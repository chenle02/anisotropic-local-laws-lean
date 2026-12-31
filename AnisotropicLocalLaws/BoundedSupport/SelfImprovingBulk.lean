import AnisotropicLocalLaws.LocalLaw.EdgeAndBulk

/-! # Improvement on exterior and regular bulk domains

`SelfImpLaw` collects improved averaged, auxiliary scalar, and anisotropic bounds.
`Model.selfImp_dom` obtains them from scalar stability on a vertically closed domain.
`self_improving_bulk` specializes the result to regular bulk intervals.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Defs
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Improved averaged, auxiliary scalar, and anisotropic error bounds on a domain,
with improved profile `PhiT` and stability function `g`. -/
def SelfImpLaw (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (g φ : ℕ → ℂ → ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  SDom μ (fun n (u : DomLab N S n) ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ =>
        PhiT (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im)
            (fun n u => φ n u.1) χ n u ^ 2 /
          (g n u.1 + PhiT (fun n (u : DomLab N S n) => u.1)
            (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u)) ∧
    SDom μ (fun n (u : DomLab N S n) ω =>
        ‖qn (B n) (A n) u.1 (Z n ω) - phi (A n) (mdet (B n) (A n) u.1)‖)
      (fun n u _ => PhiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u) ∧
    ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
        Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => PhiT (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u)

end Defs

/-! ### Constant-scale stability on vertical grids -/

section Stab
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- A positive stability-factor lower bound gives constant-scale stability on
the vertical grids of each height level. -/
theorem Model.gstab_dom_D {τ : ℝ} (hτ0 : 0 < τ) {S : ℕ → Set ℂ} (V : VertDom τ S) {N : ℕ}
    {φ : ∀ n, DomLab N S n → ℝ} (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ K)
    {cD : ℝ} (hcD : 0 < cD)
    (hD : ∀ n, N ≤ n → ∀ w ∈ S n, cD ≤ ‖1 - Sfac1 (B n) (A n) w (mdet (B n) (A n) w)
      (mdet (B n) (A n) w) * Sfac2 (A n) (mdet (B n) (A n) w) (mdet (B n) (A n) w)‖)
    {M : ℕ} (hM : GridOK τ M) (hNM : N ≤ M) (δ₁ : ℝ) (k : ℕ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ GStab (fun n (u : Lev M S δ₁ k n) => levSeg hM.1 V u)
      (AdmS fun n (u : Lev M S δ₁ k n) => u.1)
      (fun n u ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) w.1 (Z n ω)) w.1‖) (fun _ _ => 1) C0 := by
  have hK0 : 0 < K := by linarith [H.one_le]
  have hκm : 0 < 1 / K := one_div_pos.mpr hK0
  have hr : 0 < 1 / (4 * K ^ 5) := by positivity
  have H' : Model μ p B A Z (fun n (u : Lev M S δ₁ k n) => u.1)
      (fun n u => φ n ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩) K :=
    H.comap (fun n (u : Lev M S δ₁ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩)
  obtain ⟨L, lam, hL1, hLL, hKL, hlam0, hlamr, hlam⟩ := radius_choice hcD hr (2 * K) K
  refine ⟨4 / cD, by positivity, ?_⟩
  exact H'.gstab_of_D (fun n u => levSeg hM.1 V u) (fun n u => levSeq hM.1 V u)
    (fun n u => levJ τ u) (fun n u j _ => levSeq_mem hM.1 V u j)
    (fun n u => levSeq_last hM.1 V u) (fun n u => levSeq_top hM V u)
    (s := fun n => (n : ℝ) ^ (-3 : ℝ))
    (fun n u j hj => levSeq_gap hτ0.le hM.1 V u hj) hK0.le
    (fun n w w' => H'.hmlip_K n w w') hκm (fun n u => H'.hmκ_top n u)
    (fun n u => H'.hmY_sq n u) hcD hL1 hKL hlam0
    (fun n u => hD n (hNM.trans u.2.1) _ u.2.2.1)
    (fun n u v hv hvl => by
      obtain ⟨h1, h2⟩ := H'.hpert_of_le le_rfl n u v hv (hvl.trans hlamr)
      exact ⟨h1.trans hLL, h2.trans hLL⟩)
    hlam (gap_small _ (half_pos hlam0))

/-- A bound of the parameter imaginary part by a constant times height gives
constant-scale stability on the vertical grids of each height level. -/
theorem Model.gstab_dom_iii {τ : ℝ} (hτ0 : 0 < τ) {S : ℕ → Set ℂ} (V : VertDom τ S) {N : ℕ}
    {φ : ∀ n, DomLab N S n → ℝ} (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ K)
    {C : ℝ} (hC0 : 0 < C)
    (hC : ∀ n, N ≤ n → ∀ w ∈ S n, (w - phi (A n) (mdet (B n) (A n) w)).im ≤ C * w.im)
    {M : ℕ} (hM : GridOK τ M) (hNM : N ≤ M) (δ₁ : ℝ) (k : ℕ) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ GStab (fun n (u : Lev M S δ₁ k n) => levSeg hM.1 V u)
      (AdmS fun n (u : Lev M S δ₁ k n) => u.1)
      (fun n u ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) w.1 (Z n ω)) w.1‖) (fun _ _ => 1) C0 := by
  have hK0 : 0 < K := by linarith [H.one_le]
  have hκm : 0 < 1 / K := one_div_pos.mpr hK0
  have hr : 0 < 1 / (4 * K ^ 5) := by positivity
  have H' : Model μ p B A Z (fun n (u : Lev M S δ₁ k n) => u.1)
      (fun n u => φ n ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩) K :=
    H.comap (fun n (u : Lev M S δ₁ k n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩)
  obtain ⟨L, lam, hL1, hLL, hKL, hlam0, hlamr, hlam⟩ :=
    radius_choice (one_div_pos.mpr hC0) hr (2 * K) K
  refine ⟨4 / (1 / C), by positivity, ?_⟩
  exact H'.gstab_iii (fun n u => levSeg hM.1 V u) (fun n u => levSeq hM.1 V u)
    (fun n u => levJ τ u) (fun n u j _ => levSeq_mem hM.1 V u j)
    (fun n u => levSeq_last hM.1 V u) (fun n u => levSeq_top hM V u)
    (s := fun n => (n : ℝ) ^ (-3 : ℝ))
    (fun n u j hj => levSeq_gap hτ0.le hM.1 V u hj) hK0.le
    (fun n w w' => H'.hmlip_K n w w') hκm (fun n u => H'.hmκ_top n u)
    (fun n u => H'.hmY_sq n u) hC0 hL1 hKL hlam0
    (fun n u => hC n (hNM.trans u.2.1) _ u.2.2.1)
    (fun n u v hv hvl => by
      obtain ⟨h1, h2⟩ := H'.hpert_of_le le_rfl n u v hv (hvl.trans hlamr)
      exact ⟨h1.trans hLL, h2.trans hLL⟩)
    hlam (gap_small _ (half_pos hlam0))

end Stab

/-! ### Improvement on a spectral domain -/

section Core
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- A polynomially small initial profile, nonincreasing in height, and stability on vertical grids
give the improved averaged, auxiliary scalar, and anisotropic bounds on the domain. -/
theorem Model.selfImp_dom {χ : ℕ → ℝ} {C4 cχ τ c : ℝ} (hτ0 : 0 < τ) (hc : 0 < c)
    {S : ℕ → Set ℂ} (V : VertDom τ S) {N M : ℕ} (hM : GridOK τ M) (hNM : N ≤ M)
    {φ₀ : ∀ n, DomLab N S n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N S n) => u.1) φ₀ K) (E : Entries μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) (g φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ S n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => φ n u.1))
    (hg : ∀ n, N ≤ n → ∀ w ∈ S n, 0 ≤ g n w) {C0 δ₁ : ℝ} (hC0 : 0 ≤ C0) (hδ₁ : 0 < δ₁)
    (hS : GStab (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => levSeg hM.1 V u)
      (AdmS fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => u.1)
      (fun n u ω => ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) w.1 (Z n ω)) w.1‖)
      (fun n u => g n u.1) C0)
    {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n, N ≤ n → ∀ w ∈ S n, cm * w.im ≤ (mdet (B n) (A n) w).im)
    (hmono : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im →
      (mdet (B n) (A n) w').im / w'.im ≤ (mdet (B n) (A n) w).im / w.im) :
    SelfImpLaw μ p B A Z χ g φ N S := by
  have H' : Model μ p B A Z (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => u.1)
      (fun n u => φ n u.1) K :=
    (H.withPhi (φ' := fun n u => φ n u.1) (fun n u => hφ0 n u.2.1 u.1 u.2.2) hJ).comap
      (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => ⟨u.1, hNM.trans u.2.1, u.2.2.1⟩)
  have hY : ∀ n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n), (mdet (B n) (A n) u.1).im ≤ max (K ^ 2) 0 :=
    fun n u => (Complex.im_le_norm _).trans ((H'.hmY_sq n u).trans (le_max_left _ _))
  have hη : ∀ᶠ n : ℕ in atTop, ∀ u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n, (n : ℝ) ^ (-1 + τ) ≤ u.1.im :=
    Eventually.of_forall fun n u => lev_low V u
  have hη1 : ∀ᶠ n : ℕ in atTop, ∀ u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n, (n : ℝ)⁻¹ ≤ u.1.im :=
    Eventually.of_forall fun n u => lev_im_inv hτ0.le hM.1 V u
  have hφs' : ∀ᶠ n : ℕ in atTop, ∀ u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n, φ n u.1 ≤ (n : ℝ) ^ (-c₁) := by
    filter_upwards [hφs] with n h u using h u.1 u.2.2.1
  have hφ1 : ∀ᶠ n : ℕ in atTop, ∀ u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n, φ n u.1 ≤ 1 := by
    filter_upwards [hφs', eventually_one_le_natCast] with n h hn u
    exact (h u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hρ := rho2_le_one_of (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => u.1)
    (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) hτ0 (le_max_right (K ^ 2) 0) hη
    hY hφ1
  have hs : ∀ᶠ n : ℕ in atTop, ∀ u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n,
      (1 + φ n u.1) * χ n ≤ (n : ℝ) ^ (-(c / 2)) := by
    filter_upwards [hχ, hφ1, eventually_le_rpow 2 (half_pos hc), eventually_one_le_natCast]
      with n h1 h2 h3 hn u
    have h0 : (0 : ℝ) < n := by linarith
    have hχ0 := E.χ_nonneg n
    have hcp : 0 < (n : ℝ) ^ (-c) := Real.rpow_pos_of_pos h0 _
    calc (1 + φ n u.1) * χ n ≤ 2 * χ n := mul_le_mul_of_nonneg_right (by linarith [h2 u]) hχ0
      _ ≤ 2 * (n : ℝ) ^ (-c) := by linarith
      _ ≤ (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right h3 hcp.le
      _ = (n : ℝ) ^ (-(c / 2)) := by rw [← Real.rpow_add h0]; congr 1; ring
  have hmin : 0 < min c (τ / 2) := lt_min hc (by positivity)
  have r := H'.self_improving (E.withExp (half_pos hc)) hρ hs hη1 (δ₀ := min c (τ / 2) / 5)
    (by positivity) (by linarith) (le_max_right (K ^ 2) 0) hη hY hχ hc₁ hφs' hS hC0
    (levSeg_card_le hτ0.le hM.1 V _) (fun n u => hg n (hNM.trans u.2.1) _ u.2.2.1) hcm
    (fun n u => him n (hNM.trans u.2.1) _ u.2.2.1)
    (fun n w w' hre hle => ⟨hmono n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1 hre hle,
      hφm n (hNM.trans w.2.1) _ w.2.2.1 _ w'.2.2.1 hre hle⟩)
  have r3 : ODomMat μ (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) ω =>
        JmP B A (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => u.1) Z n u ω)
      (fun n u _ => PhiT (fun n (u : Lev M S δ₁ ⌈1 / δ₁⌉₊ n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => φ n u.1) χ n u) :=
    odom_of_ball r.2.2
  have hl := exists_lev_top hτ0.le V hδ₁ (N := N) hM.1
  refine ⟨SDom.of_lift r.1 (hl.mono fun n hn u => ?_),
    SDom.of_lift r.2.1 (hl.mono fun n hn u => ?_), ODomMat.of_lift r3 (hl.mono fun n hn u => ?_)⟩
  all_goals
    obtain ⟨v, hv⟩ := hn u
    refine ⟨v, ?_, ?_⟩ <;> simp only [PhiT, rr, rho2, nrho, JmP, hv]

end Core

/-! ### Exterior and regular bulk domains -/

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χt : ℕ → ℝ} {C4t ct : ℝ}

/-- On an exterior domain, a polynomially small anisotropic profile, nonincreasing in
height, improves to the three bounds with constant stability scale. -/
theorem self_improving_ext (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (E : Entries μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, 1 ≤ n → ∀ w ∈ ThetaExt p B A τ τA τ' Atoms n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ ThetaExt p B A τ τA τ' Atoms n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, 1 ≤ n → ∀ w ∈ ThetaExt p B A τ τA τ' Atoms n,
      ∀ w' ∈ ThetaExt p B A τ τA τ' Atoms n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt (fun _ _ => 1) φ 1 (ThetaExt p B A τ τA τ' Atoms) := by
  have h0 := H.tau_pos
  have hH := imhH_pos hτ h0
  have V : VertDom τ (ThetaExt p B A τ τA τ' Atoms) := vertDom_out τ τA τ' Atoms _
  have M0 := (H.ext_modelDet (τA := τA) (Atoms := Atoms) hτ hτ1 h' h1').model_of_entries E hχ
    (ThetaExt.eta_ge hτ)
  obtain ⟨M, hM, hNM, -⟩ := exists_gridOK hτ hτ1 1 one_pos
  obtain ⟨C0, hC0, hS⟩ := M0.gstab_dom_iii hτ V (C := (τ₀⁻¹ + imhH τ τ₀) ^ 2 / τ' ^ 2)
    (by positivity) (fun n hn w hw => (H.ext_im hτ h' hn hw).2) hM hNM 1 ⌈1 / (1 : ℝ)⌉₊
  exact M0.selfImp_dom hτ E.c_pos V hM hNM E hχ (fun _ _ => 1) φ hφ0 hc₁ hφs hφm hJ
    (fun _ _ _ _ => zero_le_one) hC0 (δ₁ := 1) one_pos hS
    (cm := τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2) (by positivity)
    (fun n hn w hw => (H.ext_im hτ h' hn hw).1)
    (fun n hn w hw w' _ hre him => by
      obtain ⟨_, _, -⟩ := H.at_size hn
      exact im_mdet_div_le (H.symm_B n) (H.symm_A n) hre hw.1.1 him)

/-- On regular bulk intervals with a common positive regularity bound, a polynomially
small anisotropic profile, nonincreasing in height, improves to the three bounds with constant
stability scale. -/
theorem self_improving_bulk {c₀ : ℝ} {l r : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2))
    (E : Entries μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ ThetaBulkN τ τA τ' Atoms l r n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ ThetaBulkN τ τA τ' Atoms l r n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ ThetaBulkN τ τA τ' Atoms l r n,
      ∀ w' ∈ ThetaBulkN τ τA τ' Atoms l r n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt (fun _ _ => 1) φ N (ThetaBulkN τ τA τ' Atoms l r) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have h0 := H.tau_pos
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  have M0 := (H.imh_modelDet V hτ hN w0 w1 hh).model_of_entries E hχ (V.eta_ge hτ hN)
  obtain ⟨M, hM, hNM, -⟩ := exists_gridOK hτ hτ1 N one_pos
  obtain ⟨C0, hC0, hS⟩ := M0.gstab_dom_D hτ V (cDbulk_pos w0 hτ h0)
    (fun n hn w hw => (H.imh_pt V hτ hN w0 w1 hh hn hw).2.2.2) hM hNM 1 ⌈1 / (1 : ℝ)⌉₊
  exact M0.selfImp_dom hτ E.c_pos V hM hNM E hχ (fun _ _ => 1) φ hφ0 hc₁ hφs hφm hJ
    (fun _ _ _ _ => zero_le_one) hC0 (δ₁ := 1) one_pos hS (mul_pos (imhLow_pos w0 hτ h0) hτ)
    (fun n hn w hw => H.imh_im V hτ hN w0 w1 hh hn hw)
    (fun n hn w hw w' _ hre him => by
      obtain ⟨_, _, -⟩ := H.at_size (hN.trans hn)
      exact im_mdet_div_le (H.symm_B n) (H.symm_A n) hre (V.im_pos n w hw) him)

end ModelSection

end AnisotropicLocalLaws
