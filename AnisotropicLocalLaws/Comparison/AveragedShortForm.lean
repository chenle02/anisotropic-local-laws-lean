import AnisotropicLocalLaws.Comparison.UniformRegions

/-! # Averaged comparison laws with the error `Ψ² / (g + Ψ)`

`compErr_le_shortErr` bounds the comparison error `compErr` by a constant multiple of
`Ψ² / (g + Ψ)` when `Im m ≥ c Im z` and `Im z ≥ 1/n`.
`averaged_short_uniform_edge`, `averaged_short_uniform_ext` and `averaged_short_uniform_bulk`
give the averaged law with this error on the regular edge, exterior and regular bulk domains,
beyond a threshold common to all admissible models.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### The deterministic comparison of the two errors -/

/-- The error `Ψ² / (g + Ψ)`. -/
noncomputable def shortErr {U : ℕ → Type*} (z : ∀ n, U n → ℂ) (im_m g : ∀ n, U n → ℝ)
    (n : ℕ) (u : U n) : ℝ :=
  PsiT z im_m n u ^ 2 / (g n u + PsiT z im_m n u)

/-- The constant in `Cm n^(-1/2) + Ψ ≤ shortJ c Cm * Ψ`. -/
noncomputable def shortJ (c Cm : ℝ) : ℝ := Cm / √c + 1

/-- The constant in `Φ ≤ shortL c Cm P * Ψ`, where `Ψ ≤ P`. -/
noncomputable def shortL (c Cm P : ℝ) : ℝ := (1 + shortJ c Cm * P) ^ 3 * (3 * shortJ c Cm)

/-- The constant of `compErr_le_shortErr`, where `Ψ ≤ P` and `g ≤ Cg`. -/
noncomputable def shortK (c Cm P Cg : ℝ) : ℝ := 3 * (Cg + P) + shortL c Cm P ^ 2

/-- If `0 ≤ Φ ≤ L Ψ` with `L ≥ 1` and `g ≥ 0`, then `Φ² / (g + Φ) ≤ L² Ψ² / (g + Ψ)`. -/
theorem sq_div_add_le_mul {Φ Ψ g L : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 < Ψ) (hg : 0 ≤ g) (hL : 1 ≤ L)
    (h : Φ ≤ L * Ψ) : Φ ^ 2 / (g + Φ) ≤ L ^ 2 * (Ψ ^ 2 / (g + Ψ)) := by
  rcases hΦ.eq_or_lt with rfl | hΦ0
  · have : 0 ≤ L ^ 2 * (Ψ ^ 2 / (g + Ψ)) := by positivity
    simpa using this
  · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hL0 : 0 < L := by linarith
    have h1 : Φ ^ 2 ≤ L ^ 2 * Ψ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hΦ h 2
    have h2 : Φ * Ψ ≤ L ^ 2 * Ψ ^ 2 := by
      have a : Φ * Ψ ≤ L * Ψ * Ψ := mul_le_mul_of_nonneg_right h hΨ.le
      have b : L * Ψ ^ 2 ≤ L ^ 2 * Ψ ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg Ψ)
      nlinarith
    have h3 : Φ ^ 2 * g ≤ L ^ 2 * Ψ ^ 2 * g := mul_le_mul_of_nonneg_right h1 hg
    have h4 : Φ * Ψ * Φ ≤ L ^ 2 * Ψ ^ 2 * Φ := mul_le_mul_of_nonneg_right h2 hΦ
    nlinarith

section Point
variable {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {im_m g : ∀ n, U n → ℝ} {n : ℕ} {u : U n}

/-- `Ψ` is positive at points of positive height. -/
theorem PsiT_pos (hn : 1 ≤ n) (hz : 0 < (z n u).im) : 0 < PsiT z im_m n u := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold PsiT
  exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (inv_pos.mpr (mul_pos hn0 hz))

/-- `Ψ² / (g + Ψ)` is nonnegative. -/
theorem shortErr_nonneg (hn : 1 ≤ n) (hz : 0 < (z n u).im) (hg : 0 ≤ g n u) :
    0 ≤ shortErr z im_m g n u :=
  div_nonneg (sq_nonneg _) (add_nonneg hg (PsiT_pos hn hz).le)

/-- `ϱ_Ψ² ≤ 2 Ψ²`. -/
theorem rho2_PsiT_le (hn : 1 ≤ n) (hz : 0 < (z n u).im) (hI : 0 ≤ im_m n u) :
    rho2 z im_m (PsiT z im_m) n u ≤ 2 * PsiT z im_m n u ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hΨ := PsiT_pos (im_m := im_m) hn hz
  set a := (n : ℝ)⁻¹ * (im_m n u / (z n u).im) with ha
  set s := ((n : ℝ) * (z n u).im)⁻¹ with hs
  have ha0 : 0 ≤ a := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hΨe : PsiT z im_m n u = √a + s := rfl
  have e : rho2 z im_m (PsiT z im_m) n u = a + PsiT z im_m n u * s := by
    unfold rho2 nrho
    rw [ha, hs, mul_inv]
    ring
  have h1 : a ≤ PsiT z im_m n u ^ 2 := by
    calc a = √a ^ 2 := (Real.sq_sqrt ha0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by rw [hΨe]; linarith) 2
  have h2 : PsiT z im_m n u * s ≤ PsiT z im_m n u * PsiT z im_m n u :=
    mul_le_mul_of_nonneg_left (by rw [hΨe]; linarith [Real.sqrt_nonneg a]) hΨ.le
  rw [e]
  nlinarith

/-- `√c n^(-1/2) ≤ Ψ` when `Im m ≥ c Im z`. -/
theorem sqrt_mul_le_PsiT {c : ℝ} (hn : 1 ≤ n) (hz : 0 < (z n u).im)
    (him : c * (z n u).im ≤ im_m n u) :
    √c * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ PsiT z im_m n u := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : √c * (n : ℝ) ^ (-(1 / 2 : ℝ)) = √((n : ℝ)⁻¹ * c) := by
    rw [Real.rpow_neg hn0.le, ← Real.sqrt_eq_rpow, mul_comm,
      Real.sqrt_mul (inv_nonneg.mpr hn0.le), Real.sqrt_inv]
  rw [e]
  refine le_trans (Real.sqrt_le_sqrt ?_)
    (le_add_of_nonneg_right (inv_nonneg.mpr (mul_nonneg hn0.le hz.le)))
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hz).mpr him) (inv_nonneg.mpr hn0.le)

/-- If `Im m ≥ c Im z`, `Ψ ≤ P` and `0 ≤ g ≤ Cg`, then the comparison error `compErr`
is at most a constant multiple of `Ψ² / (g + Ψ)`. -/
theorem compErr_le_shortErr {c Cm P Cg : ℝ} (hc : 0 < c) (hCm : 0 ≤ Cm) (hn : 1 ≤ n)
    (hz : 0 < (z n u).im) (him : c * (z n u).im ≤ im_m n u) (hP : PsiT z im_m n u ≤ P)
    (hg : 0 ≤ g n u) (hgC : g n u ≤ Cg) :
    compErr z im_m g Cm n u ≤ shortK c Cm P Cg * shortErr z im_m g n u := by
  have hI : 0 ≤ im_m n u := (mul_pos hc hz).le.trans him
  have hΨ := PsiT_pos (im_m := im_m) hn hz
  have hρ := rho2_PsiT_le hn hz hI
  set Ψ := PsiT z im_m n u with hΨd
  set x := (n : ℝ) ^ (-(1 / 2 : ℝ)) with hx
  have hx0 : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hs : 0 < √c := Real.sqrt_pos.mpr hc
  set J := shortJ c Cm with hJ
  have hJ1 : 1 ≤ J := le_add_of_nonneg_left (by positivity)
  have hJ0 : 0 < J := by linarith
  have hφ : Cm * x + Ψ ≤ J * Ψ := by
    have h1 := mul_le_mul_of_nonneg_left (sqrt_mul_le_PsiT hn hz him)
      (show 0 ≤ Cm / √c by positivity)
    have h2 : Cm / √c * (√c * x) = Cm * x := by field_simp
    rw [h2] at h1
    have h3 : J * Ψ = Cm / √c * Ψ + Ψ := by rw [hJ, shortJ]; ring
    rw [h3]; linarith
  have hP0 : 0 < P := hΨ.trans_le hP
  -- the size of `Φ`
  set φ : ∀ n, U n → ℝ := fun n u => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) + PsiT z im_m n u
  have hφv : φ n u = Cm * x + Ψ := rfl
  have hφ0 : 0 ≤ φ n u := by rw [hφv]; positivity
  have hr : rho2 z im_m φ n u ≤ (2 * J * Ψ) ^ 2 := by
    have h1 : rho2 z im_m φ n u ≤ rho2 z im_m (fun n u => J * PsiT z im_m n u) n u := by
      unfold rho2 nrho
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hz.le)
        (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact add_le_add le_rfl hφ
    have h2 := rho2_const_mul_le (z := z) (im_m := im_m) (n := n) (u := u)
      (PsiT z im_m) hJ1 hz hI
    have h3 : J * rho2 z im_m (PsiT z im_m) n u ≤ J * (2 * Ψ ^ 2) :=
      mul_le_mul_of_nonneg_left hρ hJ0.le
    have h4 : J * (2 * Ψ ^ 2) ≤ (2 * J * Ψ) ^ 2 := by
      have : J ≤ J ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg Ψ), sq_nonneg (J * Ψ)]
    linarith
  have hrr : rr z im_m φ n u ≤ 2 * J * Ψ := by
    unfold rr
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hr⟩
  have hrr0 : 0 ≤ rr z im_m φ n u := Real.sqrt_nonneg _
  set Φ := PhiT z im_m φ (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) n u
  have hΦv : Φ = (1 + φ n u) ^ 3 * (Cm * x + rr z im_m φ n u) := rfl
  have hΦ0 : 0 ≤ Φ := by rw [hΦv]; positivity
  set L := shortL c Cm P with hL
  have hΦL : Φ ≤ L * Ψ := by
    have h1 : 1 + φ n u ≤ 1 + J * P := by
      rw [hφv]; linarith [mul_le_mul_of_nonneg_left hP hJ0.le]
    have h2 : Cm * x + rr z im_m φ n u ≤ 3 * J * Ψ := by linarith
    calc Φ ≤ (1 + J * P) ^ 3 * (3 * J * Ψ) := by
          rw [hΦv]
          exact mul_le_mul (pow_le_pow_left₀ (by linarith) h1 3) h2 (by positivity)
            (by positivity)
      _ = L * Ψ := by rw [hL, shortL]; ring
  have hL1 : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ (1 + J * P) ^ 3 := one_le_pow₀ (by nlinarith [mul_pos hJ0 hP0])
    have h2 : (1 : ℝ) ≤ 3 * J := by linarith
    rw [hL, shortL]
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hthird := sq_div_add_le_mul hΦ0 hΨ hg hL1 hΦL
  -- `Ψ² ≤ (Cg + P) Ψ² / (g + Ψ)`
  have hsq : Ψ ^ 2 ≤ (Cg + P) * (Ψ ^ 2 / (g n u + Ψ)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity), mul_comm (Cg + P)]
    exact mul_le_mul_of_nonneg_left (add_le_add hgC hP) (sq_nonneg _)
  change rho2 z im_m (PsiT z im_m) n u + Ψ ^ 2 + Φ ^ 2 / (g n u + Φ) ≤
    (3 * (Cg + P) + L ^ 2) * (Ψ ^ 2 / (g n u + Ψ))
  rw [add_mul, mul_assoc 3]
  linarith

end Point

/-! ### The averaged law on a sequence of domains -/

section General
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct τ τA τ' c₀ K cm Cg : ℝ} {Atoms : ℕ → Set ℝ}
  {e l r : ℕ → ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- An averaged law with the error `compErr` gives the averaged law with the error
`Ψ² / (g + Ψ)`, under a lower bound for `Im m` and a bounded separation function. -/
theorem averaged_short_of_compErr {Cm : ℝ} (hCm : 0 ≤ Cm)
    (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (hg0 : ∀ n (u : DomLab N S n), 0 ≤ g n u.1)
    (hgC : ∀ n (u : DomLab N S n), g n u.1 ≤ Cg)
    (hcm : 0 < cm) (him : ∀ n (u : DomLab N S n), cm * u.1.im ≤ (mdet (B n) (A n) u.1).im)
    (h : ODom μ (fun n (u : DomLab N S n) ω => mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => compErr (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => g n u.1) Cm n u)) :
    ODom μ (fun n (u : DomLab N S n) ω => mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => shortErr (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => g n u.1) n u) := by
  refine SDom.of_const_mul (shortK cm Cm (K + 1) Cg) (fun n u _ => ?_)
    (SDom.mono_right h fun n u _ => ?_)
  · exact shortErr_nonneg (D.pos n u) (D.im_z n u) (hg0 n u)
  · exact compErr_le_shortErr hcm hCm (D.pos n u) (D.im_z n u) (him n u) (D.PsiT_le hη n u)
      (hg0 n u) (hgC n u)

/-- The averaged law with the error `Ψ² / (g + Ψ)`, `g = √(|Re z - e| + Im z)`, on a
sequence of regular edge domains. -/
theorem averaged_short_edge (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEvAS μ p Zt χt C4t ct)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (ThetaEdgeN τ τA τ' Atoms e n).Nonempty →
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    ODom μ (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => shortErr (fun n (u : DomLab N (ThetaEdgeN τ τA τ' Atoms e) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun n u => gEdge e n u.1) n u) := by
  have h := comparison_general_edge_test H E hτ hτ1 hτ' hN hR
  have hs : ∀ n, ∃ he, N ≤ n → (edgeStrip τ τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) he := fun n => by
    by_cases h : N ≤ n ∧ (edgeStrip τ τ τA τ' Atoms e n).Nonempty
    · obtain ⟨x, hx⟩ := hR n h.1 (by rw [← edgeStrip_self]; exact h.2)
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose he hhe using hs
  rw [← edgeStrip_self] at h ⊢
  exact averaged_short_of_compErr (g := gEdge e) (Cg := √(τ' + τ⁻¹)) (by positivity)
    (H.strip_modelDet hτ le_rfl hτ1.le hτ' hN hhe)
    (edgeStrip.eta_ge hτ hN) (fun _ _ => Real.sqrt_nonneg _)
    (fun _ u => Real.sqrt_le_sqrt (add_le_add u.2.2.2.2 u.2.2.1.2.2.2.1))
    (stripClo_pos hτ H.tau_pos hτ) (H.strip_im hτ le_rfl hτ1.le hτ' hN hhe) h

/-- The averaged law with the error `Ψ² / (1 + Ψ)` on a sequence of regular bulk domains. -/
theorem averaged_short_bulk (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (E : SuppEvAS μ p Zt χt C4t ct)
    (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
    ODom μ (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => shortErr (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) n u) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  exact averaged_short_of_compErr (g := fun _ _ => 1) (Cg := 1) (by positivity)
    (H.imh_modelDet V hτ hN w0 w1 hh) (V.eta_ge hτ hN) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) (cm := imhLow (bulkOm c₀ τ') τ τ₀ * τ)
    (mul_pos (imhLow_pos w0 hτ H.tau_pos) hτ)
    (fun _ u => H.imh_im V hτ hN w0 w1 hh u.2.1 u.2.2)
    (comparison_general_bulk_test H E hτ hτ1 h' h1' hN hc hR)

/-- The averaged law with the error `Ψ² / (1 + Ψ)` on a sequence of exterior domains. -/
theorem averaged_short_exterior (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (E : SuppEvAS μ p Zt χt C4t ct) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ') (h1' : τ' < 1) :
    ODom μ (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        mn (B n) (A n) u.1 (Zt n ω) - mdet (B n) (A n) u.1)
      (fun n u _ => shortErr (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) (fun _ _ => 1) n u) :=
  averaged_short_of_compErr (g := fun _ _ => 1) (Cg := 1) (by positivity)
    (H.ext_modelDet hτ hτ1 h' h1') (ThetaExt.eta_ge hτ) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) (cm := τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2)
    (by have := H.tau_pos; have := imhH_pos hτ H.tau_pos; positivity)
    (fun _ u => (H.ext_im hτ h' u.2.1 u.2.2).1)
    (comparison_general_exterior_test (τA := τA) (Atoms := Atoms) H E hτ hτ1 h' h1')

end General

/-! ### The averaged law uniformly over models -/

/-- The probability that the averaged error exceeds `n^ε Ψ(z)² / (g + Ψ(z))` is at most
`n^(-D)`, for one model and one spectral parameter. -/
def ShortLawAt {n : ℕ} (M : RowModel.{u} n) (ε D g : ℝ) (z : ℂ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * (PsiM M z ^ 2 / (g + PsiM M z)) <
    ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤ (n : ℝ) ^ (-D)

/-- The exterior averaged law with the error `Ψ² / (1 + Ψ)` holds beyond a threshold common
to all admissible models with almost sure entry bounds. -/
theorem averaged_short_uniform_ext {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, ShortLawAt M ε D 1 z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := Set ℝ) ∅
    (G := fun _ M _ => ∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ)
    (P := fun _ M At => ∀ z ∈ ThetaExtM M τ τA τ' At, ShortLawAt M ε D 1 z)
    radModel_bdd fun s x Hs hb => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have E := suppEvAS_of_modelAt hC4.le hc Hs hb
      have h := averaged_short_exterior (τA := τA) (Atoms := x) H E hτ hτ1 h' h1'
      filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact hn ⟨z, hn1, hz⟩
  filter_upwards [key] with n hn M HM hb At
  exact hn M At HM hb

/-- The averaged law with the error `Ψ² / (g + Ψ)`, `g = √(|Re z - x| + Im z)`, holds beyond
a threshold common to all admissible models with almost sure entry bounds, all regular edges
`x`, and all points of the edge domain. -/
theorem averaged_short_uniform_edge {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaEdgeM n τ τA τ' At x, ShortLawAt M ε D (√(|z.re - x| + z.im)) z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := ℝ × Set ℝ)
    (τ⁻¹ + τ' + 1, ∅)
    (G := fun n M w => (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) ∧
      ((ThetaEdgeM n τ τA τ' w.2 w.1).Nonempty →
        ∃ he, IsRegularEdge M.B M.A τ w.1 he))
    (P := fun n M w => ∀ z ∈ ThetaEdgeM n τ τA τ' w.2 w.1,
      ShortLawAt M ε D (√(|z.re - w.1| + z.im)) z)
    (fun n => ⟨radModel_bdd n, by
      rintro ⟨w, hw⟩
      have h1 := (abs_le.mp hw.1.2.1).2
      have h2 := (abs_le.mp hw.2).1
      linarith⟩)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have E := suppEvAS_of_modelAt hC4.le hc Hs (fun n => (hG n).1)
      have h := averaged_short_edge (τA := τA) (Atoms := fun n => (x n).2)
        (e := fun n => (x n).1) (N := 1) H E hτ hτ1 hτ' le_rfl
        (fun n _ => (hG n).2)
      filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact hn ⟨z, hn1, hz⟩
  filter_upwards [key] with n hn M HM hb x hx At
  exact hn M (x, At) HM ⟨hb, fun _ => hx⟩

/-- The bulk averaged law with the error `Ψ² / (1 + Ψ)` holds beyond a threshold common to
all admissible models with almost sure entry bounds and all regular bulk intervals with the
fixed positive lower bound. -/
theorem averaged_short_uniform_bulk {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaBulkM n τ τA τ' At l u, ShortLawAt M ε D 1 z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := (ℝ × ℝ) × Set ℝ)
    ((0, 0), ∅)
    (G := fun n M w => (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) ∧
      ((ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
        ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2)))
    (P := fun n M w => ∀ z ∈ ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2, ShortLawAt M ε D 1 z)
    (fun n => ⟨radModel_bdd n, by
      rintro ⟨w, hw⟩
      have h1 : (0 : ℝ) + τ' ≤ w.re := hw.2.1
      have h2 : w.re ≤ 0 - τ' := hw.2.2
      linarith⟩)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have E := suppEvAS_of_modelAt hC4.le hc Hs (fun n => (hG n).1)
      have h := averaged_short_bulk (τA := τA) (Atoms := fun n => (x n).2)
        (l := fun n => (x n).1.1) (r := fun n => (x n).1.2) (N := 1)
        H E hτ hτ1 h' h1' le_rfl hc₀ (fun n _ => (hG n).2)
      filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact hn ⟨z, hn1, hz⟩
  filter_upwards [key] with n hn M HM hb l u c hR hc0 At
  exact hn M ((l, u), At) HM ⟨hb, fun _ => ⟨c, hR, hc0⟩⟩

end AnisotropicLocalLaws
