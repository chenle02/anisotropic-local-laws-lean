import AnisotropicLocalLaws.BoundedSupport.EdgeSet
import AnisotropicLocalLaws.LocalLaw.Main

/-! # Bulk and exterior local laws for bounded support arrays

`ModelSeq.bulk_Psi_pt` and `ModelSeq.ext_Psi_pt` identify the control-parameter scales.
`truncated_bulk_const` gives local laws on bulk intervals with a common regularity bound.
`truncated_exterior` gives anisotropic and averaged local laws on the exterior domain.
-/


open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

/-! ### Control-parameter comparison constants -/

/-- The constant `c` of `Ψ ≥ c/√(nη)` in a regular bulk component with `c_{τ,τ'/2} ≥ c₀`. -/
noncomputable def bulkPsiLo (τ₀ τ τ' c₀ : ℝ) : ℝ := √(imhLow (bulkOm c₀ τ') τ τ₀)

/-- The constant `C` of `Ψ ≤ C/√(nη)` in a regular bulk component with `c_{τ,τ'/2} ≥ c₀`. -/
noncomputable def bulkPsiUp (τ₀ τ' c₀ : ℝ) : ℝ := √(1 / (τ₀ * bulkOm c₀ τ')) + 1

/-- The constant `c` of `Ψ ≥ c (1/√n + 1/(nη))` on `Θ^out`. -/
noncomputable def extPsiLo (τ₀ τ : ℝ) : ℝ := min 1 √(τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2)

/-- The constant `C` of `Ψ ≤ C (1/√n + 1/(nη))` on `Θ^out`. -/
noncomputable def extPsiUp (τ₀ τ' : ℝ) : ℝ := max 1 √(τ₀⁻¹ / τ' ^ 2)

/-- The lower bulk comparison constant is positive. -/
theorem bulkPsiLo_pos {τ₀ τ τ' c₀ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (h' : 0 < τ') (h1' : τ' < 1)
    (hc : 0 < c₀) : 0 < bulkPsiLo τ₀ τ τ' c₀ :=
  Real.sqrt_pos.mpr (imhLow_pos (bulkOm_mem hc h' h1').1 hτ h0)

/-- The upper bulk comparison constant is positive. -/
theorem bulkPsiUp_pos (τ₀ τ' c₀ : ℝ) : 0 < bulkPsiUp τ₀ τ' c₀ := by
  have := Real.sqrt_nonneg (1 / (τ₀ * bulkOm c₀ τ'))
  unfold bulkPsiUp
  linarith

/-- The lower exterior comparison constant is positive. -/
theorem extPsiLo_pos {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) : 0 < extPsiLo τ₀ τ := by
  have := imhH_pos hτ h0
  exact lt_min one_pos (Real.sqrt_pos.mpr (by positivity))

/-- The upper exterior comparison constant is positive. -/
theorem extPsiUp_pos (τ₀ τ' : ℝ) : 0 < extPsiUp τ₀ τ' := lt_max_of_lt_left one_pos

section Det
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ} {N : ℕ}

/-- At a point of a regular bulk interval with the stated uniform lower bound, `PsiT`
is comparable to `1/√(n*η)` with the defined constants. -/
theorem ModelSeq.bulk_Psi_pt (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (h' : 0 < τ')
    (h1' : τ' < 1) (hc : 0 < c₀) (hN : 1 ≤ N) (n : ℕ)
    (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) {c : ℝ → ℝ}
    (hreg : RegBulk (B n) (A n) (l n) (r n) τ c) (hc0 : c₀ ≤ c (τ' / 2)) :
    bulkPsiLo τ₀ τ τ' c₀ * (√((n : ℝ) * u.1.im))⁻¹ ≤
        PsiT (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
          (fun n u => (mdet (B n) (A n) u.1).im) n u ∧
      PsiT (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
          (fun n u => (mdet (B n) (A n) u.1).im) n u ≤
        bulkPsiUp τ₀ τ' c₀ * (√((n : ℝ) * u.1.im))⁻¹ := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have h0 := H.tau_pos
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hn1 : 1 ≤ n := hN.trans u.2.1
  obtain ⟨_, _, y1, y2⟩ := H.at_size hn1
  have hw := u.2.2
  have hh : bulkOm c₀ τ' ≤ (u.1 - phi (A n) (mdet (B n) (A n) u.1)).im := by
    have h := (bulk_ext_bounds_i (H.symm_B n) (H.symm_A n) hτ h' h1' h0 H.tau_lt.le (H.norm_A n)
      (H.norm_B n) y1 y2 hreg (thetaBulkN_subset _ _ _ _ _ _ n hw)).2.1.1
    refine le_trans ?_ h
    unfold bulkOm omegaB
    gcongr
  obtain ⟨-, k1, k2, -⟩ := imh_bounds (H.symm_B n) (H.symm_A n) h0 H.tau_lt.le (H.norm_A n)
    (H.norm_B n) y1 y2 w0 w1 hτ (V.im_pos n _ hw) (V.norm_le hw) hh
  have hn : (0 : ℝ) < n := by exact_mod_cast hn1
  have hη : 0 < u.1.im := V.im_pos n _ hw
  have hnη : 1 ≤ (n : ℝ) * u.1.im := by
    have h := V.eta_ge hτ hN n u
    calc (1 : ℝ) = n * (n : ℝ)⁻¹ := (mul_inv_cancel₀ hn.ne').symm
      _ ≤ n * u.1.im := mul_le_mul_of_nonneg_left h hn.le
  have hC : 0 ≤ 1 / (τ₀ * bulkOm c₀ τ') := by positivity
  have km : (mdet (B n) (A n) u.1).im ≤ 1 / (τ₀ * bulkOm c₀ τ') :=
    (Complex.im_le_norm _).trans k2
  obtain ⟨p1, p2⟩ := Psi_two_sided (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
    (fun n u => (mdet (B n) (A n) u.1).im) u (X := 1) hn hη (imhLow_pos w0 hτ h0).le hC
    (by rw [mul_one]; exact k1) (by rw [mul_one]; exact km)
  have e : √(1 / ((n : ℝ) * u.1.im)) = (√((n : ℝ) * u.1.im))⁻¹ := by
    rw [one_div, Real.sqrt_inv]
  have hs : (1 : ℝ) ≤ √((n : ℝ) * u.1.im) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hnη
  have hsx : √((n : ℝ) * u.1.im) ≤ (n : ℝ) * u.1.im := by
    have h1 := Real.mul_self_sqrt (le_trans zero_le_one hnη)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (Real.sqrt_nonneg ((n : ℝ) * u.1.im))]
  have hinv : ((n : ℝ) * u.1.im)⁻¹ ≤ (√((n : ℝ) * u.1.im))⁻¹ :=
    inv_anti₀ (lt_of_lt_of_le one_pos hs) hsx
  have hpos : 0 ≤ ((n : ℝ) * u.1.im)⁻¹ := by positivity
  rw [e] at p1 p2
  constructor
  · refine le_trans ?_ p1
    unfold bulkPsiLo
    linarith
  · refine p2.trans ?_
    unfold bulkPsiUp
    rw [add_mul, one_mul]
    linarith

/-- On the exterior domain, `PsiT` is comparable to `1/√n + 1/(n*η)`. -/
theorem ModelSeq.ext_Psi_pt (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (h' : 0 < τ') (n : ℕ)
    (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) :
    extPsiLo τ₀ τ * ((√(n : ℝ))⁻¹ + ((n : ℝ) * u.1.im)⁻¹) ≤
        PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
          (fun n u => (mdet (B n) (A n) u.1).im) n u ∧
      PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
          (fun n u => (mdet (B n) (A n) u.1).im) n u ≤
        extPsiUp τ₀ τ' * ((√(n : ℝ))⁻¹ + ((n : ℝ) * u.1.im)⁻¹) := by
  have h0 := H.tau_pos
  have hH := imhH_pos hτ h0
  obtain ⟨_, _, y1, y2⟩ := H.at_size u.2.1
  obtain ⟨-, k1, k2⟩ := ext_im_bounds (H.symm_B n) (H.symm_A n)
    (isLimitLaw_detLaw (H.symm_B n) (H.symm_A n)) hτ h0 H.tau_lt.le h' (H.norm_A n) (H.norm_B n)
    y1 y2 (ThetaExt.mem_ThetaOut u.2.2)
  have hn : (0 : ℝ) < n := by exact_mod_cast u.2.1
  have hη : 0 < u.1.im := u.2.2.1.1
  obtain ⟨p1, p2⟩ := Psi_two_sided (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
    (fun n u => (mdet (B n) (A n) u.1).im) u (X := u.1.im) hn hη
    (by positivity : 0 ≤ τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2) (by positivity : 0 ≤ τ₀⁻¹ / τ' ^ 2) k1 k2
  have e : √(u.1.im / ((n : ℝ) * u.1.im)) = (√(n : ℝ))⁻¹ := by
    have e1 : u.1.im / ((n : ℝ) * u.1.im) = (n : ℝ)⁻¹ := by field_simp
    rw [e1, Real.sqrt_inv]
  rw [e] at p1 p2
  have ha : 0 ≤ (√(n : ℝ))⁻¹ := by positivity
  have hb : 0 ≤ ((n : ℝ) * u.1.im)⁻¹ := by positivity
  constructor
  · refine le_trans ?_ p1
    have m1 : extPsiLo τ₀ τ ≤ 1 := min_le_left _ _
    have m2 : extPsiLo τ₀ τ ≤ √(τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2) := min_le_right _ _
    have q1 := mul_le_mul_of_nonneg_right m2 ha
    have q2 := mul_le_mul_of_nonneg_right m1 hb
    rw [mul_add]
    linarith
  · refine p2.trans ?_
    have m1 : (1 : ℝ) ≤ extPsiUp τ₀ τ' := le_max_left _ _
    have m2 : √(τ₀⁻¹ / τ' ^ 2) ≤ extPsiUp τ₀ τ' := le_max_right _ _
    have q1 := mul_le_mul_of_nonneg_right m2 ha
    have q2 := mul_le_mul_of_nonneg_right m1 hb
    rw [mul_add]
    linarith

end Det

section Law
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ} {l r : ℕ → ℝ} {N : ℕ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Z' : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ' : ℕ → ℝ} {C4' c' : ℝ}

/-- Bounded support arrays satisfy anisotropic and averaged local laws on bulk intervals
with a common regularity lower bound, together with the bulk control-parameter scale. -/
theorem truncated_bulk_const (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hN : 1 ≤ N) (hc : 0 < c₀)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2))
    (E : Entries μ' p Z' χ' C4' c') (hχ' : ∀ᶠ n : ℕ in atTop, χ' n ≤ (n : ℝ) ^ (-c')) :
    ODomMat μ' (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        Jmat (B n) (A n) u.1 (Z' n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ' n + PsiT (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ' (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) ω =>
        ‖mn (B n) (A n) u.1 (Z' n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => PsiAv (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
        (fun n u => infDist u.1.re (detEdges (B n) (A n))) χ' n u) ∧
    (0 < bulkPsiLo τ₀ τ τ' c₀ ∧ 0 < bulkPsiUp τ₀ τ' c₀ ∧
      ∀ n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n),
        bulkPsiLo τ₀ τ τ' c₀ * (√((n : ℝ) * u.1.im))⁻¹ ≤
            PsiT (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n u ∧
          PsiT (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n u ≤
            bulkPsiUp τ₀ τ' c₀ * (√((n : ℝ) * u.1.im))⁻¹) := by
  obtain ⟨w0, w1⟩ := bulkOm_mem hc h' h1'
  have V := vertDom_bulk τ τA τ' Atoms l r
  have hh := H.bulk_imh_ge hτ h' h1' hN Atoms l r hR
  obtain ⟨-, h2, h3⟩ := H.bddLaw_imh V hτ hτ1 hN w0 w1 hh Ω' μ' Z' χ' C4' c' E hχ'
  refine ⟨h3, ?_, bulkPsiLo_pos H.tau_pos hτ h' h1' hc, bulkPsiUp_pos _ _ _, fun n u => ?_⟩
  · exact cor_av (fun n (u : DomLab N (ThetaBulkN τ τA τ' Atoms l r) n) => u.1)
      (fun n u => infDist u.1.re (detEdges (B n) (A n))) (fun _ _ => 1) χ'
      (C := 2 * τ⁻¹ + lssC0 τ₀) E.χ_nonneg (fun n u => V.im_pos n _ u.2.2)
      (fun n u => Or.inr ⟨rfl, H.kappa_add_eta_le (hN.trans u.2.1) u.2.2.1⟩) h2
  · obtain ⟨c, hc1, hc2⟩ := hR n u.2.1 ⟨u.1, u.2.2⟩
    exact H.bulk_Psi_pt hτ h' h1' hc hN n u hc1 hc2

/-- Bounded support arrays satisfy anisotropic and averaged local laws outside the support,
together with the exterior control-parameter scale. -/
theorem truncated_exterior (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1)
    (E : Entries μ' p Z' χ' C4' c') (hχ' : ∀ᶠ n : ℕ in atTop, χ' n ≤ (n : ℝ) ^ (-c')) :
    ODomMat μ' (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        Jmat (B n) (A n) u.1 (Z' n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => χ' n + PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) n u) ∧
    SDom μ' (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) ω =>
        ‖mn (B n) (A n) u.1 (Z' n ω) - mdet (B n) (A n) u.1‖)
      (fun n u _ => PsiAv (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
        (fun n u => infDist u.1.re (detEdges (B n) (A n))) χ' n u) ∧
    (0 < extPsiLo τ₀ τ ∧ 0 < extPsiUp τ₀ τ' ∧
      ∀ n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n),
        extPsiLo τ₀ τ * ((√(n : ℝ))⁻¹ + ((n : ℝ) * u.1.im)⁻¹) ≤
            PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n u ∧
          PsiT (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
              (fun n u => (mdet (B n) (A n) u.1).im) n u ≤
            extPsiUp τ₀ τ' * ((√(n : ℝ))⁻¹ + ((n : ℝ) * u.1.im)⁻¹)) := by
  obtain ⟨-, h2, h3⟩ := H.bddLaw_ext (τA := τA) (Atoms := Atoms) hτ hτ1 h' h1' Ω' μ' Z' χ' C4' c'
    E hχ'
  refine ⟨h3, ?_, extPsiLo_pos H.tau_pos hτ, extPsiUp_pos _ _, H.ext_Psi_pt hτ h'⟩
  exact cor_av (fun n (u : DomLab 1 (ThetaExt p B A τ τA τ' Atoms) n) => u.1)
    (fun n u => infDist u.1.re (detEdges (B n) (A n))) (fun _ _ => 1) χ'
    (C := 2 * τ⁻¹ + lssC0 τ₀) E.χ_nonneg (fun n u => u.2.2.1.1)
    (fun n u => Or.inr ⟨rfl, H.kappa_add_eta_le u.2.1 u.2.2.1⟩) h2

end Law

end AnisotropicLocalLaws
