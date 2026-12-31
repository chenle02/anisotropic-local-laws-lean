import AnisotropicLocalLaws.Eigenvalues.OrderedEigenvalues

/-! # Reflection of edge counting estimates

`eig_mem_spectrum` identifies complexified eigenvalues with the real spectrum.
`law_refl` reflects an averaged local law under `(A,B) ↦ (-A,-B)`.
`counting_left_whp` gives a simultaneous counting bound below energies near
a regular least support point, using a local law and lower spectral confinement.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace AnisotropicLocalLaws

section Spec
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {e d : ℝ}

omit [DecidableEq n] in
/-- The eigenvalues of the complex form of `H` are those of the real `H = ZᵀAZ + B`. -/
theorem eig_mem_spectrum (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) (j : p) :
    (physH_hermitian hB hA Z).eigenvalues j ∈ spectrum ℝ (Zᵀ * A * Z + B) := by
  rw [add_comm]
  exact (mem_spectrum_iff_eig (physH_hermitian hB hA Z) _).mpr ⟨j, rfl⟩

end Spec

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {e he : ℕ → ℝ} {τ₀ τ τ' ε₀ : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The averaged law near `e`, for `(A,B)`, is the averaged law near `-e` for `(-A,-B)`. -/
theorem law_refl (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n)) {ε : ℝ}
    (h : SDom μ
      (U := fun n => ({z | e n - τ' ≤ z.re ∧ z.re ≤ e n + τ' ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
        z.im ≤ 1} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹)) :
    SDom μ
      (U := fun n => ({z | -e n - τ' ≤ z.re ∧ z.re ≤ -e n + τ' ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
        z.im ≤ 1} : Set ℂ))
      (fun n z ω => ‖mn (-B n) (-A n) z (Z n ω) - mdet (-B n) (-A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹) := by
  intro δ hδ D hD
  filter_upwards [h δ hδ D hD, H, eventually_natCast_pos] with n hn hE h0
  rintro ⟨z, z1, z2, z3, z4⟩
  obtain ⟨_, _⟩ := hE.nonempty
  have hz : 0 < z.im := (Real.rpow_pos_of_pos h0 _).trans_le z3
  have hu := hn ⟨-conj z, by
    simp only [mem_ofPred_eq, Complex.neg_re, Complex.conj_re, Complex.neg_im, Complex.conj_im,
      neg_neg]
    exact ⟨by linarith, by linarith, z3, z4⟩⟩
  refine le_trans (le_of_eq ?_) hu
  congr 1
  ext ω
  simp only [mem_ofPred_eq, Complex.neg_im, Complex.conj_im, neg_neg]
  rw [mn_refl (hB n) (hA n) hz, mdet_refl (hB n) (hA n) hz, neg_sub_neg, ← map_sub,
    RCLike.norm_conj, norm_sub_rev]

/-- An averaged local law near a regular least support point and lower spectral
confinement give, with high probability,
`|#{j : λ_j ≤ E} - pF((-∞,E])| ≤ n^δ` for all `E ≤ e + τ'` simultaneously. -/
theorem counting_left_whp (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n))
    (hmin : ∀ᶠ n : ℕ in atTop, IsLeast (detLaw (B n) (A n)).support (e n))
    (hτ' : 0 < τ') (hτT : τ' ≤ edgeTau τ₀ τ)
    (hlaw : ∀ ε : ℝ, 0 < ε → ε < τ → SDom μ
      (U := fun n => ({z | e n - τ' ≤ z.re ∧ z.re ≤ e n + τ' ∧ (n : ℝ) ^ (-1 + ε) ≤ z.im ∧
        z.im ≤ 1} : Set ℂ))
      (fun n z ω => ‖mn (B n) (A n) z (Z n ω) - mdet (B n) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹))
    (hε₀ : ε₀ < 2 / 3)
    (hii : WHP μ fun n => {ω | ∀ j, e n - (n : ℝ) ^ (-(2 / 3) + ε₀) <
      (physH_hermitian (hB n) (hA n) (Z n ω)).eigenvalues j}) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ∀ E : ℝ, E ≤ e n + τ' →
      |(lowCount (physH_hermitian (hB n) (hA n) (Z n ω)) E : ℝ) - lowDet (B n) (A n) E| ≤
        (n : ℝ) ^ δ} := by
  have hii' : WHP μ fun n => {ω | ∀ j, (physH_hermitian (symm_refl (hB n)) (symm_refl (hA n))
      (Z n ω)).eigenvalues j < -e n + (n : ℝ) ^ (-(2 / 3) + ε₀)} := by
    intro D hD
    filter_upwards [hii D hD, H] with n hn hE
    obtain ⟨_, _⟩ := hE.nonempty
    refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
    intro ω hω
    exact eig_refl_lt (hB n) (hA n) (Z n ω) fun j => by
      rw [neg_add, neg_neg, ← sub_eq_add_neg]; exact hω j
  have key := counting_whp (μ := μ) (Z := Z) (B := fun n => -B n) (A := fun n => -A n)
    (e := fun n => -e n) (he := fun n => -he n) (fun n => symm_refl (hB n))
    (fun n => symm_refl (hA n)) (H.mono fun n h => h.refl)
    (by
      filter_upwards [H, hmin] with n h h1
      obtain ⟨_, _⟩ := h.nonempty
      exact isGreatest_refl (hB n) (hA n) h1)
    hτ' hτT (fun ε h1 h2 => law_refl hB hA H (hlaw ε h1 h2)) hε₀ hii' hδ
  intro D hD
  filter_upwards [key D hD, H] with n hn hE
  obtain ⟨_, _⟩ := hE.nonempty
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  intro ω hω E h1
  have h2 := hω (-E) (by linarith)
  obtain ⟨c1, c2⟩ := eigCount_refl (hB n) (hA n) (Z n ω) E
  rwa [c1, c2] at h2

end Prob

end AnisotropicLocalLaws
