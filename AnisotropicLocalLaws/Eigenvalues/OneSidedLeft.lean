import AnisotropicLocalLaws.Eigenvalues.OneSidedRight

/-! # Exclusion below a regular least support point

`ModelSeq.oneSided_refl` preserves model assumptions under negation of A and B.
`one_sided_left` confines every eigenvalue above the least support point minus
n^{-2/3+ε} with high probability when that edge is eventually regular.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Negating A and B preserves the standing sequence assumptions. -/
theorem ModelSeq.oneSided_refl {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ : ℝ} (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) :
    ModelSeq μ p (fun n => -B n) (fun n => -A n) Z χ τ₀ C4 cχ where
  tau_pos := H.tau_pos
  tau_lt := H.tau_lt
  C4_pos := H.C4_pos
  symm_B := fun n => symm_refl (H.symm_B n)
  symm_A := fun n => symm_refl (H.symm_A n)
  c1 := H.c1
  norm_A_low := fun n hn => by rw [cx_neg, norm_neg]; exact H.norm_A_low n hn
  norm_A := fun n => by rw [cx_neg, norm_neg]; exact H.norm_A n
  norm_B := fun n => by rw [cx_neg, norm_neg]; exact H.norm_B n
  aspect_low := H.aspect_low
  aspect := H.aspect
  c4 := H.c4

/-- Under the standing assumptions and eventual regularity of the least support point,
every eigenvalue exceeds `e - n^{-2/3+ε}` with high probability for every positive ε. -/
theorem one_sided_left {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hN : 1 ≤ N)
    (hE : ∀ n, N ≤ n → IsLeast (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω |
      ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
        e n - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) < x} := by
  have hr : ∀ n, N ≤ n →
      IsGreatest (detLaw (-B n) (-A n)).support (-e n) ∧
        ∃ he, IsRegularEdge (-B n) (-A n) τ (-e n) he := by
    intro n hn
    obtain ⟨he, hh⟩ := (hE n hn).2
    obtain ⟨hp, hnp⟩ := (H.oneSided_data hτ hτ1.le (hN.trans hn) hh).nonempty
    exact ⟨isGreatest_refl (H.symm_B n) (H.symm_A n) (hE n hn).1, -he, hh.refl⟩
  intro ε hε D hD
  filter_upwards [one_sided_right H.oneSided_refl hτ hτ1 hN hr ε hε D hD] with n hn
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  intro ω hω x hx
  have hx' : -x ∈ spectrum ℝ ((Z n ω)ᵀ * (-A n) * Z n ω + (-B n)) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add]
    simpa only [← spectrum.neg_eq, Set.mem_neg, neg_neg] using hx
  have hh := hω (-x) hx'
  linarith

end AnisotropicLocalLaws
