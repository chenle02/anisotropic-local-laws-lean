import AnisotropicLocalLaws.Component.RegularBulk
import AnisotropicLocalLaws.Dyson.ImaginaryPartCriterion
import AnisotropicLocalLaws.Dyson.Perturbation

/-! # Bounds in a regular bulk interval

`bulk_ext_bounds_i` bounds the deterministic matrices and the imaginary parts of m and h.
The hypotheses are bulk regularity, bounded matrix norms and a bounded positive aspect ratio.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- In a regular bulk interval, bound the norms of M and R and the imaginary parts of m and h
by explicit constants determined by the regularity and aspect ratio bounds. -/
theorem bulk_ext_bounds_i {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {l u τ τ' τ₀ : ℝ} {c : ℝ → ℝ}
    (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ' : 0 < τ') (hτ'1 : τ' < 1)
    (hτ₀ : 0 < τ₀) (hτ₀1 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hyL : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hyU : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hreg : RegBulk B A l u τ c) {z : ℂ} (hz : z ∈ ThetaBulk l u τ τ') :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ imhUp (omegaB c τ') τ τ₀ ∧
      (omegaB c τ' ≤ (z - phi A (mdet B A z)).im ∧
        (z - phi A (mdet B A z)).im ≤ 4 * (τ₀ ^ 2)⁻¹ * (1 + 2 * τ⁻¹)) ∧
      (imhLow (omegaB c τ') τ τ₀ ≤ (mdet B A z).im ∧
        (mdet B A z).im ≤ 1 / (τ₀ * omegaB c τ')) := by
  obtain ⟨-, hm, -, hh, -⟩ := global_bounds hB hA hz.2.2.1 hτ₀ hτ₀1 hnA hnB hyL hyU
  rw [inv_pow] at hh
  obtain ⟨hω, hω1⟩ := omegaB_mem hreg hτ' hτ'1
  exact bulk_bounds hB hA hτ' hτ₀ hyU hreg hz hh hm fun h =>
    Imh_criterion hB hA hτ₀ hτ₀1 hnA hnB hyL hyU hω hω1 hτ hz.2.2.1 (ThetaBulk.norm_le hz) h

end AnisotropicLocalLaws
