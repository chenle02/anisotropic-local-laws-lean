import AnisotropicLocalLaws.Fluctuation.PartialExpectation
import AnisotropicLocalLaws.Fluctuation.StochasticEstimate

/-! # A stochastic bound for the off-diagonal covariance term

`form_row2` identifies a matrix entry of `J P₁ J` with a bilinear product.
`gamma_o_bound` bounds entries of `Gamo J * J` at the squared resolvent scale,
using the model assumptions, truncated-entry bounds, and a resolvent comparison.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- `(J P₁ J)_{μb}` as a bilinear form of the product `I · J · P₁ · J · I`. -/
theorem form_row2 {p : ℕ → ℕ} {n : ℕ} (J : Matrix (Ix p n) (Ix p n) ℂ) (m : Fin n)
    (b : Ix p n) :
    (Pi.single (lab2 m) 1 : Ix p n → ℂ) ⬝ᵥ
        (((oneB n : MBall p n).1 * Standing.Jc false J * (P1B n : MBall p n).1 *
          Standing.Jc false J * (oneB n : MBall p n).1) *ᵥ (Pi.single b 1 : Ix p n → ℂ)) =
      (J * P1 * J : Matrix (Ix p n) (Ix p n) ℂ) (lab2 m) b := by
  have e : ∀ G : Matrix (Ix p n) (Ix p n) ℂ, (G *ᵥ Pi.single b 1) (lab2 m) = G (lab2 m) b :=
    fun G => congrFun (Matrix.mulVec_single_one G b) (lab2 m)
  rw [single_one_dotProduct, e]
  simp [Standing.Jc, oneB, P1B]

section ModelSection
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {g : ℕ → ℂ → ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)] {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χt : ℕ → ℝ} {C4t ct : ℝ} {U : ℕ → Type*}

/-- Under the stated model, domain, truncation, and resolvent-comparison
hypotheses, the entries of `Gamo J * J` with a second-block row are
stochastically dominated by `rho2`, uniformly in both indices and spectral labels. -/
theorem gamma_o_bound (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : Entries μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    SDom μ' (U := fun n => U n × (Fin n × Ix p n))
      (fun n v ω => ‖(Gamo (Jmat (B n) (A n) (z n v.1) (Zt n ω)) *
        Jmat (B n) (A n) (z n v.1) (Zt n ω)) (lab2 v.2.1) v.2.2‖)
      (fun n v _ => rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1) := by
  obtain ⟨-, V, -⟩ := hS.model H E hχ
  have h2 := (product_bounds H hS E hχ z hz φ hφ0 hJ).2.1
  have h3 := h2.comap (V := fun n => U n × (Fin n × Ix p n)) fun n v =>
    (⟨v.1, false, false, ⟨Pi.single (lab2 v.2.1) 1, energy_single _⟩,
      ⟨Pi.single v.2.2 1, energy_single _⟩, oneB n, P1B n, oneB n⟩ : PBTwo U p n)
  have h4 := h3.det_mul (fun n _ => (n : ℝ)⁻¹) (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n))
  refine h4.mono_left fun n v ω => le_of_eq ?_
  have hzi : 0 < (z n v.1).im := V.im_pos n _ (hz n v.1).2
  have e1 : ‖ninv (Fin n)‖ = (n : ℝ)⁻¹ := by simp [ninv]
  rw [Gamo_J_row2 (H.symm_B n) (H.symm_A n) hzi, norm_mul, e1]
  exact congrArg (fun t : ℂ => (n : ℝ)⁻¹ * ‖t‖)
    (form_row2 (Jmat (B n) (A n) (z n v.1) (Zt n ω)) v.2.1 v.2.2).symm

end ModelSection

end AnisotropicLocalLaws
