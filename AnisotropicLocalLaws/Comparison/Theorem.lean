import AnisotropicLocalLaws.Comparison.Closing
import AnisotropicLocalLaws.Comparison.ProductFamily
import AnisotropicLocalLaws.Truncation.AveragedTransfer

/-! # Uniform Green function moment comparison

`CmpStep` requires one-entry bounds for every interpolating family on a domain.
`comparison_rho2` compares averaged error moments through the diagonal control scale.
`greenComparison_of_step` deduces the full comparison statement from those replacement bounds.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- For every interpolating family and positive moment order, the two uniform one-entry
bounds hold at the stated small exponents. -/
def CmpStep (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (S : ℕ → Set ℂ) : Prop :=
  ∀ (Ω : ℕ → Type u) [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (ξ : ∀ n, Sx p n → Ω n → ℝ) (χ : ℕ → ℝ) (C4 c : ℝ), CmpFam μ p W ξ χ C4 c →
    ∀ l : ℕ, 1 ≤ l → ∀ ε D : ℝ, 0 < ε → ε ≤ c / 10 → 0 < D →
      CmpStepS μ B A W χ N S l ε D ∧ CmpStepY μ B A W χ N S l ε D

section Main
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {K : ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- Under the deterministic bounds and uniform replacement assumptions, matching four
entry moments and an anisotropic reference bound give comparison of averaged error
moments with an additional error at the diagonal control scale. -/
theorem comparison_rho2 (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (hstep : CmpStep.{u} p B A N S)
    {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {Ω' : ℕ → Type} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
    [∀ n, IsProbabilityMeasure (μ' n)] {Zm : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ χ' : ℕ → ℝ} {C4 c c' : ℝ} (H : SuppEv μ p Z χ C4 c) (Hm : SuppEv μ' p Zm χ' C4 c')
    (hmom : ∀ᶠ n : ℕ in atTop, ∀ a b, ∀ k ∈ Finset.Icc 1 4,
      ∫ ω, Zm n ω a b ^ k ∂(μ' n) = ∫ ω, Z n ω a b ^ k ∂(μ n))
    {J : ∀ n, DomLab N S n → ℝ} (hJ0 : ∀ n u, 0 ≤ J n u)
    (hJ : ODomMat μ' (fun n (u : DomLab N S n) ω => Jmat (B n) (A n) u.1 (Zm n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => J n u)) (k : ℕ) (hk : 1 ≤ k) :
    DDom (fun n (u : DomLab N S n) =>
        ∫ ω, ‖mn (B n) (A n) u.1 (Z n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k) ∂(μ n))
      (fun n u =>
        ∫ ω, ‖mn (B n) (A n) u.1 (Zm n ω) - mdet (B n) (A n) u.1‖ ^ (2 * k) ∂(μ' n) +
          rho2 (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im) J n u ^
            (2 * k)) := by
  obtain ⟨n₀, F⟩ := cmpFam_prod H Hm hmom
  have hc : 0 < min c c' := lt_min H.c_pos Hm.c_pos
  obtain ⟨h1, h2⟩ := hstep _ (prodMu μ μ' p) _ _ _ _ _ F k hk (min c c' / 10) (2 * k + 1)
    (by positivity) le_rfl (by positivity)
  have h0 := cmpMom_supp M hη Hm hJ0 hJ k hk
  have key := F.comparison M hJ0 le_rfl h1 h2 fun ε hε => by
    filter_upwards [h0 ε hε, eventually_ge_atTop n₀] with n h hn u
    refine le_trans (le_of_eq (iSup_congr fun a => ?_)) (h u)
    simp only [cmpMomS, mixZ_empty]
    exact integral_prodY hn fun V =>
      ((Jmat (B n) (A n) u.1 V a a).im / ((n : ℝ) * u.1.im)) ^ (2 * k)
  intro ε hε
  filter_upwards [key ε hε, eventually_ge_atTop n₀] with n h hn u
  have h3 := h (u, univ)
  simp only [cmpMomY, mixZ_empty, mixZ_univ] at h3
  rwa [integral_prodX hn fun V => ‖mn (B n) (A n) u.1 V - mdet (B n) (A n) u.1‖ ^ (2 * k),
    integral_prodY hn fun V => ‖mn (B n) (A n) u.1 V - mdet (B n) (A n) u.1‖ ^ (2 * k)] at h3

/-- Uniform one-entry bounds, deterministic model bounds, and height at least `1/n`
imply Green function comparison. -/
theorem greenComparison_of_step (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (hstep : CmpStep.{u} p B A N S) :
    GreenComparison.{u} p B A N S := by
  intro Ω _ μ _ Z Ω' _ μ' _ Zm χ C4 c Cm c' H Hm hmom J K' hJ0 hK0 _ hJ _ k hk ε hε
  filter_upwards [comparison_rho2 M hη hstep H Hm hmom hJ0 hJ k hk ε hε] with n h u
  refine (h u).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hK : 0 < K := zero_lt_one.trans_le M.one_le
  refine pow_le_pow_left₀ (le_trans (by positivity) (cmpMom_rho2_ge M hJ0 n u)) ?_ _
  linarith [sq_nonneg (J n u), hK0 n u]

end Main

end AnisotropicLocalLaws
