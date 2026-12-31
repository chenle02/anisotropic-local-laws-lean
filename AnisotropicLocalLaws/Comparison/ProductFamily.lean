import AnisotropicLocalLaws.Comparison.InterpolationFamily
import AnisotropicLocalLaws.Comparison.ProductSpace

/-! # Interpolating families on a common product space

`MatchPair.cmpFam` verifies the replacement family assumptions for matched arrays.
`cmpFam_prod` places ensembles from separate spaces into such a family after a size cutoff.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

/-- Mixtures of a matched pair satisfy the replacement family assumptions. -/
theorem MatchPair.cmpFam {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {p : ℕ → ℕ} {X Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ} {C4 c : ℝ}
    (H : MatchPair μ p X Y χ C4 c) :
    CmpFam μ p (mixZ X Y) (fun n q ω => X n ω q.1 q.2) χ C4 c where
  meas_ξ n q := H.measX n q.1 q.2
  entries := H.entries
  level := H.small
  insert_eq n T q _ ω := mixZ_insert n T q ω
  indep_old n _ _ hq := H.dropE_indep_old n hq
  indep_new n T q _ := H.dropE_indep_new n T q
  moments n _ _ hq _ hk := H.moments n hq hk
  bdd_ξ n q := Eventually.of_forall (H.lawX n q.1 q.2).bdd

/-- **The product family for `Z` and an arbitrary matched `Ž`.** The hypotheses are those of
`GreenComparison` on the two matrices. The level is `max χ χ'` for `n ≥ n₀`, the constant
`max C₄ 1`, the exponent `min c c'`. -/
theorem cmpFam_prod {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Ω' n)] {μ : ∀ n, Measure (Ω n)} {μ' : ∀ n, Measure (Ω' n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (μ' n)] {p : ℕ → ℕ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {Zm : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ χ' : ℕ → ℝ} {C4 c c' : ℝ} (H : SuppEv μ p Z χ C4 c) (Hm : SuppEv μ' p Zm χ' C4 c')
    (hmom : ∀ᶠ n : ℕ in atTop, ∀ a b, ∀ k ∈ Finset.Icc 1 4,
      ∫ ω, Zm n ω a b ^ k ∂(μ' n) = ∫ ω, Z n ω a b ^ k ∂(μ n)) :
    ∃ n₀ : ℕ, CmpFam (prodMu μ μ' p) p (mixZ (prodX Ω' Z n₀) (prodY Ω Zm n₀))
      (fun n q ω => prodX Ω' Z n₀ n ω q.1 q.2) (prodChi χ χ' n₀) (max C4 1) (min c c') :=
  (matchPair_prod H Hm hmom).imp fun _ h => h.cmpFam

end AnisotropicLocalLaws
