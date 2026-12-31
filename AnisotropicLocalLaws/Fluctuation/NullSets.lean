import AnisotropicLocalLaws.BoundedSupport.FromGrid

/-! # Invariance under almost sure equality

`SDom.congr_ae` and `ODomMat.congr_ae` transfer stochastic bounds across almost sure equality.
`WHP.congr_ae` does the same for event families at sufficiently large sizes.
`integral_version` preserves integrals of quantities built from almost surely equal variables.
The remaining results transfer matrix bounds and model data to almost surely equal versions.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Rules
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Stochastic domination is preserved when both families agree almost surely
for every label at sufficiently large sizes. -/
theorem SDom.congr_ae {U : ℕ → Type*} {ξ ζ ξ' ζ' : ∀ n, U n → Ω n → ℝ} (h : SDom μ ξ ζ)
    (hξ : ∀ᶠ n : ℕ in atTop, ∀ u, ξ' n u =ᵐ[μ n] ξ n u)
    (hζ : ∀ᶠ n : ℕ in atTop, ∀ u, ζ' n u =ᵐ[μ n] ζ n u) : SDom μ ξ' ζ' := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD, hξ, hζ] with n h1 h2 h3 u
  refine le_trans (le_of_eq (measureReal_congr (eventuallyEqSet_iff.mpr ?_))) (h1 u)
  filter_upwards [h2 u, h3 u] with ω e1 e2
  simp only [e1, e2]

/-- The case where only the left-hand side changes. -/
theorem SDom.congr_ae_left {U : ℕ → Type*} {ξ ζ ξ' : ∀ n, U n → Ω n → ℝ} (h : SDom μ ξ ζ)
    (hξ : ∀ᶠ n : ℕ in atTop, ∀ u, ξ' n u =ᵐ[μ n] ξ n u) : SDom μ ξ' ζ :=
  h.congr_ae hξ (Eventually.of_forall fun _ _ => EventuallyEq.rfl)

/-- Weak operator stochastic domination is preserved under eventual
almost sure equality of the matrix family and comparison scale. -/
theorem ODomMat.congr_ae {U : ℕ → Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {K K' : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ} {ζ ζ' : ∀ n, U n → Ω n → ℝ}
    (h : ODomMat μ K ζ) (hK : ∀ᶠ n : ℕ in atTop, ∀ u, K' n u =ᵐ[μ n] K n u)
    (hζ : ∀ᶠ n : ℕ in atTop, ∀ u, ζ' n u =ᵐ[μ n] ζ n u) : ODomMat μ K' ζ' := by
  unfold ODomMat at h ⊢
  refine h.congr_ae (hK.mono fun n hn u => ?_) (hζ.mono fun n hn u => ?_)
  · filter_upwards [hn u.1] with ω e
    simp only [e]
  · filter_upwards [hn u.1] with ω e
    simp only [e]

/-- The case where only the matrix changes. -/
theorem ODomMat.congr_ae_left {U : ℕ → Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {K K' : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ} {ζ : ∀ n, U n → Ω n → ℝ}
    (h : ODomMat μ K ζ) (hK : ∀ᶠ n : ℕ in atTop, ∀ u, K' n u =ᵐ[μ n] K n u) : ODomMat μ K' ζ :=
  h.congr_ae hK (Eventually.of_forall fun _ _ => EventuallyEq.rfl)

/-- High probability is preserved by eventual almost sure equality of event families. -/
theorem WHP.congr_ae {Ξ Ξ' : ∀ n, Set (Ω n)} (h : WHP μ Ξ)
    (hΞ : ∀ᶠ n : ℕ in atTop, Ξ' n =ᵐ[μ n] Ξ n) : WHP μ Ξ' := by
  intro D hD
  filter_upwards [h D hD, hΞ] with n h1 h2
  exact (measureReal_congr h2.compl).le.trans h1

end Rules

/-! ### One matrix size: expectations and the law -/

section OneSize
variable {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X X' : Ω → α}

/-- **Replacing `X` by an almost surely equal variable does not change the integral of `F(X)`.** When
`F(X)` is integrable, this integral is its expectation. -/
theorem integral_version {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : X' =ᵐ[P] X) (F : α → E) : ∫ ω, F (X' ω) ∂P = ∫ ω, F (X ω) ∂P :=
  integral_congr_ae (h.fun_comp F)

end OneSize

/-! ### Quantities built from the random matrix -/

section Version
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
  {Z Z' : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}

/-- **`F(Z') ≺ G(Z')` gives `F(Z) ≺ G(Z)`**, for any quantities `F`, `G` built from the matrix,
when `Z' = Z` almost surely for large `n`. -/
theorem SDom.of_version {U : ℕ → Type*} (hZ : ∀ᶠ n : ℕ in atTop, Z' n =ᵐ[μ n] Z n)
    (F G : ∀ n, U n → Matrix (Fin n) (Fin (p n)) ℝ → ℝ)
    (h : SDom μ (fun n u ω => F n u (Z' n ω)) (fun n u ω => G n u (Z' n ω))) :
    SDom μ (fun n u ω => F n u (Z n ω)) (fun n u ω => G n u (Z n ω)) := by
  refine h.congr_ae (hZ.mono fun n hn u => ?_) (hZ.mono fun n hn u => ?_)
  · filter_upwards [hn] with ω e
    simp only [e]
  · filter_upwards [hn] with ω e
    simp only [e]

variable {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}

/-- The three local-law bounds on a domain are preserved when the random
matrix is replaced by an almost surely equal matrix at sufficiently large sizes. -/
theorem DomLaw.congr_version {χ : ℕ → ℝ} {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ}
    (h : DomLaw μ p B A Z χ g N S) (hZ : ∀ᶠ n : ℕ in atTop, Z' n =ᵐ[μ n] Z n) :
    DomLaw μ p B A Z' χ g N S := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.congr_ae_left ?_, h2.congr_ae_left ?_, h3.congr_ae_left ?_⟩
  all_goals
    filter_upwards [hZ] with n hn u
    filter_upwards [hn] with ω e
    simp only [e]

/-- The model record is preserved by eventual almost sure equality
of the random matrix family. -/
theorem Model.congr_version {U : ℕ → Type*} {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}
    (H : Model μ p B A Z z φ K) (hZ : ∀ᶠ n : ℕ in atTop, Z' n =ᵐ[μ n] Z n) :
    Model μ p B A Z' z φ K where
  one_le := H.one_le
  pos := H.pos
  symm_B := H.symm_B
  symm_A := H.symm_A
  aspect := H.aspect
  aspect_low := H.aspect_low
  norm_A := H.norm_A
  norm_B := H.norm_B
  im_z := H.im_z
  norm_z := H.norm_z
  phi_nonneg := H.phi_nonneg
  norm_M := H.norm_M
  norm_R := H.norm_R
  norm_Z := by
    refine H.norm_Z.congr_ae (hZ.mono fun n hn => eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hn] with ω e
    simp only [e]
  close := by
    refine H.close.congr_ae_left (hZ.mono fun n hn u => ?_)
    filter_upwards [hn] with ω e
    simp only [e]

end Version

end AnisotropicLocalLaws
