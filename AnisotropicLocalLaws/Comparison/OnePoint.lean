import AnisotropicLocalLaws.LocalLaw.Main

/-! # Restriction of comparison to spectral subdomains

`ModelDet.restrict` and `BddLaw.restrict` preserve hypotheses on a smaller spectral domain.
`greenComparison_subdomain` obtains Green function comparison on that subdomain.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Restrict
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {K : ℝ} {g : ℕ → ℂ → ℝ} {N N' : ℕ} {S S' : ℕ → Set ℂ}

/-- The deterministic bounds on a domain hold on every subdomain. -/
theorem ModelDet.restrict (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K) (hN : N ≤ N')
    (hS : ∀ n, N' ≤ n → S' n ⊆ S n) :
    ModelDet p B A (fun n (u : DomLab N' S' n) => u.1) K :=
  ⟨M.one_le, fun n u => M.pos n ⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩, M.symm_B, M.symm_A,
    M.aspect, M.aspect_low, M.norm_A, M.norm_B,
    fun n u => M.im_z n ⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩,
    fun n u => M.norm_z n ⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩,
    fun n u => M.norm_M n ⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩,
    fun n u => M.norm_R n ⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩⟩

/-- The law for matrices of bounded support on a domain holds on every subdomain, with the same
function `g`. -/
theorem BddLaw.restrict (L : BddLaw.{u} p B A g N S) (hN : N ≤ N')
    (hS : ∀ n, N' ≤ n → S' n ⊆ S n) : BddLaw.{u} p B A g N' S' := by
  intro Ω _ μ _ Z χ C4 c E hχ
  obtain ⟨h1, h2, h3⟩ := L Ω μ Z χ C4 c E hχ
  have hl : ∀ n (u : DomLab N' S' n), ∃ v : DomLab N S n, v.1 = u.1 := fun n u =>
    ⟨⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩, rfl⟩
  refine ⟨SDom.of_lift h1 (Eventually.of_forall fun n u => ?_),
    SDom.of_lift h2 (Eventually.of_forall fun n u => ?_),
    ODomMat.of_lift h3 (Eventually.of_forall fun n u => ?_)⟩
  all_goals
    obtain ⟨v, hv⟩ := hl n u
    refine ⟨v, ?_, ?_⟩ <;> simp only [PhiT, PsiT, rr, rho2, nrho, hv]

/-- Deterministic bounds, height at least `1/n`, and a bounded support law on a domain
imply Green function comparison on every stated subdomain. -/
theorem greenComparison_subdomain (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im) (L : BddLaw.{u} p B A g N S)
    (hN : N ≤ N') (hS : ∀ n, N' ≤ n → S' n ⊆ S n) : GreenComparison.{u} p B A N' S' :=
  greenComparison (M.restrict hN hS)
    (fun n u => hη n ⟨u.1, hN.trans u.2.1, hS n u.2.1 u.2.2⟩) (L.restrict hN hS)

end Restrict

end AnisotropicLocalLaws
