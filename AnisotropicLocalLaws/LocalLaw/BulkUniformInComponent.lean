import AnisotropicLocalLaws.LocalLaw.EdgeAndBulk
import AnisotropicLocalLaws.Probability.UniformSelection

/-! # Probability estimates uniform over bulk components

`BulkAdm` specifies components with a common interior regularity bound.
`main_bulk_aniso_uniform` gives one probability threshold for the anisotropic law
on all such components. `main_bulk_average_uniform` gives the averaged law
uniformly under Green function comparison for every sequence of admissible components.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- `(l, r)` is regular with parameter `τ` and some constants with `c_{τ,τ'/2} ≥ c₀`, or
`Θ^bulk(τ, τ', n)` has no point for it. -/
def BulkAdm {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Atoms : ℕ → Set ℝ) (τ τA τ' c₀ : ℝ) (n : ℕ)
    (k : ℝ × ℝ) : Prop :=
  (ThetaBulkN τ τA τ' Atoms (fun _ => k.1) (fun _ => k.2) n).Nonempty →
    ∃ c : ℝ → ℝ, RegBulk (B n) (A n) k.1 k.2 τ c ∧ c₀ ≤ c (τ' / 2)

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {Atoms : ℕ → Set ℝ}

omit [∀ n, MeasurableSpace (Ω n)] in
theorem bulkAdm_fill (h' : 0 < τ') (n : ℕ) : ∃ k, BulkAdm B A Atoms τ τA τ' c₀ n k := by
  refine ⟨(0, 0), ?_⟩
  rintro ⟨w, hw⟩
  have h1 : (0 : ℝ) + τ' ≤ w.re := hw.2.1
  have h2 : w.re ≤ 0 - τ' := hw.2.2
  linarith

/-- The anisotropic local law has a common probability threshold over all bulk
components with the prescribed positive interior bound. -/
theorem main_bulk_aniso_uniform (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℝ × ℝ, BulkAdm B A Atoms τ τA τ' c₀ n k →
      ∀ w : DomLab 1 (ThetaBulkN τ τA τ' Atoms (fun _ => k.1) fun _ => k.2) n ×
          (Ix p n → ℝ) × (Ix p n → ℝ),
        (μ n).real {ω | (n : ℝ) ^ ε * ((χ n +
            PsiT (fun n (u : DomLab 1 (ThetaBulkN τ τA τ' Atoms (fun _ => k.1) fun _ => k.2) n) =>
              u.1) (fun n u => (mdet (B n) (A n) u.1).im) n w.1) *
            (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) <
          ‖(fun a => (w.2.1 a : ℂ)) ⬝ᵥ (Jmat (B n) (A n) w.1.1 (Z n ω) -
            Pimat (B n) (A n) w.1.1 (mdet (B n) (A n) w.1.1)).mulVec
              (fun a => (w.2.2 a : ℂ))‖} ≤ (n : ℝ) ^ (-D) :=
  eventually_forall_of_selection (C := fun _ => ℝ × ℝ)
    (Adm := fun n k => BulkAdm B A Atoms τ τA τ' c₀ n k) (bulkAdm_fill h') fun s hs =>
      (main_bulk_law (l := fun n => (s n).1) (r := fun n => (s n).2) H hτ hτ1 h' h1' le_rfl hc
        fun n _ => hs n).2 ε hε D hD

/-- Green function comparison for every admissible component sequence gives a common
probability threshold for the averaged local law over all such components. -/
theorem main_bulk_average_uniform (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc : 0 < c₀)
    (G : ∀ s : ℕ → ℝ × ℝ, (∀ n, BulkAdm B A Atoms τ τA τ' c₀ n (s n)) → GreenComparison.{u} p B A 1
      (ThetaBulkN τ τA τ' Atoms (fun n => (s n).1) fun n => (s n).2))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℝ × ℝ, BulkAdm B A Atoms τ τA τ' c₀ n k →
      ∀ w : DomLab 1 (ThetaBulkN τ τA τ' Atoms (fun _ => k.1) fun _ => k.2) n,
        (μ n).real {ω | (n : ℝ) ^ ε * ((n : ℝ) * w.1.im)⁻¹ <
          ‖mn (B n) (A n) w.1 (Z n ω) - mdet (B n) (A n) w.1‖} ≤ (n : ℝ) ^ (-D) :=
  eventually_forall_of_selection (C := fun _ => ℝ × ℝ)
    (Adm := fun n k => BulkAdm B A Atoms τ τA τ' c₀ n k) (bulkAdm_fill h') fun s hs =>
      main_bulk_average (l := fun n => (s n).1) (r := fun n => (s n).2) H hτ hτ1 h' h1' le_rfl hc
        (fun n _ => hs n) (G s hs) ε hε D hD

end AnisotropicLocalLaws
