import AnisotropicLocalLaws.BoundedSupport.UniformSelection
import AnisotropicLocalLaws.Fluctuation.AlmostSureLaws

/-! # Uniform domain local laws for bounded support models

`trunc_bddLaw_ext_uniform` gives one threshold for all exterior local-law bounds.
`trunc_bddLaw_strip_uniform` gives the corresponding bounds on regular edge strips,
including smaller positive lower height exponents.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The three exterior local-law probability bounds hold with a threshold shared
by all models in the fixed finite-size bounded support class. -/
theorem trunc_bddLaw_ext_uniform {τ₀ C4 cχ τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1) (h' : 0 < τ')
    (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At, BddLawsAt M ε D z 1 := by
  have key := trunc_select (C4 := C4) h0 h01.le hc (X := Set ℝ) ∅
    (G := fun _ _ _ => True)
    (P := fun _ M At => ∀ z ∈ ThetaExtM M τ τA τ' At, BddLawsAt M ε D z 1)
    (fun _ => trivial) fun s x hs _ => by
      have H := (TruncAt.detSeq h0 h01 hs).modelSeq
      have T := TruncAt.truncAS hc hs
      have L := H.bddLawAS_ext (τA := τA) (Atoms := x) hτ hτ1 h' h1'
        (fun n => (s n).Ω) (fun n => (s n).μ) (fun n => (s n).Z)
        (fun n => (s n).χ) C4 cχ T.entriesAS T.up_ev
      filter_upwards [trunc_domLaw_at L hε hD, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M hM At
  exact hn M At hM trivial

/-- The three local-law probability bounds on regular edge strips hold with
a threshold shared by all admissible models, edges, and atom sets. -/
theorem trunc_bddLaw_strip_uniform {τ₀ C4 cχ α τ τA τ' : ℝ} (h0 : 0 < τ₀)
    (h01 : τ₀ < 1) (hc : 0 < cχ) (hα : 0 < α) (hατ : α ≤ τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, TruncAt M τ₀ C4 cχ →
      ∀ (e : ℝ) (At : Set ℝ),
        ((edgeStrip α τ τA τ' (fun _ => At) (fun _ => e) n).Nonempty →
          ∃ he, IsRegularEdge M.B M.A τ e he) →
        ∀ z ∈ edgeStrip α τ τA τ' (fun _ => At) (fun _ => e) n,
          BddLawsAt M ε D z (√(|z.re - e| + z.im)) := by
  have key := trunc_select (C4 := C4) h0 h01.le hc (X := ℝ × Set ℝ)
    (τ⁻¹ + τ' + 1, ∅)
    (G := fun n M w => (edgeStrip α τ τA τ' (fun _ => w.2) (fun _ => w.1) n).Nonempty →
      ∃ he, IsRegularEdge M.B M.A τ w.1 he)
    (P := fun n M w => ∀ z ∈ edgeStrip α τ τA τ' (fun _ => w.2) (fun _ => w.1) n,
      BddLawsAt M ε D z (√(|z.re - w.1| + z.im)))
    (fun _ => by
      rintro ⟨z, hz⟩
      have h1 := (abs_le.mp hz.2.1).2
      have h2 := (abs_le.mp hz.2.2).1
      linarith)
    fun s x hs hG => by
      have H := (TruncAt.detSeq h0 h01 hs).modelSeq
      have T := TruncAt.truncAS hc hs
      have hR : ∀ n, ∃ he, 1 ≤ n →
          (edgeStrip α τ τA τ' (fun n => (x n).2) (fun n => (x n).1) n).Nonempty →
          IsRegularEdge (s n).B (s n).A τ (x n).1 he := fun n => by
        by_cases hne : (edgeStrip α τ τA τ' (fun n => (x n).2) (fun n => (x n).1) n).Nonempty
        · obtain ⟨he, h⟩ := hG n hne
          exact ⟨he, fun _ _ => h⟩
        · exact ⟨0, fun _ h => absurd h hne⟩
      choose he hhe using hR
      have L := H.bddLawAS_strip hα hατ hτ1 hτ' le_rfl hhe
        (fun n => (s n).Ω) (fun n => (s n).μ) (fun n => (s n).Z)
        (fun n => (s n).χ) C4 cχ T.entriesAS T.up_ev
      filter_upwards [trunc_domLaw_at L hε hD, eventually_ge_atTop 1] with n hn hn1
      exact hn hn1
  filter_upwards [key] with n hn M hM e At hR
  exact hn M (e, At) hM hR

end AnisotropicLocalLaws
