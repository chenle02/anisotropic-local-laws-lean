import AnisotropicLocalLaws.Comparison.Regions
import AnisotropicLocalLaws.LocalLaw.UniformFullSpectrum

/-! # Uniform averaged comparison laws on spectral regions

`ComparisonLawAt` states a finite-size probability bound for the averaged resolvent error.
`comparison_general_uniform_edge` gives a threshold uniform over models and regular edges.
`comparison_general_uniform_bulk` gives the corresponding regular bulk bound.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- The deterministic averaged comparison error at one model and spectral parameter. -/
noncomputable def comparisonErrorAt {n : ℕ} (M : RowModel.{u} n) (Cm g : ℝ) (z : ℂ) : ℝ :=
  compErr (U := fun _ => Unit) (fun _ _ => z) (fun _ _ => (mdet M.B M.A z).im)
    (fun _ _ => g) Cm n ()

/-- A finite-size probability bound for the averaged resolvent error at one spectral parameter. -/
def ComparisonLawAt {n : ℕ} (M : RowModel.{u} n) (ε D Cm g : ℝ) (z : ℂ) : Prop :=
  M.μ.real {ω | (n : ℝ) ^ ε * comparisonErrorAt M Cm g z <
    ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖} ≤ (n : ℝ) ^ (-D)

/-- The scaled independent sign array satisfies the entry support bound almost surely. -/
theorem radModel_bdd (n : ℕ) :
    ∀ᵐ ω ∂(radModel.{u} n).μ, ∀ a b,
      |(radModel.{u} n).Z ω a b| ≤ (radModel.{u} n).χ := by
  refine Eventually.of_forall fun ω a b => ?_
  change |sgn ((n : ℝ) ^ (-(1 / 2 : ℝ))) (ω (a, b))| ≤ (n : ℝ) ^ (-(1 / 2 : ℝ))
  rw [sgn]
  split_ifs
  · rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]

/-- Finite-size model assumptions and almost sure entry bounds give the sequencewise
bounded support entry assumptions. -/
theorem suppEvAS_of_modelAt {s : ∀ n, RowModel.{u} n} {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}
    (hC : 0 ≤ C4) (hc : 0 < cχ) (Hs : ∀ n, ModelAt (s n) τ₀ C4 cχ r)
    (hb : ∀ n, ∀ᵐ ω ∂(s n).μ, ∀ a b, |(s n).Z ω a b| ≤ (s n).χ) :
    SuppEvAS (fun n => (s n).μ) (fun n => (s n).p) (fun n => (s n).Z)
      (fun n => (s n).χ) C4 cχ :=
  ⟨hC, hc, fun n => (Hs n).meas,
    Eventually.of_forall fun n => ⟨(Hs n).c1At, hb n, (Hs n).chi_low, (Hs n).chi_high⟩⟩

/-- The exterior averaged comparison law holds beyond a threshold common to all
admissible models with almost sure entry bounds. -/
theorem comparison_general_uniform_ext {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaExtM M τ τA τ' At,
        ComparisonLawAt M ε D (max 1 (2 * √C4)) 1 z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := Set ℝ) ∅
    (G := fun _ M _ => ∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ)
    (P := fun _ M At => ∀ z ∈ ThetaExtM M τ τA τ' At,
      ComparisonLawAt M ε D (max 1 (2 * √C4)) 1 z)
    radModel_bdd fun s x Hs hb => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have E := suppEvAS_of_modelAt hC4.le hc Hs hb
      have h := comparison_general_exterior_test (τA := τA) (Atoms := x) H E hτ hτ1 h' h1'
      filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact hn ⟨z, hn1, hz⟩
  filter_upwards [key] with n hn M HM hb At
  exact hn M At HM hb

/-- The averaged comparison law holds beyond a threshold common to all admissible
models, regular edges, and points, under almost sure entry bounds. -/
theorem comparison_general_uniform_edge {τ₀ C4 cχ τ τA τ' : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hτ' : τ' ≤ edgeTau τ₀ τ) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ x : ℝ,
      (∃ he, IsRegularEdge M.B M.A τ x he) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaEdgeM n τ τA τ' At x,
        ComparisonLawAt M ε D (max 1 (2 * √C4)) (√(|z.re - x| + z.im)) z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := ℝ × Set ℝ)
    (τ⁻¹ + τ' + 1, ∅)
    (G := fun n M w => (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) ∧
      ((ThetaEdgeM n τ τA τ' w.2 w.1).Nonempty →
        ∃ he, IsRegularEdge M.B M.A τ w.1 he))
    (P := fun n M w => ∀ z ∈ ThetaEdgeM n τ τA τ' w.2 w.1,
      ComparisonLawAt M ε D (max 1 (2 * √C4)) (√(|z.re - w.1| + z.im)) z)
    (fun n => ⟨radModel_bdd n, by
      rintro ⟨w, hw⟩
      have h1 := (abs_le.mp hw.1.2.1).2
      have h2 := (abs_le.mp hw.2).1
      linarith⟩)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have E := suppEvAS_of_modelAt hC4.le hc Hs (fun n => (hG n).1)
      have h := comparison_general_edge_test (τA := τA) (Atoms := fun n => (x n).2)
        (e := fun n => (x n).1) (N := 1) H E hτ hτ1 hτ' le_rfl
        (fun n _ => (hG n).2)
      filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact hn ⟨z, hn1, hz⟩
  filter_upwards [key] with n hn M HM hb x hx At
  exact hn M (x, At) HM ⟨hb, fun _ => hx⟩

/-- The bulk averaged comparison law holds beyond a threshold common to all admissible
models with entries almost surely bounded by `χ` and all regular bulk intervals with the fixed
positive lower bound. -/
theorem comparison_general_uniform_bulk {τ₀ C4 cχ τ τA τ' c₀ : ℝ} {r : ℝ → ℝ → ℕ}
    (h0 : 0 < τ₀) (h01 : τ₀ < 1) (hc : 0 < cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (h' : 0 < τ') (h1' : τ' < 1) (hc₀ : 0 < c₀) {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, ModelAt M τ₀ C4 cχ r →
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) → ∀ (l u : ℝ) (c : ℝ → ℝ),
      RegBulk M.B M.A l u τ c → c₀ ≤ c (τ' / 2) → ∀ At : Set ℝ,
      ∀ z ∈ ThetaBulkM n τ τA τ' At l u,
        ComparisonLawAt M ε D (max 1 (2 * √C4)) 1 z := by
  have key := model_select_data (C4 := C4) (r := r) h0 h01.le hc (X := (ℝ × ℝ) × Set ℝ)
    ((0, 0), ∅)
    (G := fun n M w => (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) ∧
      ((ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2).Nonempty →
        ∃ c : ℝ → ℝ, RegBulk M.B M.A w.1.1 w.1.2 τ c ∧ c₀ ≤ c (τ' / 2)))
    (P := fun n M w => ∀ z ∈ ThetaBulkM n τ τA τ' w.2 w.1.1 w.1.2,
      ComparisonLawAt M ε D (max 1 (2 * √C4)) 1 z)
    (fun n => ⟨radModel_bdd n, by
      rintro ⟨w, hw⟩
      have h1 : (0 : ℝ) + τ' ≤ w.re := hw.2.1
      have h2 : w.re ≤ 0 - τ' := hw.2.2
      linarith⟩)
    fun s x Hs hG => by
      have hC4 : 0 < C4 := lt_of_lt_of_le one_pos ((Hs 1).one_le_C4_of_size h0 le_rfl)
      have H := modelSeq_of_modelAt h0 h01 hC4 hc Hs
      have E := suppEvAS_of_modelAt hC4.le hc Hs (fun n => (hG n).1)
      have h := comparison_general_bulk_test (τA := τA) (Atoms := fun n => (x n).2)
        (l := fun n => (x n).1.1) (r := fun n => (x n).1.2) (N := 1)
        H E hτ hτ1 h' h1' le_rfl hc₀ (fun n _ => (hG n).2)
      filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn hn1 z hz
      exact hn ⟨z, hn1, hz⟩
  filter_upwards [key] with n hn M HM hb l u c hR hc0 At
  exact hn M ((l, u), At) HM ⟨hb, fun _ => ⟨c, hR, hc0⟩⟩

end AnisotropicLocalLaws
