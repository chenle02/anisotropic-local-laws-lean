import AnisotropicLocalLaws.Comparison.UniformRegions

/-! # Finite-size inputs for uniform moment comparison

`ComparisonTest` stores a reference ensemble, spectral domain, and error functions.
`ComparisonInputAt` specifies finite-size support, matching, and resolvent assumptions.
`comparison_of_inputs` obtains eventual moment bounds along a sequence with common thresholds.
-/

open MeasureTheory Filter Set Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- A reference ensemble indexed by natural coordinates, together with a spectral
domain and two error functions. -/
structure ComparisonTest where
  Ω : ℕ → Type
  [mΩ : ∀ n, MeasurableSpace (Ω n)]
  μ : ∀ n, Measure (Ω n)
  [prob : ∀ n, IsProbabilityMeasure (μ n)]
  raw : ∀ n, Ω n → ℕ → ℕ → ℝ
  S : Set ℂ
  J : ℂ → ℝ
  K : ℂ → ℝ

attribute [instance] ComparisonTest.mΩ ComparisonTest.prob

/-- The reference finite matrix obtained by restricting the natural coordinate array. -/
def ComparisonTest.matrix (T : ComparisonTest) (n p : ℕ) (ω : T.Ω n) :
    Matrix (Fin n) (Fin p) ℝ := fun a b => T.raw n ω a b

/-- Finite-size support, four-moment matching, and reference resolvent bounds with
threshold functions shared across sizes. -/
structure ComparisonInputAt {n : ℕ} (M : RowModel.{u} n) (T : ComparisonTest) (C4 Cm : ℝ)
    (r₀ : ℝ → ℕ) (rJ rK : ℝ → ℝ → ℕ) : Prop where
  bdd : ∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ
  matched : IidEntries (T.μ n) n M.p (T.matrix n M.p) C4
  matched_bdd : ∀ᵐ ω ∂T.μ n, ∀ a b,
    |T.matrix n M.p ω a b| ≤ Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))
  moments : ∀ a b, ∀ k ∈ Finset.Icc 1 4,
    ∫ ω, T.matrix n M.p ω a b ^ k ∂T.μ n = ∫ ω, M.Z ω a b ^ k ∂M.μ
  J_nonneg : ∀ z ∈ T.S, 0 ≤ T.J z
  K_nonneg : ∀ z ∈ T.S, 0 ≤ T.K z
  small : ∀ ε : ℝ, 0 < ε → r₀ ε ≤ n → ∀ z ∈ T.S, T.J z + T.K z ≤ (n : ℝ) ^ ε
  aniso : SDomAt (T.μ n)
    (U := T.S × (Idx (Fin M.p) (Fin n) → ℝ) × (Idx (Fin M.p) (Fin n) → ℝ))
    (fun w ω => ‖(fun a => (w.2.1 a : ℂ)) ⬝ᵥ
      (Jmat M.B M.A w.1.1 (T.matrix n M.p ω) -
        Pimat M.B M.A w.1.1 (mdet M.B M.A w.1.1)).mulVec (fun a => (w.2.2 a : ℂ))‖)
    (fun w _ => T.J w.1.1 * (√(∑ a, w.2.1 a ^ 2) * √(∑ a, w.2.2 a ^ 2))) rJ n
  averaged : SDomAt (T.μ n) (U := T.S)
    (fun w ω => ‖mn M.B M.A w.1 (T.matrix n M.p ω) - mdet M.B M.A w.1‖)
    (fun w _ => T.K w.1) rK n

/-- The finite-size even-moment comparison bound for the averaged resolvent error. -/
def ComparisonMomentAt {n : ℕ} (M : RowModel.{u} n) (T : ComparisonTest) (ε : ℝ)
    (ℓ : ℕ) (z : ℂ) : Prop :=
  (∫ ω, ‖mn M.B M.A z (M.Z ω) - mdet M.B M.A z‖ ^ (2 * ℓ) ∂M.μ) ≤
    (n : ℝ) ^ ε * ((∫ ω, ‖mn M.B M.A z (T.matrix n M.p ω) - mdet M.B M.A z‖ ^ (2 * ℓ) ∂T.μ n) +
      ((n : ℝ)⁻¹ * (((mdet M.B M.A z).im + T.J z) / z.im) + T.J z ^ 2 + T.K z) ^ (2 * ℓ))

/-- An independent sign reference ensemble with empty spectral domain and zero error functions. -/
noncomputable def signComparisonTest : ComparisonTest where
  Ω := fun n => (radModel.{0} n).Ω
  μ := fun n => (radModel.{0} n).μ
  raw := fun n ω a b => if ha : a < n then
    if hb : b < n then (radModel.{0} n).Z ω ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
  S := ∅
  J := fun _ => 0
  K := fun _ => 0

/-- The square reference matrix of the sign construction equals the original sign array. -/
theorem signComparisonTest_matrix (n : ℕ) :
    signComparisonTest.matrix n n = (radModel.{0} n).Z := by
  funext ω a b
  change (if ha : (a : ℕ) < n then
    if hb : (b : ℕ) < n then (radModel.{0} n).Z ω ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0) = _
  simp only [dite_eq_left a.isLt, dite_eq_left b.isLt]
  rfl

/-- The sign reference satisfies the finite-size comparison assumptions when both
moment and support constants are at least one. -/
theorem signComparisonTest_input {C4 Cm : ℝ} (hC4 : 1 ≤ C4) (hCm : 1 ≤ Cm)
    (r₀ : ℝ → ℕ) (rJ rK : ℝ → ℝ → ℕ) (n : ℕ) :
    ComparisonInputAt (radModel.{u} n) signComparisonTest C4 Cm r₀ rJ rK := by
  have D := radModel_modelAt.{0} (τ₀ := 1 / 2) (cχ := 1 / 2)
    (by norm_num) (by norm_num) hC4 (by norm_num) le_rfl (fun _ _ => 0) n
  refine ⟨radModel_bdd n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IidEntries (radModel.{0} n).μ n n (signComparisonTest.matrix n n) C4
    rw [signComparisonTest_matrix]
    exact D.c1At
  · change ∀ᵐ ω ∂(radModel.{0} n).μ, ∀ a b : Fin n,
      |signComparisonTest.matrix n n ω a b| ≤ Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))
    rw [signComparisonTest_matrix]
    filter_upwards [radModel_bdd.{0} n] with ω hω a b
    exact (hω a b).trans (le_mul_of_one_le_left
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) hCm)
  · intro a b k _
    change (∫ ω, signComparisonTest.matrix n n ω a b ^ k ∂(radModel.{0} n).μ) = _
    rw [signComparisonTest_matrix]
    exact (radModel_integral.{0} n a b (fun x => x ^ k) (by fun_prop)).trans
      (radModel_integral.{u} n a b (fun x => x ^ k) (by fun_prop)).symm
  · intro z hz
    exact False.elim hz
  · intro z hz
    exact False.elim hz
  · intro ε _ _ z hz
    exact False.elim hz
  · intro ε _ D _ _ w
    exact False.elim w.1.2
  · intro ε _ D _ _ w
    exact False.elim w.2

/-- Common finite-size thresholds and uniform comparison give eventual comparison
of averaged resolvent moments along a sequence. -/
theorem comparison_of_inputs {s : ∀ n, RowModel.{u} n} {t : ℕ → ComparisonTest}
    {τ₀ C4 cχ Cm : ℝ} {r : ℝ → ℝ → ℕ} {r₀ : ℝ → ℕ} {rJ rK : ℝ → ℝ → ℕ}
    (hC4 : 0 ≤ C4) (hc : 0 < cχ) (hCm : 1 ≤ Cm)
    (Hs : ∀ n, ModelAt (s n) τ₀ C4 cχ r)
    (Ht : ∀ n, ComparisonInputAt (s n) (t n) C4 Cm r₀ rJ rK)
    (G : GreenComparisonTest.{u} (fun n => (s n).p) (fun n => (s n).B) (fun n => (s n).A)
      1 (fun n => (t n).S)) (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ (t n).S, ComparisonMomentAt (s n) (t n) ε ℓ z := by
  have E := suppEvAS_of_modelAt hC4 hc Hs (fun n => (Ht n).bdd)
  have Em : SuppEvAS (fun n => (t n).μ n) (fun n => (s n).p)
      (fun n => (t n).matrix n (s n).p)
      (fun n => Cm * (n : ℝ) ^ (-(1 / 2 : ℝ))) C4 (1 / 4) := by
    refine ⟨hC4, by norm_num, fun n a b => ((Ht n).matched.entry a b).meas, ?_⟩
    filter_upwards [eventually_le_rpow Cm (show (0 : ℝ) < 1 / 4 by norm_num),
      eventually_natCast_pos] with n hn hn0
    have hr := Real.rpow_nonneg hn0.le (-(1 / 2 : ℝ))
    refine ⟨(Ht n).matched, (Ht n).matched_bdd, le_mul_of_one_le_left hr hCm, ?_⟩
    calc Cm * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hn hr
      _ = (n : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add hn0]; norm_num
  have hJK : DDom (fun n (w : DomLab 1 (fun n => (t n).S) n) => (t n).J w.1 + (t n).K w.1)
      (fun _ _ => 1) := by
    intro δ hδ
    filter_upwards [eventually_ge_atTop (r₀ δ)] with n hn w
    simpa only [mul_one] using (Ht n).small δ hδ hn w.1 w.2.2
  have hJm : ODomMat (fun n => (t n).μ n)
      (fun n (w : DomLab 1 (fun n => (t n).S) n) ω =>
        Jmat (s n).B (s n).A w.1 ((t n).matrix n (s n).p ω) -
        Pimat (s n).B (s n).A w.1 (mdet (s n).B (s n).A w.1))
      (fun n w _ => (t n).J w.1) := by
    intro δ hδ D hD
    filter_upwards [eventually_ge_atTop (rJ δ D)] with n hn w
    exact (Ht n).aniso δ hδ D hD hn (⟨w.1.1, w.1.2.2⟩, w.2.1, w.2.2)
  have hKm : SDom (fun n => (t n).μ n)
      (fun n (w : DomLab 1 (fun n => (t n).S) n) ω =>
        ‖mn (s n).B (s n).A w.1 ((t n).matrix n (s n).p ω) - mdet (s n).B (s n).A w.1‖)
      (fun n w _ => (t n).K w.1) := by
    intro δ hδ D hD
    filter_upwards [eventually_ge_atTop (rK δ D)] with n hn w
    exact (Ht n).averaged δ hδ D hD hn ⟨w.1, w.2.2⟩
  have h := G (fun n => (s n).Ω) (fun n => (s n).μ) (fun n => (s n).Z)
    (fun n => (t n).Ω n) (fun n => (t n).μ n) (fun n => (t n).matrix n (s n).p)
    (fun n => (s n).χ) C4 cχ Cm (1 / 4) E Em (Eventually.of_forall fun n => (Ht n).moments)
    (fun n w => (t n).J w.1) (fun n w => (t n).K w.1)
    (fun n w => (Ht n).J_nonneg w.1 w.2.2) (fun n w => (Ht n).K_nonneg w.1 w.2.2)
    hJK hJm hKm ℓ
  filter_upwards [h ε hε, eventually_ge_atTop 1] with n hn hn1 z hz
  exact hn ⟨z, hn1, hz⟩

end AnisotropicLocalLaws
