import AnisotropicLocalLaws.Resolvent.ModelBounds

/-! # Uniform selection and changes of size

`eventually_forall_of_selection` turns eventual statements for every sequence
into an eventual statement uniform over admissible objects.
`SDomAt` records stochastic domination with explicit size thresholds.
`uwhp_iff` and `UWHP.second_size` give uniform high probability and change its size parameter.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v w

namespace AnisotropicLocalLaws

/-! ### The selection principle -/

/-- **Selection of a worst object at each size.** If `P` holds eventually along every admissible
sequence, then eventually it holds for all admissible objects at once. -/
theorem eventually_forall_of_selection {C : ℕ → Type v} {Adm P : ∀ n, C n → Prop}
    (fill : ∀ n, ∃ c, Adm n c)
    (h : ∀ s : ∀ n, C n, (∀ n, Adm n (s n)) → ∀ᶠ n in atTop, P n (s n)) :
    ∀ᶠ n in atTop, ∀ c, Adm n c → P n c := by
  have h1 : ∀ n, ∃ c, Adm n c ∧ ((∃ c', Adm n c' ∧ ¬ P n c') → ¬ P n c) := by
    intro n
    by_cases hb : ∃ c', Adm n c' ∧ ¬ P n c'
    · obtain ⟨c, hc, hp⟩ := hb
      exact ⟨c, hc, fun _ => hp⟩
    · obtain ⟨c, hc⟩ := fill n
      exact ⟨c, hc, fun h' => absurd h' hb⟩
  choose s hs hw using h1
  filter_upwards [h s hs] with n hn c hc
  by_contra hp
  exact hw n ⟨c, hc, hp⟩ hn

/-! ### One size, with a threshold function -/

section OneSize
variable {Ω : Type u} [MeasurableSpace Ω]

/-- `ξ ≺ ζ` at one size: the bound holds for each `ε`, `D` whose threshold `r ε D` is at most
`n`. -/
def SDomAt (μ : Measure Ω) {U : Type w} (ξ ζ : U → Ω → ℝ) (r : ℝ → ℝ → ℕ) (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → r ε D ≤ n → ∀ u : U,
    μ.real {ω | (n : ℝ) ^ ε * ζ u ω < ξ u ω} ≤ (n : ℝ) ^ (-D)

variable {μ : Measure Ω} {U : Type w}

/-- `N^{-2D} ≤ n^{-D}` if `n ≤ K N` and `n ≥ K²`. -/
theorem size_rpow_neg_le {K : ℝ} (hK : 1 ≤ K) {n N : ℕ} (h1 : (n : ℝ) ≤ K * N)
    (hn : K ^ 2 ≤ n) {D : ℝ} (hD : 0 < D) : (N : ℝ) ^ (-(2 * D)) ≤ (n : ℝ) ^ (-D) := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hN0 : (0 : ℝ) < N := by
    by_contra hc
    have : K * (N : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (not_lt.mp hc)
    linarith
  have h2 : (n : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h3 : (n : ℝ) ^ 2 ≤ K ^ 2 * (N : ℝ) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hn0.le h1 2
    have h4 : K ^ 2 * (N : ℝ) ^ 2 ≤ n * (N : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    nlinarith
  have e : (N : ℝ) ^ (-(2 * D)) = ((N : ℝ) ^ 2) ^ (-D) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    congr 1
    push_cast
    ring
  rw [e]
  exact Real.rpow_le_rpow_of_nonpos hn0 h2 (by linarith)

/-- `N^{ε/2} ≤ n^ε` if `N ≤ K n` and `n ≥ K²`. -/
theorem size_rpow_le {K : ℝ} (hK : 1 ≤ K) {n N : ℕ} (h2 : (N : ℝ) ≤ K * n) (hn : K ^ 2 ≤ n)
    {ε : ℝ} (hε : 0 < ε) : (N : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ ε := by
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have h3 : (N : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have e : (n : ℝ) ^ ε = ((n : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1
    push_cast
    ring
  rw [e]
  exact Real.rpow_le_rpow (Nat.cast_nonneg N) h3 (by linarith)

/-- The threshold after a change of size with ratio at most `K`. -/
noncomputable def sizeThr (K : ℝ) (r : ℕ) : ℕ := max ⌈K ^ 2⌉₊ ⌈K * r⌉₊

theorem sizeThr_spec {K : ℝ} (hK : 1 ≤ K) {r n N : ℕ} (h1 : (n : ℝ) ≤ K * N)
    (hn : sizeThr K r ≤ n) : K ^ 2 ≤ (n : ℝ) ∧ r ≤ N := by
  have h3 := Nat.ceil_le.mp ((le_max_left _ _).trans hn)
  have h4 := Nat.ceil_le.mp ((le_max_right _ _).trans hn)
  refine ⟨h3, ?_⟩
  have h5 : (r : ℝ) ≤ N := le_of_mul_le_mul_left (h4.trans h1) (by linarith)
  exact_mod_cast h5

/-- Domination at size `N` transfers to size `n` under
`n ≤ K N`, `N ≤ K n`, and `ζ ≥ 0`, with the displayed transformed thresholds. -/
theorem SDomAt.size [IsFiniteMeasure μ] {ξ ζ : U → Ω → ℝ} {r : ℝ → ℝ → ℕ} {K : ℝ} (hK : 1 ≤ K)
    {n N : ℕ} (h : SDomAt μ ξ ζ r N) (hζ : ∀ u ω, 0 ≤ ζ u ω) (h1 : (n : ℝ) ≤ K * N)
    (h2 : (N : ℝ) ≤ K * n) :
    SDomAt μ ξ ζ (fun ε D => sizeThr K (r (ε / 2) (2 * D))) n := by
  intro ε hε D hD hn u
  obtain ⟨h3, h4⟩ := sizeThr_spec hK h1 hn
  refine le_trans (measureReal_mono fun ω hω => ?_)
    ((h (ε / 2) (by linarith) (2 * D) (by linarith) h4 u).trans (size_rpow_neg_le hK h1 h3 hD))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (size_rpow_le hK h2 h3 hε) (hζ u ω)) hω

end OneSize

section Thresholds
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- `SDom` is `SDomAt` at every size, for some threshold function. -/
theorem sDom_iff_exists_at {U : ℕ → Type w} {ξ ζ : ∀ n, U n → Ω n → ℝ} :
    SDom μ ξ ζ ↔ ∃ r : ℝ → ℝ → ℕ, ∀ n, SDomAt (μ n) (ξ n) (ζ n) r n := by
  constructor
  · intro h
    have h1 : ∀ ε D : ℝ, ∃ r : ℕ, 0 < ε → 0 < D → ∀ n, r ≤ n → ∀ u : U n,
        (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} ≤ (n : ℝ) ^ (-D) := by
      intro ε D
      by_cases hc : 0 < ε ∧ 0 < D
      · obtain ⟨r, hr⟩ := eventually_atTop.mp (h ε hc.1 D hc.2)
        exact ⟨r, fun _ _ => hr⟩
      · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
    choose r hr using h1
    exact ⟨r, fun n ε hε D hD hn => hr ε D hε hD n hn⟩
  · rintro ⟨r, hr⟩ ε hε D hD
    filter_upwards [eventually_ge_atTop (r ε D)] with n hn
    exact hr n ε hε D hD hn

end Thresholds

/-! ### Models with their probability space -/

/-- A model with `n` rows: a probability space, a column count, deterministic
matrices, a random `n` by `p` matrix, and a support parameter. -/
structure RowModel (n : ℕ) : Type (u + 1) where
  /-- The probability space. -/
  Ω : Type u
  [mΩ : MeasurableSpace Ω]
  /-- The probability measure. -/
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  /-- The number of columns. -/
  p : ℕ
  /-- The additive matrix. -/
  B : Matrix (Fin p) (Fin p) ℝ
  /-- The matrix between `Zᵀ` and `Z`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- The random matrix. -/
  Z : Ω → Matrix (Fin n) (Fin p) ℝ
  /-- The entry support parameter. -/
  χ : ℝ

attribute [instance] RowModel.mΩ RowModel.prob

/-- **High probability, uniformly over the class `Adm`**: one threshold for each `D`. -/
def UWHP (Adm : ∀ n, RowModel.{u} n → Prop) (Ξ : ∀ n (M : RowModel.{u} n), Set M.Ω) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, Adm n M →
    M.μ.real (Ξ n M)ᶜ ≤ (n : ℝ) ^ (-D)

/-- **`ξ ≺ ζ`, uniformly over the class `Adm` and the labels.** The label set may depend on the
model (a spectral domain does). -/
def USDom (Adm : ∀ n, RowModel.{u} n → Prop) {U : ∀ n, RowModel.{u} n → Type w}
    (ξ ζ : ∀ n (M : RowModel.{u} n), U n M → M.Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ M : RowModel.{u} n, Adm n M →
    ∀ u : U n M, M.μ.real {ω | (n : ℝ) ^ ε * ζ n M u ω < ξ n M u ω} ≤ (n : ℝ) ^ (-D)

variable {Adm : ∀ n, RowModel.{u} n → Prop}

/-! ### Uniform high probability -/

/-- High probability along every admissible sequence is equivalent to high
probability with one size threshold for all admissible models at each exponent. -/
theorem uwhp_iff {Ξ : ∀ n (M : RowModel.{u} n), Set M.Ω} (fill : ∀ n, ∃ M, Adm n M) :
    UWHP Adm Ξ ↔ ∀ s : ∀ n, RowModel.{u} n, (∀ n, Adm n (s n)) →
      WHP (fun n => (s n).μ) (fun n => Ξ n (s n)) := by
  constructor
  · intro h s hs D hD
    filter_upwards [h D hD] with n hn
    exact hn (s n) (hs n)
  · intro h D hD
    exact eventually_forall_of_selection fill fun s hs => h s hs D hD

/-! ### Changing the size parameter -/

/-- Uniform high probability gives a common threshold in terms of `n`
for all admissible models with row count `N` satisfying `n ≤ K N`. -/
theorem UWHP.second_size {Ξ : ∀ n (M : RowModel.{u} n), Set M.Ω} (h : UWHP Adm Ξ) {K : ℝ}
    (hK : 1 ≤ K) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (n : ℝ) ≤ K * N → ∀ M : RowModel.{u} N, Adm N M →
      M.μ.real (Ξ N M)ᶜ ≤ (n : ℝ) ^ (-D) := by
  obtain ⟨r, hr⟩ := eventually_atTop.mp (h (2 * D) (by linarith))
  filter_upwards [eventually_ge_atTop (sizeThr K r)] with n hn N h1 M hM
  obtain ⟨h3, h4⟩ := sizeThr_spec hK h1 hn
  exact (hr N h4 M hM).trans (size_rpow_neg_le hK h1 h3 hD)

end AnisotropicLocalLaws
