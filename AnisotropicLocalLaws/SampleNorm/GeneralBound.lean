import AnisotropicLocalLaws.SampleNorm.SharpBound

/-! # High probability sample norm bounds

`norm_Z_general_const` bounds the sample norm under eventual bounded-entry assumptions.
`trunc_norm_general_sharp` and `trunc_norm_general_const` give sharp squared norm and
constant norm bounds for truncated entries.
`ModelSeq.norm_Z_general` collects both bounds for the original and truncated model matrices.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- From the sharp bound to the constant: if `x² ≤ (1 + √y)² + 1` and `y ≤ t`, then
`x ≤ 2 + √t`. -/
theorem norm_const_of_sharp {x y t : ℝ} (hyt : y ≤ t) (h : x ^ 2 ≤ (1 + √y) ^ 2 + 1) :
    x ≤ 2 + √t := by
  have h1 := Real.sqrt_le_sqrt hyt
  have h0 := Real.sqrt_nonneg y
  have hr := Real.sqrt_nonneg t
  by_contra hc
  have hc' : 2 + √t < x := not_le.mp hc
  nlinarith [mul_pos (sub_pos.mpr hc') (by linarith : (0 : ℝ) < x + (2 + √t)),
    mul_nonneg (sub_nonneg.mpr h1) (by linarith : (0 : ℝ) ≤ 4 + √t + √y)]

section Rand
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ τ₀ : ℝ}

/-- A two-sided aspect ratio bound and eventually independent centred bounded entries
with variance 1/n and the specified fourth moment bound give
`‖Z‖ ≤ 2 + √(τ₀⁻¹)` with high probability when the entry bound decays polynomially. -/
theorem norm_Z_general_const (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹)
    (H : ∀ᶠ n : ℕ in atTop, IidEntries (μ n) n (p n) (Z n) C4 ∧ ∀ a b, ∀ᵐ ω ∂(μ n), |Z n ω a b| ≤ χ n)
    (hc : 0 < cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ)) :
    WHP μ fun n => {ω | ‖(Z n ω).map Complex.ofReal‖ ≤ 2 + √τ₀⁻¹} := by
  intro D hD
  filter_upwards [norm_Z_general_sharp hτ hy H hc hχ one_pos D hD, eventually_ge_atTop 1]
    with n h hn
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr fun ω hω => ?_)) h
  have hω' : ‖(Z n ω).map Complex.ofReal‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + 1 := hω
  show ‖(Z n ω).map Complex.ofReal‖ ≤ 2 + √τ₀⁻¹
  exact norm_const_of_sharp (hy n hn).2 hω'

/-- Under the standing entry and tail assumptions and a bounded positive aspect ratio,
the truncated matrix satisfies `‖Z̃‖² ≤ (1 + √(p/n))² + δ` with high probability
for positive δ and truncation exponent `0 < ε < cχ/2`. -/
theorem trunc_norm_general_sharp (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹)
    (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ‖(truncZ μ Z χ ε n ω).map Complex.ofReal‖ ^ 2 ≤
      (1 + √((p n : ℝ) / n)) ^ 2 + δ} := by
  have h := as_support_i H S hε hε2
  exact norm_Z_general_sharp hτ hy (C4 := 16 * C4) (χ := fun n => 3 * ((n : ℝ) ^ ε * χ n))
    (h.mono fun n h => ⟨h.1, fun a b => Eventually.of_forall fun ω => h.2.1 ω a b⟩)
    (by linarith [S.c_pos]) (h.mono fun n h => h.2.2.2) hδ

/-- Under the entry, tail and aspect ratio assumptions, truncation with `0 < ε < cχ/2`
gives `‖Z̃‖ ≤ 2 + √(τ₀⁻¹)` with high probability. -/
theorem trunc_norm_general_const (hτ : 0 < τ₀)
    (hy : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹)
    (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < cχ / 2) :
    WHP μ fun n => {ω | ‖(truncZ μ Z χ ε n ω).map Complex.ofReal‖ ≤ 2 + √τ₀⁻¹} := by
  have h := as_support_i H S hε hε2
  exact norm_Z_general_const hτ hy (C4 := 16 * C4) (χ := fun n => 3 * ((n : ℝ) ^ ε * χ n))
    (h.mono fun n h => ⟨h.1, fun a b => Eventually.of_forall fun ω => h.2.1 ω a b⟩)
    (by linarith [S.c_pos]) (h.mono fun n h => h.2.2.2)

/-! ### Bounds for a model sequence -/

section ModelSection
variable {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The model aspect ratio satisfies `τ₀ ≤ p/n ≤ τ₀⁻¹` for `n ≥ 1`. -/
theorem ModelSeq.aspect_between (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (n : ℕ) (hn : 1 ≤ n) :
    τ₀ ≤ (p n : ℝ) / n ∧ (p n : ℝ) / n ≤ τ₀⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact ⟨(le_div_iff₀ hn0).mpr (H.aspect_low n), (div_le_iff₀ hn0).mpr (H.aspect n)⟩

/-- The standing assumptions give `‖Z‖ ≤ 2 + √(τ₀⁻¹)` with high probability. -/
theorem ModelSeq.norm_const (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) :
    WHP μ fun n => {ω | ‖cx (Z n ω)‖ ≤ 2 + √τ₀⁻¹} := by
  intro D hD
  filter_upwards [norm_sq_whp H one_pos D hD, eventually_ge_atTop 1] with n h hn
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr fun ω hω => ?_)) h
  have hω' : ‖cx (Z n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + 1 := hω
  show ‖cx (Z n ω)‖ ≤ 2 + √τ₀⁻¹
  exact norm_const_of_sharp (H.aspect_between n hn).2 hω'

/-- Under the standing assumptions, the truncated matrix satisfies
`‖Z̃‖² ≤ (1 + √(p/n))² + δ` with high probability for positive δ and `0 < ε < cχ/2`. -/
theorem ModelSeq.trunc_norm_sq (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {δ : ℝ} (hδ : 0 < δ) :
    WHP μ fun n => {ω | ‖cx (truncZ μ Z χ ε n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + δ} :=
  trunc_norm_general_sharp H.tau_pos H.aspect_between H.c1 H.c4 hε hε2 hδ

/-- Under the standing assumptions, truncation with `0 < ε < cχ/2` gives
`‖Z̃‖ ≤ 2 + √(τ₀⁻¹)` with high probability. -/
theorem ModelSeq.trunc_norm_const (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < cχ / 2) : WHP μ fun n => {ω | ‖cx (truncZ μ Z χ ε n ω)‖ ≤ 2 + √τ₀⁻¹} :=
  trunc_norm_general_const H.tau_pos H.aspect_between H.c1 H.c4 hε hε2

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- A model's aspect ratio bound applies to any other bounded-entry sequence of the same
sizes satisfying the stated entry assumptions eventually. That sequence has the sharp squared
norm bound and the constant norm bound with high probability. -/
theorem ModelSeq.norm_Z_general_i (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {Ω₁ : ℕ → Type v}
    [∀ n, MeasurableSpace (Ω₁ n)] {μ₁ : ∀ n, Measure (Ω₁ n)} [∀ n, IsProbabilityMeasure (μ₁ n)]
    {Z₁ : ∀ n, Ω₁ n → Matrix (Fin n) (Fin (p n)) ℝ} {χ₁ : ℕ → ℝ} {C₁ c₁ : ℝ}
    (H₁ : ∀ᶠ n : ℕ in atTop,
      IidEntries (μ₁ n) n (p n) (Z₁ n) C₁ ∧ ∀ a b, ∀ᵐ ω ∂(μ₁ n), |Z₁ n ω a b| ≤ χ₁ n)
    (hc : 0 < c₁) (hχ : ∀ᶠ n : ℕ in atTop, χ₁ n ≤ (n : ℝ) ^ (-c₁)) {ε : ℝ} (hε : 0 < ε) :
    (WHP μ₁ fun n => {ω | ‖cx (Z₁ n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + ε}) ∧
      WHP μ₁ fun n => {ω | ‖cx (Z₁ n ω)‖ ≤ 2 + √τ₀⁻¹} :=
  ⟨norm_Z_general_sharp H.tau_pos H.aspect_between H₁ hc hχ hε,
    norm_Z_general_const H.tau_pos H.aspect_between H₁ hc hχ⟩

/-- Under the standing assumptions, both the original matrix and its truncation have
squared norm at most `(1 + √(p/n))² + δ` and norm at most `2 + √(τ₀⁻¹)`
with high probability, for positive δ and `0 < ε < cχ/2`. -/
theorem ModelSeq.norm_Z_general (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε < cχ / 2) {δ : ℝ} (hδ : 0 < δ) :
    (WHP μ fun n => {ω | ‖cx (Z n ω)‖ ^ 2 ≤ (1 + √((p n : ℝ) / n)) ^ 2 + δ}) ∧
      (WHP μ fun n => {ω | ‖cx (Z n ω)‖ ≤ 2 + √τ₀⁻¹}) ∧
      (WHP μ fun n => {ω | ‖cx (truncZ μ Z χ ε n ω)‖ ^ 2 ≤
        (1 + √((p n : ℝ) / n)) ^ 2 + δ}) ∧
      WHP μ fun n => {ω | ‖cx (truncZ μ Z χ ε n ω)‖ ≤ 2 + √τ₀⁻¹} :=
  ⟨norm_sq_whp H hδ, H.norm_const, H.trunc_norm_sq hε hε2 hδ, H.trunc_norm_const hε hε2⟩

end ModelSection

end Rand

end AnisotropicLocalLaws
