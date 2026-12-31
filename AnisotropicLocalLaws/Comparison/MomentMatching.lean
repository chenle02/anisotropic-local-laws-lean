import AnisotropicLocalLaws.Comparison.MatchedLaw

/-! # Bounded independent arrays with four prescribed moments

`IidEntries.moment_matching_gen` constructs a bounded array matching four entry moments.
`moment_matching` gives the bound 8*√C4*n^(-1/2) under the scaled moment assumptions.
`signsZ` defines an array of signs of size n^(-1/2).
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators

namespace AnisotropicLocalLaws

/-- The standing entry assumptions with moment constant `C` give an independent,
identically distributed partner array matching four moments and bounded by `2*√C*n^(-1/2)`. -/
theorem IidEntries.moment_matching_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C : ℝ}
    (H : IidEntries P n p Z C) :
    ∃ (Q : Measure (Fin n × Fin p → ℝ)) (Y : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ),
      IsProbabilityMeasure Q ∧ (∀ a b, Measurable fun w => Y w a b) ∧
      iIndepFun (fun (q : Fin n × Fin p) w => Y w q.1 q.2) Q ∧
      (∀ q q' : Fin n × Fin p,
        IdentDistrib (fun w => Y w q.1 q.2) (fun w => Y w q'.1 q'.2) Q Q) ∧
      (∀ a b, ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∫ w, Y w a b ^ k ∂Q = ∫ ω, Z ω a b ^ k ∂P) ∧
      ∀ w a b, |Y w a b| ≤ 2 * √C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  rcases isEmpty_or_nonempty (Fin n × Fin p) with he | ⟨⟨q₀⟩⟩
  · exact ⟨Measure.pi fun _ => Measure.dirac 0, fun w => Matrix.of fun a b => w (a, b),
      inferInstance, fun a b => (he.false (a, b)).elim,
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id,
      fun q => (he.false q).elim, fun a b => (he.false (a, b)).elim,
      fun _ a b => (he.false (a, b)).elim⟩
  have hn : 1 ≤ n := by have := q₀.1.2; omega
  obtain ⟨ν, hν⟩ := (H.entry q₀.1 q₀.2).exists_partner hn
  have hp := hν.prob
  have hc : 0 ≤ 2 * √(C / n) := by positivity
  have hg : ∀ q : Fin n × Fin p, MeasurePreserving (fun w : Fin n × Fin p → ℝ => w q)
      (Measure.pi fun _ => ν) ν := fun q => measurePreserving_eval (fun _ => ν) q
  have hm : ∀ q : Fin n × Fin p, Measurable fun w : Fin n × Fin p → ℝ =>
      cutE (2 * √(C / n)) (w q) := fun q => (cutE_measurable _).comp (measurable_pi_apply q)
  refine ⟨Measure.pi fun _ => ν, fun w => Matrix.of fun a b => cutE (2 * √(C / n)) (w (a, b)),
    inferInstance, fun a b => hm (a, b),
    iIndepFun_pi (X := fun _ => cutE (2 * √(C / n))) fun _ => (cutE_measurable _).aemeasurable,
    fun q q' => ?_, fun a b k h1 h4 => ?_, fun w a b => ?_⟩
  · have e : IdentDistrib (fun w : Fin n × Fin p → ℝ => w q) (fun w => w q')
        (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) :=
      ⟨(hg q).measurable.aemeasurable, (hg q').measurable.aemeasurable, by
        rw [(hg q).map_eq, (hg q').map_eq]⟩
    exact e.comp (cutE_measurable (2 * √(C / n)))
  · have hck : Measurable fun x : ℝ => cutE (2 * √(C / n)) x ^ k :=
      (cutE_measurable _).pow_const k
    have hid := (H.ident q₀ (a, b)).comp (measurable_id.pow_const k)
    calc ∫ w : Fin n × Fin p → ℝ, cutE (2 * √(C / n)) (w (a, b)) ^ k ∂(Measure.pi fun _ => ν)
        = ∫ x, cutE (2 * √(C / n)) x ^ k ∂ν := by
          rw [← (hg (a, b)).map_eq,
            integral_map (hg (a, b)).measurable.aemeasurable hck.aestronglyMeasurable]
          rw [(hg (a, b)).map_eq]
      _ = ∫ x, x ^ k ∂ν := integral_congr_ae (hν.bdd.mono fun x hx => by
          change cutE (2 * √(C / n)) x ^ k = x ^ k
          rw [cutE, ite_eq_left hx])
      _ = ∫ x, x ^ k ∂(P.map fun ω => Z ω q₀.1 q₀.2) := hν.mom k h1 h4
      _ = ∫ ω, Z ω q₀.1 q₀.2 ^ k ∂P :=
          integral_map (H.entry q₀.1 q₀.2).meas.aemeasurable (by fun_prop)
      _ = _ := hid.integral_eq
  · have e : 2 * √(C / n) = 2 * √C * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_div' _ (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n),
        ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_assoc]
    rw [← e]
    exact abs_cutE_le hc _

/-- Under the standing entry assumptions with moment constant `16*C4`, there is an
independent, identically distributed four-moment partner bounded by `8*√C4*n^(-1/2)`. -/
theorem moment_matching {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n p : ℕ} {Z : Ω → Matrix (Fin n) (Fin p) ℝ} {C4 : ℝ}
    (H : IidEntries P n p Z (16 * C4)) :
    ∃ (Q : Measure (Fin n × Fin p → ℝ)) (Y : (Fin n × Fin p → ℝ) → Matrix (Fin n) (Fin p) ℝ),
      IsProbabilityMeasure Q ∧ (∀ a b, Measurable fun w => Y w a b) ∧
      iIndepFun (fun (q : Fin n × Fin p) w => Y w q.1 q.2) Q ∧
      (∀ q q' : Fin n × Fin p,
        IdentDistrib (fun w => Y w q.1 q.2) (fun w => Y w q'.1 q'.2) Q Q) ∧
      (∀ a b, ∀ k : ℕ, 1 ≤ k → k ≤ 4 → ∫ w, Y w a b ^ k ∂Q = ∫ ω, Z ω a b ^ k ∂P) ∧
      ∀ w a b, |Y w a b| ≤ 8 * √C4 * (n : ℝ) ^ (-(1 / 2) : ℝ) := by
  have e : 2 * √(16 * C4) = 8 * √C4 := by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  rw [← e]
  exact H.moment_matching_gen

/-! ### Sign arrays -/

/-- The matrix of independent signs `± n^{-1/2}`. -/
noncomputable def signsZ (p : ℕ → ℕ) (n : ℕ) (w : Sx p n → Bool) :
    Matrix (Fin n) (Fin (p n)) ℝ :=
  Matrix.of fun a b => signE ((n : ℝ) ^ (-(1 / 2) : ℝ)) (w (a, b))

end AnisotropicLocalLaws
