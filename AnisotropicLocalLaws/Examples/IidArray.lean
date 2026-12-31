import AnisotropicLocalLaws.Truncation.MomentConditions

/-! # Independent arrays with a common entry law

`IidArray` records measurability, independence, and a common law of the entries.
`IidArray.c1At` transfers scalar mean, variance, and fourth-moment bounds to a transformed array.
`iidArray_pi` realizes the array by product coordinates.
`eventually_pos_of_aspect` deduces eventual positive column count from an aspect lower bound.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped BigOperators ENNReal

namespace AnisotropicLocalLaws

section Iid
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n p : ℕ} {ρ : Measure ℝ}

/-- The entries are measurable and independent, with common law `ρ`. -/
structure IidArray (P : Measure Ω) (Y : Ω → Matrix (Fin n) (Fin p) ℝ) (ρ : Measure ℝ) : Prop where
  meas : ∀ a b, Measurable fun ω => Y ω a b
  indep : iIndepFun (fun (q : Fin n × Fin p) ω => Y ω q.1 q.2) P
  law : ∀ a b, P.map (fun ω => Y ω a b) = ρ

variable {Y : Ω → Matrix (Fin n) (Fin p) ℝ}

theorem IidArray.mp (H : IidArray P Y ρ) (a : Fin n) (b : Fin p) :
    MeasurePreserving (fun ω => Y ω a b) P ρ :=
  ⟨H.meas a b, H.law a b⟩

/-- A measurable transformation of independent entries inherits the scalar
centering, variance, and fourth-moment conditions. Scalar conditions are
needed only when the array has a row. -/
theorem IidArray.c1At (H : IidArray P Y ρ) {g : ℝ → ℝ} {C4 : ℝ} (hgm : Measurable g)
    (hg : 1 ≤ n → NormalizedEntry ρ g n C4) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ : ∀ ω a b, Z ω a b = g (Y ω a b)) : IidEntries P n p Z C4 := by
  have e : Z = fun ω => Matrix.of fun a b => g (Y ω a b) := by
    funext ω; ext a b; simp [hZ]
  subst e
  refine ⟨fun a b => (hg (Nat.one_le_iff_ne_zero.mpr (by have := a.2; omega))).comp_mp (H.mp a b),
    ?_, fun q q' => ?_⟩
  · exact H.indep.comp (fun _ => g) fun _ => hgm
  · have h : IdentDistrib (fun ω => Y ω q.1 q.2) (fun ω => Y ω q'.1 q'.2) P P :=
      ⟨(H.meas _ _).aemeasurable, (H.meas _ _).aemeasurable, by rw [H.law, H.law]⟩
    exact h.comp hgm

/-- The expectation of a function of one entry is an integral against the law `ρ`. -/
theorem IidArray.integral_entry (H : IidArray P Y ρ) (a : Fin n) (b : Fin p) {f : ℝ → ℝ}
    (hf : Measurable f) : ∫ ω, f (Y ω a b) ∂P = ∫ x, f x ∂ρ := by
  rw [← H.law a b, integral_map (H.meas a b).aemeasurable hf.aestronglyMeasurable]

/-- The probability of an event of one entry is its probability under the law `ρ`. -/
theorem IidArray.real_entry (H : IidArray P Y ρ) (a : Fin n) (b : Fin p) {s : Set ℝ}
    (hs : MeasurableSet s) : P.real {ω | Y ω a b ∈ s} = ρ.real s := by
  rw [← H.law a b, map_measureReal_apply (H.meas a b) hs]
  rfl

end Iid

/-! ### The product space -/

/-- The sample space of an `n × p(n)` array of real numbers. -/
abbrev ArrΩ (p : ℕ → ℕ) (n : ℕ) : Type := Fin n × Fin (p n) → ℝ

/-- The matrix of the coordinates. -/
def arrY (p : ℕ → ℕ) (n : ℕ) (ω : ArrΩ p n) : Matrix (Fin n) (Fin (p n)) ℝ :=
  Matrix.of fun a b => ω (a, b)

/-- Under the product of copies of `ρ`, the coordinates are independent with the law `ρ`. -/
theorem iidArray_pi (p : ℕ → ℕ) (n : ℕ) (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
    IidArray (Measure.pi fun _ : Fin n × Fin (p n) => ρ) (arrY p n) ρ := by
  refine ⟨fun a b => measurable_pi_apply (a, b), ?_, fun a b => ?_⟩
  · exact iIndepFun_pi (X := fun _ : Fin n × Fin (p n) => (id : ℝ → ℝ)) fun _ => aemeasurable_id
  · exact (measurePreserving_eval (fun _ : Fin n × Fin (p n) => ρ) (a, b)).map_eq

/-- A positive linear lower bound on the column count makes that count eventually positive. -/
theorem eventually_pos_of_aspect {p : ℕ → ℕ} {τ₀ : ℝ} (hτ : 0 < τ₀)
    (h : ∀ n : ℕ, τ₀ * n ≤ p n) : ∀ᶠ n in atTop, 0 < p n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < p n := lt_of_lt_of_le (mul_pos hτ (by linarith)) (h n)
  exact_mod_cast h2



end AnisotropicLocalLaws
