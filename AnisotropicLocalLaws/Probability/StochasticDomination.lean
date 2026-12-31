import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Stochastic domination and moment criteria

`SDom` defines uniform stochastic domination, allowing random comparison scales.
`ODomMat` gives its weak operator form for deterministic real test vectors.
`WHP` expresses high probability. The rules for sums, products, maxima, and expectations
lead to `moment_reduction`, which deduces domination from a self-bounding moment inequality.
-/

open MeasureTheory Filter Finset
open scoped BigOperators ENNReal

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- Stochastic domination `ξ ≺ ζ`, uniformly over the labels. -/
def SDom (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*} (ξ ζ : ∀ n, U n → Ω n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ u : U n,
    (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} ≤ (n : ℝ) ^ (-D)

/-- `ξ = O_≺(ζ)` for complex families. -/
def ODom (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*} (ξ : ∀ n, U n → Ω n → ℂ)
    (ζ : ∀ n, U n → Ω n → ℝ) : Prop :=
  SDom μ (fun n u ω => ‖ξ n u ω‖) ζ

/-- Weak operator stochastic domination, uniform over deterministic real vectors. -/
def ODomMat (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*} {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ) (ζ : ∀ n, U n → Ω n → ℝ) : Prop :=
  SDom μ (U := fun n => U n × (I n → ℝ) × (I n → ℝ))
    (fun n u ω => ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (K n u.1 ω).mulVec (fun a => (u.2.2 a : ℂ))‖)
    (fun n u ω => ζ n u.1 ω * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2)))

/-- Domination between deterministic families: `a ≤ n^ε b` for large `n`, uniformly. -/
def DDom {U : ℕ → Type*} (a b : ∀ n, U n → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : U n, a n u ≤ (n : ℝ) ^ ε * b n u

/-- The event family holds with high probability: its failure probability
is eventually at most `n^(-D)` for every `D > 0`. -/
def WHP (μ : ∀ n, Measure (Ω n)) (Ξ : ∀ n, Set (Ω n)) : Prop :=
  ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, (μ n).real (Ξ n)ᶜ ≤ (n : ℝ) ^ (-D)

section Arithmetic

theorem eventually_le_rpow (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ) ^ δ :=
  ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c

theorem eventually_natCast_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact_mod_cast hn

theorem eventually_one_le_natCast : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ n := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact_mod_cast hn

/-- If `n ≥ 1` and `c ≤ n^C`, then `c n^(-(D + |C|)) ≤ n^(-D)`. -/
theorem card_mul_rpow_le {n c C D : ℝ} (hn : 1 ≤ n) (hc : c ≤ n ^ C) :
    c * n ^ (-(D + |C|)) ≤ n ^ (-D) := by
  have h0 : 0 < n := lt_of_lt_of_le one_pos hn
  calc c * n ^ (-(D + |C|)) ≤ n ^ |C| * n ^ (-(D + |C|)) := by
        refine mul_le_mul_of_nonneg_right (hc.trans ?_) (Real.rpow_nonneg h0.le _)
        exact Real.rpow_le_rpow_of_exponent_le hn (le_abs_self C)
    _ = n ^ (-D) := by rw [← Real.rpow_add h0]; congr 1; ring

end Arithmetic

section Rules
variable {U : ℕ → Type*} {ξ ζ ξ' ζ' θ : ∀ n, U n → Ω n → ℝ}

/-- For sufficiently large `n`, the sum of two copies of `n^(-(D + 1))`
is at most `n^(-D)`. -/
theorem two_mul_rpow_le {D : ℝ} : ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ (-(D + 1)) + (n : ℝ) ^ (-(D + 1)) ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have e : (n : ℝ) ^ (-D) = (n : ℝ) ^ (-(D + 1)) * n := by
    rw [← Real.rpow_add_one h0.ne']; congr 1; ring
  rw [e]
  nlinarith [Real.rpow_pos_of_pos h0 (-(D + 1))]

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem SDom.mono_left (h : SDom μ ξ ζ) (hle : ∀ n u ω, ξ' n u ω ≤ ξ n u ω) : SDom μ ξ' ζ := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  exact (measureReal_mono fun ω hω => lt_of_lt_of_le hω (hle n u ω)).trans (hn u)

theorem SDom.mono_right (h : SDom μ ξ ζ) (hle : ∀ n u ω, ζ n u ω ≤ ζ' n u ω) : SDom μ ξ ζ' := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle n u ω)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hω

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `ξ ≤ ζ` gives `ξ ≺ ζ`, for `ζ ≥ 0`. -/
theorem SDom.of_le (hζ : ∀ n u ω, 0 ≤ ζ n u ω) (hle : ∀ n u ω, ξ n u ω ≤ ζ n u ω) :
    SDom μ ξ ζ := by
  intro ε hε D _
  filter_upwards [eventually_one_le_natCast] with n hn u
  have he : {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact (hle n u ω).trans (le_mul_of_one_le_left (hζ n u ω) (Real.one_le_rpow hn hε.le))
  rw [he, measureReal_empty]
  positivity

/-- Transitivity. -/
theorem SDom.trans (h₁ : SDom μ ξ ζ) (h₂ : SDom μ ζ θ) : SDom μ ξ θ := by
  intro ε hε D hD
  filter_upwards [h₁ (ε / 2) (by linarith) (D + 1) (by linarith),
    h₂ (ε / 2) (by linarith) (D + 1) (by linarith), two_mul_rpow_le (D := D),
    eventually_natCast_pos] with n h1 h2 h3 h0 u
  refine le_trans ?_ ((add_le_add (h1 u) (h2 u)).trans h3)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have := mul_le_mul_of_nonneg_left hc.2 (Real.rpow_nonneg h0.le (ε / 2))
  rw [e, mul_assoc] at hω
  linarith [hc.1]

/-- Sum of two. -/
theorem SDom.add (h₁ : SDom μ ξ ζ) (h₂ : SDom μ ξ' ζ') :
    SDom μ (fun n u ω => ξ n u ω + ξ' n u ω) (fun n u ω => ζ n u ω + ζ' n u ω) := by
  intro ε hε D hD
  filter_upwards [h₁ ε hε (D + 1) (by linarith), h₂ ε hε (D + 1) (by linarith),
    two_mul_rpow_le (D := D)] with n h1 h2 h3 u
  refine le_trans ?_ ((add_le_add (h1 u) (h2 u)).trans h3)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
  rw [mul_add] at hω
  linarith [hc.1, hc.2]

/-- Constants are absorbed: `ξ ≺ Cζ` gives `ξ ≺ ζ`, for `ζ ≥ 0`. -/
theorem SDom.of_const_mul (C : ℝ) (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (h : SDom μ ξ (fun n u ω => C * ζ n u ω)) : SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h (ε / 2) (by linarith) D hD, eventually_le_rpow C (half_pos hε),
    eventually_natCast_pos] with n h1 hC h0 u
  refine (measureReal_mono fun ω hω => ?_).trans (h1 u)
  have hω' : (n : ℝ) ^ ε * ζ n u ω < ξ n u ω := hω
  refine lt_of_le_of_lt ?_ hω'
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  rw [e, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC (hζ n u ω))
    (Real.rpow_nonneg h0.le _)

/-- Uniform stochastic domination is preserved by sums over polynomially many labels. -/
theorem SDom.sum {V : ℕ → Type*} [∀ n, Fintype (V n)] {ξ ζ : ∀ n, U n → V n → Ω n → ℝ} (C : ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, (Fintype.card (V n) : ℝ) ≤ (n : ℝ) ^ C)
    (h : SDom μ (U := fun n => U n × V n) (fun n u => ξ n u.1 u.2) (fun n u => ζ n u.1 u.2)) :
    SDom μ (fun n u ω => ∑ v, ξ n u v ω) (fun n u ω => ∑ v, ζ n u v ω) := by
  intro ε hε D hD
  filter_upwards [h ε hε (D + |C|) (by positivity), hV, eventually_one_le_natCast]
    with n h1 hc hn u
  calc (μ n).real {ω | (n : ℝ) ^ ε * ∑ v, ζ n u v ω < ∑ v, ξ n u v ω}
      ≤ (μ n).real (⋃ v ∈ (univ : Finset (V n)), {ω | (n : ℝ) ^ ε * ζ n u v ω < ξ n u v ω}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        simp only [Set.mem_ofPred_eq, mul_sum] at hω
        obtain ⟨v, hv, hlt⟩ := exists_lt_of_sum_lt hω
        exact Set.mem_iUnion₂.mpr ⟨v, hv, hlt⟩
    _ ≤ ∑ v, (μ n).real {ω | (n : ℝ) ^ ε * ζ n u v ω < ξ n u v ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v : V n, (n : ℝ) ^ (-(D + |C|)) := sum_le_sum fun v _ => h1 (u, v)
    _ = (Fintype.card (V n) : ℝ) * (n : ℝ) ^ (-(D + |C|)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := card_mul_rpow_le hn hc

/-- Stochastic domination is preserved by products when the second left factor
and the first comparison scale are nonnegative. -/
theorem SDom.mul (hξ' : ∀ n u ω, 0 ≤ ξ' n u ω) (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (h₁ : SDom μ ξ ζ) (h₂ : SDom μ ξ' ζ') :
    SDom μ (fun n u ω => ξ n u ω * ξ' n u ω) (fun n u ω => ζ n u ω * ζ' n u ω) := by
  intro ε hε D hD
  filter_upwards [h₁ (ε / 2) (by linarith) (D + 1) (by linarith),
    h₂ (ε / 2) (by linarith) (D + 1) (by linarith), two_mul_rpow_le (D := D),
    eventually_natCast_pos] with n h1 h2 h3 h0 u
  refine le_trans ?_ ((add_le_add (h1 u) (h2 u)).trans h3)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have := mul_le_mul hc.1 hc.2 (hξ' n u ω)
    (mul_nonneg (Real.rpow_nonneg h0.le _) (hζ n u ω))
  rw [e] at hω
  linarith

/-- Uniform domination passes to the maximum over at most `n^C` labels. -/
theorem SDom.iSup {W : ℕ → Type*} [∀ n, Finite (W n)] {ξ : ∀ n, W n → Ω n → ℝ}
    {ψ : ∀ n, Ω n → ℝ} (hψ : ∀ n ω, 0 ≤ ψ n ω) (C : ℝ)
    (hW : ∀ᶠ n : ℕ in atTop, (Nat.card (W n) : ℝ) ≤ (n : ℝ) ^ C)
    (h : SDom μ ξ (fun n _ => ψ n)) :
    SDom μ (U := fun _ => Unit) (fun n _ ω => ⨆ w, ξ n w ω) (fun n _ => ψ n) := by
  intro ε hε D hD
  filter_upwards [h ε hε (D + |C|) (by positivity), hW, eventually_one_le_natCast]
    with n h1 hc hn _
  have := Fintype.ofFinite (W n)
  rw [Nat.card_eq_fintype_card] at hc
  calc (μ n).real {ω | (n : ℝ) ^ ε * ψ n ω < ⨆ w, ξ n w ω}
      ≤ (μ n).real (⋃ w ∈ (univ : Finset (W n)), {ω | (n : ℝ) ^ ε * ψ n ω < ξ n w ω}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        have hω' : (n : ℝ) ^ ε * ψ n ω < ⨆ w, ξ n w ω := hω
        rcases isEmpty_or_nonempty (W n) with hE | hE
        · have h0 : (0 : ℝ) ≤ (n : ℝ) ^ ε * ψ n ω := mul_nonneg (by positivity) (hψ n ω)
          rw [Real.iSup_of_isEmpty] at hω'
          exact absurd hω' (not_lt.mpr h0)
        · obtain ⟨w, hw⟩ := exists_lt_of_lt_ciSup hω'
          exact Set.mem_iUnion₂.mpr ⟨w, mem_univ w, hw⟩
    _ ≤ ∑ w, (μ n).real {ω | (n : ℝ) ^ ε * ψ n ω < ξ n w ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _w : W n, (n : ℝ) ^ (-(D + |C|)) := sum_le_sum fun w _ => h1 w
    _ = (Fintype.card (W n) : ℝ) * (n : ℝ) ^ (-(D + |C|)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := card_mul_rpow_le hn hc

/-- For deterministic families `≺` is the deterministic comparison `DDom`. -/
theorem sDom_const_iff {a b : ∀ n, U n → ℝ} :
    SDom μ (fun n u _ => a n u) (fun n u _ => b n u) ↔ DDom a b := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε 1 one_pos, eventually_ge_atTop 2] with n hn h2 u
    by_contra hc
    have hs : {ω : Ω n | (n : ℝ) ^ ε * b n u < a n u} = Set.univ := by
      ext; simpa using not_le.mp hc
    have h3 := hn u
    rw [hs, probReal_univ, Real.rpow_neg_one] at h3
    have h4 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have h5 : ((n : ℝ))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h4
    norm_num at h5
    linarith
  · intro h ε hε D _
    filter_upwards [h ε hε] with n hn u
    have hs : {ω : Ω n | (n : ℝ) ^ ε * b n u < a n u} = ∅ := by
      ext; simpa using hn u
    rw [hs, measureReal_empty]
    positivity

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- High probability is equivalent to stochastic domination of the failure indicator by zero. -/
theorem whp_iff (Ξ : ∀ n, Set (Ω n)) :
    WHP μ Ξ ↔ SDom μ (U := fun _ => Unit)
      (fun n _ ω => 1 - (Ξ n).indicator (fun _ => (1 : ℝ)) ω) (fun _ _ _ => 0) := by
  have hs : ∀ (n : ℕ) (ε : ℝ),
      {ω | (n : ℝ) ^ ε * 0 < 1 - (Ξ n).indicator (fun _ => (1 : ℝ)) ω} = (Ξ n)ᶜ := by
    intro n ε
    ext ω
    by_cases hω : ω ∈ Ξ n <;> simp [hω]
  constructor
  · intro h ε _ D hD
    filter_upwards [h D hD] with n hn _
    rw [hs]; exact hn
  · intro h D hD
    filter_upwards [h 1 one_pos D hD] with n hn
    have := hn ()
    rwa [hs] at this

/-- A bound that holds on an event of high probability is a domination. -/
theorem SDom.of_whp {Ξ : ∀ n, Set (Ω n)} (hΞ : WHP μ Ξ) (hζ : ∀ n u ω, 0 ≤ ζ n u ω)
    (hle : ∀ n u, ∀ ω ∈ Ξ n, ξ n u ω ≤ ζ n u ω) : SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [hΞ D hD, eventually_one_le_natCast] with n hn h1 u
  refine (measureReal_mono fun ω hω => ?_).trans hn
  intro hin
  have hω' : (n : ℝ) ^ ε * ζ n u ω < ξ n u ω := hω
  exact absurd hω' (not_lt.mpr ((hle n u ω hin).trans
    (le_mul_of_one_le_left (hζ n u ω) (Real.one_le_rpow h1 hε.le))))

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `K = O_≺(ζ)` bounds each entry, uniformly in the two labels. -/
theorem ODomMat.entry {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
    {K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ} (h : ODomMat μ K ζ) :
    SDom μ (U := fun n => U n × I n × I n) (fun n u ω => ‖K n u.1 ω u.2.1 u.2.2‖)
      (fun n u => ζ n u.1) := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  obtain ⟨u, a, b⟩ := u
  have hc : ∀ c : I n, (fun d => ((Pi.single c (1 : ℝ) : I n → ℝ) d : ℂ)) = Pi.single c 1 := by
    intro c; ext d
    by_cases hd : d = c
    · subst hd; simp
    · simp [hd]
  have hs : ∀ c : I n, √(∑ d, (Pi.single c (1 : ℝ) : I n → ℝ) d ^ 2) = 1 := by
    intro c
    rw [Finset.sum_eq_single c (fun d _ hd => by simp [hd]) (by simp)]
    simp
  simpa [hc, hs] using hn (u, Pi.single a 1, Pi.single b 1)

/-! ### Expectations and moments -/

/-- A nonnegative family dominated by a deterministic scale has dominated
expectation if the scale has a polynomial lower bound and the second moments
have a polynomial upper bound. -/
theorem SDom.expectation {ψ : ∀ n, U n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hξ : ∀ n u ω, 0 ≤ ξ n u ω) (hL2 : ∀ n u, MemLp (ξ n u) 2 (μ n))
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hmom : ∀ᶠ n : ℕ in atTop, ∀ u, ∫ ω, ξ n u ω ^ 2 ∂(μ n) ≤ (n : ℝ) ^ C)
    (h : SDom μ ξ (fun n u _ => ψ n u)) :
    DDom (fun n u => ∫ ω, ξ n u ω ∂(μ n)) ψ := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith) (3 * C + 1) (by linarith), hψ, hmom,
    eventually_le_rpow 2 (half_pos hε), eventually_one_le_natCast] with n h1 h2 h3 h4 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  set x := (n : ℝ) ^ (ε / 2) with hx
  set δ := (n : ℝ) ^ (-(2 * C)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos h0 _
  have hψ0 : 0 < ψ n u := lt_of_lt_of_le (Real.rpow_pos_of_pos h0 _) (h2 u)
  set S : Set (Ω n) := {ω | x * ψ n u < ξ n u ω} with hS
  have hint : Integrable (ξ n u) (μ n) := (hL2 n u).integrable one_le_two
  have hint2 : Integrable (fun ω => ξ n u ω ^ 2) (μ n) := (hL2 n u).integrable_sq
  have hSm : NullMeasurableSet S (μ n) :=
    nullMeasurableSet_lt aemeasurable_const hint.aemeasurable
  have hind : Integrable (S.indicator fun _ => δ⁻¹) (μ n) :=
    (integrable_const δ⁻¹).indicator₀ hSm
  have hpt : ∀ ω, ξ n u ω ≤ x * ψ n u + δ * ξ n u ω ^ 2 + S.indicator (fun _ => δ⁻¹) ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have a1 : 0 ≤ x * ψ n u := by positivity
      have a2 : ξ n u ω ≤ δ * ξ n u ω ^ 2 + δ⁻¹ := by
        have a3 : 0 ≤ δ⁻¹ * ((δ * ξ n u ω - 1) ^ 2 + δ * ξ n u ω) :=
          mul_nonneg (by positivity)
            (add_nonneg (sq_nonneg _) (mul_nonneg hδ0.le (hξ n u ω)))
        have a4 : δ⁻¹ * ((δ * ξ n u ω - 1) ^ 2 + δ * ξ n u ω) =
            δ * ξ n u ω ^ 2 + δ⁻¹ - ξ n u ω := by
          field_simp; ring
        linarith
      linarith
    · rw [Set.indicator_of_notMem hω]
      have a1 : ξ n u ω ≤ x * ψ n u := not_lt.mp hω
      have a2 : 0 ≤ δ * ξ n u ω ^ 2 := by positivity
      linarith
  have hE : ∫ ω, ξ n u ω ∂(μ n) ≤
      x * ψ n u + δ * ∫ ω, ξ n u ω ^ 2 ∂(μ n) + (μ n).real S * δ⁻¹ := by
    have i1 : Integrable (fun ω => x * ψ n u + δ * ξ n u ω ^ 2) (μ n) :=
      (integrable_const _).add (hint2.const_mul δ)
    calc ∫ ω, ξ n u ω ∂(μ n)
        ≤ ∫ ω, (x * ψ n u + δ * ξ n u ω ^ 2 + S.indicator (fun _ => δ⁻¹) ω) ∂(μ n) :=
          integral_mono hint (i1.add hind) hpt
      _ = _ := by
          rw [integral_add i1 hind, integral_add (integrable_const _) (hint2.const_mul δ),
            integral_const_mul δ, integral_indicator₀ hSm, setIntegral_const]
          simp
  have b1 : δ * ∫ ω, ξ n u ω ^ 2 ∂(μ n) ≤ ψ n u := by
    calc δ * ∫ ω, ξ n u ω ^ 2 ∂(μ n) ≤ δ * (n : ℝ) ^ C :=
          mul_le_mul_of_nonneg_left (h3 u) hδ0.le
      _ = (n : ℝ) ^ (-C) := by rw [hδ, ← Real.rpow_add h0]; congr 1; ring
      _ ≤ ψ n u := h2 u
  have b2 : (μ n).real S * δ⁻¹ ≤ ψ n u := by
    calc (μ n).real S * δ⁻¹ ≤ (n : ℝ) ^ (-(3 * C + 1)) * δ⁻¹ :=
          mul_le_mul_of_nonneg_right (h1 u) (by positivity)
      _ = (n : ℝ) ^ (-C - 1) := by
          rw [hδ, ← Real.rpow_neg h0.le, ← Real.rpow_add h0]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-C) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ ≤ ψ n u := h2 u
  have e : (n : ℝ) ^ ε = x * x := by rw [hx, ← Real.rpow_add h0]; congr 1; ring
  change ∫ ω, ξ n u ω ∂(μ n) ≤ (n : ℝ) ^ ε * ψ n u
  rw [e]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h4) (by linarith : 0 ≤ x + 1)) hψ0.le]

/-- Uniform integrable even-moment bounds at all positive even orders
imply stochastic domination, including when the comparison scale vanishes. -/
theorem moment_criterion {Y : ∀ n, U n → Ω n → ℂ} {ψ : ∀ n, U n → ℝ} (hψ : ∀ n u, 0 ≤ ψ n u)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (hmom : ∀ k : ℕ, 1 ≤ k →
      DDom (fun n u => ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n)) (fun n u => ψ n u ^ (2 * k))) :
    ODom μ Y (fun n u _ => ψ n u) := by
  intro ε hε D hD
  obtain ⟨k, hk⟩ := exists_nat_gt ((D + 1) / (2 * ε))
  have hk0 : 1 ≤ k := by
    have h1 : (0 : ℝ) < k := lt_trans (by positivity) hk
    exact_mod_cast h1
  have hkD : D + 1 ≤ 2 * k * ε := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < 2 * ε)).mp hk
    linarith
  filter_upwards [hmom k hk0 1 one_pos, eventually_one_le_natCast] with n h1 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hm := h1 u
  simp only [Real.rpow_one] at hm
  rcases (hψ n u).eq_or_lt with hz | hpos
  · -- `ψ = 0`: the moment vanishes and `Y = 0` almost surely
    have hzero : ∫ ω, ‖Y n u ω‖ ^ (2 * k) ∂(μ n) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun ω => by positivity)
      rwa [← hz, zero_pow (by omega), mul_zero] at hm
    have hae := (integral_eq_zero_iff_of_nonneg (fun ω => by positivity) (hint k hk0 n u)).mp hzero
    have hnull : (μ n) {ω | (n : ℝ) ^ ε * ψ n u < ‖Y n u ω‖} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.mp hae)
      simp only [Set.mem_ofPred_eq, ← hz, mul_zero] at hω
      exact (pow_pos hω _).ne'
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
    positivity
  · set c := (n : ℝ) ^ ε * ψ n u with hc
    have hc0 : 0 < c := by positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ n)
      (Eventually.of_forall fun ω => pow_nonneg (norm_nonneg (Y n u ω)) (2 * k))
      (hint k hk0 n u) (c ^ (2 * k))
    have hsub : (μ n).real {ω | c < ‖Y n u ω‖} ≤
        (μ n).real {ω | c ^ (2 * k) ≤ ‖Y n u ω‖ ^ (2 * k)} :=
      measureReal_mono fun ω hω => pow_le_pow_left₀ hc0.le (le_of_lt hω) _
    have hcp : 0 < c ^ (2 * k) := pow_pos hc0 _
    have h5 : c ^ (2 * k) * (μ n).real {ω | c < ‖Y n u ω‖} ≤ n * ψ n u ^ (2 * k) :=
      (mul_le_mul_of_nonneg_left hsub hcp.le).trans (hmarkov.trans hm)
    have h6 : (n : ℝ) * ψ n u ^ (2 * k) ≤ c ^ (2 * k) * (n : ℝ) ^ (-D) := by
      have e1 : c ^ (2 * k) = (n : ℝ) ^ (2 * k * ε) * ψ n u ^ (2 * k) := by
        rw [hc, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ε), ← Real.rpow_mul h0.le]
        congr 2; push_cast; ring
      have e2 : (n : ℝ) ≤ (n : ℝ) ^ (2 * k * ε) * (n : ℝ) ^ (-D) := by
        rw [← Real.rpow_add h0]
        calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      rw [e1]
      nlinarith [mul_le_mul_of_nonneg_right e2 (pow_nonneg hpos.le (2 * k))]
    exact le_of_mul_le_mul_left (h5.trans h6) hcp

omit [∀ n, MeasurableSpace (Ω n)] in
/-- The self-bounding inequality: `x^{2e} ≤ K (∑_{s=1}^{2e} ψ^s x^{2e-s} + ψ^{2e})` with
`K ≥ 1` gives `x ≤ (2e+1) K ψ`. -/
theorem self_bound {x ψ K : ℝ} {e : ℕ} (he : 1 ≤ e) (hψ : 0 ≤ ψ) (hK : 1 ≤ K)
    (h : x ^ (2 * e) ≤ K * (∑ s ∈ Icc 1 (2 * e), ψ ^ s * x ^ (2 * e - s) + ψ ^ (2 * e))) :
    x ≤ (2 * e + 1) * K * ψ := by
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  rcases le_or_gt x ψ with hle | hlt
  · nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 * e) hψ, mul_nonneg hψ (by linarith : 0 ≤ K - 1),
      mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * e) hψ) (by linarith : (0:ℝ) ≤ K)]
  · have hx : 0 < x := lt_of_le_of_lt hψ hlt
    have hterm : ∀ s ∈ Icc 1 (2 * e), ψ ^ s * x ^ (2 * e - s) ≤ ψ * x ^ (2 * e - 1) := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_Icc.mp hs
      calc ψ ^ s * x ^ (2 * e - s) = ψ * (ψ ^ (s - 1) * x ^ (2 * e - s)) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]
        _ ≤ ψ * (x ^ (s - 1) * x ^ (2 * e - s)) := by gcongr
        _ = ψ * x ^ (2 * e - 1) := by rw [← pow_add]; congr 2; omega
    have hlast : ψ ^ (2 * e) ≤ ψ * x ^ (2 * e - 1) := by
      simpa using hterm (2 * e) (mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have hsum : ∑ s ∈ Icc 1 (2 * e), ψ ^ s * x ^ (2 * e - s) ≤ 2 * e * (ψ * x ^ (2 * e - 1)) := by
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      simp
    have hpow : x ^ (2 * e) = x * x ^ (2 * e - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have h1 : x * x ^ (2 * e - 1) ≤ (2 * e + 1) * K * ψ * x ^ (2 * e - 1) := by
      rw [← hpow]
      refine h.trans ?_
      calc K * (∑ s ∈ Icc 1 (2 * e), ψ ^ s * x ^ (2 * e - s) + ψ ^ (2 * e))
          ≤ K * (2 * e * (ψ * x ^ (2 * e - 1)) + ψ * x ^ (2 * e - 1)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h1 (pow_pos hx _)

/-- The normalized even moment `(E ‖Y‖^(2e))^(1/(2e))`. -/
noncomputable def momNorm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℂ) (e : ℕ) : ℝ :=
  (∫ ω, ‖Y ω‖ ^ (2 * e) ∂μ) ^ (((2 * e : ℕ) : ℝ)⁻¹)

/-- A self-bounding inequality for every normalized even moment, with
integrability at all positive even orders, implies stochastic domination. -/
theorem moment_reduction {Y : ∀ n, U n → Ω n → ℂ} {ψ : ∀ n, U n → ℝ} (hψ : ∀ n u, 0 ≤ ψ n u)
    (hint : ∀ k : ℕ, 1 ≤ k → ∀ n u, Integrable (fun ω => ‖Y n u ω‖ ^ (2 * k)) (μ n))
    (h : ∀ e : ℕ, 1 ≤ e →
      DDom (fun n u => momNorm (μ n) (Y n u) e ^ (2 * e))
        (fun n u => ∑ s ∈ Icc 1 (2 * e), ψ n u ^ s * momNorm (μ n) (Y n u) e ^ (2 * e - s) +
          ψ n u ^ (2 * e))) :
    ODom μ Y (fun n u _ => ψ n u) := by
  refine moment_criterion hψ hint fun e he ε hε => ?_
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  filter_upwards [h e he (ε / (4 * e)) (by positivity),
    eventually_le_rpow ((2 * e + 1 : ℝ) ^ (2 * e)) (half_pos hε),
    eventually_one_le_natCast] with n h1 h2 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hI : 0 ≤ ∫ ω, ‖Y n u ω‖ ^ (2 * e) ∂(μ n) := integral_nonneg fun ω => by positivity
  have hx0 : 0 ≤ momNorm (μ n) (Y n u) e := Real.rpow_nonneg hI _
  have hK : 1 ≤ (n : ℝ) ^ (ε / (4 * e)) := Real.one_le_rpow hn (by positivity)
  have hb := self_bound he (hψ n u) hK (h1 u)
  have hp : momNorm (μ n) (Y n u) e ^ (2 * e) = ∫ ω, ‖Y n u ω‖ ^ (2 * e) ∂(μ n) :=
    Real.rpow_inv_natCast_pow hI (by omega)
  change ∫ ω, ‖Y n u ω‖ ^ (2 * e) ∂(μ n) ≤ (n : ℝ) ^ ε * ψ n u ^ (2 * e)
  rw [← hp]
  calc momNorm (μ n) (Y n u) e ^ (2 * e)
      ≤ ((2 * e + 1) * (n : ℝ) ^ (ε / (4 * e)) * ψ n u) ^ (2 * e) := pow_le_pow_left₀ hx0 hb _
    _ = (2 * e + 1 : ℝ) ^ (2 * e) * (n : ℝ) ^ (ε / 2) * ψ n u ^ (2 * e) := by
        rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (ε / (4 * e))),
          ← Real.rpow_mul h0.le]
        congr 3
        push_cast
        field_simp
        ring
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) * ψ n u ^ (2 * e) := by
        have := pow_nonneg (hψ n u) (2 * e)
        gcongr
    _ = (n : ℝ) ^ ε * ψ n u ^ (2 * e) := by
        rw [← Real.rpow_add h0]; congr 2; ring

end Rules

end AnisotropicLocalLaws
