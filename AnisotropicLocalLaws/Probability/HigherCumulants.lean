import AnisotropicLocalLaws.Probability.Lyapunov
import AnisotropicLocalLaws.Probability.PowerCounting
import AnisotropicLocalLaws.Probability.StochasticDomination

/-! # Cumulant and derivative-allocation bounds

`EntryLaw` records centering, variance, fourth moment, and a pointwise support bound.
`cumulant_bound_four` bounds higher cumulants at the truncation scale.
`higher_cumulants_i` turns allocation bounds into moment estimates for derivative sums.
`higher_cumulants_ii_cases` gives sharper allocation estimates in three extremal cases.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

/-! ### Cumulants of bounded entries -/

section CumulantBounds
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The truncation assumption for one entry: centred, variance `1/n`, fourth moment at most
`C₄/n²`, bounded by `χ`. -/
structure EntryLaw (μ : Measure Ω) (ξ : Ω → ℝ) (n : ℕ) (χ C4 : ℝ) : Prop where
  meas : AEStronglyMeasurable ξ μ
  bdd : ∀ ω, |ξ ω| ≤ χ
  mean : ∫ ω, ξ ω ∂μ = 0
  var : ∫ ω, ξ ω ^ 2 ∂μ = (n : ℝ)⁻¹
  fourth : ∫ ω, ξ ω ^ 4 ∂μ ≤ C4 / (n : ℝ) ^ 2

/-- The constant `C_k`; it depends on `k` and `C₄` only. -/
noncomputable def Ccum (C4 : ℝ) (k : ℕ) : ℝ := PowerCounting.cumConst (1 + C4) k

theorem Ccum_nonneg {C4 : ℝ} (h : 0 ≤ C4) (k : ℕ) : 0 ≤ Ccum C4 k :=
  PowerCounting.cumConst_nonneg (by linarith) k

theorem EntryLaw.chi_pos {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (h : EntryLaw μ ξ n χ C4) :
    0 < χ :=
  PowerCounting.q_pos_of_var (n := Fin n) (p := Unit) (μ := μ) (fun ω _ _ => ξ ω) χ
    (by rw [Fintype.card_fin]; exact_mod_cast hn) (fun ω _ => h.bdd ω) (fun _ => h.meas)
    (fun _ => by simpa using h.var) (⟨0, hn⟩, ())

theorem EntryLaw.cumulant_scale {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C4)
    (h : EntryLaw μ ξ n χ C4) (k : ℕ) (hk : 2 ≤ k) :
    |CumulantRecursion.cumulant k ξ μ| ≤ Ccum C4 k * CumulantRecursion.scale n χ k := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hχ := h.chi_pos hn
  let X : Ω → Matrix (Fin n) Unit ℝ := fun ω _ _ => ξ ω
  let e : Fin n × Unit := (⟨0, hn⟩, ())
  have hsq := PowerCounting.inv_card_le_sq (μ := μ) X χ (fun ω _ => h.bdd ω) (fun _ => h.meas)
    (fun _ => by simpa using h.var) e
  have hmom := PowerCounting.entry_moment_scale (μ := μ) X χ C4 hχ hC
    (by rw [Fintype.card_fin]; exact_mod_cast hn)
    (fun ω _ => h.bdd ω) (fun _ => h.meas) (fun _ => by simpa using h.var)
    (fun _ => by simpa using h.fourth) e
  rw [Fintype.card_fin] at hsq
  simp only [Fintype.card_fin] at hmom
  exact PowerCounting.explicit_cumulant_bound hn0 hχ
    (by rw [Real.rpow_neg_one, Real.rpow_two]; exact hsq)
    (PowerCounting.entry_interior X χ (fun ω _ => h.bdd ω) (fun _ => h.meas) e)
    (by linarith) hmom h.mean k k hk le_rfl

/-- The third cumulant of a truncated entry is bounded by `Ccum C4 3 * n^(-3/2)`. -/
theorem cumulant_bound_three {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C4)
    (h : EntryLaw μ ξ n χ C4) :
    |CumulantRecursion.cumulant 3 ξ μ| ≤ Ccum C4 3 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have := h.cumulant_scale hn hC 3 (by norm_num)
  rwa [PowerCounting.scale_three_eq] at this

/-- For `k ≥ 4`, the cumulant of a truncated entry is bounded by
`Ccum C4 k * n⁻² * χ^(k - 4)`. -/
theorem cumulant_bound_four {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C4)
    (h : EntryLaw μ ξ n χ C4) (k : ℕ) (hk : 4 ≤ k) :
    |CumulantRecursion.cumulant k ξ μ| ≤ Ccum C4 k * ((n : ℝ) ^ (-(2 : ℝ)) * χ ^ (k - 4)) := by
  have := h.cumulant_scale hn hC k (by omega)
  rwa [PowerCounting.scale_ge_four_eq hk] at this

/-- For `k ≥ 2` and `χ ≥ n^(-1/2)`, the cumulant of order `k + 1` is bounded
by `Ccum C4 (k + 1) * n^(-3/2) * χ^(k - 2)`. -/
theorem kappa_used {ξ : Ω → ℝ} {n : ℕ} {χ C4 : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C4)
    (h : EntryLaw μ ξ n χ C4) (hχ : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ) (k : ℕ) (hk : 2 ≤ k) :
    |CumulantRecursion.cumulant (k + 1) ξ μ| ≤
      Ccum C4 (k + 1) * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * χ ^ (k - 2)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · have e : k = 2 := by omega
    subst e
    simpa using cumulant_bound_three hn hC h
  · refine (cumulant_bound_four hn hC h (k + 1) (by omega)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Ccum_nonneg hC _)
    have hχ0 := h.chi_pos hn
    have e1 : (n : ℝ) ^ (-(2 : ℝ)) = (n : ℝ) ^ (-(3 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hn0]; norm_num
    have e2 : χ ^ (k - 2) = χ * χ ^ (k + 1 - 4) := by
      rw [← pow_succ']; congr 1; omega
    rw [e1, e2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right hχ (by positivity)

end CumulantBounds

/-! ### Moment estimates for derivative sums -/

section Higher
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*}

/-- `(E Y^{2e})^{1/(2e)}` for a nonnegative `Y`. -/
noncomputable def momR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Y : Ω → ℝ) (e : ℕ) : ℝ :=
  (∫ ω, Y ω ^ (2 * e) ∂μ) ^ (((2 * e : ℕ) : ℝ)⁻¹)

/-- For nonnegative measurable `W`, `Y` with polynomial upper bounds,
`W ≺ b` and a polynomial lower bound on `g` imply
`E[W Y^m] ≺ b (E Y^(2e))^(m/(2e)) + g` for `m ≤ 2e`. -/
theorem expectation_mul_pow {W Y : ∀ n, U n → Ω n → ℝ} {b g : ∀ n, U n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    {e m : ℕ} (he : 1 ≤ e) (hm : m ≤ 2 * e)
    (hW0 : ∀ n u ω, 0 ≤ W n u ω) (hY0 : ∀ n u ω, 0 ≤ Y n u ω) (hb0 : ∀ n u, 0 ≤ b n u)
    (hWm : ∀ n u, AEStronglyMeasurable (W n u) (μ n))
    (hYm : ∀ n u, AEStronglyMeasurable (Y n u) (μ n))
    (hWC : ∀ᶠ n : ℕ in atTop, ∀ u ω, W n u ω ≤ (n : ℝ) ^ C)
    (hYC : ∀ᶠ n : ℕ in atTop, ∀ u ω, Y n u ω ≤ (n : ℝ) ^ C)
    (hg : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ g n u)
    (h : SDom μ W (fun n u _ => b n u)) :
    DDom (fun n u => ∫ ω, W n u ω * Y n u ω ^ m ∂(μ n))
      (fun n u => b n u * momR (μ n) (Y n u) e ^ m + g n u) := by
  intro ε hε
  filter_upwards [h ε hε (C * (1 + m) + C + 1) (by positivity), hWC, hYC, hg,
    eventually_one_le_natCast] with n h1 h2 h3 h4 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  set x := (n : ℝ) ^ ε with hx
  have hx1 : 1 ≤ x := Real.one_le_rpow hn hε.le
  set S : Set (Ω n) := {ω | x * b n u < W n u ω} with hS
  set T := (n : ℝ) ^ (C * (1 + m)) with hT
  have hT0 : 0 ≤ T := Real.rpow_nonneg h0.le _
  have hSm : NullMeasurableSet S (μ n) :=
    nullMeasurableSet_lt aemeasurable_const (hWm n u).aemeasurable
  have hYi : ∀ j : ℕ, Integrable (fun ω => Y n u ω ^ j) (μ n) := fun j =>
    Integrable.of_bound ((hYm n u).pow j) (((n : ℝ) ^ C) ^ j) (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hY0 n u ω) j)]
      exact pow_le_pow_left₀ (hY0 n u ω) (h3 u ω) j)
  have hTe : T = (n : ℝ) ^ C * ((n : ℝ) ^ C) ^ m := by
    rw [hT, ← Real.rpow_natCast ((n : ℝ) ^ C) m, ← Real.rpow_mul h0.le, ← Real.rpow_add h0]
    congr 1; ring
  have hWY : ∀ ω, W n u ω * Y n u ω ^ m ≤ T := fun ω => by
    rw [hTe]
    exact mul_le_mul (h2 u ω) (pow_le_pow_left₀ (hY0 n u ω) (h3 u ω) m)
      (pow_nonneg (hY0 n u ω) m) (by positivity)
  have hWYi : Integrable (fun ω => W n u ω * Y n u ω ^ m) (μ n) :=
    Integrable.of_bound ((hWm n u).mul ((hYm n u).pow m)) T (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 n u ω) (pow_nonneg (hY0 n u ω) m))]
      exact hWY ω)
  have hind : Integrable (S.indicator fun _ => T) (μ n) := (integrable_const T).indicator₀ hSm
  have hpt : ∀ ω, W n u ω * Y n u ω ^ m ≤ x * b n u * Y n u ω ^ m + S.indicator (fun _ => T) ω := by
    intro ω
    have hYp := pow_nonneg (hY0 n u ω) m
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_mem hω]
      have : 0 ≤ x * b n u * Y n u ω ^ m :=
        mul_nonneg (mul_nonneg (by linarith) (hb0 n u)) hYp
      linarith [hWY ω]
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact mul_le_mul_of_nonneg_right (not_lt.mp hω) hYp
  have hE : ∫ ω, W n u ω * Y n u ω ^ m ∂(μ n) ≤
      x * b n u * ∫ ω, Y n u ω ^ m ∂(μ n) + (μ n).real S * T := by
    refine (integral_mono (g := fun ω => x * b n u * Y n u ω ^ m + S.indicator (fun _ => T) ω)
      hWYi (((hYi m).const_mul (x * b n u)).add hind) hpt).trans (le_of_eq ?_)
    rw [integral_add ((hYi m).const_mul _) hind, integral_const_mul (x * b n u),
      integral_indicator₀ hSm, setIntegral_const, smul_eq_mul]
  have hlyap : ∫ ω, Y n u ω ^ m ∂(μ n) ≤ momR (μ n) (Y n u) e ^ m := by
    have hI : 0 ≤ ∫ ω, Y n u ω ^ (2 * e) ∂(μ n) :=
      integral_nonneg fun ω => pow_nonneg (hY0 n u ω) _
    have hL := Lyapunov.lyapunov (μ := μ n) (Y n u) ((n : ℝ) ^ C) (hY0 n u)
      (h3 u) (hYm n u) (j := m) (N := 2 * e) (by omega) hm
    refine hL.trans (le_of_eq ?_)
    rw [momR, ← Real.rpow_natCast (_ ^ _) m, ← Real.rpow_mul hI]
    congr 1
    rw [div_eq_inv_mul]
  have hbad : (μ n).real S * T ≤ g n u := by
    calc (μ n).real S * T ≤ (n : ℝ) ^ (-(C * (1 + m) + C + 1)) * T :=
          mul_le_mul_of_nonneg_right (h1 u) hT0
      _ = (n : ℝ) ^ (-C - 1) := by rw [hT, ← Real.rpow_add h0]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-C) := Real.rpow_le_rpow_of_exponent_le hn (by linarith)
      _ ≤ g n u := h4 u
  have hg0 : 0 ≤ g n u := (Real.rpow_nonneg h0.le _).trans (h4 u)
  calc ∫ ω, W n u ω * Y n u ω ^ m ∂(μ n)
      ≤ x * b n u * momR (μ n) (Y n u) e ^ m + g n u :=
        hE.trans (add_le_add (mul_le_mul_of_nonneg_left hlyap
          (mul_nonneg (by linarith) (hb0 n u))) hbad)
    _ ≤ x * (b n u * momR (μ n) (Y n u) e ^ m + g n u) := by nlinarith

/-! ### Deterministic domination -/

omit [∀ n, MeasurableSpace (Ω n)] in
theorem DDom.mono_right {a b b' : ∀ n, U n → ℝ} (h : DDom a b) (hle : ∀ n u, b n u ≤ b' n u) :
    DDom a b' := by
  intro ε hε
  filter_upwards [h ε hε] with n hn u
  exact (hn u).trans (mul_le_mul_of_nonneg_left (hle n u) (Real.rpow_nonneg (Nat.cast_nonneg n) _))

omit [∀ n, MeasurableSpace (Ω n)] in
theorem DDom.mono_left {a a' b : ∀ n, U n → ℝ} (h : DDom a b)
    (hle : ∀ᶠ n in atTop, ∀ u, a' n u ≤ a n u) : DDom a' b := by
  intro ε hε
  filter_upwards [h ε hε, hle] with n hn hl u
  exact (hl u).trans (hn u)

omit [∀ n, MeasurableSpace (Ω n)] in
theorem DDom.const_mul {a b : ∀ n, U n → ℝ} {c : ℝ} (hc : 0 ≤ c) (hb : ∀ n u, 0 ≤ b n u)
    (h : DDom a b) : DDom (fun n u => c * a n u) b := by
  intro ε hε
  filter_upwards [h (ε / 2) (by linarith), eventually_le_rpow c (half_pos hε),
    eventually_natCast_pos] with n hn hC h0 u
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  calc c * a n u ≤ c * ((n : ℝ) ^ (ε / 2) * b n u) := mul_le_mul_of_nonneg_left (hn u) hc
    _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * b n u) :=
        mul_le_mul_of_nonneg_right hC (mul_nonneg (Real.rpow_nonneg h0.le _) (hb n u))
    _ = _ := by rw [e]; ring

omit [∀ n, MeasurableSpace (Ω n)] in
theorem DDom.finset_sum {ι : Type*} (I : Finset ι) {a : ι → ∀ n, U n → ℝ} {b : ∀ n, U n → ℝ}
    (hb : ∀ n u, 0 ≤ b n u) (h : ∀ i ∈ I, DDom (a i) b) : DDom (fun n u => ∑ i ∈ I, a i n u) b := by
  intro ε hε
  have h1 : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, ∀ u : U n, a i n u ≤ (n : ℝ) ^ (ε / 2) * b n u :=
    (Filter.eventually_all_finset I).mpr fun i hi => h i hi (ε / 2) (by linarith)
  filter_upwards [h1, eventually_le_rpow (I.card : ℝ) (half_pos hε),
    eventually_natCast_pos] with n hn hC h0 u
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have hb' : 0 ≤ (n : ℝ) ^ (ε / 2) * b n u := mul_nonneg (Real.rpow_nonneg h0.le _) (hb n u)
  calc ∑ i ∈ I, a i n u ≤ ∑ _i ∈ I, (n : ℝ) ^ (ε / 2) * b n u := sum_le_sum fun i hi => hn i hi u
    _ = (I.card : ℝ) * ((n : ℝ) ^ (ε / 2) * b n u) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * b n u) := mul_le_mul_of_nonneg_right hC hb'
    _ = _ := by rw [e]; ring

/-! ### Allocating derivatives among factors -/

/-- The factors other than `a` that are differentiated. -/
def act {e : ℕ} (κ : Fin (2 * e) → ℕ) : Finset (Fin (2 * e)) :=
  univ.filter fun i => (i : ℕ) ≠ 0 ∧ κ i ≠ 0

/-- The order `r` of the derivative of `a`. -/
def ordA {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) : ℕ := κ ⟨0, by omega⟩

/-- The weighted site sum of `dA` at the first-factor order times the
product of `dY` over the other factors with positive derivative orders. -/
noncomputable def calW {St : Type*} [Fintype St] {e : ℕ} (he : 1 ≤ e) (c : ℝ)
    (dA dY : St → ℕ → ℝ) (κ : Fin (2 * e) → ℕ) : ℝ :=
  c * ∑ s, dA s (ordA he κ) * ∏ i ∈ act κ, dY s (κ i)

theorem act_card_lt {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) : (act κ).card + 1 ≤ 2 * e := by
  have h : act κ ⊆ univ.erase ⟨0, by omega⟩ := by
    intro i hi
    simp only [act, mem_filter, mem_univ, true_and] at hi
    refine mem_erase.mpr ⟨fun h => hi.1 (by rw [h]), mem_univ _⟩
  have h1 := card_le_card h
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
  omega

/-- The product over all factors except the first splits into the active
factors and a power of the order-zero value. -/
theorem prod_split {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) (dY : ℕ → ℝ) :
    ∏ i ∈ univ.erase (⟨0, by omega⟩ : Fin (2 * e)), dY (κ i) =
      (∏ i ∈ act κ, dY (κ i)) * dY 0 ^ (2 * e - 1 - (act κ).card) := by
  set z : Fin (2 * e) := ⟨0, by omega⟩ with hz
  have hsub : act κ ⊆ univ.erase z := by
    intro i hi
    simp only [act, mem_filter, mem_univ, true_and] at hi
    exact mem_erase.mpr ⟨fun h => hi.1 (by rw [h]), mem_univ _⟩
  rw [← prod_sdiff hsub, mul_comm]
  congr 1
  rw [prod_congr rfl (g := fun _ => dY 0), prod_const, card_sdiff_of_subset hsub,
    card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  intro i hi
  have hi' := Finset.mem_sdiff.mp hi
  have h0 : (i : ℕ) ≠ 0 := fun h => (Finset.mem_erase.mp hi'.1).1 (Fin.ext h)
  have h1 : κ i = 0 := by
    by_contra h
    exact hi'.2 (by simp only [act, mem_filter, mem_univ, true_and]; exact ⟨h0, h⟩)
  rw [h1]

/-- The Leibniz bound at one site. -/
theorem leibniz_site {e k : ℕ} (he : 1 ≤ e) {a Y : ℝ → ℂ} (ha : ContDiff ℝ k a)
    (hY : ContDiff ℝ k Y) (t : ℝ) :
    ‖iteratedDeriv k (fun t => a t * Y t ^ (e - 1) * (starRingEnd ℂ (Y t)) ^ e) t‖ ≤
      ∑ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k, (Nat.multinomial univ κ : ℝ) *
        (‖iteratedDeriv (ordA he κ) a t‖ * ((∏ i ∈ act κ, ‖iteratedDeriv (κ i) Y t‖) *
          ‖Y t‖ ^ (2 * e - 1 - (act κ).card))) := by
  have hYc : ContDiff ℝ k (fun t => starRingEnd ℂ (Y t)) :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.comp hY
  have hconj : ∀ j ≤ k, ‖iteratedDeriv j (fun t => starRingEnd ℂ (Y t)) t‖ =
      ‖iteratedDeriv j Y t‖ := by
    intro j hj
    have h1 : iteratedDeriv j (fun t => starRingEnd ℂ (Y t)) t =
        starRingEnd ℂ (iteratedDeriv j Y t) := by
      rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv]
      have h2 := Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left
        (hY.contDiffAt (x := t)) (i := j) (by exact_mod_cast hj)
      change iteratedFDeriv ℝ j (⇑Complex.conjCLE.toContinuousLinearMap ∘ Y) t _ = _
      rw [h2]
      rfl
    rw [h1, Complex.norm_conj]
  rw [LeibnizCount.iteratedDeriv_cubicProduct he ha hY hYc t]
  refine (norm_sum_le _ _).trans (sum_le_sum fun κ hκ => ?_)
  rw [mem_piAntidiag] at hκ
  have hle : ∀ i, κ i ≤ k := fun i => by
    rw [← hκ.1]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [norm_mul, Complex.norm_natCast, norm_prod]
  refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Nat.cast_nonneg _)
  rw [← mul_prod_erase univ _ (mem_univ (⟨0, by omega⟩ : Fin (2 * e)))]
  have h0 : LeibnizCount.cubicFactor e a Y (fun t => starRingEnd ℂ (Y t))
      (⟨0, by omega⟩ : Fin (2 * e)) = a := by
    simp [LeibnizCount.cubicFactor]
  rw [h0]
  congr 1
  have h1 := prod_split he κ (fun j => ‖iteratedDeriv j Y t‖)
  simp only [iteratedDeriv_zero] at h1
  rw [← h1]
  refine prod_congr rfl fun i hi => ?_
  have hi0 : (i : ℕ) ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
  unfold LeibnizCount.cubicFactor
  rw [ite_eq_right hi0]
  split_ifs
  · rfl
  · exact hconj _ (hle i)

/-- Nonnegative measurable site data, a weight in `[0, 1]`, a polynomial
site-count bound, and a polynomial bound on the common undifferentiated factor. -/
structure SiteData {St : ℕ → Type*} [∀ n, Fintype (St n)]
    (μ : ∀ n, Measure (Ω n)) (c : ∀ n, U n → ℝ) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (Yabs : ∀ n, U n → Ω n → ℝ) (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  c_nonneg : ∀ n u, 0 ≤ c n u
  c_le : ∀ n u, c n u ≤ 1
  card : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C
  dA_nonneg : ∀ n u s r ω, 0 ≤ dA n u s r ω
  dY_nonneg : ∀ n u s l ω, 0 ≤ dY n u s l ω
  dA_meas : ∀ n u s r, AEStronglyMeasurable (dA n u s r) (μ n)
  dY_meas : ∀ n u s l, AEStronglyMeasurable (dY n u s l) (μ n)
  Y_meas : ∀ n u, AEStronglyMeasurable (Yabs n u) (μ n)
  Y_nonneg : ∀ n u ω, 0 ≤ Yabs n u ω
  dY_zero : ∀ n u s ω, dY n u s 0 ω = Yabs n u ω
  Y_le : ∀ᶠ n : ℕ in atTop, ∀ u ω, Yabs n u ω ≤ (n : ℝ) ^ C

variable {St : ℕ → Type*} [∀ n, Fintype (St n)] {c : ∀ n, U n → ℝ}
  {dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ} {Yabs : ∀ n, U n → Ω n → ℝ} {C : ℝ}

/-- `𝒲` as a random family. -/
noncomputable def famW {e : ℕ} (he : 1 ≤ e) (c : ∀ n, U n → ℝ)
    (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ) (κ : Fin (2 * e) → ℕ) (n : ℕ) (u : U n) (ω : Ω n) : ℝ :=
  calW he (c n u) (fun s r => dA n u s r ω) (fun s l => dY n u s l ω) κ

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem famW_nonneg (H : SiteData μ c dA dY Yabs C) {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ)
    (n : ℕ) (u : U n) (ω : Ω n) : 0 ≤ famW he c dA dY κ n u ω :=
  mul_nonneg (H.c_nonneg n u) (sum_nonneg fun s _ => mul_nonneg (H.dA_nonneg n u s _ ω)
    (prod_nonneg fun _ _ => H.dY_nonneg n u s _ ω))

/-- Stochastic bounds for each derivative allocation imply deterministic
domination of the expected Leibniz sum by powers of `ψ` and normalized moments,
under the stated polynomial bounds on the site data. -/
theorem higher_cumulants_data (H : SiteData μ c dA dY Yabs C) {e k : ℕ} (he : 1 ≤ e)
    (hdA : ∀ᶠ n : ℕ in atTop, ∀ u s ω, ∀ r ≤ k, dA n u s r ω ≤ (n : ℝ) ^ C)
    (hdY : ∀ᶠ n : ℕ in atTop, ∀ u s ω, ∀ l ≤ k, dY n u s l ω ≤ (n : ℝ) ^ C)
    {ψ : ∀ n, U n → ℝ} (hψ0 : ∀ n u, 0 ≤ ψ n u)
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hW : ∀ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
      SDom μ (famW he c dA dY κ) (fun n u _ => ψ n u ^ ((act κ).card + 1))) :
    DDom (fun n u => ∑ s, c n u * ∫ ω, ∑ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
        (Nat.multinomial univ κ : ℝ) * (dA n u s (ordA he κ) ω *
          ((∏ i ∈ act κ, dY n u s (κ i) ω) * Yabs n u ω ^ (2 * e - 1 - (act κ).card))) ∂(μ n))
      (fun n u => ∑ j ∈ Icc 1 (2 * e), ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j)) := by
  set I := piAntidiag (univ : Finset (Fin (2 * e))) k with hI
  have hC := H.C_nonneg
  have hle : ∀ κ ∈ I, ∀ i, κ i ≤ k := fun κ hκ i => by
    rw [← (mem_piAntidiag.mp hκ).1]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hM0 : ∀ n u, 0 ≤ momR (μ n) (Yabs n u) e := fun n u =>
    Real.rpow_nonneg (integral_nonneg fun ω => pow_nonneg (H.Y_nonneg n u ω) _) _
  have hR0 : ∀ n u, 0 ≤ ∑ j ∈ Icc 1 (2 * e), ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j) :=
    fun n u => sum_nonneg fun j _ => mul_nonneg (pow_nonneg (hψ0 n u) _) (pow_nonneg (hM0 n u) _)
  -- crude bound for the terms of one site
  have hterm : ∀ᶠ n : ℕ in atTop, ∀ κ ∈ I, ∀ u s ω,
      dA n u s (ordA he κ) ω * ∏ i ∈ act κ, dY n u s (κ i) ω ≤ (n : ℝ) ^ (C * (2 * e)) := by
    filter_upwards [hdA, hdY, eventually_one_le_natCast] with n h1 h2 hn κ hκ u s ω
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have hx : 1 ≤ (n : ℝ) ^ C := Real.one_le_rpow hn hC
    calc dA n u s (ordA he κ) ω * ∏ i ∈ act κ, dY n u s (κ i) ω
        ≤ (n : ℝ) ^ C * ∏ _i ∈ act κ, (n : ℝ) ^ C :=
          mul_le_mul (h1 u s ω _ (hle κ hκ _))
            (Finset.prod_le_prod₀ (fun i _ => H.dY_nonneg n u s _ ω) fun i _ => h2 u s ω _ (hle κ hκ i))
            (prod_nonneg fun i _ => H.dY_nonneg n u s _ ω) (by positivity)
      _ = ((n : ℝ) ^ C) ^ ((act κ).card + 1) := by rw [prod_const, pow_succ']
      _ ≤ ((n : ℝ) ^ C) ^ (2 * e) := pow_le_pow_right₀ hx (act_card_lt he κ)
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; push_cast; rfl
  have htm : ∀ (κ : Fin (2 * e) → ℕ) n u s, AEStronglyMeasurable
      (fun ω => dA n u s (ordA he κ) ω * ∏ i ∈ act κ, dY n u s (κ i) ω) (μ n) := fun κ n u s =>
    (H.dA_meas n u s _).mul (Finset.aestronglyMeasurable_fun_prod _ fun i _ => H.dY_meas n u s _)
  set C' := C * (2 * e) + C + C * (2 * e) with hC'
  have hCe : 0 ≤ C * (2 * e) := by positivity
  have hC'0 : 0 ≤ C' := by positivity
  -- each allocation
  have hκ : ∀ κ ∈ I, DDom (fun n u => ∫ ω, famW he c dA dY κ n u ω *
      Yabs n u ω ^ (2 * e - 1 - (act κ).card) ∂(μ n))
      (fun n u => ∑ j ∈ Icc 1 (2 * e), ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j)) := by
    intro κ hκ
    have hcard := act_card_lt he κ
    have h1 := expectation_mul_pow (μ := μ) (W := famW he c dA dY κ) (Y := Yabs)
      (b := fun n u => ψ n u ^ ((act κ).card + 1)) (g := fun n u => ψ n u ^ (2 * e)) hC'0 he
      (m := 2 * e - 1 - (act κ).card) (by omega) (famW_nonneg H he κ) H.Y_nonneg
      (fun n u => pow_nonneg (hψ0 n u) _)
      (fun n u => (Finset.aestronglyMeasurable_fun_sum _ fun s _ => htm κ n u s).const_mul _)
      H.Y_meas
      (by
        filter_upwards [hterm, H.card, eventually_one_le_natCast] with n h2 h3 hn u ω
        have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
        have h4 : ∑ s, dA n u s (ordA he κ) ω * ∏ i ∈ act κ, dY n u s (κ i) ω ≤
            (n : ℝ) ^ C * (n : ℝ) ^ (C * (2 * e)) := by
          refine (sum_le_sum fun s _ => h2 κ hκ u s ω).trans ?_
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
        have h5 : 0 ≤ ∑ s, dA n u s (ordA he κ) ω * ∏ i ∈ act κ, dY n u s (κ i) ω :=
          sum_nonneg fun s _ => mul_nonneg (H.dA_nonneg n u s _ ω)
            (prod_nonneg fun i _ => H.dY_nonneg n u s _ ω)
        calc famW he c dA dY κ n u ω ≤ 1 * ((n : ℝ) ^ C * (n : ℝ) ^ (C * (2 * e))) :=
              mul_le_mul (H.c_le n u) h4 h5 zero_le_one
          _ = (n : ℝ) ^ (C + C * (2 * e)) := by rw [one_mul, ← Real.rpow_add h0]
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn (by rw [hC']; linarith))
      (by
        filter_upwards [H.Y_le, eventually_one_le_natCast] with n h2 hn u ω
        exact (h2 u ω).trans (Real.rpow_le_rpow_of_exponent_le hn (by rw [hC']; linarith)))
      (by
        filter_upwards [hψ, eventually_one_le_natCast] with n h2 hn u
        have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
        calc (n : ℝ) ^ (-C') ≤ (n : ℝ) ^ (-(C * (2 * e))) :=
              Real.rpow_le_rpow_of_exponent_le hn (by rw [hC']; linarith)
          _ = ((n : ℝ) ^ (-C)) ^ (2 * e) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; push_cast; congr 1; ring
          _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg h0.le _) (h2 u) _)
      (hW κ hκ)
    have h2 := DDom.const_mul (b := fun n u => ∑ j ∈ Icc 1 (2 * e),
      ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j)) (c := 1) zero_le_one hR0
      (a := fun n u => (∫ ω, famW he c dA dY κ n u ω *
        Yabs n u ω ^ (2 * e - 1 - (act κ).card) ∂(μ n)) / 2)
      (by
        intro ε hε
        filter_upwards [h1 ε hε] with n hn u
        have ha : ψ n u ^ ((act κ).card + 1) *
            momR (μ n) (Yabs n u) e ^ (2 * e - 1 - (act κ).card) ≤
            ∑ j ∈ Icc 1 (2 * e), ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j) := by
          have := single_le_sum (f := fun j => ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j))
            (fun j _ => mul_nonneg (pow_nonneg (hψ0 n u) _) (pow_nonneg (hM0 n u) _))
            (mem_Icc.mpr ⟨by omega, hcard⟩ : (act κ).card + 1 ∈ Icc 1 (2 * e))
          rwa [show 2 * e - ((act κ).card + 1) = 2 * e - 1 - (act κ).card by omega] at this
        have hb : ψ n u ^ (2 * e) ≤
            ∑ j ∈ Icc 1 (2 * e), ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j) := by
          have := single_le_sum (f := fun j => ψ n u ^ j * momR (μ n) (Yabs n u) e ^ (2 * e - j))
            (fun j _ => mul_nonneg (pow_nonneg (hψ0 n u) _) (pow_nonneg (hM0 n u) _))
            (mem_Icc.mpr ⟨by omega, le_rfl⟩ : 2 * e ∈ Icc 1 (2 * e))
          simpa using this
        have hx : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg n) _
        have := mul_le_mul_of_nonneg_left (add_le_add ha hb) hx
        have h3 := (hn u).trans this
        linarith)
    refine (DDom.const_mul (c := 2) zero_le_two hR0 h2).mono_left (Eventually.of_forall fun n u => ?_)
    linarith
  -- put the allocations together
  refine (DDom.finset_sum I hR0 (a := fun κ n u => (Nat.multinomial univ κ : ℝ) *
    ∫ ω, famW he c dA dY κ n u ω * Yabs n u ω ^ (2 * e - 1 - (act κ).card) ∂(μ n))
    fun κ hκ' => DDom.const_mul (Nat.cast_nonneg _) hR0 (hκ κ hκ')).mono_left ?_
  filter_upwards [hterm, H.Y_le, eventually_one_le_natCast] with n h2 h3 hn u
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  have hint : ∀ κ ∈ I, ∀ s, Integrable (fun ω => dA n u s (ordA he κ) ω *
      ((∏ i ∈ act κ, dY n u s (κ i) ω) * Yabs n u ω ^ (2 * e - 1 - (act κ).card))) (μ n) := by
    intro κ hκ' s
    refine Integrable.of_bound (C := (n : ℝ) ^ (C * (2 * e)) *
      ((n : ℝ) ^ C) ^ (2 * e - 1 - (act κ).card)) ?_ (Eventually.of_forall fun ω => ?_)
    · simp only [← mul_assoc]
      exact (htm κ n u s).mul ((H.Y_meas n u).pow _)
    · have hp : 0 ≤ dA n u s (ordA he κ) ω * ∏ i ∈ act κ, dY n u s (κ i) ω :=
        mul_nonneg (H.dA_nonneg n u s _ ω) (prod_nonneg fun i _ => H.dY_nonneg n u s _ ω)
      rw [← mul_assoc, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hp (pow_nonneg (H.Y_nonneg n u ω) _))]
      exact mul_le_mul (h2 κ hκ' u s ω) (pow_le_pow_left₀ (H.Y_nonneg n u ω) (h3 u ω) _)
        (pow_nonneg (H.Y_nonneg n u ω) _) (by positivity)
  refine le_of_eq ?_
  have e1 : ∀ s, ∫ ω, ∑ κ ∈ I, (Nat.multinomial univ κ : ℝ) * (dA n u s (ordA he κ) ω *
      ((∏ i ∈ act κ, dY n u s (κ i) ω) * Yabs n u ω ^ (2 * e - 1 - (act κ).card))) ∂(μ n) =
      ∑ κ ∈ I, (Nat.multinomial univ κ : ℝ) * ∫ ω, dA n u s (ordA he κ) ω *
        ((∏ i ∈ act κ, dY n u s (κ i) ω) * Yabs n u ω ^ (2 * e - 1 - (act κ).card)) ∂(μ n) := by
    intro s
    rw [integral_finsetSum _ fun κ hκ' => (hint κ hκ' s).const_mul _]
    exact sum_congr rfl fun κ _ => integral_const_mul _ _
  simp only [e1, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun κ hκ' => ?_
  have e2 : ∀ ω, famW he c dA dY κ n u ω * Yabs n u ω ^ (2 * e - 1 - (act κ).card) =
      ∑ s, c n u * (dA n u s (ordA he κ) ω * ((∏ i ∈ act κ, dY n u s (κ i) ω) *
        Yabs n u ω ^ (2 * e - 1 - (act κ).card))) := by
    intro ω
    rw [famW, calW, mul_assoc, sum_mul, mul_sum]
    exact sum_congr rfl fun s _ => by ring
  simp only [e2]
  rw [integral_finsetSum _ fun s _ => (hint κ hκ' s).const_mul _, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_const_mul]
  ring

/-- Bounds on derivative allocations and cumulant weights imply deterministic
domination of the cumulant-weighted derivative sum by powers of `ψ` and
normalized even moments of the common value `Y₀`. -/
theorem higher_cumulants_i {a Y : ∀ n, U n → St n → Ω n → ℝ → ℂ} {t₀ : ∀ n, St n → Ω n → ℝ}
    {Y₀ : ∀ n, U n → Ω n → ℂ}
    (H : SiteData μ c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
      (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) (fun n u ω => ‖Y₀ n u ω‖) C)
    {e k : ℕ} (he : 1 ≤ e) (hY₀ : ∀ n u s ω, Y n u s ω (t₀ n s ω) = Y₀ n u ω)
    (ha : ∀ n u s ω, ContDiff ℝ k (a n u s ω)) (hY : ∀ n u s ω, ContDiff ℝ k (Y n u s ω))
    (hdA : ∀ᶠ n : ℕ in atTop, ∀ u s ω, ∀ r ≤ k,
      ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    (hdY : ∀ᶠ n : ℕ in atTop, ∀ u s ω, ∀ l ≤ k,
      ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    {kap : ∀ n, St n → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck) (hkap : ∀ n u s, |kap n s| ≤ Ck * c n u)
    {ψ : ∀ n, U n → ℝ} (hψ0 : ∀ n u, 0 ≤ ψ n u)
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hW : ∀ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
      SDom μ (famW he c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
        (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) κ)
        (fun n u _ => ψ n u ^ ((act κ).card + 1))) :
    DDom (fun n u => ‖∑ s, ((kap n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
        (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) * (starRingEnd ℂ (Y n u s ω t)) ^ e)
        (t₀ n s ω) ∂(μ n)‖)
      (fun n u => ∑ j ∈ Icc 1 (2 * e),
        ψ n u ^ j * momR (μ n) (fun ω => ‖Y₀ n u ω‖) e ^ (2 * e - j)) := by
  have hR0 : ∀ n u, 0 ≤ ∑ j ∈ Icc 1 (2 * e),
      ψ n u ^ j * momR (μ n) (fun ω => ‖Y₀ n u ω‖) e ^ (2 * e - j) := fun n u =>
    sum_nonneg fun j _ => mul_nonneg (pow_nonneg (hψ0 n u) _) (pow_nonneg (Real.rpow_nonneg
      (integral_nonneg fun ω => pow_nonneg (norm_nonneg _) _) _) _)
  refine (DDom.const_mul hCk hR0 (higher_cumulants_data H he hdA hdY hψ0 hψ hW)).mono_left ?_
  filter_upwards [hdA, hdY, H.Y_le] with n h1 h2 h3 u
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  set I := piAntidiag (univ : Finset (Fin (2 * e))) k with hI
  have hle : ∀ κ ∈ I, ∀ i, κ i ≤ k := fun κ hκ i => by
    rw [← (mem_piAntidiag.mp hκ).1]; exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hx : 0 ≤ (n : ℝ) ^ C := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hpt : ∀ ω, ‖iteratedDeriv k (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) *
      (starRingEnd ℂ (Y n u s ω t)) ^ e) (t₀ n s ω)‖ ≤ ∑ κ ∈ I, (Nat.multinomial univ κ : ℝ) *
        (‖iteratedDeriv (ordA he κ) (a n u s ω) (t₀ n s ω)‖ *
          ((∏ i ∈ act κ, ‖iteratedDeriv (κ i) (Y n u s ω) (t₀ n s ω)‖) *
            ‖Y₀ n u ω‖ ^ (2 * e - 1 - (act κ).card))) := by
    intro ω
    have := leibniz_site he (ha n u s ω) (hY n u s ω) (t₀ n s ω)
    rwa [hY₀] at this
  have hint : Integrable (fun ω => ∑ κ ∈ I, (Nat.multinomial univ κ : ℝ) *
      (‖iteratedDeriv (ordA he κ) (a n u s ω) (t₀ n s ω)‖ *
        ((∏ i ∈ act κ, ‖iteratedDeriv (κ i) (Y n u s ω) (t₀ n s ω)‖) *
          ‖Y₀ n u ω‖ ^ (2 * e - 1 - (act κ).card)))) (μ n) := by
    refine integrable_finsetSum _ fun κ hκ => Integrable.const_mul ?_ _
    refine Integrable.of_bound (C := (n : ℝ) ^ C * ((∏ _i ∈ act κ, (n : ℝ) ^ C) *
      ((n : ℝ) ^ C) ^ (2 * e - 1 - (act κ).card))) ?_ (Eventually.of_forall fun ω => ?_)
    · exact (H.dA_meas n u s _).mul ((Finset.aestronglyMeasurable_fun_prod _
        fun i _ => H.dY_meas n u s _).mul ((H.Y_meas n u).pow _))
    · have hp : 0 ≤ ∏ i ∈ act κ, ‖iteratedDeriv (κ i) (Y n u s ω) (t₀ n s ω)‖ :=
        prod_nonneg fun i _ => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine mul_le_mul (h1 u s ω _ (hle κ hκ _)) ?_ (by positivity) hx
      exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        fun i _ => h2 u s ω _ (hle κ hκ i)) (pow_le_pow_left₀ (norm_nonneg _) (h3 u ω) _)
        (by positivity) (by positivity)
  have hE : ‖∫ ω, iteratedDeriv k (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) *
      (starRingEnd ℂ (Y n u s ω t)) ^ e) (t₀ n s ω) ∂(μ n)‖ ≤ _ :=
    norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
  have hk : ‖((kap n s / k.factorial : ℝ) : ℂ)‖ ≤ Ck * c n u := by
    rw [Complex.norm_real, norm_div, Real.norm_eq_abs, Real.norm_natCast]
    refine (div_le_self (abs_nonneg _) ?_).trans (hkap n u s)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul hk hE (norm_nonneg _) ((abs_nonneg _).trans (hkap n u s))

/-! ### Bounds for individual allocations -/

/-- Products over a fixed finite set. -/
theorem SDom.finset_prod {ι : Type*} (I : Finset ι) {ξ ζ : ι → ∀ n, U n → Ω n → ℝ}
    (hξ : ∀ i ∈ I, ∀ n u ω, 0 ≤ ξ i n u ω) (hζ : ∀ i ∈ I, ∀ n u ω, 0 ≤ ζ i n u ω)
    (h : ∀ i ∈ I, SDom μ (ξ i) (ζ i)) :
    SDom μ (fun n u ω => ∏ i ∈ I, ξ i n u ω) (fun n u ω => ∏ i ∈ I, ζ i n u ω) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact SDom.of_le (fun _ _ _ => zero_le_one) fun _ _ _ => le_rfl
  | insert i I hi ih =>
    simp only [prod_insert hi]
    exact SDom.mul (fun n u ω => prod_nonneg fun j hj => hξ j (mem_insert_of_mem hj) n u ω)
      (hζ i (mem_insert_self i I)) (h i (mem_insert_self i I))
      (ih (fun j hj => hξ j (mem_insert_of_mem hj)) (fun j hj => hζ j (mem_insert_of_mem hj))
        fun j hj => h j (mem_insert_of_mem hj))

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem det_mul' [∀ n, IsProbabilityMeasure (μ n)] {ξ ζ : ∀ n, U n → Ω n → ℝ}
    (b : ∀ n, U n → ℝ) (hb : ∀ n u, 0 ≤ b n u) (h : SDom μ ξ ζ) :
    SDom μ (fun n u ω => b n u * ξ n u ω) (fun n u ω => b n u * ζ n u ω) := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  have hω' : (n : ℝ) ^ ε * (b n u * ζ n u ω) < b n u * ξ n u ω := hω
  change (n : ℝ) ^ ε * ζ n u ω < ξ n u ω
  by_contra hcon
  have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) (hb n u)
  nlinarith

/-- Bound a subset `I` of the differentiated factors uniformly, and keep the rest in the sum. -/
theorem famW_dom_of_keep (H : SiteData μ c dA dY Yabs C) {e : ℕ} (he : 1 ≤ e)
    (κ : Fin (2 * e) → ℕ) (I J : Finset (Fin (2 * e))) (hIJ : Disjoint I J) (hU : I ∪ J = act κ)
    {b : ℕ → ∀ n, U n → ℝ} (hb0 : ∀ l n u, 0 ≤ b l n u) {G : ∀ n, U n → ℝ}
    (hb : ∀ i ∈ I, SDom μ (U := fun n => U n × St n) (fun n u ω => dY n u.1 u.2 (κ i) ω)
      (fun n u _ => b (κ i) n u.1))
    (hG : SDom μ (fun n u ω => ∑ s, dA n u s (ordA he κ) ω * ∏ i ∈ J, dY n u s (κ i) ω)
      (fun n u _ => G n u)) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u * ((∏ i ∈ I, b (κ i) n u) * G n u)) := by
  classical
  have h1 := SDom.finset_prod (μ := μ) (U := fun n => U n × St n) I
    (ξ := fun i n u ω => dY n u.1 u.2 (κ i) ω) (ζ := fun i n u _ => b (κ i) n u.1)
    (fun i _ n u ω => H.dY_nonneg n u.1 u.2 _ ω) (fun i _ n u _ => hb0 _ n u.1) hb
  have hk0 : ∀ n (u : U n × St n) ω, 0 ≤ dA n u.1 u.2 (ordA he κ) ω *
      ∏ i ∈ J, dY n u.1 u.2 (κ i) ω := fun n u ω =>
    mul_nonneg (H.dA_nonneg n u.1 u.2 _ ω) (prod_nonneg fun i _ => H.dY_nonneg n u.1 u.2 _ ω)
  have h2 := SDom.mul (μ := μ) (U := fun n => U n × St n) hk0
    (fun n u _ => prod_nonneg fun i _ => hb0 _ n u.1) h1 (SDom.of_le hk0 fun _ _ _ => le_rfl)
  have h3 := SDom.sum (μ := μ) (U := U) (V := St)
    (ξ := fun n u s ω => (∏ i ∈ I, dY n u s (κ i) ω) *
      (dA n u s (ordA he κ) ω * ∏ i ∈ J, dY n u s (κ i) ω))
    (ζ := fun n u s ω => (∏ i ∈ I, b (κ i) n u) *
      (dA n u s (ordA he κ) ω * ∏ i ∈ J, dY n u s (κ i) ω)) C H.card h2
  have h4 := det_mul' (fun n u => ∏ i ∈ I, b (κ i) n u) (fun n u => prod_nonneg fun i _ => hb0 _ n u) hG
  have h5 := (h3.mono_right (ζ' := fun n u ω => (∏ i ∈ I, b (κ i) n u) *
    ∑ s, dA n u s (ordA he κ) ω * ∏ i ∈ J, dY n u s (κ i) ω)
    fun n u ω => le_of_eq (by rw [mul_sum])).trans h4
  refine (det_mul' c H.c_nonneg h5).mono_left fun n u ω => le_of_eq ?_
  rw [famW, calW]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [← hU, prod_union hIJ]
  ring

/-- Stochastic bounds on site sums, individual derivative factors, and
three mixed sums used for the extremal derivative allocations. -/
structure SiteBounds (μ : ∀ n, Measure (Ω n)) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ) : Prop where
  φ_nonneg : ∀ n u, 0 ≤ φ n u
  α_nonneg : ∀ n u, 0 ≤ α n u
  β_nonneg : ∀ n u, 0 ≤ β n u
  sumA : ∀ r, SDom μ (fun n u ω => ∑ s, dA n u s r ω) (fun n u _ => (1 + φ n u) ^ r * α n u)
  supY : ∀ l, 1 ≤ l → SDom μ (U := fun n => U n × St n) (fun n u ω => dY n u.1 u.2 l ω)
    (fun n u _ => (1 + φ n u.1) ^ (l - 1) * β n u.1)
  g0 : SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 1 ω) (fun n u _ => γ₀ n u)
  g1 : SDom μ (fun n u ω => ∑ s, dA n u s 1 ω * dY n u s 1 ω) (fun n u _ => γ₁ n u)
  g2 : SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 2 ω) (fun n u _ => γ₂ n u)

variable {φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ}

/-- The orders of the differentiated factors add up to `k - r`. -/
theorem sum_act {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    ordA he κ + ∑ i ∈ act κ, κ i = k := by
  rw [← (mem_piAntidiag.mp hκ).1, ← add_sum_erase univ κ (mem_univ (⟨0, by omega⟩ : Fin (2 * e)))]
  congr 1
  refine sum_subset ?_ ?_
  · intro i hi
    simp only [act, mem_filter, mem_univ, true_and] at hi
    exact Finset.mem_erase.mpr ⟨fun h => hi.1 (by rw [h]), mem_univ _⟩
  · intro i hi hni
    by_contra h
    refine hni ?_
    simp only [act, mem_filter, mem_univ, true_and]
    exact ⟨fun h0 => (Finset.mem_erase.mp hi).1 (Fin.ext h0), h⟩

theorem one_le_of_act {e : ℕ} {κ : Fin (2 * e) → ℕ} {i : Fin (2 * e)} (hi : i ∈ act κ) :
    1 ≤ κ i := by
  simp only [act, mem_filter, mem_univ, true_and] at hi
  omega

/-- For an allocation of total order `k` with `w` active factors,
the weighted site sum is dominated by `c (1 + φ)^(k - w) β^w α`. -/
theorem higher_cumulants_ii (H : SiteData μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u *
      ((1 + φ n u) ^ (k - (act κ).card) * β n u ^ (act κ).card * α n u)) := by
  have hφ : ∀ n u, 0 ≤ 1 + φ n u := fun n u => by linarith [B.φ_nonneg n u]
  have h := famW_dom_of_keep H he κ (act κ) ∅ (disjoint_empty_right _) (union_empty _)
    (b := fun l n u => (1 + φ n u) ^ (l - 1) * β n u)
    (fun l n u => mul_nonneg (pow_nonneg (hφ n u) _) (B.β_nonneg n u))
    (G := fun n u => (1 + φ n u) ^ ordA he κ * α n u)
    (fun i hi => B.supY _ (one_le_of_act hi)) (by simpa using B.sumA (ordA he κ))
  refine h.mono_right fun n u ω => le_of_eq ?_
  have hs := sum_act he hκ
  have h1 : ∑ i ∈ act κ, (κ i - 1) + (act κ).card = ∑ i ∈ act κ, κ i := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (one_le_of_act hi)
  have h2 : k - (act κ).card = ∑ i ∈ act κ, (κ i - 1) + ordA he κ := by omega
  rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, h2, pow_add]
  ring

/-- The three cases with `w ≥ k - 1`. -/
theorem act_cases {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) (hw : k - 1 ≤ (act κ).card) (hk : 2 ≤ k) :
    (ordA he κ = 0 ∧ (act κ).card = k ∧ ∀ i ∈ act κ, κ i = 1) ∨
    (ordA he κ = 1 ∧ (act κ).card = k - 1 ∧ ∀ i ∈ act κ, κ i = 1) ∨
    (ordA he κ = 0 ∧ (act κ).card = k - 1 ∧
      ∃ i₀ ∈ act κ, κ i₀ = 2 ∧ ∀ i ∈ act κ, i ≠ i₀ → κ i = 1) := by
  have hs := sum_act he hκ
  have h1 : ∑ i ∈ act κ, (κ i - 1) + (act κ).card = ∑ i ∈ act κ, κ i := by
    rw [card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => Nat.sub_add_cancel (one_le_of_act hi)
  rcases Nat.eq_zero_or_pos (∑ i ∈ act κ, (κ i - 1)) with h0 | h0
  · have hall : ∀ i ∈ act κ, κ i = 1 := fun i hi => by
      have h2 := (sum_eq_zero_iff.mp h0) i hi
      have h3 := one_le_of_act hi
      omega
    rcases Nat.eq_zero_or_pos (ordA he κ) with hr | hr
    · exact Or.inl ⟨hr, by omega, hall⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, hall⟩)
  · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
    have h2 : ∑ i ∈ act κ, (κ i - 1) = 1 := by omega
    obtain ⟨i₀, hi₀, hne⟩ := exists_ne_zero_of_sum_ne_zero (by omega : ∑ i ∈ act κ, (κ i - 1) ≠ 0)
    have h3 := add_sum_erase (act κ) (fun i => κ i - 1) hi₀
    refine ⟨i₀, hi₀, by omega, fun i hi hii => ?_⟩
    have h4 : ∑ i ∈ (act κ).erase i₀, (κ i - 1) = 0 := by omega
    have h5 := (sum_eq_zero_iff.mp h4) i (Finset.mem_erase.mpr ⟨hii, hi⟩)
    have h6 := one_le_of_act hi
    omega

/-- One factor is kept in the sum and the others, all of order one, are bounded by `β`. -/
theorem famW_keep_one (H : SiteData μ c dA dY Yabs C) (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂)
    {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) {i₀ : Fin (2 * e)} (hi₀ : i₀ ∈ act κ)
    (h1 : ∀ i ∈ act κ, i ≠ i₀ → κ i = 1) {G : ∀ n, U n → ℝ}
    (hG : SDom μ (fun n u ω => ∑ s, dA n u s (ordA he κ) ω * dY n u s (κ i₀) ω)
      (fun n u _ => G n u)) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ ((act κ).card - 1) * G n u)) := by
  have hφ : ∀ n u, 0 ≤ 1 + φ n u := fun n u => by linarith [B.φ_nonneg n u]
  have h := famW_dom_of_keep H he κ ((act κ).erase i₀) {i₀}
    (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase i₀ _))
    (by rw [union_comm, ← insert_eq, insert_erase hi₀])
    (b := fun l n u => (1 + φ n u) ^ (l - 1) * β n u)
    (fun l n u => mul_nonneg (pow_nonneg (hφ n u) _) (B.β_nonneg n u)) (G := G)
    (fun i hi => B.supY _ (one_le_of_act (Finset.mem_of_mem_erase hi))) (by simpa using hG)
  refine h.mono_right fun n u ω => le_of_eq ?_
  have h2 : ∏ i ∈ (act κ).erase i₀, ((1 + φ n u) ^ (κ i - 1) * β n u) =
      β n u ^ ((act κ).card - 1) := by
    rw [prod_congr rfl (g := fun _ => β n u), prod_const, card_erase_of_mem hi₀]
    intro i hi
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    rw [h1 i hm hne]; simp
  rw [h2]

/-- When the number of active factors is at least `k - 1`, one of three
allocation patterns holds, with its corresponding bound using `γ₀`, `γ₁`, or `γ₂`. -/
theorem higher_cumulants_ii_cases (H : SiteData μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) (hk : 2 ≤ k)
    {κ : Fin (2 * e) → ℕ} (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k)
    (hw : k - 1 ≤ (act κ).card) :
    (ordA he κ = 0 ∧ (act κ).card = k ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 1) * γ₀ n u))) ∨
    (ordA he κ = 1 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₁ n u))) ∨
    (ordA he κ = 0 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₂ n u))) := by
  rcases act_cases he hκ hw hk with ⟨hr, hc, h1⟩ | ⟨hr, hc, h1⟩ | ⟨hr, hc, i₀, hi₀, h2, h1⟩
  · obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < (act κ).card)
    refine Or.inl ⟨hr, hc, ?_⟩
    have h := famW_keep_one H B he κ hi₀ (fun i hi _ => h1 i hi) (G := γ₀)
      (by rw [hr, h1 i₀ hi₀]; exact B.g0)
    rwa [hc] at h
  · obtain ⟨i₀, hi₀⟩ := card_pos.mp (by omega : 0 < (act κ).card)
    refine Or.inr (Or.inl ⟨hr, hc, ?_⟩)
    have h := famW_keep_one H B he κ hi₀ (fun i hi _ => h1 i hi) (G := γ₁)
      (by rw [hr, h1 i₀ hi₀]; exact B.g1)
    rwa [hc, show k - 1 - 1 = k - 2 by omega] at h
  · refine Or.inr (Or.inr ⟨hr, hc, ?_⟩)
    have h := famW_keep_one H B he κ hi₀ h1 (G := γ₂) (by rw [hr, h2]; exact B.g2)
    rwa [hc, show k - 1 - 1 = k - 2 by omega] at h

end Higher

end AnisotropicLocalLaws
