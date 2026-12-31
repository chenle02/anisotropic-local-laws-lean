import AnisotropicLocalLaws.Probability.ScalarExpansion

/-! # Finite moment recursions and tail moments

`MomCumRec` states the moment–cumulant recursion through a fixed order.
`MomCumRec.unique` proves uniqueness of its coefficients when the zeroth moment is one.
`abs_moment_mul_le` compares products of absolute moments with the combined moment.
`abs_moment_mul_tail_le` gives the analogous estimate for a tail moment.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

/-! ### The recursion -/

/-- The moment-cumulant recursion up to order `K`:
`m_{n+1} = Σ_{j ≤ n} C(n,j) c_{j+1} m_{n-j}` for every `n < K`. -/
def MomCumRec (m : ℕ → ℝ) (c : ℕ → ℂ) (K : ℕ) : Prop :=
  ∀ n, n < K → ((m (n + 1) : ℝ) : ℂ) =
    ∑ j ∈ range (n + 1), (n.choose j : ℂ) * c (j + 1) * ((m (n - j) : ℝ) : ℂ)

/-- The recursion solved for the top term. -/
theorem MomCumRec.solve {m : ℕ → ℝ} {c : ℕ → ℂ} {K : ℕ} (h0 : m 0 = 1) (h : MomCumRec m c K)
    {n : ℕ} (hn : n < K) :
    c (n + 1) = ((m (n + 1) : ℝ) : ℂ) -
      ∑ j ∈ range n, (n.choose j : ℂ) * c (j + 1) * ((m (n - j) : ℝ) : ℂ) := by
  have h1 := h n hn
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, h0] at h1
  rw [h1]
  push_cast
  ring

/-- With `m_0 = 1` the recursion determines `c_1, …, c_K`. -/
theorem MomCumRec.unique {m : ℕ → ℝ} {a b : ℕ → ℂ} {K : ℕ} (h0 : m 0 = 1)
    (ha : MomCumRec m a K) (hb : MomCumRec m b K) : ∀ n, n < K → a (n + 1) = b (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [ha.solve h0 hn, hb.solve h0 hn]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < n := Finset.mem_range.mp hj
    rw [ih j hj' (lt_trans hj' hn)]

/-- With real moments and `m_0 = 1` the solution of the recursion is real. -/
theorem MomCumRec.im_eq_zero {m : ℕ → ℝ} {c : ℕ → ℂ} {K : ℕ} (h0 : m 0 = 1)
    (h : MomCumRec m c K) : ∀ n, n < K → (c (n + 1)).im = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rw [h.solve h0 hn, Complex.sub_im, Complex.ofReal_im, Complex.im_sum, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j < n := Finset.mem_range.mp hj
    simp [Complex.mul_im, ih j hj' (lt_trans hj' hn)]

/-- `c_1 = m_1`. -/
theorem MomCumRec.one {m : ℕ → ℝ} {c : ℕ → ℂ} {K : ℕ} (h0 : m 0 = 1) (h : MomCumRec m c K)
    (hK : 1 ≤ K) : c 1 = ((m 1 : ℝ) : ℂ) := by
  have h1 := h.solve h0 (n := 0) (by omega)
  simpa using h1

/-- A solution of the recursion is bounded by the absolute moments:
`‖c_{n+1}‖ ≤ (n+1)! 2^n A_{n+1}` when `|m_r| ≤ A_r` and `A_a A_b ≤ A_{a+b}`. -/
theorem MomCumRec.norm_le {m Am : ℕ → ℝ} {c : ℕ → ℂ} {K : ℕ} (h0 : m 0 = 1)
    (h : MomCumRec m c K) (hm : ∀ r, r ≤ K → |m r| ≤ Am r) (hA : ∀ r, 0 ≤ Am r)
    (hprod : ∀ a b, a + b ≤ K → Am a * Am b ≤ Am (a + b)) :
    ∀ n, n < K → ‖c (n + 1)‖ ≤ ((n + 1).factorial : ℝ) * 2 ^ n * Am (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hterm : ∀ j ∈ range n,
        ‖(n.choose j : ℂ) * c (j + 1) * ((m (n - j) : ℝ) : ℂ)‖ ≤
          ((n + 1).factorial : ℝ) * 2 ^ j * Am (n + 1) := by
      intro j hj
      have hjn : j < n := mem_range.mp hj
      have hp := hprod (j + 1) (n - j) (by omega)
      rw [show j + 1 + (n - j) = n + 1 by omega] at hp
      have hcj := ih j hjn (lt_trans hjn hn)
      have hmj := hm (n - j) (by omega)
      have hch := ScalarExpansion.choose_factorial_bound n j hjn.le
      have hc0 : (0 : ℝ) ≤ (n.choose j : ℝ) := Nat.cast_nonneg _
      have hf0 : (0 : ℝ) ≤ ((j + 1).factorial : ℝ) := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ 2 ^ j := by positivity
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      calc (n.choose j : ℝ) * ‖c (j + 1)‖ * |m (n - j)|
          ≤ (n.choose j : ℝ) * (((j + 1).factorial : ℝ) * 2 ^ j * Am (j + 1)) * Am (n - j) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcj hc0) hmj (abs_nonneg _)
              (mul_nonneg hc0 (mul_nonneg (mul_nonneg hf0 h2) (hA _)))
        _ = ((n.choose j : ℝ) * ((j + 1).factorial : ℝ)) * 2 ^ j *
              (Am (j + 1) * Am (n - j)) := by ring
        _ ≤ ((n + 1).factorial : ℝ) * 2 ^ j * Am (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hch h2) hp
              (mul_nonneg (hA _) (hA _)) (mul_nonneg (Nat.cast_nonneg _) h2)
    have hsolve := h.solve h0 hn
    have h1 : ‖c (n + 1)‖ ≤ |m (n + 1)| +
        ∑ j ∈ range n, ((n + 1).factorial : ℝ) * 2 ^ j * Am (n + 1) := by
      rw [hsolve]
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm))
    have h2 : (∑ j ∈ range n, ((n + 1).factorial : ℝ) * 2 ^ j * Am (n + 1)) =
        ((n + 1).factorial : ℝ) * (2 ^ n - 1) * Am (n + 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, ScalarExpansion.sum_two_powers]
    have hf : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_pos (n + 1)
    have hAn := hA (n + 1)
    have hmn := hm (n + 1) (by omega)
    have h3 : Am (n + 1) ≤ ((n + 1).factorial : ℝ) * Am (n + 1) :=
      le_mul_of_one_le_left hAn hf
    rw [h2] at h1
    calc ‖c (n + 1)‖
        ≤ |m (n + 1)| + ((n + 1).factorial : ℝ) * (2 ^ n - 1) * Am (n + 1) := h1
      _ ≤ Am (n + 1) + ((n + 1).factorial : ℝ) * (2 ^ n - 1) * Am (n + 1) := by linarith
      _ = ((n + 1).factorial : ℝ) * 2 ^ n * Am (n + 1) -
            (((n + 1).factorial : ℝ) * Am (n + 1) - Am (n + 1)) := by ring
      _ ≤ ((n + 1).factorial : ℝ) * 2 ^ n * Am (n + 1) := by linarith

/-- The recursion turns the Taylor moments `Σ_j d_j m_{j+1}/j!` into
`Σ_k c_{k+1}/k! Σ_i d_{k+i} m_i/i!`. -/
theorem MomCumRec.moment_side {m : ℕ → ℝ} {c : ℕ → ℂ} {K : ℕ} (h : MomCumRec m c (K + 1))
    (d : ℕ → ℂ) :
    ∑ j ∈ range (K + 1), d j * ((m (j + 1) / (j.factorial : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ range (K + 1), (c (k + 1) / (k.factorial : ℂ)) *
        ∑ i ∈ range (K - k + 1), d (k + i) * ((m i / (i.factorial : ℝ) : ℝ) : ℂ) := by
  have hL : ∀ j ∈ range (K + 1), d j * ((m (j + 1) / (j.factorial : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ range (j + 1), d (k + (j - k)) * ((c (k + 1) / (k.factorial : ℂ)) *
        ((m (j - k) / ((j - k).factorial : ℝ) : ℝ) : ℂ)) := by
    intro j hj
    have hrec := h j (mem_range.mp hj)
    rw [Complex.ofReal_div, hrec, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show k + (j - k) = j by omega, Nat.cast_choose ℂ hkj]
    have h1 : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h2 : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h3 : (((j - k).factorial : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  rw [Finset.sum_congr rfl hL,
    Finset.sum_range_diag_flip (K + 1) (fun k i => d (k + i) * ((c (k + 1) / (k.factorial : ℂ)) *
      ((m i / (i.factorial : ℝ) : ℝ) : ℂ)))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkK : k ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show K + 1 - k = K - k + 1 by omega, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Moments of a variable with `E|ξ|^K < ∞` -/

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem abs_pow_le_one_add_abs_pow (x : ℝ) {k K : ℕ} (hk : k ≤ K) : |x| ^ k ≤ 1 + |x| ^ K := by
  rcases le_total |x| 1 with h | h
  · have h1 : |x| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg x) h
    have h2 : 0 ≤ |x| ^ K := pow_nonneg (abs_nonneg x) K
    linarith
  · have h1 : |x| ^ k ≤ |x| ^ K := pow_le_pow_right₀ h hk
    linarith

/-- On a finite measure space `E|ξ|^K < ∞` gives `E|ξ|^k < ∞` for `k ≤ K`. -/
theorem integrable_abs_pow_of_le [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    {k K : ℕ} (hk : k ≤ K) (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    Integrable (fun ω => |ξ ω| ^ k) μ := by
  have hb : Integrable (fun ω => 1 + |ξ ω| ^ K) μ := (integrable_const (1 : ℝ)).add h
  refine Integrable.mono' hb ((continuous_abs.pow k).comp_aestronglyMeasurable hm)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact abs_pow_le_one_add_abs_pow (ξ ω) hk

theorem integrable_pow_of_le [IsFiniteMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    {k K : ℕ} (hk : k ≤ K) (h : Integrable (fun ω => |ξ ω| ^ K) μ) :
    Integrable (fun ω => ξ ω ^ k) μ := by
  refine Integrable.mono' (integrable_abs_pow_of_le hm hk h)
    ((continuous_pow k).comp_aestronglyMeasurable hm) (Filter.Eventually.of_forall fun ω => ?_)
  exact (by rw [Real.norm_eq_abs, abs_pow] : ‖ξ ω ^ k‖ = |ξ ω| ^ k).le

theorem abs_integral_pow_le (ξ : Ω → ℝ) (r : ℕ) :
    |∫ ω, ξ ω ^ r ∂μ| ≤ ∫ ω, |ξ ω| ^ r ∂μ := by
  simpa only [abs_pow] using
    (abs_integral_le_integral_abs (μ := μ) (f := fun ω => ξ ω ^ r))

/-- `E|ξ|^a · E|ξ|^b ≤ E|ξ|^{a+b}` on a probability space, for `ξ` with `E|ξ|^{a+b} < ∞`. -/
theorem abs_moment_mul_le [IsProbabilityMeasure μ] {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ)
    (a b : ℕ) (h : Integrable (fun ω => |ξ ω| ^ (a + b)) μ) :
    (∫ ω, |ξ ω| ^ a ∂μ) * (∫ ω, |ξ ω| ^ b ∂μ) ≤ ∫ ω, |ξ ω| ^ (a + b) ∂μ := by
  have ha : Integrable (fun ω => |ξ ω| ^ a) μ :=
    integrable_abs_pow_of_le hm (Nat.le_add_right a b) h
  have hb : Integrable (fun ω => |ξ ω| ^ b) μ :=
    integrable_abs_pow_of_le hm (Nat.le_add_left b a) h
  have hpt : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x ^ a * y ^ b + y ^ a * x ^ b ≤ x ^ (a + b) + y ^ (a + b) := by
    intro x y hx hy
    rw [pow_add, pow_add]
    rcases le_total x y with hxy | hxy
    · have h1 := pow_le_pow_left₀ hx hxy a
      have h2 := pow_le_pow_left₀ hx hxy b
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    · have h1 := pow_le_pow_left₀ hy hxy a
      have h2 := pow_le_pow_left₀ hy hxy b
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have h1 : ∀ y : ℝ, 0 ≤ y →
      (∫ ω, |ξ ω| ^ a ∂μ) * y ^ b + y ^ a * (∫ ω, |ξ ω| ^ b ∂μ) ≤
        (∫ ω, |ξ ω| ^ (a + b) ∂μ) + y ^ (a + b) := by
    intro y hy
    have i1 : Integrable (fun ω => |ξ ω| ^ a * y ^ b + y ^ a * |ξ ω| ^ b) μ :=
      (ha.mul_const (y ^ b)).add (hb.const_mul (y ^ a))
    have i2 : Integrable (fun ω => |ξ ω| ^ (a + b) + y ^ (a + b)) μ :=
      h.add (integrable_const (y ^ (a + b)))
    have hmono := integral_mono i1 i2 (fun ω => hpt _ _ (abs_nonneg (ξ ω)) hy)
    rw [integral_add (ha.mul_const (y ^ b)) (hb.const_mul (y ^ a)), integral_mul_const,
      integral_const_mul, integral_add h (integrable_const (y ^ (a + b))), integral_const,
      probReal_univ, one_smul] at hmono
    exact hmono
  have i3 : Integrable (fun ω => (∫ ω, |ξ ω| ^ a ∂μ) * |ξ ω| ^ b +
      |ξ ω| ^ a * (∫ ω, |ξ ω| ^ b ∂μ)) μ :=
    (hb.const_mul (∫ ω, |ξ ω| ^ a ∂μ)).add (ha.mul_const (∫ ω, |ξ ω| ^ b ∂μ))
  have i4 : Integrable (fun ω => (∫ ω, |ξ ω| ^ (a + b) ∂μ) + |ξ ω| ^ (a + b)) μ :=
    (integrable_const (∫ ω, |ξ ω| ^ (a + b) ∂μ)).add h
  have hmono := integral_mono i3 i4 (fun ω => h1 _ (abs_nonneg (ξ ω)))
  rw [integral_add (hb.const_mul (∫ ω, |ξ ω| ^ a ∂μ)) (ha.mul_const (∫ ω, |ξ ω| ^ b ∂μ)),
    integral_const_mul, integral_mul_const,
    integral_add (integrable_const (∫ ω, |ξ ω| ^ (a + b) ∂μ)) h, integral_const,
    probReal_univ, one_smul] at hmono
  linarith

/-! ### The tail part `|x|^b 1(|x| > s)` -/

/-- `|x|^b 1(|x| > s)`. -/
noncomputable def tailPow (s : ℝ) (b : ℕ) (x : ℝ) : ℝ := if s < |x| then |x| ^ b else 0

theorem tailPow_of_lt {s x : ℝ} (h : s < |x|) (b : ℕ) : tailPow s b x = |x| ^ b := ite_eq_left h

theorem tailPow_of_le {s x : ℝ} (h : |x| ≤ s) (b : ℕ) : tailPow s b x = 0 :=
  ite_eq_right (not_lt.2 h)

theorem tailPow_nonneg (s : ℝ) (b : ℕ) (x : ℝ) : 0 ≤ tailPow s b x := by
  rcases lt_or_ge s |x| with h | h
  · rw [tailPow_of_lt h]; exact pow_nonneg (abs_nonneg x) b
  · rw [tailPow_of_le h]

theorem tailPow_le (s : ℝ) (b : ℕ) (x : ℝ) : tailPow s b x ≤ |x| ^ b := by
  rcases lt_or_ge s |x| with h | h
  · rw [tailPow_of_lt h]
  · rw [tailPow_of_le h]; exact pow_nonneg (abs_nonneg x) b

theorem abs_mul_tailPow (s : ℝ) (b : ℕ) (x : ℝ) : |x| * tailPow s b x = tailPow s (b + 1) x := by
  rcases lt_or_ge s |x| with h | h
  · rw [tailPow_of_lt h, tailPow_of_lt h, pow_succ, mul_comm]
  · rw [tailPow_of_le h, tailPow_of_le h, mul_zero]

theorem measurable_tailPow (s : ℝ) (b : ℕ) : Measurable (tailPow s b) :=
  Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
    (continuous_abs.measurable.pow_const b) measurable_const

omit [MeasurableSpace Ω] in
/-- The indicator form of the tail part. -/
theorem indicator_abs_pow (ξ : Ω → ℝ) (s : ℝ) (b : ℕ) (ω : Ω) :
    {ω | s < |ξ ω|}.indicator (fun ω => |ξ ω| ^ b) ω = tailPow s b (ξ ω) := by
  rcases lt_or_ge s |ξ ω| with h | h
  · rw [tailPow_of_lt h, Set.indicator_of_mem (show ω ∈ {ω | s < |ξ ω|} from h)]
  · rw [tailPow_of_le h,
      Set.indicator_of_notMem (show ω ∉ {ω | s < |ξ ω|} from not_lt.2 h)]

theorem integrable_tailPow {ξ : Ω → ℝ} (hm : AEStronglyMeasurable ξ μ) (s : ℝ) {b : ℕ}
    (h : Integrable (fun ω => |ξ ω| ^ b) μ) : Integrable (fun ω => tailPow s b (ξ ω)) μ := by
  refine Integrable.mono' h
    ((measurable_tailPow s b).comp_aemeasurable hm.aemeasurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (tailPow_nonneg s b _)]
  exact tailPow_le s b _

theorem abs_pow_mul_tailPow_le (s : ℝ) (a b : ℕ) (u v : ℝ) :
    |u| ^ a * tailPow s b v ≤ tailPow s (a + b) u + tailPow s (a + b) v := by
  have h0u := tailPow_nonneg s (a + b) u
  have h0v := tailPow_nonneg s (a + b) v
  rcases lt_or_ge s |v| with hv | hv
  · rcases le_total |u| |v| with huv | huv
    · rw [tailPow_of_lt hv b, tailPow_of_lt hv (a + b), pow_add]
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) huv a)
        (pow_nonneg (abs_nonneg v) b)
      linarith
    · have hu : s < |u| := lt_of_lt_of_le hv huv
      rw [tailPow_of_lt hv b, tailPow_of_lt hu (a + b), pow_add]
      have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg v) huv b)
        (pow_nonneg (abs_nonneg u) a)
      linarith
  · rw [tailPow_of_le hv b, mul_zero]
    linarith

/-- `E|ξ|^a · E[|ξ|^b 1(|ξ|>s)] ≤ 2 E[|ξ|^{a+b} 1(|ξ|>s)]` on a probability space. -/
theorem abs_moment_mul_tail_le [IsProbabilityMeasure μ] {ξ : Ω → ℝ}
    (hm : AEStronglyMeasurable ξ μ) (s : ℝ) (a b : ℕ)
    (h : Integrable (fun ω => |ξ ω| ^ (a + b)) μ) :
    (∫ ω, |ξ ω| ^ a ∂μ) * (∫ ω, tailPow s b (ξ ω) ∂μ) ≤
      2 * ∫ ω, tailPow s (a + b) (ξ ω) ∂μ := by
  have ha : Integrable (fun ω => |ξ ω| ^ a) μ :=
    integrable_abs_pow_of_le hm (Nat.le_add_right a b) h
  have hb : Integrable (fun ω => |ξ ω| ^ b) μ :=
    integrable_abs_pow_of_le hm (Nat.le_add_left b a) h
  have hTb : Integrable (fun ω => tailPow s b (ξ ω)) μ := integrable_tailPow hm s hb
  have hT : Integrable (fun ω => tailPow s (a + b) (ξ ω)) μ := integrable_tailPow hm s h
  have h1 : ∀ v : ℝ, (∫ ω, |ξ ω| ^ a ∂μ) * tailPow s b v ≤
      (∫ ω, tailPow s (a + b) (ξ ω) ∂μ) + tailPow s (a + b) v := by
    intro v
    have i1 : Integrable (fun ω => |ξ ω| ^ a * tailPow s b v) μ := ha.mul_const _
    have i2 : Integrable (fun ω => tailPow s (a + b) (ξ ω) + tailPow s (a + b) v) μ :=
      hT.add (integrable_const (tailPow s (a + b) v))
    have hmono := integral_mono i1 i2 (fun ω => abs_pow_mul_tailPow_le s a b (ξ ω) v)
    rw [integral_mul_const, integral_add hT (integrable_const (tailPow s (a + b) v)),
      integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  have i3 : Integrable (fun ω => (∫ ω, |ξ ω| ^ a ∂μ) * tailPow s b (ξ ω)) μ := hTb.const_mul _
  have i4 : Integrable (fun ω => (∫ ω, tailPow s (a + b) (ξ ω) ∂μ) +
      tailPow s (a + b) (ξ ω)) μ :=
    (integrable_const (∫ ω, tailPow s (a + b) (ξ ω) ∂μ)).add hT
  have hmono := integral_mono i3 i4 (fun ω => h1 (ξ ω))
  rw [integral_const_mul,
    integral_add (integrable_const (∫ ω, tailPow s (a + b) (ξ ω) ∂μ)) hT, integral_const,
    probReal_univ, one_smul] at hmono
  linarith

end Moments

end AnisotropicLocalLaws
