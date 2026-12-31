import AnisotropicLocalLaws.Fluctuation.SiteCounting

/-! # Abstract site estimates for quadratic fluctuations

`QSite` collects pointwise inequalities and stochastic bounds for nonnegative site data.
`QSite.alpha` bounds sums of coefficient derivatives.
`QSite.siteBounds` assembles mixed derivative estimates for higher cumulants.
`QSite.counting` bounds each derivative allocation at the comparison scale.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Rules
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {V St : ℕ → Type*} [∀ n, Fintype (St n)]

/-- A weight bounded uniformly in the site can be taken out of a sum over sites. -/
theorem SDom.weighted_sum {g w : ∀ n, V n → St n → Ω n → ℝ} {d R : ∀ n, V n → ℝ} (C : ℝ)
    (hcard : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C)
    (hw0 : ∀ n v s ω, 0 ≤ w n v s ω) (hd0 : ∀ n v, 0 ≤ d n v)
    (hg : SDom μ (U := fun n => V n × St n) (fun n u ω => g n u.1 u.2 ω) (fun n u _ => d n u.1))
    (hw : SDom μ (fun n v ω => ∑ s, w n v s ω) (fun n v _ => R n v)) :
    SDom μ (fun n v ω => ∑ s, g n v s ω * w n v s ω) (fun n v _ => d n v * R n v) := by
  have h1 : SDom μ (U := fun n => V n × St n) (fun n u ω => g n u.1 u.2 ω * w n u.1 u.2 ω)
      (fun n u ω => d n u.1 * w n u.1 u.2 ω) :=
    SDom.mul (fun n u ω => hw0 n u.1 u.2 ω) (fun n u _ => hd0 n u.1) hg
      (SDom.refl fun n u ω => hw0 n u.1 u.2 ω)
  have h2 := SDom.sum (ξ := fun n v s ω => g n v s ω * w n v s ω)
    (ζ := fun n v s ω => d n v * w n v s ω) C hcard h1
  refine h2.trans (((hw.det_mul d hd0)).mono_left fun n v ω => le_of_eq ?_)
  rw [mul_sum]

theorem SDom.sqrt {E : ∀ n, V n → Ω n → ℝ} {R : ∀ n, V n → ℝ} (h : SDom μ E fun n v _ => R n v)
    (hE : ∀ n v ω, 0 ≤ E n v ω) :
    SDom μ (fun n v ω => √(E n v ω)) (fun n v _ => √(R n v)) := by
  intro ε hε D hD
  filter_upwards [h (2 * ε) (by linarith) D hD] with n hn v
  refine le_trans ?_ (hn v)
  refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have h0 : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have e : (n : ℝ) ^ (2 * ε) = ((n : ℝ) ^ ε) ^ 2 := by
    rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [e]
  have h1 := mul_self_lt_mul_self (mul_nonneg h0 (Real.sqrt_nonneg _)) hω
  rw [Real.mul_self_sqrt (hE n v ω)] at h1
  rcases le_total 0 (R n v) with hR | hR
  · nlinarith [Real.mul_self_sqrt hR]
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hR)
      (lt_of_le_of_lt (mul_self_nonneg _) h1)

end Rules

/-! ### The abstract site bounds -/

section Abstract
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {V St : ℕ → Type*} [∀ n, Fintype (St n)]

/-- Pointwise and stochastic information at the sites; `a = 1 + φ`, `r = ϱ`, `l = λ`. -/
structure QSite (μ : ∀ n, Measure (Ω n)) (C : ℝ) (sig s ν b q0 q1 r0 r1 : ∀ n, V n → St n → Ω n → ℝ)
    (a r l : ∀ n, V n → ℝ) : Prop where
  card : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C
  s_nonneg : ∀ n v t ω, 0 ≤ s n v t ω
  ν_nonneg : ∀ n v t ω, 0 ≤ ν n v t ω
  b_nonneg : ∀ n v t ω, 0 ≤ b n v t ω
  q0_nonneg : ∀ n v t ω, 0 ≤ q0 n v t ω
  q1_nonneg : ∀ n v t ω, 0 ≤ q1 n v t ω
  r0_nonneg : ∀ n v t ω, 0 ≤ r0 n v t ω
  r1_nonneg : ∀ n v t ω, 0 ≤ r1 n v t ω
  a_ge : ∀ n v, 1 ≤ a n v
  r_nonneg : ∀ n v, 0 ≤ r n v
  l_nonneg : ∀ n v, 0 ≤ l n v
  s_le : ∀ n v t ω, s n v t ω ≤ sig n v t ω
  sig_le : ∀ n v t ω, sig n v t ω ≤ 4 * b n v t ω * ν n v t ω
  ν_le : ∀ n v t ω, ν n v t ω ≤ 4 * b n v t ω
  b_dom : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω) (fun n u _ => a n u.1)
  q0_dom : SDom μ (U := fun n => V n × St n) (fun n u ω => q0 n u.1 u.2 ω) (fun n u _ => l n u.1)
  q1_dom : SDom μ (U := fun n => V n × St n) (fun n u ω => q1 n u.1 u.2 ω)
    (fun n u _ => a n u.1 ^ 2 * r n u.1 ^ 2)
  r0_dom : SDom μ (U := fun n => V n × St n) (fun n u ω => r0 n u.1 u.2 ω) (fun n u _ => r n u.1 ^ 4)
  r1_dom : SDom μ (U := fun n => V n × St n) (fun n u ω => r1 n u.1 u.2 ω)
    (fun n u _ => a n u.1 * r n u.1 ^ 4)
  sum_sig : SDom μ (fun n v ω => ∑ t, sig n v t ω) (fun n v _ => (n : ℝ) ^ 2 * r n v ^ 2)
  sum_sν : SDom μ (fun n v ω => ∑ t, s n v t ω * ν n v t ω) (fun n v _ => (n : ℝ) ^ 2 * r n v ^ 3)
  sum_sq : SDom μ (fun n v ω => ∑ t, s n v t ω ^ 2) (fun n v _ => (n : ℝ) ^ 2 * r n v ^ 4)

variable {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {C : ℝ}
  {sig s ν b q0 q1 r0 r1 : ∀ n, V n → St n → Ω n → ℝ} {a r l : ∀ n, V n → ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem QSite.sig_nonneg (H : QSite μ C sig s ν b q0 q1 r0 r1 a r l) (n : ℕ) (v : V n) (t : St n)
    (ω : Ω n) : 0 ≤ sig n v t ω := (H.s_nonneg n v t ω).trans (H.s_le n v t ω)

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem QSite.a_nonneg (H : QSite μ C sig s ν b q0 q1 r0 r1 a r l) (n : ℕ) (v : V n) :
    0 ≤ a n v := zero_le_one.trans (H.a_ge n v)

/-- Under the stated coefficient bound, the site sum is dominated by
`a^k n r²`. -/
theorem QSite.alpha (H : QSite μ C sig s ν b q0 q1 r0 r1 a r l) {c : ℝ} (hc : 0 ≤ c) (k : ℕ)
    {dA : ∀ n, V n → St n → Ω n → ℝ}
    (hA : ∀ n v t ω, dA n v t ω ≤ c * ((n : ℝ)⁻¹ * (b n v t ω ^ k * sig n v t ω))) :
    SDom μ (fun n v ω => ∑ t, dA n v t ω) (fun n v _ => a n v ^ k * (n * r n v ^ 2)) := by
  have hb : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω ^ k)
      (fun n u _ => a n u.1 ^ k) :=
    SDom.pow (U := fun n => V n × St n) (ξ := fun n u ω => b n u.1 u.2 ω)
      (ζ := fun n u _ => a n u.1) (fun n u ω => H.b_nonneg n u.1 u.2 ω)
      (fun n u _ => H.a_nonneg n u.1) H.b_dom k
  have h1 := SDom.weighted_sum (g := fun n v t ω => b n v t ω ^ k) (d := fun n v => a n v ^ k) C
    H.card H.sig_nonneg (fun n v => pow_nonneg (H.a_nonneg n v) k) hb H.sum_sig
  have h2 := h1.det_mul (fun n _ => c * (n : ℝ)⁻¹)
    fun n _ => mul_nonneg hc (inv_nonneg.mpr (Nat.cast_nonneg n))
  refine SDom.of_const_mul c (fun n v _ => mul_nonneg (pow_nonneg (H.a_nonneg n v) k)
    (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)))
    ((h2.mono_left fun n v ω => ?_).mono_right fun n v ω => le_of_eq ?_)
  · rw [mul_sum]
    exact sum_le_sum fun t _ => (hA n v t ω).trans (le_of_eq (by ring))
  · rcases eq_or_ne (n : ℝ) 0 with h | h
    · rw [h]; simp
    · field_simp

section Gammas
variable {Xi : ∀ n, V n → ℝ} {K : ℝ}

/-- The mixed site sum is dominated by `n Ξ l` under the stated
first-derivative, scale, and site bounds. -/
theorem QSite.gamma0 (H : QSite μ C sig s ν b q0 q1 r0 r1 a r l) (hK : 0 ≤ K)
    (hXi : ∀ n v, r n v ^ 3 ≤ Xi n v) (hXl : ∀ n v, Xi n v ≤ l n v)
    (hn : ∀ᶠ n : ℕ in atTop, ∀ v, (n : ℝ)⁻¹ ≤ K * r n v ^ 2)
    {dA dY : ∀ n, V n → St n → Ω n → ℝ} (hY0 : ∀ n v t ω, 0 ≤ dY n v t ω)
    (hA : ∀ n v t ω, dA n v t ω ≤ (n : ℝ)⁻¹ * s n v t ω)
    (hY : ∀ n v t ω, dY n v t ω ≤ ν n v t ω * q0 n v t ω + (n : ℝ)⁻¹ * s n v t ω + r0 n v t ω) :
    SDom μ (fun n v ω => ∑ t, dA n v t ω * dY n v t ω) (fun n v _ => n * (Xi n v * l n v)) := by
  have hr := H.r_nonneg
  have hX0 : ∀ n v, 0 ≤ Xi n v := fun n v => (pow_nonneg (hr n v) 3).trans (hXi n v)
  have h1 := (SDom.weighted_sum C H.card
    (fun n v t ω => mul_nonneg (H.s_nonneg n v t ω) (H.ν_nonneg n v t ω)) H.l_nonneg H.q0_dom
    H.sum_sν).det_mul (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  have h2 := H.sum_sq.det_mul (fun n _ => (n : ℝ)⁻¹ ^ 2) fun n _ => sq_nonneg _
  have h3 := (SDom.weighted_sum C H.card H.sig_nonneg (fun n v => pow_nonneg (hr n v) 4) H.r0_dom
    H.sum_sig).det_mul (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  refine SDom.of_const_mul (2 + K) (fun n v _ => mul_nonneg (Nat.cast_nonneg n)
    (mul_nonneg (hX0 n v) (H.l_nonneg n v)))
    ((((h1.add h2).add h3).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hi : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hs := H.s_nonneg n v t ω
    calc dA n v t ω * dY n v t ω ≤ ((n : ℝ)⁻¹ * s n v t ω) *
          (ν n v t ω * q0 n v t ω + (n : ℝ)⁻¹ * s n v t ω + r0 n v t ω) :=
          mul_le_mul (hA n v t ω) (hY n v t ω) (hY0 n v t ω) (mul_nonneg hi hs)
      _ = (n : ℝ)⁻¹ * (q0 n v t ω * (s n v t ω * ν n v t ω)) + (n : ℝ)⁻¹ ^ 2 * s n v t ω ^ 2 +
          (n : ℝ)⁻¹ * (r0 n v t ω * s n v t ω) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.s_le n v t ω)
            (H.r0_nonneg n v t ω)) hi
          linarith
  · filter_upwards [hn, eventually_natCast_pos] with n h0 hpos v _
    have hr0 := hr n v
    have hl := H.l_nonneg n v
    have e1 : (n : ℝ)⁻¹ * (l n v * ((n : ℝ) ^ 2 * r n v ^ 3)) = n * (r n v ^ 3 * l n v) := by
      field_simp
    have e2 : (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) ^ 2 * r n v ^ 4) = n * ((n : ℝ)⁻¹ * r n v ^ 4) := by
      field_simp
    have e3 : (n : ℝ)⁻¹ * (r n v ^ 4 * ((n : ℝ) ^ 2 * r n v ^ 2)) = n * r n v ^ 6 := by
      field_simp
    rw [e1, e2, e3]
    have i1 : r n v ^ 3 * l n v ≤ Xi n v * l n v := mul_le_mul_of_nonneg_right (hXi n v) hl
    have i2 : r n v ^ 6 ≤ Xi n v * l n v := by
      calc r n v ^ 6 = r n v ^ 3 * r n v ^ 3 := by ring
        _ ≤ _ := mul_le_mul (hXi n v) ((hXi n v).trans (hXl n v)) (pow_nonneg hr0 3) (hX0 n v)
    have i3 : (n : ℝ)⁻¹ * r n v ^ 4 ≤ K * (Xi n v * l n v) := by
      calc _ ≤ K * r n v ^ 2 * r n v ^ 4 := mul_le_mul_of_nonneg_right (h0 v) (pow_nonneg hr0 4)
        _ = K * r n v ^ 6 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left i2 hK
    calc _ = n * (r n v ^ 3 * l n v + (n : ℝ)⁻¹ * r n v ^ 4 + r n v ^ 6) := by ring
      _ ≤ n * (Xi n v * l n v + K * (Xi n v * l n v) + Xi n v * l n v) :=
          mul_le_mul_of_nonneg_left (by linarith) hpos.le
      _ = _ := by ring

/-- The mixed site sum is dominated by `a² (n r² l + r³)`
under the stated first-derivative and scale bounds. -/
theorem QSite.gamma1 (H : QSite μ C sig s ν b q0 q1 r0 r1 a r l) {c : ℝ} (hc : 0 ≤ c)
    (hXl : ∀ n v, r n v ^ 3 ≤ l n v) (hr1 : ∀ᶠ n : ℕ in atTop, ∀ v, r n v ≤ 1)
    {dA dY : ∀ n, V n → St n → Ω n → ℝ} (hY0 : ∀ n v t ω, 0 ≤ dY n v t ω)
    (hA : ∀ n v t ω, dA n v t ω ≤ c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω)))
    (hY : ∀ n v t ω, dY n v t ω ≤ ν n v t ω * q0 n v t ω + (n : ℝ)⁻¹ * s n v t ω + r0 n v t ω) :
    SDom μ (fun n v ω => ∑ t, dA n v t ω * dY n v t ω)
      (fun n v _ => a n v ^ 2 * (n * r n v ^ 2 * l n v + r n v ^ 3)) := by
  have hr := H.r_nonneg
  have ha := H.a_nonneg
  have hN : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun n => inv_nonneg.mpr (Nat.cast_nonneg n)
  have hb2 : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω ^ 2)
      (fun n u _ => a n u.1 ^ 2) :=
    SDom.pow (U := fun n => V n × St n) (ξ := fun n u ω => b n u.1 u.2 ω)
      (ζ := fun n u _ => a n u.1) (fun n u ω => H.b_nonneg n u.1 u.2 ω)
      (fun n u _ => ha n u.1) H.b_dom 2
  have hbq : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω ^ 2 * q0 n u.1 u.2 ω)
      (fun n u _ => a n u.1 ^ 2 * l n u.1) :=
    SDom.mul (U := fun n => V n × St n) (ξ := fun n u ω => b n u.1 u.2 ω ^ 2)
      (ξ' := fun n u ω => q0 n u.1 u.2 ω) (ζ := fun n u _ => a n u.1 ^ 2) (ζ' := fun n u _ => l n u.1)
      (fun n u ω => H.q0_nonneg n u.1 u.2 ω) (fun n u _ => pow_nonneg (ha n u.1) 2)
      hb2 H.q0_dom
  have hbr : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω * r0 n u.1 u.2 ω)
      (fun n u _ => a n u.1 * r n u.1 ^ 4) :=
    SDom.mul (U := fun n => V n × St n) (ξ := fun n u ω => b n u.1 u.2 ω)
      (ξ' := fun n u ω => r0 n u.1 u.2 ω) (ζ := fun n u _ => a n u.1) (ζ' := fun n u _ => r n u.1 ^ 4)
      (fun n u ω => H.r0_nonneg n u.1 u.2 ω) (fun n u _ => ha n u.1) H.b_dom H.r0_dom
  have h1 := (SDom.weighted_sum (g := fun n v t ω => b n v t ω ^ 2 * q0 n v t ω)
    (d := fun n v => a n v ^ 2 * l n v) C H.card H.sig_nonneg
    (fun n v => mul_nonneg (pow_nonneg (ha n v) 2) (H.l_nonneg n v))
    hbq H.sum_sig).det_mul (fun n _ => 4 * c * (n : ℝ)⁻¹)
    fun n _ => mul_nonneg (by positivity) (hN n)
  have h2 := (SDom.weighted_sum (g := fun n v t ω => b n v t ω ^ 2)
    (w := fun n v t ω => s n v t ω * ν n v t ω) (d := fun n v => a n v ^ 2) C H.card
    (fun n v t ω => mul_nonneg (H.s_nonneg n v t ω) (H.ν_nonneg n v t ω))
    (fun n v => pow_nonneg (ha n v) 2) hb2 H.sum_sν).det_mul (fun n _ => 4 * c * (n : ℝ)⁻¹ ^ 2)
    fun n _ => mul_nonneg (by positivity) (sq_nonneg _)
  have h3 := (SDom.weighted_sum (g := fun n v t ω => b n v t ω * r0 n v t ω)
    (d := fun n v => a n v * r n v ^ 4) C H.card H.sig_nonneg
    (fun n v => mul_nonneg (ha n v) (pow_nonneg (hr n v) 4))
    hbr H.sum_sig).det_mul (fun n _ => c * (n : ℝ)⁻¹) fun n _ => mul_nonneg hc (hN n)
  refine SDom.of_const_mul (9 * c) (fun n v _ => mul_nonneg (sq_nonneg _) (add_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (H.l_nonneg n v))
    (pow_nonneg (hr n v) 3)))
    ((((h1.add h2).add h3).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hi := hN n
    have hs := H.s_nonneg n v t ω
    have hb := H.b_nonneg n v t ω
    have hq := H.q0_nonneg n v t ω
    have hσ := H.sig_nonneg n v t ω
    have hν := H.ν_nonneg n v t ω
    have k1 : c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω)) * (ν n v t ω * q0 n v t ω) ≤
        c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω)) * (4 * b n v t ω * q0 n v t ω) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (H.ν_le n v t ω) hq) (by positivity)
    have k2 : c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω)) * ((n : ℝ)⁻¹ * s n v t ω) ≤
        c * ((n : ℝ)⁻¹ * (b n v t ω * (4 * b n v t ω * ν n v t ω))) * ((n : ℝ)⁻¹ * s n v t ω) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (H.sig_le n v t ω) hb) hi) hc) (mul_nonneg hi hs)
    calc dA n v t ω * dY n v t ω ≤ (c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω))) *
          (ν n v t ω * q0 n v t ω + (n : ℝ)⁻¹ * s n v t ω + r0 n v t ω) :=
          mul_le_mul (hA n v t ω) (hY n v t ω) (hY0 n v t ω) (by positivity)
      _ = c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω)) * (ν n v t ω * q0 n v t ω) +
          c * ((n : ℝ)⁻¹ * (b n v t ω * sig n v t ω)) * ((n : ℝ)⁻¹ * s n v t ω) +
          c * (n : ℝ)⁻¹ * (b n v t ω * r0 n v t ω * sig n v t ω) := by ring
      _ ≤ _ := add_le_add (add_le_add (k1.trans (le_of_eq (by ring)))
          (k2.trans (le_of_eq (by ring)))) le_rfl
  · filter_upwards [hr1, eventually_natCast_pos] with n h1' hpos v _
    have hr0 := hr n v
    have hl := H.l_nonneg n v
    have ha1 := H.a_ge n v
    have ha0 := ha n v
    have e1 : 4 * c * (n : ℝ)⁻¹ * (a n v ^ 2 * l n v * ((n : ℝ) ^ 2 * r n v ^ 2)) =
        4 * c * (a n v ^ 2 * (n * r n v ^ 2 * l n v)) := by field_simp
    have e2 : 4 * c * (n : ℝ)⁻¹ ^ 2 * (a n v ^ 2 * ((n : ℝ) ^ 2 * r n v ^ 3)) =
        4 * c * (a n v ^ 2 * r n v ^ 3) := by field_simp
    have e3 : c * (n : ℝ)⁻¹ * (a n v * r n v ^ 4 * ((n : ℝ) ^ 2 * r n v ^ 2)) =
        c * (a n v * (n * r n v ^ 2 * r n v ^ 4)) := by field_simp
    rw [e1, e2, e3]
    have i1 : r n v ^ 4 ≤ l n v :=
      (pow_le_pow_of_le_one hr0 (h1' v) (by norm_num)).trans (hXl n v)
    have i2 : a n v ≤ a n v ^ 2 := le_self_pow₀ ha1 two_ne_zero
    have i3 : a n v * (n * r n v ^ 2 * r n v ^ 4) ≤ a n v ^ 2 * (n * r n v ^ 2 * l n v) :=
      mul_le_mul i2 (mul_le_mul_of_nonneg_left i1 (by positivity)) (by positivity) (by positivity)
    have i4 := mul_le_mul_of_nonneg_left i3 hc
    have p1 : 0 ≤ c * (a n v ^ 2 * (n * r n v ^ 2 * l n v)) := by positivity
    have p2 : 0 ≤ c * (a n v ^ 2 * r n v ^ 3) := by positivity
    linarith

/-- The mixed site sum is dominated by `a² n r³ (l + r²) + a n r⁶`
under the stated second-derivative and scale bounds. -/
theorem QSite.gamma2 (H : QSite μ C sig s ν b q0 q1 r0 r1 a r l) (hK : 0 ≤ K)
    (hn : ∀ᶠ n : ℕ in atTop, ∀ v, (n : ℝ)⁻¹ ≤ K * r n v ^ 2)
    {dA dY : ∀ n, V n → St n → Ω n → ℝ} (hY0 : ∀ n v t ω, 0 ≤ dY n v t ω)
    (hA : ∀ n v t ω, dA n v t ω ≤ (n : ℝ)⁻¹ * s n v t ω)
    (hY : ∀ n v t ω, dY n v t ω ≤ ν n v t ω * (4 * b n v t ω * q0 n v t ω + 4 * q1 n v t ω +
      32 * b n v t ω ^ 2 * (n : ℝ)⁻¹) + r1 n v t ω) :
    SDom μ (fun n v ω => ∑ t, dA n v t ω * dY n v t ω)
      (fun n v _ => a n v ^ 2 * (n * r n v ^ 3 * (l n v + r n v ^ 2)) + a n v * (n * r n v ^ 6)) := by
  have hr := H.r_nonneg
  have ha := H.a_nonneg
  have hN : ∀ n : ℕ, (0 : ℝ) ≤ (n : ℝ)⁻¹ := fun n => inv_nonneg.mpr (Nat.cast_nonneg n)
  have hsν : ∀ n v t ω, 0 ≤ s n v t ω * ν n v t ω := fun n v t ω =>
    mul_nonneg (H.s_nonneg n v t ω) (H.ν_nonneg n v t ω)
  have hb2 : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω ^ 2)
      (fun n u _ => a n u.1 ^ 2) :=
    SDom.pow (U := fun n => V n × St n) (ξ := fun n u ω => b n u.1 u.2 ω)
      (ζ := fun n u _ => a n u.1) (fun n u ω => H.b_nonneg n u.1 u.2 ω)
      (fun n u _ => ha n u.1) H.b_dom 2
  have hbq : SDom μ (U := fun n => V n × St n) (fun n u ω => b n u.1 u.2 ω * q0 n u.1 u.2 ω)
      (fun n u _ => a n u.1 * l n u.1) :=
    SDom.mul (U := fun n => V n × St n) (ξ := fun n u ω => b n u.1 u.2 ω)
      (ξ' := fun n u ω => q0 n u.1 u.2 ω) (ζ := fun n u _ => a n u.1) (ζ' := fun n u _ => l n u.1)
      (fun n u ω => H.q0_nonneg n u.1 u.2 ω) (fun n u _ => ha n u.1) H.b_dom H.q0_dom
  have h1 := (SDom.weighted_sum (g := fun n v t ω => b n v t ω * q0 n v t ω)
    (w := fun n v t ω => s n v t ω * ν n v t ω) (d := fun n v => a n v * l n v) C H.card hsν
    (fun n v => mul_nonneg (ha n v) (H.l_nonneg n v))
    hbq H.sum_sν).det_mul (fun n _ => 4 * (n : ℝ)⁻¹) fun n _ => mul_nonneg (by norm_num) (hN n)
  have h2 := (SDom.weighted_sum (g := q1) (w := fun n v t ω => s n v t ω * ν n v t ω)
    (d := fun n v => a n v ^ 2 * r n v ^ 2) C H.card hsν
    (fun n v => mul_nonneg (sq_nonneg (a n v)) (sq_nonneg (r n v))) H.q1_dom H.sum_sν).det_mul
    (fun n _ => 4 * (n : ℝ)⁻¹) fun n _ => mul_nonneg (by norm_num) (hN n)
  have h3 := (SDom.weighted_sum (g := fun n v t ω => b n v t ω ^ 2)
    (w := fun n v t ω => s n v t ω * ν n v t ω) (d := fun n v => a n v ^ 2) C H.card hsν
    (fun n v => pow_nonneg (ha n v) 2) hb2
    H.sum_sν).det_mul (fun n _ => 32 * (n : ℝ)⁻¹ ^ 2) fun n _ => by positivity
  have h4 := (SDom.weighted_sum (g := r1) (d := fun n v => a n v * r n v ^ 4) C H.card H.sig_nonneg
    (fun n v => mul_nonneg (ha n v) (pow_nonneg (hr n v) 4)) H.r1_dom H.sum_sig).det_mul
    (fun n _ => (n : ℝ)⁻¹) fun n _ => hN n
  refine SDom.of_const_mul (8 + 32 * K) (fun n v _ => ?_)
    (((((h1.add h2).add h3).add h4).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · have := hr n v
    have := ha n v
    have := H.l_nonneg n v
    positivity
  · rw [mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    have hi := hN n
    have hs := H.s_nonneg n v t ω
    calc dA n v t ω * dY n v t ω ≤ ((n : ℝ)⁻¹ * s n v t ω) * (ν n v t ω * (4 * b n v t ω *
          q0 n v t ω + 4 * q1 n v t ω + 32 * b n v t ω ^ 2 * (n : ℝ)⁻¹) + r1 n v t ω) :=
          mul_le_mul (hA n v t ω) (hY n v t ω) (hY0 n v t ω) (mul_nonneg hi hs)
      _ = 4 * (n : ℝ)⁻¹ * (b n v t ω * q0 n v t ω * (s n v t ω * ν n v t ω)) +
          4 * (n : ℝ)⁻¹ * (q1 n v t ω * (s n v t ω * ν n v t ω)) +
          32 * (n : ℝ)⁻¹ ^ 2 * (b n v t ω ^ 2 * (s n v t ω * ν n v t ω)) +
          (n : ℝ)⁻¹ * (r1 n v t ω * s n v t ω) := by ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (H.s_le n v t ω)
            (H.r1_nonneg n v t ω)) hi
          linarith
  · filter_upwards [hn, eventually_natCast_pos] with n h0 hpos v _
    have hr0 := hr n v
    have hl := H.l_nonneg n v
    have ha1 := H.a_ge n v
    have ha0 := ha n v
    have e1 : 4 * (n : ℝ)⁻¹ * (a n v * l n v * ((n : ℝ) ^ 2 * r n v ^ 3)) =
        4 * (a n v * (n * r n v ^ 3 * l n v)) := by field_simp
    have e2 : 4 * (n : ℝ)⁻¹ * (a n v ^ 2 * r n v ^ 2 * ((n : ℝ) ^ 2 * r n v ^ 3)) =
        4 * (a n v ^ 2 * (n * r n v ^ 3 * r n v ^ 2)) := by field_simp
    have e3 : 32 * (n : ℝ)⁻¹ ^ 2 * (a n v ^ 2 * ((n : ℝ) ^ 2 * r n v ^ 3)) =
        32 * (a n v ^ 2 * (n * r n v ^ 3 * (n : ℝ)⁻¹)) := by field_simp
    have e4 : (n : ℝ)⁻¹ * (a n v * r n v ^ 4 * ((n : ℝ) ^ 2 * r n v ^ 2)) =
        a n v * (n * r n v ^ 6) := by field_simp
    rw [e1, e2, e3, e4]
    have i2 : a n v ≤ a n v ^ 2 := le_self_pow₀ ha1 two_ne_zero
    have j1 : a n v * (n * r n v ^ 3 * l n v) ≤ a n v ^ 2 * (n * r n v ^ 3 * l n v) :=
      mul_le_mul_of_nonneg_right i2 (by positivity)
    have j2 : a n v ^ 2 * (n * r n v ^ 3 * (n : ℝ)⁻¹) ≤
        a n v ^ 2 * (n * r n v ^ 3 * (K * r n v ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h0 v) (by positivity)) (by positivity)
    have p1 : 0 ≤ a n v ^ 2 * (n * r n v ^ 3 * l n v) := by positivity
    have p2 : 0 ≤ a n v ^ 2 * (n * r n v ^ 3 * r n v ^ 2) := by positivity
    have p3 : 0 ≤ a n v * (n * r n v ^ 6) := by positivity
    have p4 := mul_nonneg hK p1
    have p5 := mul_nonneg hK p3
    nlinarith

/-- The site and derivative bounds give `SiteBounds` with the displayed
coefficient, derivative, and mixed-sum comparison scales. -/
theorem QSite.siteBounds {f : ∀ n, V n → ℝ} (hf : ∀ n v, 0 ≤ f n v)
    (H : QSite μ C sig s ν b q0 q1 r0 r1 (fun n v => 1 + f n v) r l) (hK : 0 ≤ K)
    (hXi : ∀ n v, r n v ^ 3 ≤ Xi n v) (hXl : ∀ n v, Xi n v ≤ l n v)
    (hr1 : ∀ᶠ n : ℕ in atTop, ∀ v, r n v ≤ 1)
    (hn : ∀ᶠ n : ℕ in atTop, ∀ v, (n : ℝ)⁻¹ ≤ K * r n v ^ 2)
    {dA dY : ∀ n, V n → St n → ℕ → Ω n → ℝ} (hY0 : ∀ n v t j ω, 0 ≤ dY n v t j ω) {c : ℕ → ℝ}
    (hc : ∀ k, 0 ≤ c k)
    (hA : ∀ k n v t ω, dA n v t k ω ≤ c k * ((n : ℝ)⁻¹ * (b n v t ω ^ k * sig n v t ω)))
    (hA0 : ∀ n v t ω, dA n v t 0 ω ≤ (n : ℝ)⁻¹ * s n v t ω)
    (hY1 : ∀ n v t ω, dY n v t 1 ω ≤
      ν n v t ω * q0 n v t ω + (n : ℝ)⁻¹ * s n v t ω + r0 n v t ω)
    (hY2 : ∀ n v t ω, dY n v t 2 ω ≤ ν n v t ω * (4 * b n v t ω * q0 n v t ω + 4 * q1 n v t ω +
      32 * b n v t ω ^ 2 * (n : ℝ)⁻¹) + r1 n v t ω)
    (hY : ∀ j, 1 ≤ j → SDom μ (U := fun n => V n × St n) (fun n u ω => dY n u.1 u.2 j ω)
      (fun n u _ => (1 + f n u.1) ^ (j - 1) * ((1 + f n u.1) ^ 2 * r n u.1 ^ 2))) :
    SiteBounds μ dA dY f (fun n v => n * r n v ^ 2) (fun n v => (1 + f n v) ^ 2 * r n v ^ 2)
      (fun n v => n * (Xi n v * l n v))
      (fun n v => (1 + f n v) ^ 2 * (n * r n v ^ 2 * l n v + r n v ^ 3))
      (fun n v => (1 + f n v) ^ 2 * (n * r n v ^ 3 * (l n v + r n v ^ 2)) +
        (1 + f n v) * (n * r n v ^ 6)) where
  φ_nonneg := hf
  α_nonneg n v := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  β_nonneg n v := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  sumA k := H.alpha (dA := fun n v t ω => dA n v t k ω) (hc k) k (hA k)
  supY := hY
  g0 := H.gamma0 (dA := fun n v t ω => dA n v t 0 ω) (dY := fun n v t ω => dY n v t 1 ω) hK
    hXi hXl hn (fun n v t ω => hY0 n v t 1 ω) hA0 hY1
  g1 := H.gamma1 (dA := fun n v t ω => dA n v t 1 ω) (dY := fun n v t ω => dY n v t 1 ω) (hc 1)
    (fun n v => (hXi n v).trans (hXl n v)) hr1 (fun n v t ω => hY0 n v t 1 ω)
    (fun n v t ω => (hA 1 n v t ω).trans (le_of_eq (by rw [pow_one]))) hY1
  g2 := H.gamma2 (dA := fun n v t ω => dA n v t 0 ω) (dY := fun n v t ω => dY n v t 2 ω) hK hn
    (fun n v t ω => hY0 n v t 2 ω) hA0 hY2

/-- For total derivative order `k ≥ 2`, the stated site data and scale
inequalities give domination of each weighted allocation by `ψ^(w + 1)`,
where `w` is its number of active factors. -/
theorem QSite.counting {f : ∀ n, V n → ℝ} {χ : ℕ → ℝ} {ψ : ∀ n, V n → ℝ}
    {dA dY : ∀ n, V n → St n → ℕ → Ω n → ℝ} {Yabs : ∀ n, V n → Ω n → ℝ} {e k : ℕ} (he : 1 ≤ e)
    (hk : 2 ≤ k)
    (D : SiteData μ (fun n (_ : V n) => ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 3 * χ n ^ (k - 2)) dA dY Yabs C)
    (S : SiteBounds μ dA dY f (fun n v => n * r n v ^ 2) (fun n v => (1 + f n v) ^ 2 * r n v ^ 2)
      (fun n v => n * (Xi n v * l n v))
      (fun n v => (1 + f n v) ^ 2 * (n * r n v ^ 2 * l n v + r n v ^ 3))
      (fun n v => (1 + f n v) ^ 2 * (n * r n v ^ 3 * (l n v + r n v ^ 2)) +
        (1 + f n v) * (n * r n v ^ 6)))
    (P : ∀ᶠ n : ℕ in atTop, ∀ v, Params (n : ℝ) ((n : ℝ) ^ (-(1 / 2) : ℝ)) (χ n) (r n v) (1 + f n v)
      (Xi n v) (l n v) (ψ n v)) (hψ : ∀ n v, 0 ≤ ψ n v) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he (fun n (_ : V n) => ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 3 * χ n ^ (k - 2)) dA dY κ)
      (fun n v _ => ψ n v ^ ((act κ).card + 1)) := by
  rcases lt_or_ge ((act κ).card) (k - 1) with hw | hw
  · refine (higher_cumulants_ii D S he hκ).mono_right_ev ?_
    filter_upwards [P] with n hP v _
    exact count_low (hP v) (by omega)
  · have hψ' : ∀ n (v : V n) (_ : Ω n), 0 ≤ ψ n v ^ ((act κ).card + 1) :=
      fun n v _ => pow_nonneg (hψ n v) _
    rcases higher_cumulants_ii_cases D S he hk hκ hw with ⟨-, hc, h⟩ | ⟨-, hc, h⟩ | ⟨-, hc, h⟩
    · refine h.mono_right_ev ?_
      filter_upwards [P] with n hP v _
      rw [hc]
      exact count_zero (hP v) hk
    · refine SDom.of_const_mul 2 hψ' (h.mono_right_ev ?_)
      filter_upwards [P] with n hP v _
      rw [hc, show k - 1 + 1 = k by omega]
      exact count_one (hP v) hk
    · refine SDom.of_const_mul 3 hψ' (h.mono_right_ev ?_)
      filter_upwards [P] with n hP v _
      rw [hc, show k - 1 + 1 = k by omega]
      exact count_two (hP v) hk

end Gammas
end Abstract

end AnisotropicLocalLaws
