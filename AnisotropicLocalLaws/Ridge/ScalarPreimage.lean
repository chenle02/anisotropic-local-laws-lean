import AnisotropicLocalLaws.Dyson.Endpoints
import AnisotropicLocalLaws.Ridge.Linearization

/-! # Scalar bounds below the spectrum

`ridge_scalar_term` bounds a rational scalar term from below.
`ridge_pb_bounds` controls normalized reciprocal sums below a spectral cutoff.
`ridge_scalar_preimage` gives a preimage with positive derivative below the lower spectral bound.
-/

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators MatrixOrder

namespace AnisotropicLocalLaws

open TraceFunctional (pbTrace)

/-- If `d ≥ -a` and `1 + md ≥ k > 0`, with `a ≥ 0`, then
`d/(1 + md) ≥ -a/k` and `d/(1 + md) - m(d/(1 + md))² ≥ -a/k²`. -/
theorem ridge_scalar_term {a m k d : ℝ} (ha : 0 ≤ a) (hk : 0 < k)
    (hd : -a ≤ d) (hden : k ≤ 1 + m * d) :
    -a / k ≤ d / (1 + m * d) ∧
      -a / k ^ 2 ≤ d / (1 + m * d) - m * (d / (1 + m * d)) ^ 2 := by
  have hp : 0 < 1 + m * d := hk.trans_le hden
  constructor
  · rw [div_le_div_iff₀ hk hp]
    nlinarith [mul_le_mul_of_nonneg_left hden ha, mul_le_mul_of_nonneg_right hd hk.le]
  · have he : d / (1 + m * d) - m * (d / (1 + m * d)) ^ 2 =
        d / (1 + m * d) ^ 2 := by field_simp; ring
    rw [he, div_le_div_iff₀ (sq_pos_of_pos hk) (sq_pos_of_pos hp)]
    have hs := sq_le_sq₀ hk.le hp.le |>.mpr hden
    nlinarith [mul_le_mul_of_nonneg_left hs ha,
      mul_le_mul_of_nonneg_right hd (sq_nonneg k)]

/-- Below the cutoff `b - a(y + √y)`, the normalized reciprocal sum m and squared
reciprocal sum q are nonnegative, `q(b - h) ≤ m`, and `ma ≤ 1 - (1 + √y)⁻¹`. -/
theorem ridge_pb_bounds {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {v : ι → ℝ} {b a h : ℝ} (hv : ∀ j, b ≤ v j) (ha : 0 < a)
    (hh : h ≤ b - a * ((Fintype.card ι : ℝ) / Fintype.card κ +
      √((Fintype.card ι : ℝ) / Fintype.card κ))) :
    let m := pbTrace (Fintype.card κ : ℝ) v h
    let q := (Fintype.card κ : ℝ)⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2
    let s := √((Fintype.card ι : ℝ) / Fintype.card κ)
    h < b ∧ 0 ≤ m ∧ 0 ≤ q ∧ q * (b - h) ≤ m ∧ m * a ≤ 1 - (1 + s)⁻¹ := by
  intro m q s
  have hN : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hy : 0 < (Fintype.card ι : ℝ) / Fintype.card κ :=
    div_pos (by exact_mod_cast Fintype.card_pos) hN
  have hs : 0 < s := Real.sqrt_pos.mpr hy
  have hs2 : s ^ 2 = (Fintype.card ι : ℝ) / Fintype.card κ := Real.sq_sqrt hy.le
  have hhb : h < b := by nlinarith [mul_pos ha (add_pos hy hs)]
  have hi : ∀ j, 0 < v j - h := fun j => by linarith [hv j]
  have hm : 0 ≤ m := mul_nonneg (inv_nonneg.mpr hN.le)
    (Finset.sum_nonneg fun j _ => inv_nonneg.mpr (hi j).le)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hterm : ∀ j, (v j - h)⁻¹ * (b - h) ≤ 1 := fun j => by
    have := mul_le_mul_of_nonneg_left (show b - h ≤ v j - h by linarith [hv j])
      (inv_nonneg.mpr (hi j).le)
    rwa [inv_mul_cancel₀ (hi j).ne'] at this
  have hmt : m * (b - h) ≤ (Fintype.card ι : ℝ) / Fintype.card κ := by
    dsimp [m, pbTrace]
    rw [mul_assoc, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ => hterm j)
      (inv_nonneg.mpr hN.le)
    simpa [div_eq_mul_inv, mul_comm] using this
  have hqt : q * (b - h) ≤ m := by
    dsimp [q, m, pbTrace]
    rw [mul_assoc, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (inv_nonneg.mpr hN.le)
    nlinarith [mul_le_mul_of_nonneg_left (hterm j) (inv_nonneg.mpr (hi j).le)]
  have hma : m * a * (1 + s) ≤ s := by
    have ht : a * (s ^ 2 + s) ≤ b - h := by nlinarith [hh]
    have hprod : s * (m * a * (1 + s)) ≤ s * s := by
      nlinarith [mul_le_mul_of_nonneg_left ht hm]
    exact le_of_mul_le_mul_left hprod hs
  have hk : 0 < 1 + s := by linarith
  have hma' : m * a ≤ 1 - (1 + s)⁻¹ := by
    have := (le_div_iff₀ hk).mpr hma
    have he : s / (1 + s) = 1 - (1 + s)⁻¹ := by field_simp; ring
    rwa [he] at this
  exact ⟨hhb, hm, hq, hqt, hma'⟩

/-- Every energy below `b - a(1 + √y)²` has a preimage in the scalar parametrization
with nonzero denominators and positive derivative, when `v ≥ b` and `d ≥ -a`. -/
theorem ridge_scalar_preimage {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {v : ι → ℝ} {d : κ → ℝ} {b a E : ℝ}
    (hv : ∀ j, b ≤ v j) (ha : 0 < a) (hd : ∀ i, -a ≤ d i)
    (hE : E < b - a * (1 + √((Fintype.card ι : ℝ) / Fintype.card κ)) ^ 2) :
    ∃ h : ℝ, (∀ j, v j ≠ h) ∧
      (∀ i, 1 + d i * pbTrace (Fintype.card κ : ℝ) v h ≠ 0) ∧
      xEig (Fintype.card κ : ℝ) v d h = E ∧
      0 < xEigD (Fintype.card κ : ℝ) v d h := by
  classical
  let N : ℝ := Fintype.card κ
  let s : ℝ := √((Fintype.card ι : ℝ) / N)
  let k : ℝ := (1 + s)⁻¹
  let H : ℝ := b - a * ((Fintype.card ι : ℝ) / N + s)
  have hN : 0 < N := by dsimp [N]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card κ)
  have hs : 0 < s := Real.sqrt_pos.mpr
    (div_pos (by exact_mod_cast Fintype.card_pos) hN)
  have hs2 : s ^ 2 = (Fintype.card ι : ℝ) / N := Real.sq_sqrt (by positivity)
  have hk : 0 < k := by dsimp [k]; positivity
  have hki : k⁻¹ = 1 + s := by simp [k]
  have bounds (h : ℝ) (hh : h ≤ H) := ridge_pb_bounds hv ha hh
  have den (h : ℝ) (hh : h ≤ H) (i : κ) : k ≤ 1 + d i * pbTrace N v h := by
    obtain ⟨-, hm, -, -, hma⟩ := bounds h hh
    have := mul_le_mul_of_nonneg_right (hd i) hm
    dsimp [k, s, N] at *
    nlinarith
  have hdif (h : ℝ) (hh : h ≤ H) : HasDerivAt (xEig N v d) (xEigD N v d h) h :=
    xEig_hasDerivAt _ _ _ (fun j => ne_of_gt ((bounds h hh).1.trans_le (hv j)))
      (fun i => ne_of_gt (hk.trans_le (den h hh i)))
  have endpoint : E ≤ xEig N v d H := by
    have ht := fun i => (ridge_scalar_term ha.le hk (hd i)
      (by simpa [mul_comm] using den H le_rfl i)).1
    have havg : -a / k ≤ N⁻¹ * ∑ i, d i / (1 + d i * pbTrace N v H) := by
      have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => ht i) (inv_nonneg.mpr hN.le)
      simpa [N, Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm,
        ne_of_gt hN] using this
    have he : H + -a / k = b - a * (1 + s) ^ 2 := by
      rw [div_eq_mul_inv, hki]; dsimp [H]; nlinarith [hs2]
    have hE' : E < H + -a / k := by rw [he]; exact hE
    dsimp [xEig]
    simp only [← div_eq_mul_inv] at *
    linarith
  obtain ⟨l, hlE, hlH⟩ := ((tendsto_xEig_atBot N v d).eventually_le_atBot E).and
    (eventually_le_atBot H) |>.exists
  have hc : ContinuousOn (xEig N v d) (Icc l H) := fun h hh =>
    (hdif h hh.2).continuousAt.continuousWithinAt
  obtain ⟨h, hh, he⟩ := intermediate_value_Icc hlH hc ⟨hlE, endpoint⟩
  refine ⟨h, fun j => ne_of_gt ((bounds h hh.2).1.trans_le (hv j)),
    fun i => ne_of_gt (hk.trans_le (den h hh.2 i)), he, ?_⟩
  by_contra hn
  have hnon : xEigD N v d h ≤ 0 := not_lt.mp hn
  let m := pbTrace N v h
  let q := N⁻¹ * ∑ j, ((v j - h)⁻¹) ^ 2
  let P := N⁻¹ * ∑ i, (d i / (1 + d i * m)) ^ 2
  obtain ⟨hhb, hm, hq, hqt, -⟩ := bounds h hh.2
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hPq : 1 ≤ P * q := by
    change 1 - (N⁻¹ * ∑ i, (d i * (1 + d i * m)⁻¹) ^ 2) * q ≤ 0 at hnon
    simpa only [P, div_eq_mul_inv] using (sub_nonpos.mp hnon)
  have ht : b - h ≤ m * P := by
    have := mul_le_mul_of_nonneg_left hqt hP
    have := mul_le_mul_of_nonneg_right hPq (show 0 ≤ b - h by linarith)
    nlinarith
  have ht' := fun i => (ridge_scalar_term ha.le hk (hd i)
    (by simpa [mul_comm] using den h hh.2 i)).2
  have havg : -a / k ^ 2 ≤ N⁻¹ * ∑ i,
      (d i / (1 + d i * m) - m * (d i / (1 + d i * m)) ^ 2) := by
    have := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => ht' i) (inv_nonneg.mpr hN.le)
    simpa [N, Finset.sum_const, nsmul_eq_mul, mul_assoc, mul_comm, mul_left_comm,
      ne_of_gt hN] using this
  have hid : N⁻¹ * ∑ i, (d i / (1 + d i * m) - m * (d i / (1 + d i * m)) ^ 2) =
      xEig N v d h - h - m * P := by
    dsimp [xEig, P, m]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [div_eq_mul_inv]
    ring
  have he' : a / k ^ 2 = a * (1 + s) ^ 2 := by rw [div_eq_mul_inv, ← inv_pow, hki]
  rw [hid, he, neg_div] at havg
  have : b - a / k ^ 2 ≤ E := by linarith
  rw [he'] at this
  exact (not_le.mpr hE) this

end AnisotropicLocalLaws
