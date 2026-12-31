import AnisotropicLocalLaws.BoundedSupport.EdgeGridLaw
import AnisotropicLocalLaws.Dyson.LimitingMeasure
import AnisotropicLocalLaws.Edge.GridMoves
import AnisotropicLocalLaws.Edge.LowerBoundD

/-! # Deterministic estimates for edge-domain grids

`EdgeData.im_ge` and `EdgeData.im_le` bound the scalar imaginary part on an edge domain.
`edgeLawEps` measures coordinate changes on a vertical mesh.
`edgeLawEps_small` makes these changes small compared with the inverse square-root size.
-/


open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

section Point
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ} {ψ : ℂ → ℂ}

/-- **`c η ≤ Im m`** on `Θ̃^edge_e(τ, τ')`, `τ' ≤ τ_*`, with `c = edgeClo/√(2/τ)`. -/
theorem EdgeData.im_ge (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ' : τ' ≤ edgeTau τ₀ τ) {z : ℂ}
    (hz : z ∈ ThetaEdge τ τ' e) :
    edgeClo τ₀ τ / √(2 / τ) * z.im ≤ (mdet B A z).im := by
  obtain ⟨hp, hn⟩ := H.nonempty
  obtain ⟨F, hF⟩ := exists_specMeasure H.symm_B H.symm_A
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hτ := H.tau_pos
  have hc := edgeClo_pos H.tau0_pos H.tau_pos
  have hz' : z ∈ ThetaEdge τ (edgeTau τ₀ τ) e := ⟨hz.1, hz.2.1.trans hτ', hz.2.2⟩
  obtain ⟨-, -, h1, h2⟩ := (regular_edge_bounds H hF).2.1 _ hT le_rfl z hz'
  have hz0 := hz.2.2.1
  have hκ := abs_nonneg (z.re - e)
  have hx : 0 < |z.re - e| + z.im := by linarith
  have hτi : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr H.tau_le
  have hTτ := (edgeTau_le H.tau0_pos hτ H.tau_le).trans H.tau_le
  have hq0 : 0 < √(|z.re - e| + z.im) := Real.sqrt_pos.mpr hx
  have hqS : √(|z.re - e| + z.im) ≤ √(2 / τ) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_eq_mul_inv]
    linarith [hz'.2.1, hz.2.2.2]
  have hlow : z.im / √(2 / τ) ≤ z.im / √(|z.re - e| + z.im) :=
    div_le_div_of_nonneg_left hz0.le hq0 hqS
  have hmid : z.im / √(|z.re - e| + z.im) ≤ √(|z.re - e| + z.im) := by
    rw [div_le_iff₀ hq0, Real.mul_self_sqrt hx.le]; linarith
  have e1 : edgeClo τ₀ τ / √(2 / τ) * z.im = edgeClo τ₀ τ * (z.im / √(2 / τ)) := by ring
  rw [e1]
  by_cases hs : z.re ∈ F.support
  · exact (mul_le_mul_of_nonneg_left (hlow.trans hmid) hc.le).trans (h1 hs).1.1
  · exact (mul_le_mul_of_nonneg_left hlow hc.le).trans (h2 hs).1.1

theorem edgeCup_pos {τ₀ τ : ℝ} (h : 0 < τ) : 0 < edgeCup τ₀ τ := by
  have h1 := edgeUp_pos h
  unfold edgeCup
  exact lt_max_of_lt_left (mul_pos h1 (lt_max_of_lt_left one_pos))

/-- **`Im m ≤ C√(κ + η)`** on `Θ̃^edge_e(τ, τ')`, `τ' ≤ τ_*`, with `C = edgeCup`. -/
theorem EdgeData.im_le (H : EdgeData B A τ₀ τ e he) {τ' : ℝ} (hτ' : τ' ≤ edgeTau τ₀ τ) {z : ℂ}
    (hz : z ∈ ThetaEdge τ τ' e) :
    (mdet B A z).im ≤ edgeCup τ₀ τ * √(|z.re - e| + z.im) := by
  obtain ⟨hp, hn⟩ := H.nonempty
  obtain ⟨F, hF⟩ := exists_specMeasure H.symm_B H.symm_A
  have hT := edgeTau_pos H.tau0_pos H.tau_pos
  have hc := edgeCup_pos (τ₀ := τ₀) H.tau_pos
  obtain ⟨-, -, h1, h2⟩ := (regular_edge_bounds H hF).2.1 _ hT le_rfl z
    ⟨hz.1, hz.2.1.trans hτ', hz.2.2⟩
  have hz0 := hz.2.2.1
  have hκ := abs_nonneg (z.re - e)
  have hx : 0 < |z.re - e| + z.im := by linarith
  have hq0 : 0 < √(|z.re - e| + z.im) := Real.sqrt_pos.mpr hx
  have hmid : z.im / √(|z.re - e| + z.im) ≤ √(|z.re - e| + z.im) := by
    rw [div_le_iff₀ hq0, Real.mul_self_sqrt hx.le]; linarith
  by_cases hs : z.re ∈ F.support
  · exact (h1 hs).1.2
  · exact (h2 hs).1.2.trans (mul_le_mul_of_nonneg_left hmid hc.le)

/-- `|w - e| < τ_*/8` when `κ < τ_*/32` and `Im w < τ_*/16`. -/
theorem norm_sub_lt_eighth {w : ℂ} {T : ℝ} (h0 : 0 < w.im) (h1 : |w.re - e| < T / 32)
    (h2 : w.im < 2 * (T / 32)) : ‖w - e‖ < T / 8 := by
  have h3 := Complex.norm_le_abs_re_add_abs_im (w - e)
  rw [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero,
    abs_of_pos h0] at h3
  linarith

/-- `|w' - e| ≤ |w - e|` for `w'` below `w` on the same vertical line, above the real axis. -/
theorem norm_sub_le_of_below {w w' : ℂ} (hre : w'.re = w.re) (h0 : 0 < w'.im)
    (hle : w'.im ≤ w.im) : ‖w' - e‖ ≤ ‖w - e‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero, hre]
  have := mul_self_le_mul_self h0.le hle
  linarith

end Point

/-- `ε_n = (3/2)(n⁻⁵ + C_φ K n⁻³)`, the size of the moves of `P` and `Q`. -/
noncomputable def edgeLawEps (τ₀ τ K : ℝ) (n : ℕ) : ℝ :=
  3 / 2 * (mesh n + edgeCphi τ₀ τ * (K * (n : ℝ) ^ (-3 : ℝ)))

/-- `ε_n ≤ (3/2)(1 + C_φ K) n⁻¹` for `n ≥ 1`. -/
theorem edgeLawEps_le {τ₀ τ K : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) (hK : 0 ≤ K) {n : ℕ} (hn : 1 ≤ n) :
    edgeLawEps τ₀ τ K n ≤ 3 / 2 * (1 + edgeCphi τ₀ τ * K) * (n : ℝ) ^ (-1 : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hC := edgeCphi_pos h0 h
  have h1 : mesh n ≤ (n : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h2 : (n : ℝ) ^ (-3 : ℝ) ≤ (n : ℝ) ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hK)
  unfold edgeLawEps
  linarith

/-- `4ε_n ≤ c n^{-1/2}` for large `n`. -/
theorem edgeLawEps_small {τ₀ τ K c : ℝ} (h0 : 0 < τ₀) (h : 0 < τ) (hK : 0 ≤ K) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, 2 * (edgeLawEps τ₀ τ K n + edgeLawEps τ₀ τ K n) ≤ c * √((n : ℝ) ^ (-1 : ℝ)) := by
  obtain ⟨C, hC⟩ : ∃ C, C = 3 / 2 * (1 + edgeCphi τ₀ τ * K) := ⟨_, rfl⟩
  filter_upwards [eventually_le_rpow (4 * C / c) (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_ge_atTop 1] with n h1 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := edgeLawEps_le h0 h hK hn
  rw [← hC] at h2
  rw [div_le_iff₀ hc] at h1
  have e1 : √((n : ℝ) ^ (-1 : ℝ)) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-1 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']; norm_num
  rw [e1]
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn'.le (-1 : ℝ))
  calc _ ≤ 4 * C * (n : ℝ) ^ (-1 : ℝ) := by linarith
    _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * c * (n : ℝ) ^ (-1 : ℝ) := h3
    _ = _ := by ring

/-- `n⁻⁵ · n · n = n⁻³` for the heights `≥ n⁻¹`. -/
theorem mesh_heights_le {n : ℕ} (hn : 1 ≤ n) {x y d : ℝ} (hx : (n : ℝ) ^ (-1 : ℝ) ≤ x)
    (hy : (n : ℝ) ^ (-1 : ℝ) ≤ y) (hd : d ≤ mesh n) :
    d * (x⁻¹ * y⁻¹) ≤ (n : ℝ) ^ (-3 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) ^ (-1 : ℝ) := Real.rpow_pos_of_pos hn' _
  have e0 : ((n : ℝ) ^ (-1 : ℝ))⁻¹ = (n : ℝ) ^ (1 : ℝ) := by rw [← Real.rpow_neg hn'.le]; norm_num
  have h1 : x⁻¹ ≤ (n : ℝ) ^ (1 : ℝ) := e0 ▸ inv_anti₀ hp hx
  have h2 : y⁻¹ ≤ (n : ℝ) ^ (1 : ℝ) := e0 ▸ inv_anti₀ hp hy
  have hy0 : 0 ≤ y⁻¹ := inv_nonneg.mpr (hp.le.trans hy)
  have hq := Real.rpow_nonneg hn'.le (1 : ℝ)
  have hx0 : 0 ≤ x⁻¹ := inv_nonneg.mpr (hp.le.trans hx)
  calc d * (x⁻¹ * y⁻¹) ≤ mesh n * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (1 : ℝ)) :=
        mul_le_mul hd (mul_le_mul h1 h2 hy0 hq) (mul_nonneg hx0 hy0) (mesh_pos hn).le
    _ = _ := by rw [mesh, ← Real.rpow_add hn', ← Real.rpow_add hn']; norm_num

end AnisotropicLocalLaws
