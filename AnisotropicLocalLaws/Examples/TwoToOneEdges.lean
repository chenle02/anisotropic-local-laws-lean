import AnisotropicLocalLaws.BoundedSupport.EdgeLawExample
import AnisotropicLocalLaws.Examples.TwoToOneSystem

/-! # Regular edges at column-to-row ratio two

`twoToOne_xtilde` and `twoToOne_xtilde_deriv2` compute the real parameter map
and its curvature for identity population and zero deformation.
`twoToOne_edge_lower` and `twoToOne_edge_upper` prove regularity of both edges
for `n ≥ 1` and regularity parameter at most `1/2`.
-/

open Filter Set
open scoped Topology Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

variable {n : ℕ}

theorem twoToOne_mtilde (hn : 1 ≤ n) (h : ℝ) :
    mtilde (Fin n) (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) h = -(2 * h⁻¹) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) - h • 1 = (-h) • 1 := by simp
  rw [mtilde, e, edgeLaw_scalar_inv, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    Fintype.card_fin, smul_eq_mul, inv_neg]
  push_cast
  field_simp

theorem twoToOne_xtilde (hn : 1 ≤ n) {h : ℝ} (h0 : h ≠ 0) (h1 : h ≠ 2) :
    xtilde (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) h
      = h + 1 + 2 * (h - 2)⁻¹ := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h2 : h - 2 ≠ 0 := sub_ne_zero.mpr h1
  have e : (1 : Matrix (Fin n) (Fin n) ℝ) + (-(2 * h⁻¹)) • 1 = ((h - 2) / h) • 1 := by
    have : (h - 2) / h = 1 + -(2 * h⁻¹) := by field_simp; ring
    rw [this, add_smul, one_smul]
  rw [xtilde, twoToOne_mtilde hn, Matrix.one_mul, e, edgeLaw_scalar_inv, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  field_simp
  ring

theorem twoToOne_xtilde_deriv (hn : 1 ≤ n) {h : ℝ} (h0 : h ≠ 0) (h1 : h ≠ 2) :
    HasDerivAt (xtilde (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))
      (1 - 2 * ((h - 2) ^ 2)⁻¹) h := by
  have h2 := ((hasDerivAt_id h).add_const (1 : ℝ)).add
    ((((hasDerivAt_id h).sub_const (2 : ℝ)).inv (sub_ne_zero.mpr h1)).const_mul 2)
  have h3 : HasDerivAt (fun h : ℝ => h + 1 + 2 * (h - 2)⁻¹) (1 - 2 * ((h - 2) ^ 2)⁻¹) h := by
    refine h2.congr_deriv ?_
    simp only [id_eq]; ring
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with t t0 t1
  exact twoToOne_xtilde hn t0 t1

theorem twoToOne_xtilde_deriv2 (hn : 1 ≤ n) {h : ℝ} (h0 : h ≠ 0) (h1 : h ≠ 2) :
    deriv (deriv
      (xtilde (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ))) h =
        4 * ((h - 2) ^ 3)⁻¹ := by
  have h2 : h - 2 ≠ 0 := sub_ne_zero.mpr h1
  have hd : deriv
      (xtilde (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)) =ᶠ[𝓝 h]
        fun t => 1 - 2 * ((t - 2) ^ 2)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with t t0 t1
    exact (twoToOne_xtilde_deriv hn t0 t1).deriv
  rw [hd.deriv_eq]
  have h3 := ((((hasDerivAt_id h).sub_const (2 : ℝ)).pow 2).inv (pow_ne_zero 2 h2)).const_mul 2
    |>.const_sub 1
  refine h3.deriv.trans ?_
  simp only [id_eq]
  field_simp
  norm_num
  ring

/-- For `n ≥ 1`, a real parameter different from zero and two is admissible. -/
theorem twoToOne_mem_admD (hn : 1 ≤ n) {h : ℝ} (h0 : h ≠ 0) (h1 : h ≠ 2) :
    h ∈ admD (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun hs => ?_, ?_⟩
  · rw [spectrum.zero_eq] at hs
    exact h0 hs
  · have e : (1 : Matrix (Fin n) (Fin n) ℝ) + (-(2 * h⁻¹)) • 1 = (1 + -(2 * h⁻¹)) • 1 := by
      rw [add_smul, one_smul]
    rw [twoToOne_mtilde hn, e, Matrix.det_smul, Matrix.det_one, mul_one]
    refine pow_ne_zero _ fun hc => h1 ?_
    field_simp at hc
    linarith

/-- **The lower edge `l = 3 - 2√2` is regular**, `hₑ = 2 - √2`, for every `τ ≤ 1/2` and `n ≥ 1`. -/
theorem twoToOne_edge_lower (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    IsRegularEdge (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) τ
      twoToOneL (2 - √2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨s1, s2⟩ := twoToOne_sqrt_two
  have sp : √2 ≠ 0 := by positivity
  have h0 : 2 - √2 ≠ 0 := by linarith
  have h1 : 2 - √2 ≠ 2 := by linarith
  have e : 2 - √2 - 2 = -√2 := by ring
  refine ⟨fun h hh => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hh
    exact twoToOne_mem_admD hn (by linarith) (by linarith)
  · rw [twoToOne_xtilde hn h0 h1, e, twoToOneL]
    field_simp
    linear_combination hs
  · rw [(twoToOne_xtilde_deriv hn h0 h1).deriv, e, neg_sq, hs]; norm_num
  · rw [twoToOne_xtilde_deriv2 hn h0 h1, e]
    have : 4 * ((-√2) ^ 3)⁻¹ = -√2 := by
      field_simp
      linear_combination (√2 ^ 2 + 2) * hs
    rw [this, abs_neg, abs_of_pos (by linarith)]
    linarith

/-- **The upper edge `u = 3 + 2√2` is regular**, `hₑ = 2 + √2`, for every `τ ≤ 1/2` and `n ≥ 1`. -/
theorem twoToOne_edge_upper (hn : 1 ≤ n) {τ : ℝ} (hτ : τ ≤ 1 / 2) :
    IsRegularEdge (0 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) τ
      twoToOneU (2 + √2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  obtain ⟨s1, s2⟩ := twoToOne_sqrt_two
  have sp : √2 ≠ 0 := by positivity
  have h0 : 2 + √2 ≠ 0 := by linarith
  have h1 : 2 + √2 ≠ 2 := by linarith
  have e : 2 + √2 - 2 = √2 := by ring
  refine ⟨fun h hh => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, b⟩ := hh
    exact twoToOne_mem_admD hn (by linarith) (by linarith)
  · rw [twoToOne_xtilde hn h0 h1, e, twoToOneU]
    field_simp
    linear_combination -hs
  · rw [(twoToOne_xtilde_deriv hn h0 h1).deriv, e, hs]; norm_num
  · rw [twoToOne_xtilde_deriv2 hn h0 h1, e]
    have : 4 * (√2 ^ 3)⁻¹ = √2 := by
      field_simp
      linear_combination -(√2 ^ 2 + 2) * hs
    rw [this, abs_of_pos (by linarith)]
    linarith

end AnisotropicLocalLaws
