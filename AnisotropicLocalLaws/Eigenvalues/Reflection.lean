import AnisotropicLocalLaws.Edge.EdgeMass

/-! # Reflection of deterministic and empirical laws

`mdet_refl` and `mn_refl` reflect scalar resolvents under `(A,B) ↦ (-A,-B)`.
`detLaw_refl` identifies the reflected deterministic measure as the image under negation.
`EdgeData.refl` preserves regular edge data while negating the edge and its real parameter.
-/

open MeasureTheory Filter Set Topology
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {τ₀ τ e he : ℝ}

theorem symm_refl {ι : Type*} {M : Matrix ι ι ℝ} (h : Mᵀ = M) : (-M)ᵀ = -M := by
  rw [Matrix.transpose_neg, h]

theorem inv_neg_mat {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    (M : Matrix ι ι K) : (-M)⁻¹ = -M⁻¹ := by
  by_cases h : IsUnit M.det
  · refine Matrix.inv_eq_right_inv ?_
    rw [neg_mul_neg, Matrix.mul_nonsing_inv _ h]
  · have h' : ¬IsUnit (-M).det := fun hc => h (by
      rw [← Matrix.isUnit_iff_isUnit_det] at hc ⊢
      simpa using hc.neg)
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h', neg_zero]

theorem cx_neg {k l : Type*} (M : Matrix k l ℝ) : cx (-M) = -cx M := by
  ext i j; simp

omit [DecidableEq p] in
theorem conj_ninv : conj (ninv p) = ninv p := by
  rw [ninv_eq_ofReal, Complex.conj_ofReal]

/-- `Tr (cx M + c)⁻¹` for symmetric real `M`: conjugation moves to `c`. -/
theorem trace_inv_conj {M : Matrix p p ℝ} (hM : Mᵀ = M) (c : ℂ) :
    conj (Matrix.trace (cx M + c • 1)⁻¹) = Matrix.trace (cx M + conj c • 1)⁻¹ := by
  have h : (cx M)ᴴ = cx M := real_symmetric_matrix_hermitian M hM
  have h1 := Matrix.trace_conjTranspose (cx M + c • (1 : Matrix p p ℂ))⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, h] at h1
  exact h1.symm

/-- `φ` for `-A` at `-ū` is `-conj φ(u)`. -/
theorem phi_refl (hA : Aᵀ = A) (u : ℂ) : phi (-A) (-conj u) = -conj (phi A u) := by
  have h : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  have h1 := Matrix.trace_conjTranspose (cx A * (1 + u • cx A)⁻¹)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, h, Matrix.trace_mul_comm] at h1
  have e : (1 : Matrix n n ℂ) + -conj u • cx (-A) = 1 + star u • cx A := by
    rw [cx_neg, smul_neg, neg_smul, neg_neg]; rfl
  rw [phi, phi, Rof, Rof, e, map_mul, conj_ninv, cx_neg, neg_mul, Matrix.trace_neg, h1, mul_neg]
  rfl

theorem trace_Mof_refl (hB : Bᵀ = B) (z q : ℂ) :
    Matrix.trace (Mof (-B) z (-conj q)) = -conj (Matrix.trace (Mof B (-conj z) q)) := by
  have e : cx (-B) + (-conj q - z) • (1 : Matrix p p ℂ) = -(cx B + conj (q - -conj z) • 1) := by
    rw [cx_neg, map_sub, map_neg, Complex.conj_conj, neg_add, ← neg_smul]
    congr 2; ring
  rw [Mof, Mof, trace_inv_conj hB, e, inv_neg_mat, Matrix.trace_neg]

/-- **`m` of `(-A,-B)` at `z` is `-conj m(-z̄)`.** -/
theorem mdet_refl [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    mdet (-B) (-A) z = -conj (mdet B A (-conj z)) := by
  have hz' : 0 < (-conj z).im := by simpa using hz
  obtain ⟨h1, h2⟩ := mdet_spec hB hA hz'
  refine (existsUnique_solvesDyson (symm_refl hB) (symm_refl hA) hz).unique
    (mdet_spec (symm_refl hB) (symm_refl hA) hz) ⟨by simpa using h1, ?_⟩
  rw [phi_refl hA, trace_Mof_refl hB, mul_neg, ← conj_ninv, ← map_mul, ← h2]

/-- **`m_n` of `(-A,-B)` at `z` is `-conj m_n(-z̄)`**, for the same `Z`. -/
theorem mn_refl (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    mn (-B) (-A) z Z = -conj (mn B A (-conj z) Z) := by
  have hz' : 0 < (-conj z).im := by simpa using hz
  have hH : (B + Zᵀ * A * Z)ᵀ = B + Zᵀ * A * Z := by
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, hB, Matrix.mul_assoc]
  have e : ∀ (B' : Matrix p p ℝ) (A' : Matrix n n ℝ),
      cx B' + (cx Z)ᵀ * cx A' * cx Z = cx (B' + Zᵀ * A' * Z) := by
    intro B' A'
    ext i j
    simp [Matrix.mul_apply]
  have e2 : cx (-B + Zᵀ * -A * Z) - z • (1 : Matrix p p ℂ) =
      -(cx (B + Zᵀ * A * Z) + conj (conj z) • 1) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, cx_neg, Complex.conj_conj, neg_add,
      sub_eq_add_neg]
  have e3 : cx (B + Zᵀ * A * Z) - (-conj z) • (1 : Matrix p p ℂ) =
      cx (B + Zᵀ * A * Z) + conj z • 1 := by rw [neg_smul, sub_neg_eq_add]
  rw [mn, mn, blk11_J_eq_G (symm_refl hB) (symm_refl hA) hz, blk11_J_eq_G hB hA hz', e, e, e2, e3,
    inv_neg_mat, Matrix.trace_neg, map_mul, conj_ninv, trace_inv_conj hH, mul_neg]

/-- The transform of the image of a measure under `x ↦ -x`. -/
theorem stieltjes_map_neg (F : Measure ℝ) (z : ℂ) :
    stieltjes (F.map Neg.neg) z = -conj (stieltjes F (-conj z)) := by
  have hm : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [StieltjesTransform.stieltjes_apply, StieltjesTransform.stieltjes_apply, hm.integral_map,
    ← integral_conj, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_inv₀, map_sub, map_neg, Complex.conj_conj, Complex.conj_ofReal,
    Complex.ofReal_neg]
  rw [← inv_neg]
  congr 1; ring

/-- **The measure of `(-A,-B)`** is the image of `F` under `x ↦ -x`. -/
theorem detLaw_refl [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) :
    detLaw (-B) (-A) = (detLaw B A).map Neg.neg := by
  have : IsFiniteMeasure ((detLaw B A).map Neg.neg) := inferInstance
  refine (detLaw_unique (symm_refl hB) (symm_refl hA) fun z hz => ?_).symm
  have hz' : 0 < (-conj z).im := by simpa using hz
  have h := stieltjes_map_neg (detLaw B A) z
  rw [StieltjesTransform.stieltjes_apply] at h
  rw [h, mdet_refl hB hA hz, mdet_rep hB hA _ hz', map_mul, Complex.conj_ofReal, mul_neg]

theorem map_neg_real (F : Measure ℝ) (s : Set ℝ) :
    (F.map Neg.neg).real s = F.real (Neg.neg ⁻¹' s) := by
  have hm : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [measureReal_def, measureReal_def, hm.map_apply]

theorem mem_support_map_neg {F : Measure ℝ} {x : ℝ} :
    x ∈ (F.map Neg.neg).support ↔ -x ∈ F.support := by
  have hm : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
  constructor
  · intro h U hU
    have h1 := h (Neg.neg ⁻¹' U) (continuous_neg.continuousAt.preimage_mem_nhds hU)
    rw [hm.map_apply] at h1
    simpa [← preimage_comp] using h1
  · intro h U hU
    rw [hm.map_apply]
    exact h _ (continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hU))

/-- `e = min supp F` gives `-e = max supp` for `(-A,-B)`. -/
theorem isGreatest_refl [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (h : IsLeast (detLaw B A).support e) : IsGreatest (detLaw (-B) (-A)).support (-e) := by
  rw [detLaw_refl hB hA]
  refine ⟨mem_support_map_neg.mpr (by rw [neg_neg]; exact h.1), fun x hx => ?_⟩
  linarith [h.2 (mem_support_map_neg.mp hx)]

/-! ### Regular edges -/

omit [DecidableEq n] in
theorem mtilde_refl (B : Matrix p p ℝ) (h : ℝ) : mtilde n (-B) h = -mtilde n B (-h) := by
  have e : -B - h • (1 : Matrix p p ℝ) = -(B - (-h) • 1) := by
    rw [neg_smul, sub_neg_eq_add, neg_add, sub_eq_add_neg]
  rw [mtilde, mtilde, e, inv_neg_mat, Matrix.trace_neg, mul_neg]

theorem one_add_mtilde_refl (B : Matrix p p ℝ) (A : Matrix n n ℝ) (h : ℝ) :
    1 + mtilde n (-B) h • (-A) = 1 + mtilde n B (-h) • A := by
  rw [mtilde_refl, smul_neg, neg_smul, neg_neg]

theorem xtilde_refl (B : Matrix p p ℝ) (A : Matrix n n ℝ) :
    xtilde (-B) (-A) = fun h => -xtilde B A (-h) := by
  funext h
  rw [xtilde, xtilde, one_add_mtilde_refl, Matrix.neg_mul, Matrix.trace_neg]
  ring

theorem deriv_neg_comp_neg (f : ℝ → ℝ) : deriv (fun h => -f (-h)) = fun h => deriv f (-h) := by
  funext h
  rw [deriv.fun_neg, deriv_comp_neg, neg_neg]

/-- **Regular edges are reflected**: `e`, `hₑ` become `-e`, `-hₑ`, with the same `τ`. -/
theorem IsRegularEdge.refl (H : IsRegularEdge B A τ e he) :
    IsRegularEdge (-B) (-A) τ (-e) (-he) := by
  have d1 : deriv (xtilde (-B) (-A)) = fun h => deriv (xtilde B A) (-h) := by
    rw [xtilde_refl, deriv_neg_comp_neg]
  refine ⟨fun h hh => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := H.nhd (show -h ∈ Ioo (he - τ) (he + τ) from
      ⟨by linarith [hh.2], by linarith [hh.1]⟩)
    refine ⟨fun hc => h1 ?_, ?_⟩
    · rw [← spectrum.neg_eq] at hc
      exact hc
    · rw [one_add_mtilde_refl]; exact h2
  · rw [xtilde_refl]
    simp only [neg_neg, H.value]
  · rw [d1]
    simp only [neg_neg, H.crit]
  · rw [d1, deriv_comp_neg, neg_neg, abs_neg]
    exact H.curv

/-- **The standing conditions of an edge are reflected.** -/
theorem EdgeData.refl (H : EdgeData B A τ₀ τ e he) : EdgeData (-B) (-A) τ₀ τ (-e) (-he) where
  symm_B := symm_refl H.symm_B
  symm_A := symm_refl H.symm_A
  tau0_pos := H.tau0_pos
  tau0_le := H.tau0_le
  tau_pos := H.tau_pos
  tau_le := H.tau_le
  norm_A := by rw [norm_neg]; exact H.norm_A
  norm_B := by rw [norm_neg]; exact H.norm_B
  aspect_low := H.aspect_low
  aspect_up := H.aspect_up
  regular := H.regular.refl

end AnisotropicLocalLaws
