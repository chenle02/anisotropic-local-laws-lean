import AnisotropicLocalLaws.Probability.NetLipschitz
import AnisotropicLocalLaws.Ridge.Event
import AnisotropicLocalLaws.Stability.Domains

/-! # Deterministic ridge hypotheses and analytic estimates

`RidgeSetup` collects square root, positivity, support gap and deterministic bounds.
`RidgeSetup.equations` gives the scalar equations and deterministic inverse at zero.
`RidgeSetup.reduced_aniso` and `RidgeSetup.reduced_trace` transfer assumed exterior local laws
to stochastic estimates at zero using analytic continuation.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate MatrixOrder

namespace AnisotropicLocalLaws

/-! ### Bilinear forms and stochastic bounds -/

section Tools
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- A change of labels for large `n`, with a constant. -/
theorem SDom.of_ev_comp {U U' : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ}
    {ξ' ζ' : ∀ n, U' n → Ω n → ℝ} (C : ℝ) (h : SDom μ ξ ζ) (hζ : ∀ n u ω, 0 ≤ ζ' n u ω)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ v : U' n, ∃ u : U n, ∀ ω,
      ξ' n v ω ≤ ξ n u ω ∧ ζ n u ω ≤ C * ζ' n v ω) : SDom μ ξ' ζ' := by
  refine SDom.of_const_mul C hζ ?_
  intro ε hε D hD
  filter_upwards [h ε hε D hD, hle] with n h1 h2 v
  obtain ⟨u, hu⟩ := h2 v
  refine (measureReal_mono fun ω hω => ?_).trans (h1 u)
  have hω' : (n : ℝ) ^ ε * (C * ζ' n v ω) < ξ' n v ω := hω
  exact (mul_le_mul_of_nonneg_left (hu ω).2 (by positivity)).trans_lt (hω'.trans_le (hu ω).1)

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [DecidableEq ι] in
/-- `|x·K* y| = |x·K y|` for a symmetric matrix `K` and real `x`, `y` (the two numbers are complex
conjugates). -/
theorem norm_bilin_conjTranspose {K : Matrix ι ι ℂ} (hK : Kᵀ = K) (x y : ι → ℝ) :
    ‖(fun a => (x a : ℂ)) ⬝ᵥ (Kᴴ *ᵥ fun a => (y a : ℂ))‖ =
      ‖(fun a => (x a : ℂ)) ⬝ᵥ (K *ᵥ fun a => (y a : ℂ))‖ := by
  have e : ∀ i j, Kᴴ i j = conj (K i j) := fun i j => by
    rw [Matrix.conjTranspose_apply, ← Matrix.transpose_apply K, hK]; rfl
  rw [← Complex.norm_conj]
  congr 1
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, Complex.conj_ofReal, e, Complex.conj_conj]

theorem norm_bilin_le (K : Matrix ι ι ℂ) (x y : ι → ℝ) :
    ‖(fun a => (x a : ℂ)) ⬝ᵥ (K *ᵥ fun a => (y a : ℂ))‖ ≤
      ‖K‖ * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2)) := by
  refine (norm_dotProduct_le_en _ _).trans ?_
  have hc : ∀ w : ι → ℝ, √(∑ a, w a ^ 2) = en fun a => (w a : ℂ) := fun w => by
    rw [← dot_self_eq_sum_sq, ← en_ofReal_sq, Real.sqrt_sq (en_nonneg _)]
  rw [hc, hc]
  calc _ ≤ en (fun a => (x a : ℂ)) * (‖K‖ * en fun a => (y a : ℂ)) :=
        mul_le_mul_of_nonneg_left (en_mulVec_le _ _) (en_nonneg _)
    _ = _ := by ring

/-- The bilinear form as a linear map of the matrix. -/
noncomputable def bilinL (x y : ι → ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ where
  toFun K := x ⬝ᵥ (K *ᵥ y)
  map_add' K K' := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c K := by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl

theorem lin_differentiableAt (L : Matrix ι ι ℂ →ₗ[ℂ] ℂ) {K : ℂ → Matrix ι ι ℂ} {z : ℂ}
    (hK : DifferentiableAt ℂ K z) : DifferentiableAt ℂ (fun w => L (K w)) z :=
  (LinearMap.toContinuousLinearMap L).differentiableAt.comp z hK

omit [DecidableEq ι] in
/-- The bilinear form of the upper left block. -/
theorem bilin_blk11 (K : Matrix (Idx ι κ) (Idx ι κ) ℂ) (x y : ι → ℝ) :
    (fun a => (x a : ℂ)) ⬝ᵥ (blk11 K *ᵥ fun a => (y a : ℂ)) =
      (fun a => ((Sum.elim x 0 : Idx ι κ → ℝ) a : ℂ)) ⬝ᵥ
        (K *ᵥ fun a => ((Sum.elim y 0 : Idx ι κ → ℝ) a : ℂ)) := by
  simp [dotProduct, Matrix.mulVec, blk11, Fintype.sum_sum_type]

omit [DecidableEq ι] in
theorem sum_sq_elim (x : ι → ℝ) :
    ∑ a, (Sum.elim x 0 : Idx ι κ → ℝ) a ^ 2 = ∑ a, x a ^ 2 := by
  simp [Fintype.sum_sum_type]

end Tools

/-- The atoms of `F` lie in its support. -/
theorem atoms_subset_support (F : Measure ℝ) : {a | F {a} ≠ 0} ⊆ F.support := by
  intro a ha
  rw [Measure.mem_support_iff_forall]
  intro U hU
  exact (pos_iff_ne_zero.mpr ha).trans_le (measure_mono (singleton_subset_iff.mpr
    (mem_of_mem_nhds hU)))

/-! ### Symmetries of `G` and `M` -/

section Sym
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [Fintype p] in
theorem cx_shift_transpose {H : Matrix p p ℝ} (hH : Hᵀ = H) (z : ℂ) :
    (cx H - z • (1 : Matrix p p ℂ))ᵀ = cx H - z • 1 := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
    show (cx H)ᵀ = cx Hᵀ from rfl, hH]

omit [DecidableEq n] in
theorem ridge_Gres_transpose (hB : Bᵀ = B) (hA : Aᵀ = A) (z : ℂ) (Z : Matrix n p ℝ) :
    (Gres B A z Z)ᵀ = Gres B A z Z := by
  rw [Gres_eq_cx, Matrix.transpose_nonsing_inv]
  classical rw [cx_shift_transpose (physH_symm hB hA Z)]

omit [DecidableEq n] in
theorem Gres_conj (hB : Bᵀ = B) (hA : Aᵀ = A) (z : ℂ) (Z : Matrix n p ℝ) :
    Gres B A (conj z) Z = (Gres B A z Z)ᴴ := by
  classical
  have hH : (cx (B + Zᵀ * A * Z))ᴴ = cx (B + Zᵀ * A * Z) :=
    real_symmetric_matrix_hermitian _ (physH_symm hB hA Z)
  rw [Gres_eq_cx, Gres_eq_cx, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH]
  rfl

theorem MExt_transpose (hB : Bᵀ = B) (z : ℂ) : (MExt B A z)ᵀ = MExt B A z := by
  rw [MExt, Mof, Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_one, show (cx B)ᵀ = cx Bᵀ from rfl, hB]

end Sym

/-! ### Deterministic hypotheses -/

/-- Symmetric matrices, an invertible covariance square root, bounded norms and aspect ratio,
a positive lower quadratic form bound, and a support gap, with `0 < τ ≤ 1/2`. -/
structure RidgeSetup (p : ℕ → ℕ) (Sg Sh V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τ₀ : ℝ) : Prop where
  tau_pos : 0 < τ
  tau_le : τ ≤ 1 / 2
  tau0_pos : 0 < τ₀
  tau0_le : τ₀ ≤ 1
  root : ∀ n, IsRoot (Sg n) (Sh n)
  symm_V : ∀ n, (V n)ᵀ = V n
  symm_A : ∀ n, (A n)ᵀ = A n
  norm_A : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹
  norm_B : ∀ n, ‖cx (ridgeB (Sh n) (V n))‖ ≤ τ₀⁻¹
  norm_Sinv : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹
  ratio_low : ∀ n : ℕ, τ₀ * n ≤ p n
  ratio_high : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n
  pos : ∀ n : ℕ, 1 ≤ n → 2 * τ ≤ lamMin (V n) * ‖cx (Sg n)‖⁻¹ -
    ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2
  gap : ∀ n : ℕ, 1 ≤ n → τ ≤ infDist 0 (detLaw (ridgeB (Sh n) (V n)) (A n)).support

section Main
variable {p : ℕ → ℕ} {Sg Sh V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {τ τ₀ : ℝ} {n : ℕ} {z : ℂ}

/-- The bound of `‖G - M‖` on the circle. -/
noncomputable def ridgeCb (τ τ₀ : ℝ) : ℝ := 2 / τ + |Kext τ τ₀ (τ / 2)|

theorem ridgeCb_nonneg (hτ : 0 < τ) : 0 ≤ ridgeCb τ τ₀ := by unfold ridgeCb; positivity

theorem RidgeSetup.symm_B (h : RidgeSetup p Sg Sh V A τ τ₀) (n : ℕ) :
    (ridgeB (Sh n) (V n))ᵀ = ridgeB (Sh n) (V n) := ridgeB_symm (h.root n) (h.symm_V n)

theorem RidgeSetup.p_pos (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) : 0 < p n := by
  have h1 := h.ratio_low n
  have h2 : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (0 : ℝ) < p n := (mul_pos h.tau0_pos h2).trans_le h1
  exact_mod_cast h3

theorem RidgeSetup.ratio (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) :
    τ₀ ≤ (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ∧
      (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) ≤ τ₀⁻¹ := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fintype.card_fin, Fintype.card_fin]
  exact ⟨(le_div_iff₀ h0).mpr (h.ratio_low n), (div_le_iff₀ h0).mpr (h.ratio_high n)⟩

theorem RidgeSetup.lamMin_nonneg (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) :
    0 ≤ lamMin (V n) := by
  have h1 := h.pos n hn
  have h2 : 0 ≤ ‖cx (A n)⁻‖ * (1 + √((p n : ℝ) / n)) ^ 2 := by positivity
  have h3 : 0 < lamMin (V n) * ‖cx (Sg n)‖⁻¹ := by linarith [h.tau_pos]
  exact (pos_of_mul_pos_left h3 (by positivity)).le

/-- On `|z| < τ/2`, m equals the normalized trace of M; M and R satisfy a norm bound,
and M is complex differentiable. -/
theorem RidgeSetup.disk (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) (hz : ‖z‖ < τ / 2) :
    mExt (ridgeB (Sh n) (V n)) (A n) z =
        ninv (Fin n) * Matrix.trace (MExt (ridgeB (Sh n) (V n)) (A n) z) ∧
      ‖MExt (ridgeB (Sh n) (V n)) (A n) z‖ + ‖Rof (A n) (mExt (ridgeB (Sh n) (V n)) (A n) z)‖ ≤
        Kext τ τ₀ (τ / 2) ∧
      DifferentiableAt ℂ (MExt (ridgeB (Sh n) (V n)) (A n)) z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, h.p_pos hn⟩⟩
  have hτ1 : τ ≤ 1 := by linarith [h.tau_le]
  obtain ⟨-, -, h1, h2⟩ := ext_disk (h.symm_B n) (h.symm_A n) h.tau_pos hτ1 h.tau0_pos h.tau0_le
    (h.norm_A n) (h.norm_B n) (h.ratio hn).1 (h.ratio hn).2 (h.gap n hn) hz
  exact ⟨h1, h2, MExt_differentiableAt (h.symm_B n) (h.symm_A n) h.tau_pos hτ1 h.tau0_pos h.tau0_le
    (h.norm_A n) (h.norm_B n) (h.ratio hn).1 (h.ratio hn).2 (h.gap n hn) hz⟩

/-- On the upper half plane `mExt = mdet` and `MExt = M`. -/
theorem RidgeSetup.upper (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) (hz : 0 < z.im) :
    mExt (ridgeB (Sh n) (V n)) (A n) z = mdet (ridgeB (Sh n) (V n)) (A n) z ∧
      MExt (ridgeB (Sh n) (V n)) (A n) z = Mof (ridgeB (Sh n) (V n)) z
        (phi (A n) (mdet (ridgeB (Sh n) (V n)) (A n) z)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, h.p_pos hn⟩⟩
  exact ⟨mExt_eq_mdet (h.symm_B n) (h.symm_A n) hz, MExt_eq (h.symm_B n) (h.symm_A n) hz⟩

/-- The scalar equations, inverse identities and deterministic ridge norm bound hold at zero. -/
theorem RidgeSetup.equations (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) :
    IsUnit (1 + ridgeM0 (ridgeB (Sh n) (V n)) (A n) • A n) ∧
      IsUnit (V n + ridgeQ0 (ridgeB (Sh n) (V n)) (A n) • Sg n) ∧
      ridgeM0 (ridgeB (Sh n) (V n)) (A n) = (n : ℝ)⁻¹ *
        Matrix.trace (Sg n * (V n + ridgeQ0 (ridgeB (Sh n) (V n)) (A n) • Sg n)⁻¹) ∧
      ridgeQ0 (ridgeB (Sh n) (V n)) (A n) = (n : ℝ)⁻¹ *
        Matrix.trace (A n * (1 + ridgeM0 (ridgeB (Sh n) (V n)) (A n) • A n)⁻¹) ∧
      cx (ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (Sh n) (V n)) (A n))) =
        cx (Sh n)⁻¹ * MExt (ridgeB (Sh n) (V n)) (A n) 0 * cx (Sh n)⁻¹ ∧
      ‖cx (ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (Sh n) (V n)) (A n)))‖ ≤
        τ₀⁻¹ * Kext τ τ₀ (τ / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, h.p_pos hn⟩⟩
  have := ridge_equations (h.root n) (h.symm_V n) (h.symm_A n) h.tau_pos (by linarith [h.tau_le])
    h.tau0_pos h.tau0_le (h.norm_A n) (h.norm_B n) (h.norm_Sinv n) (h.ratio hn).1 (h.ratio hn).2
    (h.gap n hn)
  simpa only [Fintype.card_fin] using this

/-- Under the ridge norm condition, G is complex differentiable on `|z| < τ/2`
and has norm at most `2/τ`. -/
theorem RidgeSetup.disk_G (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n)
    {Z : Matrix (Fin n) (Fin (p n)) ℝ} (hZ : RidgeNorm (A n) ((p n : ℝ) / n) τ Z)
    (hz : ‖z‖ < τ / 2) :
    ‖Gres (ridgeB (Sh n) (V n)) (A n) z Z‖ ≤ 2 / τ ∧
      DifferentiableAt ℂ (fun w => Gres (ridgeB (Sh n) (V n)) (A n) w Z) z := by
  have hτ := h.tau_pos
  obtain ⟨h1, h2⟩ := coercive_resolvent (ridge_quad (h.root n) (h.symm_V n) (h.lamMin_nonneg hn)
    (h.symm_A n) (h.pos n hn) hZ) (z := z) (by linarith)
  refine ⟨?_, ?_⟩
  · rw [Gres_eq_cx]
    refine h2.trans ?_
    rw [show 2 / τ = (τ / 2)⁻¹ by rw [inv_div]]
    exact inv_anti₀ (by linarith) (by linarith)
  · simp only [Gres_eq_cx]
    exact (resolvent_hasDerivAt _ h1).differentiableAt

/-- Under the ridge norm condition, G - M is bounded and complex differentiable
on `|z| < τ/2`. -/
theorem RidgeSetup.diff (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n)
    {Z : Matrix (Fin n) (Fin (p n)) ℝ} (hZ : RidgeNorm (A n) ((p n : ℝ) / n) τ Z)
    (hz : ‖z‖ < τ / 2) :
    ‖Gres (ridgeB (Sh n) (V n)) (A n) z Z - MExt (ridgeB (Sh n) (V n)) (A n) z‖ ≤ ridgeCb τ τ₀ ∧
      DifferentiableAt ℂ (fun w => Gres (ridgeB (Sh n) (V n)) (A n) w Z -
        MExt (ridgeB (Sh n) (V n)) (A n) w) z := by
  obtain ⟨g1, g2⟩ := h.disk_G hn hZ hz
  obtain ⟨-, m1, m2⟩ := h.disk hn hz
  refine ⟨(norm_sub_le _ _).trans (add_le_add g1 ?_), g2.sub m2⟩
  linarith [le_abs_self (Kext τ τ₀ (τ / 2)),
    norm_nonneg (Rof (A n) (mExt (ridgeB (Sh n) (V n)) (A n) z))]

theorem RidgeSetup.diff_conj (h : RidgeSetup p Sg Sh V A τ τ₀)
    (Z : Matrix (Fin n) (Fin (p n)) ℝ) (z : ℂ) :
    Gres (ridgeB (Sh n) (V n)) (A n) (conj z) Z - MExt (ridgeB (Sh n) (V n)) (A n) (conj z) =
      (Gres (ridgeB (Sh n) (V n)) (A n) z Z - MExt (ridgeB (Sh n) (V n)) (A n) z)ᴴ := by
  rw [Gres_conj (h.symm_B n) (h.symm_A n), MExt_conj (h.symm_B n) (h.symm_A n),
    Matrix.conjTranspose_sub]

theorem RidgeSetup.diff_transpose (h : RidgeSetup p Sg Sh V A τ τ₀)
    (Z : Matrix (Fin n) (Fin (p n)) ℝ) (z : ℂ) :
    (Gres (ridgeB (Sh n) (V n)) (A n) z Z - MExt (ridgeB (Sh n) (V n)) (A n) z)ᵀ =
      Gres (ridgeB (Sh n) (V n)) (A n) z Z - MExt (ridgeB (Sh n) (V n)) (A n) z := by
  rw [Matrix.transpose_sub, ridge_Gres_transpose (h.symm_B n) (h.symm_A n), MExt_transpose (h.symm_B n)]

variable {τA τ' : ℝ} {Atoms : ℕ → Set ℝ}

/-- The upper circle arc with `|z| = τ/4` and `Im z ≥ n^{-1+τ}` lies in the exterior domain
when the atom set is contained in the support and the separation parameters are small enough. -/
theorem RidgeSetup.arc_subset (h : RidgeSetup p Sg Sh V A τ τ₀) (hn : 1 ≤ n) (hτA : τA ≤ τ / 4)
    (hτ' : τ' ≤ τ / 4)
    (hAt : ∀ n, Atoms n ⊆ (detLaw (ridgeB (Sh n) (V n)) (A n)).support)
    (hz : z ∈ ridgeArc (τ / 4) τ n) :
    0 < z.im ∧ z ∈ ThetaOutN τ τA τ' Atoms
      (fun n => (detLaw (ridgeB (Sh n) (V n)) (A n)).support) n := by
  have hτ := h.tau_pos
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : 0 < z.im := (Real.rpow_pos_of_pos h0 _).trans_le hz.2
  have h1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr (by linarith [h.tau_le])
  have hr : |z.re| ≤ τ / 4 := (Complex.abs_re_le_norm z).trans hz.1.le
  have hm : z.im ≤ τ / 4 := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans hz.1.le
  have hs : ∀ x ∈ (detLaw (ridgeB (Sh n) (V n)) (A n)).support, τ / 2 ≤ |z.re - x| := fun x hx =>
    (infDist_half (h.gap n hn) (by linarith)).trans (infDist_le_dist_of_mem hx)
  have ht := h.tau_le
  exact ⟨hi, ⟨hi, by linarith, hz.2, by linarith, fun a ha => by linarith [hs a (hAt n ha)]⟩,
    fun x hx => by linarith [hs x hx]⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ}

/-- An assumed exterior anisotropic law gives an arc bound for G - M
with error scale `χ + n^{-1/2} + (n Im z)⁻¹`. -/
theorem RidgeSetup.law_arc (h : RidgeSetup p Sg Sh V A τ τ₀) (hτA : τA ≤ τ / 4) (hτ' : τ' ≤ τ / 4)
    (hAt : ∀ n, Atoms n ⊆ (detLaw (ridgeB (Sh n) (V n)) (A n)).support) (hχ : ∀ n, 0 ≤ χ n)
    (hJ : ODomMat μ (U := fun n => (ThetaOutN τ τA τ' Atoms
        (fun n => (detLaw (ridgeB (Sh n) (V n)) (A n)).support) n : Set ℂ))
      (I := fun n => Idx (Fin (p n)) (Fin n))
      (fun n z ω => Jmat (ridgeB (Sh n) (V n)) (A n) z (Z n ω) -
        Pimat (ridgeB (Sh n) (V n)) (A n) z (mdet (ridgeB (Sh n) (V n)) (A n) z))
      (fun n z _ => χ n + PsiT (fun _ z => (z : ℂ))
        (fun n z => (mdet (ridgeB (Sh n) (V n)) (A n) z).im) n z)) :
    ODomMat μ (U := fun n => ({z | ‖z‖ = τ / 4 ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im} : Set ℂ))
      (I := fun n => Fin (p n))
      (fun n z ω => Gres (ridgeB (Sh n) (V n)) (A n) z (Z n ω) - Mof (ridgeB (Sh n) (V n)) z
        (phi (A n) (mdet (ridgeB (Sh n) (V n)) (A n) z)))
      (fun n z _ => (χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) + ((n : ℝ) * (z : ℂ).im)⁻¹) := by
  unfold ODomMat at hJ ⊢
  set c := τ₀⁻¹ / (τ / 2) ^ 2 with hc
  have hτ := h.tau_pos
  have h00 := h.tau0_pos
  have hc0 : 0 ≤ c := by positivity
  refine SDom.of_ev_comp (1 + √c) hJ (fun n v ω => ?_) ?_
  · have h1 := hχ n
    have h2 : 0 ≤ (v.1 : ℂ).im := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans v.1.2.2
    positivity
  filter_upwards [eventually_ge_atTop 1] with n hn v
  obtain ⟨hi, hmem⟩ := h.arc_subset hn hτA hτ' hAt (z := v.1) v.1.2
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, h.p_pos hn⟩⟩
  refine ⟨(⟨v.1, hmem⟩, (Sum.elim v.2.1 0 : Idx (Fin (p n)) (Fin n) → ℝ),
    (Sum.elim v.2.2 0 : Idx (Fin (p n)) (Fin n) → ℝ)), fun ω => ⟨le_of_eq ?_, ?_⟩⟩
  · have e : Gres (ridgeB (Sh n) (V n)) (A n) v.1 (Z n ω) - Mof (ridgeB (Sh n) (V n)) v.1
        (phi (A n) (mdet (ridgeB (Sh n) (V n)) (A n) v.1)) =
        blk11 (Jmat (ridgeB (Sh n) (V n)) (A n) v.1 (Z n ω) -
          Pimat (ridgeB (Sh n) (V n)) (A n) v.1 (mdet (ridgeB (Sh n) (V n)) (A n) v.1)) := by
      rw [← blk11_J (h.symm_B n) (h.symm_A n) hi]
      rfl
    dsimp only
    rw [e, bilin_blk11]
  · dsimp only
    rw [sum_sq_elim, sum_sq_elim, ← mul_assoc (1 + √c)]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hm := (bulk_ext_bounds_ii (h.symm_B n) (h.symm_A n)
      (detLaw_isLimitLaw (h.symm_B n) (h.symm_A n)) hτ (by linarith [h.tau_le]) h00 h.tau0_le
      (half_pos hτ) (by linarith [h.tau_le]) (h.norm_A n) (h.norm_B n) (h.ratio hn).1
      (h.ratio hn).2 v.1 (disk_mem_ThetaOut hτ (by linarith [h.tau_le]) (h.gap n hn)
        (by linarith [v.1.2.1]) hi)).2.2.2
    have hs : √((n : ℝ)⁻¹ * ((mdet (ridgeB (Sh n) (V n)) (A n) v.1).im / (v.1 : ℂ).im)) ≤
        √c * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg h0.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv, ← Real.sqrt_mul hc0, mul_comm c]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((div_le_iff₀ hi).mpr hm) (by positivity))
    have h1 := hχ n
    have h2 : 0 ≤ ((n : ℝ) * (v.1 : ℂ).im)⁻¹ := by positivity
    have h3 : 0 ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have h4 := Real.sqrt_nonneg c
    unfold PsiT
    dsimp only
    nlinarith [mul_nonneg h4 h1, mul_nonneg h4 h2]

/-- `|m(z) - m(z')| ≤ τ₀⁻¹ |z - z'|/(ηη')` for the models of the setting. -/
theorem RidgeSetup.lip (h : RidgeSetup p Sg Sh V A τ τ₀) :
    ∀ᶠ n : ℕ in atTop, ∀ z z' : ℂ, 0 < z.im → 0 < z'.im →
      ‖mdet (ridgeB (Sh n) (V n)) (A n) z - mdet (ridgeB (Sh n) (V n)) (A n) z'‖ ≤
        τ₀⁻¹ * (‖z - z'‖ * (z.im⁻¹ * z'.im⁻¹)) := by
  filter_upwards [eventually_ge_atTop 1] with n hn z z' hz hz'
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin (p n)) := ⟨⟨0, h.p_pos hn⟩⟩
  refine (norm_sub_le_of_stieltjes (by positivity)
    (mdet_rep (h.symm_B n) (h.symm_A n)) hz hz').trans ?_
  exact mul_le_mul_of_nonneg_right (h.ratio hn).2 (by positivity)

/-- An exterior anisotropic law and the ridge norm event give
`G(0) - M(0) = O_≺(χ + n^{-1/2})`. -/
theorem RidgeSetup.reduced_aniso (h : RidgeSetup p Sg Sh V A τ τ₀) (hτA : τA ≤ τ / 4)
    (hτ' : τ' ≤ τ / 4)
    (hAt : ∀ n, Atoms n ⊆ (detLaw (ridgeB (Sh n) (V n)) (A n)).support) (hχ : ∀ n, 0 ≤ χ n)
    (hΩ : WHP μ fun n => {ω | RidgeNorm (A n) ((p n : ℝ) / n) τ (Z n ω)})
    (hJ : ODomMat μ (U := fun n => (ThetaOutN τ τA τ' Atoms
        (fun n => (detLaw (ridgeB (Sh n) (V n)) (A n)).support) n : Set ℂ))
      (I := fun n => Idx (Fin (p n)) (Fin n))
      (fun n z ω => Jmat (ridgeB (Sh n) (V n)) (A n) z (Z n ω) -
        Pimat (ridgeB (Sh n) (V n)) (A n) z (mdet (ridgeB (Sh n) (V n)) (A n) z))
      (fun n z _ => χ n + PsiT (fun _ z => (z : ℂ))
        (fun n z => (mdet (ridgeB (Sh n) (V n)) (A n) z).im) n z)) :
    ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω =>
      Gres (ridgeB (Sh n) (V n)) (A n) 0 (Z n ω) - MExt (ridgeB (Sh n) (V n)) (A n) 0)
      (fun n _ _ => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hτ := h.tau_pos
  have h00 := h.tau0_pos
  have ha : ∀ n, 0 ≤ χ n + (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n => by
    have := hχ n; positivity
  set K := max τ₀⁻¹ (Kext τ τ₀ (τ / 2)) with hK
  have harc0 := GM_all_arc (K := K) (Cm := τ₀⁻¹) (r := τ / 4) h.symm_B h.symm_A
    (fun n => (h.norm_A n).trans (le_max_left _ _))
    (by
      filter_upwards with n
      have h1 := h.ratio_low n
      have h2 : (n : ℝ) ≤ τ₀⁻¹ * p n := by rw [← div_eq_inv_mul, le_div_iff₀ h00]; linarith
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
    h.lip hτ.le ha
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn z hz
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn
      have hi : 0 < z.im := (Real.rpow_pos_of_pos h0 _).trans_le hz.2
      obtain ⟨-, m1, -⟩ := h.disk hn (z := z) (by rw [hz.1]; linarith)
      rw [(h.upper hn hi).2, (h.upper hn hi).1] at m1
      have k := le_max_right τ₀⁻¹ (Kext τ τ₀ (τ / 2))
      constructor
      · linarith [norm_nonneg (Rof (A n) (mdet (ridgeB (Sh n) (V n)) (A n) z))]
      · linarith [norm_nonneg (Mof (ridgeB (Sh n) (V n)) z
          (phi (A n) (mdet (ridgeB (Sh n) (V n)) (A n) z)))])
    (h.law_arc hτA hτ' hAt hχ hJ)
  have key := SDom.of_arc (μ := μ) (W := fun n => (Fin (p n) → ℝ) × (Fin (p n) → ℝ))
    (f := fun n v ω z => (fun i => (v.1 i : ℂ)) ⬝ᵥ ((Gres (ridgeB (Sh n) (V n)) (A n) z (Z n ω) -
      MExt (ridgeB (Sh n) (V n)) (A n) z) *ᵥ fun i => (v.2 i : ℂ)))
    (L := fun n v => √(∑ i, v.1 i ^ 2) * √(∑ i, v.2 i ^ 2))
    (a := fun n => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ))) (ζ := fun n => χ n + (n : ℝ) ^ (-(1 / 2 : ℝ)))
    (r := τ / 4) (R := τ / 2) (C := ridgeCb τ τ₀) (C' := 2) (by positivity) (by linarith) h.tau_le
    (ridgeCb_nonneg hτ) ha (fun n v => by positivity) ha ?_ hΩ ?_ ?_
  · exact SDom.comp (U' := fun n => Unit × (Fin (p n) → ℝ) × (Fin (p n) → ℝ)) key fun _ u => u.2
  · filter_upwards [eventually_one_le_natCast] with n hn
    have h1 : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
    linarith [hχ n]
  · filter_upwards [eventually_ge_atTop 1] with n hn v ω hω
    refine ⟨fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · exact (lin_differentiableAt (bilinL _ _)
        (h.diff hn hω (mem_ball_zero_iff.mp hz)).2).differentiableWithinAt
    · rw [h.diff_conj, norm_bilin_conjTranspose (h.diff_transpose _ _)]
    · exact (norm_bilin_le _ _ _).trans (mul_le_mul_of_nonneg_right
        (h.diff hn hω (by rw [hz]; linarith)).1 (by positivity))
  · refine harc0.mono_on ?_
    filter_upwards [eventually_ge_atTop 1] with n hn v z hz ω
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hi : 0 < z.im := (Real.rpow_pos_of_pos h0 _).trans_le hz.2
    refine ⟨le_of_eq ?_, le_rfl⟩
    rw [(h.upper hn hi).2]

/-- An exterior averaged law and the ridge norm event give
`n⁻¹ Tr(G(0) - M(0)) = O_≺(n⁻¹)`. -/
theorem RidgeSetup.reduced_trace (h : RidgeSetup p Sg Sh V A τ τ₀) (hτA : τA ≤ τ / 4)
    (hτ' : τ' ≤ τ / 4)
    (hAt : ∀ n, Atoms n ⊆ (detLaw (ridgeB (Sh n) (V n)) (A n)).support)
    (hΩ : WHP μ fun n => {ω | RidgeNorm (A n) ((p n : ℝ) / n) τ (Z n ω)})
    (hav : SDom μ (U := fun n => (ThetaOutN τ τA τ' Atoms
        (fun n => (detLaw (ridgeB (Sh n) (V n)) (A n)).support) n : Set ℂ))
      (fun n z ω => ‖mn (ridgeB (Sh n) (V n)) (A n) z (Z n ω) -
        mdet (ridgeB (Sh n) (V n)) (A n) z‖)
      (fun n z _ => ((n : ℝ) * (z : ℂ).im)⁻¹)) :
    SDom μ (U := fun _ => Unit) (fun n _ ω =>
      ‖ninv (Fin n) * Matrix.trace (Gres (ridgeB (Sh n) (V n)) (A n) 0 (Z n ω) -
        MExt (ridgeB (Sh n) (V n)) (A n) 0)‖) (fun n _ _ => (n : ℝ)⁻¹) := by
  have hτ := h.tau_pos
  have h00 := h.tau0_pos
  have harc0 := mn_all_of_law (μ := μ) (V := fun _ => Unit) (Z := Z) (K := τ₀⁻¹) (Cm := τ₀⁻¹)
    (S := fun n _ => ridgeArc (τ / 4) τ n) (R := τ / 4) h.symm_B h.symm_A
    (Eventually.of_forall h.ratio_high) h.lip
    (by
      filter_upwards [eventually_one_le_natCast] with n hn v z hz
      exact ⟨hz.1.le, (inv_natCast_le_rpow hn hτ.le).trans hz.2⟩)
    (by
      refine SDom.of_ev_comp 1 hav (fun n v ω => ?_) ?_
      · have h2 : 0 ≤ (v.1.2 : ℂ).im := (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans v.2.2
        positivity
      · filter_upwards [eventually_ge_atTop 1] with n hn v
        exact ⟨⟨v.1.2, (h.arc_subset hn hτA hτ' hAt v.2).2⟩, fun ω => ⟨le_rfl, by rw [one_mul]⟩⟩)
  have key := SDom.of_arc (μ := μ) (W := fun _ => Unit)
    (f := fun n _ ω z => ninv (Fin n) * Matrix.trace (Gres (ridgeB (Sh n) (V n)) (A n) z (Z n ω) -
      MExt (ridgeB (Sh n) (V n)) (A n) z))
    (L := fun _ _ => 1) (a := fun _ => 0) (ζ := fun n => (n : ℝ)⁻¹)
    (r := τ / 4) (R := τ / 2) (C := τ₀⁻¹ * ridgeCb τ τ₀) (C' := 1) (by positivity) (by linarith) h.tau_le
    (mul_nonneg (by positivity) (ridgeCb_nonneg hτ)) (fun _ => le_rfl) (fun _ _ => zero_le_one)
    (fun n => by positivity) (Eventually.of_forall fun n => by rw [zero_add, one_mul]) hΩ ?_ ?_
  · exact key.mono_right fun n u ω => le_of_eq (mul_one _)
  · filter_upwards [eventually_ge_atTop 1] with n hn v ω hω
    refine ⟨fun z hz => ?_, fun z hz => ⟨?_, ?_⟩⟩
    · exact ((lin_differentiableAt (Matrix.traceLinearMap _ ℂ ℂ)
        (h.diff hn hω (mem_ball_zero_iff.mp hz)).2).const_mul _).differentiableWithinAt
    · rw [h.diff_conj, Matrix.trace_conjTranspose, norm_mul, norm_mul, norm_star]
    · have h0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_one, norm_mul, ninv, norm_inv, Complex.norm_natCast]
      have h1 := (h.diff hn hω (z := z) (by rw [hz]; linarith)).1
      calc _ ≤ (Fintype.card (Fin n) : ℝ)⁻¹ * (Fintype.card (Fin (p n)) * ridgeCb τ τ₀) :=
            mul_le_mul_of_nonneg_left ((norm_trace_le _).trans
              (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))) (by positivity)
        _ = (Fintype.card (Fin (p n)) : ℝ) / Fintype.card (Fin n) * ridgeCb τ τ₀ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h.ratio hn).2 (ridgeCb_nonneg hτ)
  · refine harc0.mono_on ?_
    filter_upwards [eventually_ge_atTop 1] with n hn v z hz ω
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hi : 0 < z.im := (Real.rpow_pos_of_pos h0 _).trans_le hz.2
    refine ⟨le_of_eq ?_, by rw [zero_add, mul_one]⟩
    rw [Matrix.trace_sub, mul_sub, ← (h.disk hn (z := z) (by rw [hz.1]; linarith)).1,
      (h.upper hn hi).1, mn, blk11_J (h.symm_B n) (h.symm_A n) hi]

/-- The ridge norm event gives invertibility with high probability and
`‖Q_V‖ ≤ (τ₀τ)⁻¹`. -/
theorem RidgeSetup.isUnit_whp (h : RidgeSetup p Sg Sh V A τ τ₀)
    (hΩ : WHP μ fun n => {ω | RidgeNorm (A n) ((p n : ℝ) / n) τ (Z n ω)}) :
    WHP μ fun n => {ω | IsUnit (Sh n * (Z n ω)ᵀ * A n * Z n ω * Sh n + V n) ∧
      ‖cx (ridgeQ (Sh n) (V n) (A n) (Z n ω))‖ ≤ (τ₀ * τ)⁻¹} := by
  intro D hD
  filter_upwards [hΩ D hD, eventually_ge_atTop 1] with n h1 hn
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans h1
  intro ω hω
  have hτ := h.tau_pos
  have h00 := h.tau0_pos
  obtain ⟨h2, h3⟩ := coercive_resolvent (ridge_quad (h.root n) (h.symm_V n) (h.lamMin_nonneg hn)
    (h.symm_A n) (h.pos n hn) hω) (z := 0) (by rw [norm_zero]; exact hτ)
  rw [zero_smul, sub_zero] at h2 h3
  rw [norm_zero, sub_zero] at h3
  refine ⟨?_, ?_⟩
  · rw [← ridge_identity (h.root n)]
    exact ((h.root n).unit.mul ((isUnit_cx_iff_real _).mp h2)).mul (h.root n).unit
  · rw [ridgeQ_eq (h.root n), cx_mul, cx_mul, ← cx_nonsing_inv (_ + _)]
    calc _ ≤ ‖cx (Sh n)⁻¹‖ * ‖(cx (ridgeB (Sh n) (V n) + (Z n ω)ᵀ * A n * Z n ω))⁻¹‖ *
          ‖cx (Sh n)⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖cx (Sh n)⁻¹‖ ^ 2 * ‖(cx (ridgeB (Sh n) (V n) + (Z n ω)ᵀ * A n * Z n ω))⁻¹‖ := by ring
      _ ≤ τ₀⁻¹ * τ⁻¹ := by
          rw [(h.root n).norm_inv_sq]
          exact mul_le_mul (h.norm_Sinv n) h3 (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_inv]

end Main
end AnisotropicLocalLaws
