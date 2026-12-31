import AnisotropicLocalLaws.Resolvent.DerivativeGrowth

/-! # Smooth matrix observables and one-entry expansions

`iteratedDeriv_line` identifies derivatives along entry lines with directional derivatives.
`J_contDiff_matrix` proves smoothness of the linearized resolvent in all real entries.
`site_expansion` transfers a scalar expansion through independent remaining coordinates.
-/


open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Line
open scoped ContDiff
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

omit [Fintype p] [Fintype n] in
theorem replace_affine (Z : Matrix n p ℝ) (μ : n) (i : p) (t : ℝ) :
    replaceRealEntry Z μ i t = Z + (t - Z μ i) • Matrix.single μ i (1 : ℝ) := rfl

theorem replace_hasDerivAt (Z : Matrix n p ℝ) (μ : n) (i : p) (t : ℝ) :
    HasDerivAt (fun r => replaceRealEntry Z μ i r) (Matrix.single μ i (1 : ℝ)) t := by
  simp only [replace_affine Z μ i]
  simpa using (((hasDerivAt_id t).sub_const (Z μ i)).smul_const
    (Matrix.single μ i (1 : ℝ))).const_add Z

/-- The derivative of `H` in the entry `(μ, i)`, as a function of the matrix. -/
noncomputable def lineD (μ : n) (i : p) (H : Matrix n p ℝ → ℂ) (M : Matrix n p ℝ) : ℂ :=
  fderiv ℝ H M (Matrix.single μ i 1)

noncomputable def lineDk (μ : n) (i : p) (H : Matrix n p ℝ → ℂ) : ℕ → Matrix n p ℝ → ℂ
  | 0 => H
  | k + 1 => lineD μ i (lineDk μ i H k)

theorem lineDk_contDiff {H : Matrix n p ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (μ : n) (i : p) (k : ℕ) :
    ContDiff ℝ ∞ (lineDk μ i H k) := by
  induction k with
  | zero => exact hH
  | succ k ih => exact (ih.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- `∂^k` along the entry is `lineDk` at the replaced matrix. -/
theorem iteratedDeriv_line {H : Matrix n p ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (M : Matrix n p ℝ)
    (μ : n) (i : p) (k : ℕ) :
    iteratedDeriv k (fun t => H (replaceRealEntry M μ i t)) =
      fun t => lineDk μ i H k (replaceRealEntry M μ i t) := by
  induction k with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hd : DifferentiableAt ℝ (lineDk μ i H k) (replaceRealEntry M μ i t) :=
      ((lineDk_contDiff hH μ i k).differentiable (by simp)).differentiableAt
    exact (hd.hasFDerivAt.comp_hasDerivAt t (replace_hasDerivAt M μ i t)).deriv

theorem line_contDiff {H : Matrix n p ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (M : Matrix n p ℝ)
    (μ : n) (i : p) (k : ℕ) : ContDiff ℝ k (fun t => H (replaceRealEntry M μ i t)) := by
  have h : ContDiff ℝ ∞ (fun t => replaceRealEntry M μ i t) := by
    simp only [replace_affine M μ i]
    exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  exact (hH.comp h).of_le (by exact_mod_cast le_top)

/-! ### Smooth resolvent observables -/

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem pencil_contDiff (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) :
    ContDiff ℝ ∞ fun M : Matrix n p ℝ =>
      originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (M.map Complex.ofReal) z := by
  let T : Matrix n p ℝ →ₗ[ℝ] Matrix (Idx p n) (Idx p n) ℂ :=
    { toFun := fun M => Xmat M
      map_add' := fun M N => by
        simp only [Xmat_eq_sum, Matrix.add_apply, Complex.ofReal_add, add_smul,
          Finset.sum_add_distrib]
      map_smul' := fun c M => by
        simp only [Xmat_eq_sum, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_smul,
          Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact (Complex.coe_smul _ _).symm }
  simp only [pencil_split]
  exact contDiff_const.add (LinearMap.toContinuousLinearMap T).contDiff

theorem J_contDiff_matrix (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ContDiff ℝ ∞ fun M : Matrix n p ℝ => Jmat B A z M := by
  have h := pencil_contDiff B A z
  rw [contDiff_iff_contDiffAt]
  intro M
  have hu := (real_pencil_inverse_symmetric B A M z hB hA hz).1
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
  have h2 := h1.comp M (f := fun M : Matrix n p ℝ =>
    originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (M.map Complex.ofReal) z)
    h.contDiffAt
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun N => ?_)
  simp only [Jmat, Function.comp_apply, Matrix.nonsing_inv_eq_ringInverse]

variable (F : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ)

theorem s_contDiff_matrix (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (c : ℂ)
    (G : Matrix (Idx p n) (Idx p n) ℂ) :
    ContDiff ℝ ∞ fun M : Matrix n p ℝ => c * (x ⬝ᵥ ((Jmat B A z M * G * Jmat B A z M) *ᵥ y)) := by
  have hJ := J_contDiff_matrix (n := n) (p := p) hB hA hz
  exact contDiff_const.mul
    ((matrixBilinearCLM x y).contDiff.comp ((hJ.mul contDiff_const).mul hJ))

theorem Q_contDiff_matrix (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    ContDiff ℝ ∞ fun M : Matrix n p ℝ => x ⬝ᵥ (Qmat B A z F M *ᵥ y) := by
  have hJ := J_contDiff_matrix (n := n) (p := p) hB hA hz
  have hG : ∀ {f : Matrix n p ℝ → Matrix (Idx p n) (Idx p n) ℂ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ fun M => Gam (f M) := fun hf => (GamL (p := p) (n := n)).contDiff.comp hf
  have h := (((hJ.mul (contDiff_const (c := F))).sub (((hJ.mul (contDiff_const (c := F))).mul
    (contDiff_const (c := L0 B A z))).mul hJ)).add
    (((hJ.mul (contDiff_const (c := F))).mul (hG hJ)).mul hJ)).add
    ((hJ.mul (hG (hJ.mul (contDiff_const (c := F))))).mul hJ)
  have h2 := (contDiff_const (c := ninv n)).mul ((matrixBilinearCLM x y).contDiff.comp h)
  have e : (fun M : Matrix n p ℝ => x ⬝ᵥ (Qmat B A z F M *ᵥ y)) = fun M =>
      ninv n * (matrixBilinearCLM x y ∘ fun M => Jmat B A z M * F -
        Jmat B A z M * F * L0 B A z * Jmat B A z M +
        Jmat B A z M * F * Gam (Jmat B A z M) * Jmat B A z M +
        Jmat B A z M * Gam (Jmat B A z M * F) * Jmat B A z M) M := by
    funext M
    rw [Q_J_only F hB hA hz, Matrix.smul_mulVec, dotProduct_smul]
    rfl
  rw [e]
  exact h2

/-- `a · Y^{e-1} conj(Y)^e` is smooth. -/
theorem Wpow_contDiff_matrix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (e : ℕ) :
    ContDiff ℝ ∞ fun M => f M * (g M ^ (e - 1) * (starRingEnd ℂ (g M)) ^ e) :=
  hf.mul ((hg.pow _).mul (((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hg).pow _))

end Line

/-! ### Expansions with independent coordinates -/

section Fubini
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [MeasurableSpace E]

/-- The integral of `h(R, ξ)` for independent `R, ξ` is an iterated integral. -/
theorem indep_integral {R : Ω → E} {ξ : Ω → ℝ} (hR : Measurable R) (hξ : Measurable ξ)
    (hi : ProbabilityTheory.IndepFun R ξ P) {h : E × ℝ → ℂ} (hh : Measurable h)
    (hint : Integrable (fun ω => h (R ω, ξ ω)) P) :
    Integrable (fun ω => ∫ ω', h (R ω, ξ ω') ∂P) P ∧
      ∫ ω, h (R ω, ξ ω) ∂P = ∫ ω, ∫ ω', h (R ω, ξ ω') ∂P ∂P := by
  have hm : P.map (fun ω => (R ω, ξ ω)) = (P.map R).prod (P.map ξ) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hξ.aemeasurable).mp hi
  have : IsProbabilityMeasure (P.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  have hi1 : Integrable h ((P.map R).prod (P.map ξ)) := by
    rw [← hm]
    exact (integrable_map_measure hh.aestronglyMeasurable (hR.prodMk hξ).aemeasurable).mpr hint
  have e : ∀ r : E, ∫ t, h (r, t) ∂(P.map ξ) = ∫ ω', h (r, ξ ω') ∂P := fun r =>
    integral_map hξ.aemeasurable (hh.comp measurable_prodMk_left).aestronglyMeasurable
  have hi2 := hi1.integral_prod_left
  simp only [e] at hi2
  refine ⟨(integrable_map_measure hi2.aestronglyMeasurable hR.aemeasurable).mp hi2, ?_⟩
  rw [← integral_map (f := h) (hR.prodMk hξ).aemeasurable hh.aestronglyMeasurable, hm,
    integral_prod h hi1]
  simp only [e]
  exact integral_map hR.aemeasurable hi2.aestronglyMeasurable

/-- A scalar expansion for an entry independent of the remaining coordinates extends
to observables of both, with remainder controlled by the expected derivative bound. -/
theorem site_expansion {R : Ω → E} {ξ : Ω → ℝ} (hR : Measurable R) (hξ : Measurable ξ)
    (hi : ProbabilityTheory.IndepFun R ξ P) {χ : ℝ} (hb : ∀ ω, |ξ ω| ≤ χ) {l : ℕ} {kp : ℕ → ℝ}
    {c0 : ℝ}
    (hexp : ∀ f : ℝ → ℂ, (∀ k : ℕ, ContDiff ℝ k f) → ∀ m : ℝ,
      (∀ t, |t| ≤ χ → ‖iteratedDeriv (l + 1) f t‖ ≤ m) →
      ‖(∫ ω, (ξ ω : ℂ) * f (ξ ω) ∂P) - ∑ k ∈ Finset.Icc 1 l, ((kp k / k.factorial : ℝ) : ℂ) *
        ∫ ω, iteratedDeriv k f (ξ ω) ∂P‖ ≤ c0 * m)
    {g : E → ℝ → ℂ} (hg : ∀ r (k : ℕ), ContDiff ℝ k (g r))
    (hgm : ∀ k, Measurable fun q : E × ℝ => iteratedDeriv k (g q.1) q.2) {N : ℝ}
    (hgb : ∀ k ≤ l, ∀ ω t, |t| ≤ χ → ‖iteratedDeriv k (g (R ω)) t‖ ≤ N)
    {M : Ω → ℝ} (hM : Integrable M P)
    (hMb : ∀ ω t, |t| ≤ χ → ‖iteratedDeriv (l + 1) (g (R ω)) t‖ ≤ M ω) :
    ‖(∫ ω, (ξ ω : ℂ) * g (R ω) (ξ ω) ∂P) - ∑ k ∈ Finset.Icc 1 l,
      ((kp k / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k (g (R ω)) (ξ ω) ∂P‖ ≤
      c0 * ∫ ω, M ω ∂P := by
  have hmk : ∀ k, Measurable fun ω => iteratedDeriv k (g (R ω)) (ξ ω) := fun k =>
    (hgm k).comp (hR.prodMk hξ)
  have hIk : ∀ k ≤ l, Integrable (fun ω => iteratedDeriv k (g (R ω)) (ξ ω)) P := fun k hk =>
    Integrable.of_bound (hmk k).aestronglyMeasurable N
      (Filter.Eventually.of_forall fun ω => hgb k hk ω _ (hb ω))
  have hm0 : Measurable fun q : E × ℝ => (q.2 : ℂ) * g q.1 q.2 := by
    have := hgm 0
    simp only [iteratedDeriv_zero] at this
    exact (Complex.measurable_ofReal.comp measurable_snd).mul this
  have hI0 : Integrable (fun ω => (ξ ω : ℂ) * g (R ω) (ξ ω)) P := by
    refine Integrable.of_bound (hm0.comp (hR.prodMk hξ)).aestronglyMeasurable (χ * N)
      (Filter.Eventually.of_forall fun ω => ?_)
    have h1 := hgb 0 (Nat.zero_le _) ω _ (hb ω)
    rw [iteratedDeriv_zero] at h1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hb ω) h1 (norm_nonneg _) ((abs_nonneg _).trans (hb ω))
  obtain ⟨j0, e0⟩ := indep_integral hR hξ hi hm0 hI0
  have hk := fun k (hk : k ≤ l) => indep_integral hR hξ hi (hgm k) (hIk k hk)
  have hs : ∑ k ∈ Finset.Icc 1 l, ((kp k / k.factorial : ℝ) : ℂ) *
      ∫ ω, iteratedDeriv k (g (R ω)) (ξ ω) ∂P =
      ∫ ω, ∑ k ∈ Finset.Icc 1 l, ((kp k / k.factorial : ℝ) : ℂ) *
        ∫ ω', iteratedDeriv k (g (R ω)) (ξ ω') ∂P ∂P := by
    rw [integral_finsetSum _ fun k h => ((hk k (Finset.mem_Icc.mp h).2).1).const_mul _]
    refine Finset.sum_congr rfl fun k h => ?_
    rw [integral_const_mul, (hk k (Finset.mem_Icc.mp h).2).2]
  have hsi : Integrable (fun ω => ∑ k ∈ Finset.Icc 1 l, ((kp k / k.factorial : ℝ) : ℂ) *
      ∫ ω', iteratedDeriv k (g (R ω)) (ξ ω') ∂P) P :=
    integrable_finsetSum _ fun k h => ((hk k (Finset.mem_Icc.mp h).2).1).const_mul _
  rw [hs, e0]
  simp only
  rw [← integral_sub j0 hsi, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hM.const_mul c0) (Filter.Eventually.of_forall fun ω =>
    hexp (g (R ω)) (hg (R ω)) (M ω) (hMb ω))

end Fubini

end AnisotropicLocalLaws
