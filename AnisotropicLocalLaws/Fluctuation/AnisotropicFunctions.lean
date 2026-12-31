import AnisotropicLocalLaws.Fluctuation.AveragedCentered
import AnisotropicLocalLaws.Fluctuation.SignedMomentRecursion

/-! # Functions in the anisotropic moment argument

`Upso_J_only` and `Upso_expansion` express the fluctuation `Υ°` through the resolvent.
`U_decomp` gives its sitewise decomposition for random entries.
`U_cancel` identifies the normalized derivative sum with the negative covariance term.
The growth and smoothness results control entry replacements of these functions.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### One matrix size -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {x y : Idx p n → ℂ}

/-- The fluctuation satisfies `Υ° = I - L₀ J + Γ[J] J`. -/
theorem Upso_J_only (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    Upso B A z Z = 1 - L0 B A z * Jmat B A z Z + Gam (Jmat B A z Z) * Jmat B A z Z := by
  rw [Upso, X_mul_J hB hA hz]

/-- `Υ° = ∑ z_{μi} D_{μi} J + Γ[J] J`. -/
theorem Upso_expansion (Z : Matrix n p ℝ) :
    Upso B A z Z = ∑ μ : n, ∑ i : p, (Z μ i : ℂ) • (Dmat μ i * Jmat B A z Z) +
      Gam (Jmat B A z Z) * Jmat B A z Z := by
  rw [Upso, Xmat_eq_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul]

theorem norm_L0_mul_le {q : ℝ} (hq : ‖(L0 B A z : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ q) :
    ∀ M : Matrix (Idx p n) (Idx p n) ℂ,
      ‖(ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) (L0 B A z)) M‖ ≤ q * ‖M‖ :=
  fun _ => (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

variable {b j : ℝ} {μ : n} {i : p}

/-- `w_{μi}` along the entry `(μ, i)`. -/
theorem growth_wline (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (hb1 : 1 ≤ b)
    (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j) (hj : ‖Jmat B A z Z‖ ≤ j)
    (hx : vectorEnergy x ≤ 1) (hy : vectorEnergy y ≤ 1) :
    Growth (fun t => x ⬝ᵥ ((Dmat μ i * Jmat B A z (replaceRealEntry Z μ i t)) *ᵥ y)) (Z μ i) b
      (j ^ 2) cJ := by
  have hJ := growth_J hB hA hz Z μ i hb1 hb hj1 hj
  have h := (hJ.clm (ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) (Dmat μ i))
    (R := 1) (fun M => (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (norm_Dmat_le μ i) (norm_nonneg _))) zero_le_one).clm
    (matrixBilinearCLM x y) (norm_form_le hx hy) zero_le_one
  have e : (1 : ℝ) * (1 * j ^ 2) = j ^ 2 := by ring
  rw [e] at h
  exact h

/-- The constants of `Υ°_{xy}`. -/
def cU : ℕ → ℝ := fun k => (1 + cJ k) + cmul cJ cJ k

theorem cU_nonneg (k : ℕ) : 0 ≤ cU k := by
  unfold cU
  have := cJ_nonneg k
  have := cmul_nonneg cJ_nonneg cJ_nonneg k
  linarith

/-- `Υ°_{xy}` along the entry `(μ, i)`; `q` bounds `|p|`, `‖L₀‖` and `1`. -/
theorem growth_Uline (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (hb1 : 1 ≤ b)
    (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j) (hj : ‖Jmat B A z Z‖ ≤ j)
    (hx : vectorEnergy x ≤ 1) (hy : vectorEnergy y ≤ 1)
    {q : ℝ} (hq1 : 1 ≤ q) (hqp : (Fintype.card p : ℝ) ≤ q)
    (hqL : ‖(L0 B A z : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ q) :
    Growth (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry Z μ i t) *ᵥ y)) (Z μ i) b
      (j ^ 4 * q) cU := by
  have hJ := growth_J hB hA hz Z μ i hb1 hb hj1 hj
  have hb0 : 0 ≤ b := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hGam : Growth (fun t => Gam (Jmat B A z (replaceRealEntry Z μ i t))) (Z μ i) b
      (Fintype.card p * j ^ 2) cJ :=
    hJ.clm GamL (fun v => norm_Gam_le v) (Nat.cast_nonneg _)
  have hN : 0 ≤ j ^ 4 * q := by positivity
  have h1N : (1 : ℝ) ≤ j ^ 4 * q := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hj1) hq1
  have u1 : Growth (fun _ => (1 : Matrix (Idx p n) (Idx p n) ℂ)) (Z μ i) b (j ^ 4 * q)
      fun _ => 1 := Growth.const 1 hb1 (norm_one_le.trans h1N)
  have u2 := ((hJ.clm (ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) (L0 B A z))
    (norm_L0_mul_le hqL) hq0).neg).mono hb0 cJ_nonneg (by
      calc q * j ^ 2 ≤ q * j ^ 4 := mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hj1 (by norm_num)) hq0
        _ = _ := by ring) (fun _ => le_rfl) hN
  have u3 := (hGam.mul hJ).mono hb0 (cmul_nonneg cJ_nonneg cJ_nonneg) (by
      calc (Fintype.card p : ℝ) * j ^ 2 * j ^ 2 = j ^ 4 * Fintype.card p := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hqp (by positivity)) (fun _ => le_rfl) hN
  have h := ((u1.add u2).add u3).clm (matrixBilinearCLM x y) (norm_form_le hx hy) zero_le_one
  have e : (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry Z μ i t) *ᵥ y)) = fun t =>
      matrixBilinearCLM x y (1 + -((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ)
        (L0 B A z)) (Jmat B A z (replaceRealEntry Z μ i t))) +
          Gam (Jmat B A z (replaceRealEntry Z μ i t)) * Jmat B A z (replaceRealEntry Z μ i t)) := by
    funext t
    rw [Upso_J_only hB hA hz, matrixBilinearCLM_apply, ContinuousLinearMap.mul_apply', sub_eq_add_neg]
  rw [e]
  rw [one_mul] at h
  exact h

theorem w_contDiff_matrix (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (x y : Idx p n → ℂ) (μ : n)
    (i : p) : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞))
      fun M : Matrix n p ℝ => x ⬝ᵥ ((Dmat μ i * Jmat B A z M) *ᵥ y) := by
  have hJ := J_contDiff_matrix (n := n) (p := p) hB hA hz
  exact (matrixBilinearCLM x y).contDiff.comp
    ((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) (Dmat μ i)).contDiff.comp hJ)

theorem U_contDiff_matrix (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (x y : Idx p n → ℂ) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) fun M : Matrix n p ℝ => x ⬝ᵥ (Upso B A z M *ᵥ y) := by
  have hJ := J_contDiff_matrix (n := n) (p := p) hB hA hz
  have hG := (GamL (p := p) (n := n)).contDiff.comp hJ
  have h := (matrixBilinearCLM x y).contDiff.comp
    (((contDiff_const (c := (1 : Matrix (Idx p n) (Idx p n) ℂ))).sub
    ((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) (L0 B A z)).contDiff.comp hJ)).add
      (hG.mul hJ))
  have e : (fun M : Matrix n p ℝ => x ⬝ᵥ (Upso B A z M *ᵥ y)) = (matrixBilinearCLM x y) ∘
      fun M => (1 : Matrix (Idx p n) (Idx p n) ℂ) -
        ((ContinuousLinearMap.mul ℝ (Matrix (Idx p n) (Idx p n) ℂ) (L0 B A z)) ∘ Jmat B A z) M +
          (GamL ∘ Jmat B A z) M * Jmat B A z M := by
    funext M
    simp only [Function.comp_apply, matrixBilinearCLM_apply, ContinuousLinearMap.mul_apply',
      GamL_apply]
    rw [Upso_J_only hB hA hz]
  rw [e]
  exact h

end Det

/-! ### The random matrix -/

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- The index of the anisotropic bound: the spectral parameter and two vectors in the unit ball. -/
abbrev Ux (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × (Ball p n × Ball p n)

section Defs
variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (z : ∀ n, U n → ℂ)

/-- `w_{μi} = (D_{μi} J)_{xy}` as a function of the matrix. -/
noncomputable def HAU (n : ℕ) (v : Ux U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  v.2.1.1 ⬝ᵥ ((Dmat s.1 s.2 * Jmat (B n) (A n) (z n v.1) M) *ᵥ v.2.2.1)

/-- `Υ°_{xy}` as a function of the matrix. -/
noncomputable def HYU (n : ℕ) (v : Ux U p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) : ℂ :=
  v.2.1.1 ⬝ᵥ (Upso (B n) (A n) (z n v.1) M *ᵥ v.2.2.1)

noncomputable def HEU (e n : ℕ) (v : Ux U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ) :
    ℂ :=
  HAU B A z n v s M * Wpow e (HYU B A z n v M)

variable (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)

/-- `w_{μi}` along the entry. -/
noncomputable def aU (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  HAU B A z n v s (replaceRealEntry (Z n ω) s.1 s.2 r)

/-- `Υ°_{xy}` along the entry. -/
noncomputable def yU (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  HYU B A z n v (replaceRealEntry (Z n ω) s.1 s.2 r)

/-- `Υ°_{xy}`. -/
noncomputable def Uv (n : ℕ) (v : Ux U p n) (ω : Ω n) : ℂ := HYU B A z n v (Z n ω)

/-- `(Γ[J] J)_{xy}`. -/
noncomputable def GU (n : ℕ) (v : Ux U p n) (ω : Ω n) : ℂ :=
  v.2.1.1 ⬝ᵥ ((Gam (Jmat (B n) (A n) (z n v.1) (Z n ω)) * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
    v.2.2.1)

end Defs

omit [∀ n, MeasurableSpace (Ω n)] in
/-- The bilinear form of `Υ°` equals the sum of entries times
their anisotropic coefficients, plus the bilinear covariance term. -/
theorem U_decomp (n : ℕ) (v : Ux U p n) (ω : Ω n) :
    Uv B A z Z n v ω = ∑ s : Sx p n, (Z n ω s.1 s.2 : ℂ) * aU B A z Z n v s ω (Z n ω s.1 s.2) +
      GU B A z Z n v ω := by
  unfold Uv HYU GU aU HAU
  rw [Upso_expansion, Matrix.add_mulVec, dotProduct_add, Fintype.sum_prod_type]
  congr 1
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [replaceRealEntry_original, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The normalized sum of the coefficient derivatives at the current
entry values equals the negative bilinear covariance term. -/
theorem U_cancel (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (ω : Ω n) :
    ∑ s : Sx p n, (((n : ℝ)⁻¹ : ℝ) : ℂ) * deriv (aU B A z Z n v s ω) (Z n ω s.1 s.2) =
      -GU B A z Z n v ω := by
  have hB := S.symm_B n
  have hA := S.symm_A n
  have hz := S.im_z n v.1
  have ha := cancellation_a hB hA hz (Z n ω)
  have hn : (((n : ℝ)⁻¹ : ℝ) : ℂ) = ninv (Fin n) := by rw [ninv, Fintype.card_fin]; push_cast; rfl
  have hd : ∀ s : Sx p n, deriv (aU B A z Z n v s ω) (Z n ω s.1 s.2) =
      v.2.1.1 ⬝ᵥ (deriv (fun t => Dmat s.1 s.2 * Jmat (B n) (A n) (z n v.1)
        (replaceRealEntry (Z n ω) s.1 s.2 t)) (Z n ω s.1 s.2) *ᵥ v.2.2.1) := by
    intro s
    have hM : ∀ k : ℕ, ContDiff ℝ k (fun t => Dmat s.1 s.2 * Jmat (B n) (A n) (z n v.1)
        (replaceRealEntry (Z n ω) s.1 s.2 t)) := fun k =>
      contDiff_const.mul (J_contDiff hB hA hz (Z n ω) s.1 s.2 k)
    have h1 := form_iteratedDeriv hM v.2.1.1 v.2.2.1 1 (Z n ω s.1 s.2)
    rw [iteratedDeriv_one, iteratedDeriv_one] at h1
    exact h1
  simp only [hd, hn]
  have h2 := congrArg (fun M => v.2.1.1 ⬝ᵥ (M *ᵥ v.2.2.1)) ha
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum,
    Matrix.neg_mulVec, dotProduct_neg] at h2
  rw [← mul_sum, Fintype.sum_prod_type, h2, GU]

omit [∀ n, MeasurableSpace (Ω n)] in
theorem U_at_entry (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) :
    yU B A z Z n v s ω (Z n ω s.1 s.2) = Uv B A z Z n v ω := by
  simp only [yU, Uv, replaceRealEntry_original]

theorem HAU_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (s : Sx p n) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HAU B A z n v s) :=
  w_contDiff_matrix (S.symm_B n) (S.symm_A n) (S.im_z n v.1) _ _ s.1 s.2

theorem HYU_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) :
    ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HYU B A z n v) :=
  U_contDiff_matrix (S.symm_B n) (S.symm_A n) (S.im_z n v.1) _ _

theorem HEU_contDiff (S : Standing μ p B A Z z PiD im_m φ K) (e n : ℕ) (v : Ux U p n)
    (s : Sx p n) : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞)) (HEU B A z e n v s) :=
  Wpow_contDiff_matrix (HAU_contDiff S n v s) (HYU_contDiff S n v) e

/-! ### Growth under entry replacement -/

/-- The coefficient and fluctuation have entry-replacement growth
with exponents `12` and `26`; their moment product has exponent `12 + 26(2e - 1)`. -/
theorem QAss.growth_U (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    FamGrowth B A (fun n (v : Ux U p n) => z n v.1) (HAU B A z) cJ 12 ∧
    FamGrowth B A (fun n (v : Ux U p n) => z n v.1) (fun n v _ => HYU B A z n v) cU 26 ∧
    ∀ e : ℕ, 1 ≤ e → FamGrowth B A (fun n (v : Ux U p n) => z n v.1) (HEU B A z e)
      (cWp cJ cU e) (12 + 26 * (2 * e - 1)) := by
  have S := H.std
  have hK := S.one_le
  have key : ∀ᶠ n : ℕ in atTop, ∀ (v : Ux U p n) (s : Sx p n) (M : Matrix (Fin n) (Fin (p n)) ℝ),
      (∀ a b, |M a b| ≤ 1) → ∀ b : ℝ, 1 ≤ b →
      beta2 (Jmat (B n) (A n) (z n v.1) M) s.1 s.2 ≤ b →
      Growth (fun r => HAU B A z n v s (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
        ((n : ℝ) ^ 12) cJ ∧
      Growth (fun r => HYU B A z n v (replaceRealEntry M s.1 s.2 r)) (M s.1 s.2) b
        ((n : ℝ) ^ 26) cU := by
    filter_upwards [H.norm_J, eventually_ge_atTop (Nat.ceil (max (K + 2) KL)),
      eventually_one_le_natCast] with n hJ hcn hn v s M hM b hb1 hb
    have hcn' : max (K + 2) KL ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hcn)
    have hK2 : K + 2 ≤ n := (le_max_left _ _).trans hcn'
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
    have hj1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn
    constructor
    · have h := growth_wline (S.symm_B n) (S.symm_A n) (S.im_z n v.1) M hb1 hb hj1
        (hJ v.1 M hM) v.2.1.2 v.2.2.2
      refine h.mono (by linarith) cJ_nonneg (le_of_eq (by ring)) (fun _ => le_rfl) (by positivity)
    · have hq1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn
      have h := growth_Uline (S.symm_B n) (S.symm_A n) (S.im_z n v.1) M hb1 hb hj1
        (hJ v.1 M hM) v.2.1.2 v.2.2.2 hq1
        (by
          rw [Fintype.card_fin, sq]
          exact (S.aspect n).trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le))
        ((H.norm_L0 n v.1).trans (((le_max_right _ _).trans hcn').trans (le_self_pow₀ hn two_ne_zero)))
      refine h.mono (by linarith) cU_nonneg (le_of_eq (by ring)) (fun _ => le_rfl) (by positivity)
  refine ⟨?_, ?_, fun e he => ?_⟩
  · filter_upwards [key] with n h v s M hM b hb1 hb using (h v s M hM b hb1 hb).1
  · filter_upwards [key] with n h v s M hM b hb1 hb using (h v s M hM b hb1 hb).2
  · filter_upwards [key] with n h v s M hM b hb1 hb
    have g := (h v s M hM b hb1 hb).1.Wpow' (h v s M hM b hb1 hb).2 hb1 he
    have e1 : (n : ℝ) ^ 12 * ((n : ℝ) ^ 26) ^ (2 * e - 1) = (n : ℝ) ^ (12 + 26 * (2 * e - 1)) := by
      rw [pow_add, pow_mul]
    rw [e1] at g
    exact g

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The environment of the remainder for the index `(u, x, y)`. -/
theorem QAss.lineEnvU (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    LineEnv μ p B A Z (fun n (v : Ux U p n) => z n v.1) (fun n v => 1 + φ n v.1) χ C4 cχ where
  ent := H.ent
  symm_B := H.std.symm_B
  symm_A := H.std.symm_A
  im_z n v := H.std.im_z n v.1
  one_le_w n v := by linarith [H.std.phi_nonneg n v.1]
  small := by filter_upwards [H.small] with n h v using h v.1
  beta := H.beta2_dom.comap (V := fun n => Ux U p n × Sx p n) fun n u => (u.1.1, u.2)
  card := card_sites H.std
  norm_J := by filter_upwards [H.norm_J] with n h v M hM using h v.1 M hM

end Fam

end AnisotropicLocalLaws
