import AnisotropicLocalLaws.Fluctuation.UpsilonDerivative

/-! # Entry derivatives of the fluctuation `Υ°`

`U_deriv_one` and `U_deriv_two` compute the first two entry derivatives of a bilinear fluctuation.
`E_eq` expresses the first-derivative correction through block traces and site coordinates.
`w_deriv_le` bounds derivatives of the coefficient containing a resolvent.
The final estimates bound the correction terms by nonnegative site expressions.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-- `u ⬝ D_{μi} w = u_μ w_i + u_i w_μ`. -/
def dpair (u w : Idx p n → ℂ) (μ : n) (i : p) : ℂ :=
  u (lab2 μ) * w (lab1 i) + u (lab1 i) * w (lab2 μ)

/-- `|u_μ| + |u_i|`. -/
noncomputable def lsum (u : Idx p n → ℂ) (μ : n) (i : p) : ℝ := ‖u (lab2 μ)‖ + ‖u (lab1 i)‖

/-- The sum of the norms of the four entries between the two site indices. -/
noncomputable def nlab (M : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) : ℝ :=
  ‖M (lab2 μ) (lab2 μ)‖ + ‖M (lab2 μ) (lab1 i)‖ + (‖M (lab1 i) (lab2 μ)‖ + ‖M (lab1 i) (lab1 i)‖)

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem lsum_nonneg (u : Idx p n → ℂ) (μ : n) (i : p) : 0 ≤ lsum u μ i := by unfold lsum; positivity

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem nlab_nonneg (M : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) : 0 ≤ nlab M μ i := by
  unfold nlab; positivity

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem dpair_le_sV (u w : Idx p n → ℂ) (μ : n) (i : p) : ‖dpair u w μ i‖ ≤ sV u w μ i := by
  unfold dpair sV
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem sV_le_lsum (u w : Idx p n → ℂ) (μ : n) (i : p) : sV u w μ i ≤ lsum u μ i * lsum w μ i := by
  unfold sV lsum
  nlinarith [norm_nonneg (u (lab2 μ)), norm_nonneg (u (lab1 i)), norm_nonneg (w (lab2 μ)),
    norm_nonneg (w (lab1 i))]

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem dpair_le (u w : Idx p n → ℂ) (μ : n) (i : p) : ‖dpair u w μ i‖ ≤ lsum u μ i * lsum w μ i :=
  (dpair_le_sV u w μ i).trans (sV_le_lsum u w μ i)

theorem form_dpair (M N : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    x ⬝ᵥ ((M * Dmat μ i * N) *ᵥ y) = dpair (x ᵥ* M) (N *ᵥ y) μ i :=
  form_D M N x y μ i

/-- The row `e_a M` at the labels, for `a` a label. -/
theorem lsum_row_le (M : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) {a : Idx p n}
    (ha : a = lab2 μ ∨ a = lab1 i) : lsum ((Pi.single a 1 : Idx p n → ℂ) ᵥ* M) μ i ≤ nlab M μ i := by
  unfold lsum nlab
  rw [vecMul_single_entry, vecMul_single_entry]
  rcases ha with rfl | rfl
  · linarith [norm_nonneg (M (lab1 i) (lab2 μ)), norm_nonneg (M (lab1 i) (lab1 i))]
  · linarith [norm_nonneg (M (lab2 μ) (lab2 μ)), norm_nonneg (M (lab2 μ) (lab1 i))]

theorem lsum_col_le (M : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) {a : Idx p n}
    (ha : a = lab2 μ ∨ a = lab1 i) : lsum (M *ᵥ (Pi.single a 1 : Idx p n → ℂ)) μ i ≤ nlab M μ i := by
  unfold lsum nlab
  rw [mulVec_single_entry, mulVec_single_entry]
  rcases ha with rfl | rfl
  · linarith [norm_nonneg (M (lab2 μ) (lab1 i)), norm_nonneg (M (lab1 i) (lab1 i))]
  · linarith [norm_nonneg (M (lab2 μ) (lab2 μ)), norm_nonneg (M (lab1 i) (lab2 μ))]

/-- The sum of the two site-coordinate norms of `M D N y` is at most
`2 * nlab M * lsum (N y)`. -/
theorem lsum_MDN_le (M N : Matrix (Idx p n) (Idx p n) ℂ) (y : Idx p n → ℂ) (μ : n) (i : p) :
    lsum ((M * Dmat μ i * N) *ᵥ y) μ i ≤ 2 * (nlab M μ i * lsum (N *ᵥ y) μ i) := by
  have h : ∀ a : Idx p n, a = lab2 μ ∨ a = lab1 i →
      ‖((M * Dmat μ i * N) *ᵥ y) a‖ ≤ nlab M μ i * lsum (N *ᵥ y) μ i := by
    intro a ha
    rw [entry_left, form_dpair]
    exact (dpair_le _ _ μ i).trans (mul_le_mul_of_nonneg_right (lsum_row_le M μ i ha)
      (lsum_nonneg _ μ i))
  unfold lsum
  have h1 := h (lab2 μ) (Or.inl rfl)
  have h2 := h (lab1 i) (Or.inr rfl)
  unfold lsum at h1 h2
  linarith

theorem trace_MD (M : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) :
    ‖Matrix.trace (M * Dmat μ i)‖ ≤ nlab M μ i := by
  rw [trace_mul_single']
  unfold nlab
  refine (norm_add_le _ _).trans ?_
  linarith [norm_nonneg (M (lab2 μ) (lab2 μ)), norm_nonneg (M (lab1 i) (lab1 i))]

/-- `w_{μi} = x_μ (Jy)_i + x_i (Jy)_μ`. -/
theorem w_eq (J : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    x ⬝ᵥ ((Dmat μ i * J) *ᵥ y) = dpair x (J *ᵥ y) μ i := by
  have h := form_dpair 1 J x y μ i
  rwa [Matrix.one_mul, Matrix.vecMul_one] at h

/-- The entry derivative of order `r` of `x D J y` has norm at most
`2 r! (2β₂)^r (|x_μ| + |x_i|) (|(Jy)_μ| + |(Jy)_i|)`. -/
theorem w_deriv_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n) (i : p)
    (x y : Idx p n → ℂ) (r : ℕ) :
    ‖iteratedDeriv r (fun t => x ⬝ᵥ ((Dmat μ i * Jmat B A z (replaceRealEntry M μ i t)) *ᵥ y))
      (M μ i)‖ ≤ 2 * (r.factorial * (2 * beta2 (Jmat B A z M) μ i) ^ r *
        (lsum x μ i * lsum (Jmat B A z M *ᵥ y) μ i)) := by
  set J := Jmat B A z M
  have h := iteratedDeriv_clm_J hB hA hz M μ i (formCLM (Dmat μ i) 1 x y) r
  simp only [formCLM_apply, Matrix.mul_one] at h
  rw [h, Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, norm_smul, norm_sign_factorial,
    w_eq]
  suffices hd : ‖dpair x ((J * (Dmat μ i * J) ^ r) *ᵥ y) μ i‖ ≤
      2 * ((2 * beta2 J μ i) ^ r * (lsum x μ i * lsum (J *ᵥ y) μ i)) by
    calc (r.factorial : ℝ) * ‖dpair x ((J * (Dmat μ i * J) ^ r) *ᵥ y) μ i‖
        ≤ r.factorial * (2 * ((2 * beta2 J μ i) ^ r * (lsum x μ i * lsum (J *ᵥ y) μ i))) :=
          mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
      _ = _ := by ring
  refine (dpair_le _ _ μ i).trans ?_
  set L := Lab (Pi.single (lab1 i) 1 : Idx p n → ℂ) (Pi.single (lab1 i) 1) μ i
  have e2 : ‖(J *ᵥ y) (lab1 i)‖ ≤ lsum (J *ᵥ y) μ i := by
    unfold lsum; linarith [norm_nonneg ((J *ᵥ y) (lab2 μ))]
  have e3 : ‖(J *ᵥ y) (lab2 μ)‖ ≤ lsum (J *ᵥ y) μ i := by
    unfold lsum; linarith [norm_nonneg ((J *ᵥ y) (lab1 i))]
  have key : ∀ c : Idx p n, (c = lab1 i ∨ c = lab2 μ) →
      ‖(Pi.single c (1 : ℂ) : Idx p n → ℂ) ⬝ᵥ (J *ᵥ y)‖ ≤ lsum (J *ᵥ y) μ i := by
    rintro c (rfl | rfl)
    · rw [← entry_left]; exact e2
    · rw [← entry_left]; exact e3
  have hw : ∀ a, ‖L a ⬝ᵥ (J *ᵥ y)‖ ≤ lsum (J *ᵥ y) μ i := by
    intro a
    fin_cases a
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inr rfl)
  have hb := word_bound (beta2_le J μ i) y hw r
  have hl : lsum ((J * (Dmat μ i * J) ^ r) *ᵥ y) μ i ≤
      2 * ((2 * beta2 J μ i) ^ r * lsum (J *ᵥ y) μ i) := by
    have b3 : ‖(Pi.single (lab2 μ) (1 : ℂ) : Idx p n → ℂ) ⬝ᵥ ((J * (Dmat μ i * J) ^ r) *ᵥ y)‖ ≤
        (2 * beta2 J μ i) ^ r * lsum (J *ᵥ y) μ i := hb 3
    have b2 : ‖(Pi.single (lab1 i) (1 : ℂ) : Idx p n → ℂ) ⬝ᵥ ((J * (Dmat μ i * J) ^ r) *ᵥ y)‖ ≤
        (2 * beta2 J μ i) ^ r * lsum (J *ᵥ y) μ i := hb 2
    rw [← entry_left] at b2 b3
    have e : lsum ((J * (Dmat μ i * J) ^ r) *ᵥ y) μ i = ‖((J * (Dmat μ i * J) ^ r) *ᵥ y) (lab2 μ)‖ +
        ‖((J * (Dmat μ i * J) ^ r) *ᵥ y) (lab1 i)‖ := rfl
    rw [e]
    linarith
  calc lsum x μ i * lsum ((J * (Dmat μ i * J) ^ r) *ᵥ y) μ i
      ≤ lsum x μ i * (2 * ((2 * beta2 J μ i) ^ r * lsum (J *ᵥ y) μ i)) :=
        mul_le_mul_of_nonneg_left hl (lsum_nonneg _ μ i)
    _ = _ := by ring

theorem Gam_neg (M : Matrix (Idx p n) (Idx p n) ℂ) : Gam (-M) = -Gam M := by
  simpa using (GamL (p := p) (n := n)).map_neg M

/-- `Υ°` along the entry has derivative `K D J - Γ[J D J] J` at every point. -/
theorem Upso_hasDerivAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n)
    (i : p) (h : ℝ) :
    HasDerivAt (fun t => Upso B A z (replaceRealEntry M μ i t))
      (Kmat B A z (replaceRealEntry M μ i h) * Dmat μ i * Jmat B A z (replaceRealEntry M μ i h) -
        Gam (Jmat B A z (replaceRealEntry M μ i h) * Dmat μ i *
          Jmat B A z (replaceRealEntry M μ i h)) * Jmat B A z (replaceRealEntry M μ i h)) h := by
  have hJ := J_hasDerivAt hB hA hz M μ i h
  have hG := (GamL (p := p) (n := n)).hasFDerivAt.comp_hasDerivAt h hJ
  have h1 := ((hJ.const_mul (L0 B A z)).const_sub 1).add (hG.fun_mul hJ)
  have e : (fun t => Upso B A z (replaceRealEntry M μ i t)) = fun t =>
      1 - L0 B A z * Jmat B A z (replaceRealEntry M μ i t) +
        (GamL ∘ fun t => Jmat B A z (replaceRealEntry M μ i t)) t *
          Jmat B A z (replaceRealEntry M μ i t) := by
    funext t
    rw [Upso_J_only hB hA hz]
    rfl
  rw [e]
  refine h1.congr_deriv ?_
  simp only [Function.comp_apply, GamL_apply, map_neg, Kmat, neg_mul, mul_neg, sub_mul,
    Matrix.mul_assoc]
  abel

/-- The first entry derivative of the bilinear form of `Υ°` equals
the site pairing of `xK` and `Jy` minus the covariance correction. -/
theorem U_deriv_one (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n) (i : p)
    (x y : Idx p n → ℂ) :
    iteratedDeriv 1 (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry M μ i t) *ᵥ y)) (M μ i) =
      dpair (x ᵥ* Kmat B A z M) (Jmat B A z M *ᵥ y) μ i -
        x ⬝ᵥ ((Gam (Jmat B A z M * Dmat μ i * Jmat B A z M) * Jmat B A z M) *ᵥ y) := by
  have h := ((matrixBilinearCLM x y).hasFDerivAt.comp_hasDerivAt (M μ i)
    (Upso_hasDerivAt hB hA hz M μ i (M μ i)))
  rw [iteratedDeriv_one]
  have h' : HasDerivAt (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry M μ i t) *ᵥ y))
      (x ⬝ᵥ ((Kmat B A z M * Dmat μ i * Jmat B A z M -
        Gam (Jmat B A z M * Dmat μ i * Jmat B A z M) * Jmat B A z M) *ᵥ y)) (M μ i) := by
    simpa only [replaceRealEntry_original, Function.comp_def, matrixBilinearCLM_apply] using h
  rw [h'.deriv, Matrix.sub_mulVec, dotProduct_sub, form_dpair]

/-- The derivative along the entry, as a function of the point. -/
theorem U_deriv_fun (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n) (i : p)
    (x y : Idx p n → ℂ) :
    deriv (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry M μ i t) *ᵥ y)) = fun h =>
      x ⬝ᵥ ((Kmat B A z (replaceRealEntry M μ i h) * Dmat μ i *
        Jmat B A z (replaceRealEntry M μ i h) -
        Gam (Jmat B A z (replaceRealEntry M μ i h) * Dmat μ i *
          Jmat B A z (replaceRealEntry M μ i h)) * Jmat B A z (replaceRealEntry M μ i h)) *ᵥ y) := by
  funext h
  have h1 := ((matrixBilinearCLM x y).hasFDerivAt.comp_hasDerivAt h
    (Upso_hasDerivAt hB hA hz M μ i h))
  simpa only [Function.comp_def, matrixBilinearCLM_apply] using h1.deriv

/-- The second entry derivative is the bilinear form of
`-2 K D J D J + 2 Γ[J D J] J D J + 2 Γ[J D J D J] J`. -/
theorem U_deriv_two (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (M : Matrix n p ℝ) (μ : n) (i : p)
    (x y : Idx p n → ℂ) :
    iteratedDeriv 2 (fun t => x ⬝ᵥ (Upso B A z (replaceRealEntry M μ i t) *ᵥ y)) (M μ i) =
      x ⬝ᵥ (((-2 : ℂ) • (Kmat B A z M * Dmat μ i * Jmat B A z M * Dmat μ i * Jmat B A z M) +
        (2 : ℂ) • (Gam (Jmat B A z M * Dmat μ i * Jmat B A z M) * Jmat B A z M * Dmat μ i *
          Jmat B A z M) +
        (2 : ℂ) • (Gam (Jmat B A z M * Dmat μ i * Jmat B A z M * Dmat μ i * Jmat B A z M) *
          Jmat B A z M)) *ᵥ y) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, U_deriv_fun hB hA hz]
  have hJ := J_hasDerivAt hB hA hz M μ i (M μ i)
  have hK := K_derivative hB hA hz M μ i
  rw [replaceRealEntry_original] at hJ
  have hJDJ := (hJ.fun_mul (hasDerivAt_const (M μ i) (Dmat μ i))).fun_mul hJ
  have hG := (GamL (p := p) (n := n)).hasFDerivAt.comp_hasDerivAt (M μ i) hJDJ
  have hF := ((hK.fun_mul (hasDerivAt_const (M μ i) (Dmat μ i))).fun_mul hJ).sub (hG.fun_mul hJ)
  have hF' := (matrixBilinearCLM x y).hasFDerivAt.comp_hasDerivAt (M μ i) hF
  have key : HasDerivAt (fun h => x ⬝ᵥ ((Kmat B A z (replaceRealEntry M μ i h) * Dmat μ i *
        Jmat B A z (replaceRealEntry M μ i h) -
        Gam (Jmat B A z (replaceRealEntry M μ i h) * Dmat μ i *
          Jmat B A z (replaceRealEntry M μ i h)) * Jmat B A z (replaceRealEntry M μ i h)) *ᵥ y))
      (x ⬝ᵥ (((-2 : ℂ) • (Kmat B A z M * Dmat μ i * Jmat B A z M * Dmat μ i * Jmat B A z M) +
        (2 : ℂ) • (Gam (Jmat B A z M * Dmat μ i * Jmat B A z M) * Jmat B A z M * Dmat μ i *
          Jmat B A z M) +
        (2 : ℂ) • (Gam (Jmat B A z M * Dmat μ i * Jmat B A z M * Dmat μ i * Jmat B A z M) *
          Jmat B A z M)) *ᵥ y)) (M μ i) := by
    convert hF' using 1
    · funext h
      simp only [Function.comp_apply, Pi.sub_apply, matrixBilinearCLM_apply, GamL_apply]
    · rw [matrixBilinearCLM_apply]
      congr 2
      simp only [Function.comp_apply, replaceRealEntry_original, GamL_apply, Gam_add,
        Gam_neg, Kmat, neg_mul, mul_neg, sub_mul, add_mul, Matrix.mul_assoc, smul_sub,
        neg_smul, two_smul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      abel
  exact key.deriv

/-- For symmetric `J`, the covariance correction is the normalized sum
of two trace terms and two site pairings. -/
theorem E_eq (J : Matrix (Idx p n) (Idx p n) ℂ) (hJ : Jᵀ = J) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    x ⬝ᵥ ((Gam (J * Dmat μ i * J) * J) *ᵥ y) = ninv n *
      (Matrix.trace (J * P2 * J * Dmat μ i) * x ⬝ᵥ ((P1 * J) *ᵥ y) +
        Matrix.trace (J * P1 * J * Dmat μ i) * x ⬝ᵥ ((P2 * J) *ᵥ y) +
        dpair (x ᵥ* (P1 * J)) ((J * P2 * J) *ᵥ y) μ i +
        dpair (x ᵥ* (P2 * J)) ((J * P1 * J) *ᵥ y) μ i) := by
  have hT : (J * Dmat μ i * J)ᵀ = J * Dmat μ i * J := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ, D_symm, Matrix.mul_assoc]
  have t2 : Matrix.trace (P2 * (J * Dmat μ i * J)) = Matrix.trace (J * P2 * J * Dmat μ i) := by
    rw [show P2 * (J * Dmat μ i * J) = (P2 * J * Dmat μ i) * J by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t1 : Matrix.trace (P1 * (J * Dmat μ i * J)) = Matrix.trace (J * P1 * J * Dmat μ i) := by
    rw [show P1 * (J * Dmat μ i * J) = (P1 * J * Dmat μ i) * J by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have f1 : x ⬝ᵥ ((P1 * (J * Dmat μ i * J) * P2 * J) *ᵥ y) =
      dpair (x ᵥ* (P1 * J)) ((J * P2 * J) *ᵥ y) μ i := by
    rw [← form_dpair]; simp only [Matrix.mul_assoc]
  have f2 : x ⬝ᵥ ((P2 * (J * Dmat μ i * J) * P1 * J) *ᵥ y) =
      dpair (x ᵥ* (P2 * J)) ((J * P1 * J) *ᵥ y) μ i := by
    rw [← form_dpair]; simp only [Matrix.mul_assoc]
  rw [Gam_eq_proj, hT, t1, t2]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [f1, f2]

/-- The term `x Γ[J D J] J D J y` expressed through block traces
and pairings at the two site indices. -/
theorem G1_eq (J : Matrix (Idx p n) (Idx p n) ℂ) (hJ : Jᵀ = J) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    x ⬝ᵥ ((Gam (J * Dmat μ i * J) * J * Dmat μ i * J) *ᵥ y) = ninv n *
      (Matrix.trace (J * P2 * J * Dmat μ i) * dpair (x ᵥ* (P1 * J)) (J *ᵥ y) μ i +
        Matrix.trace (J * P1 * J * Dmat μ i) * dpair (x ᵥ* (P2 * J)) (J *ᵥ y) μ i +
        dpair (x ᵥ* (P1 * J)) ((J * P2 * J * Dmat μ i * J) *ᵥ y) μ i +
        dpair (x ᵥ* (P2 * J)) ((J * P1 * J * Dmat μ i * J) *ᵥ y) μ i) := by
  have hT : (J * Dmat μ i * J)ᵀ = J * Dmat μ i * J := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ, D_symm, Matrix.mul_assoc]
  have t2 : Matrix.trace (P2 * (J * Dmat μ i * J)) = Matrix.trace (J * P2 * J * Dmat μ i) := by
    rw [show P2 * (J * Dmat μ i * J) = (P2 * J * Dmat μ i) * J by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t1 : Matrix.trace (P1 * (J * Dmat μ i * J)) = Matrix.trace (J * P1 * J * Dmat μ i) := by
    rw [show P1 * (J * Dmat μ i * J) = (P1 * J * Dmat μ i) * J by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have a1 : x ⬝ᵥ ((P1 * J * Dmat μ i * J) *ᵥ y) = dpair (x ᵥ* (P1 * J)) (J *ᵥ y) μ i :=
    form_dpair _ _ _ _ μ i
  have a2 : x ⬝ᵥ ((P2 * J * Dmat μ i * J) *ᵥ y) = dpair (x ᵥ* (P2 * J)) (J *ᵥ y) μ i :=
    form_dpair _ _ _ _ μ i
  have f1 : x ⬝ᵥ ((P1 * (J * Dmat μ i * J) * P2 * J * Dmat μ i * J) *ᵥ y) =
      dpair (x ᵥ* (P1 * J)) ((J * P2 * J * Dmat μ i * J) *ᵥ y) μ i := by
    rw [← form_dpair]; simp only [Matrix.mul_assoc]
  have f2 : x ⬝ᵥ ((P2 * (J * Dmat μ i * J) * P1 * J * Dmat μ i * J) *ᵥ y) =
      dpair (x ᵥ* (P2 * J)) ((J * P1 * J * Dmat μ i * J) *ᵥ y) μ i := by
    rw [← form_dpair]; simp only [Matrix.mul_assoc]
  rw [Gam_eq_proj, hT, t1, t2]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, Matrix.mul_assoc] at *
  rw [a1, a2, f1, f2]

theorem G2_eq (J : Matrix (Idx p n) (Idx p n) ℂ) (hJ : Jᵀ = J) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    x ⬝ᵥ ((Gam (J * Dmat μ i * J * Dmat μ i * J) * J) *ᵥ y) = ninv n *
      (Matrix.trace (J * P2 * J * Dmat μ i * J * Dmat μ i) * x ⬝ᵥ ((P1 * J) *ᵥ y) +
        Matrix.trace (J * P1 * J * Dmat μ i * J * Dmat μ i) * x ⬝ᵥ ((P2 * J) *ᵥ y) +
        dpair (x ᵥ* (P1 * J)) ((J * Dmat μ i * J * P2 * J) *ᵥ y) μ i +
        dpair (x ᵥ* (P2 * J)) ((J * Dmat μ i * J * P1 * J) *ᵥ y) μ i) := by
  have hT : (J * Dmat μ i * J * Dmat μ i * J)ᵀ = J * Dmat μ i * J * Dmat μ i * J := by
    simp only [Matrix.transpose_mul, hJ, D_symm, Matrix.mul_assoc]
  have t2 : Matrix.trace (P2 * (J * Dmat μ i * J * Dmat μ i * J)) =
      Matrix.trace (J * P2 * J * Dmat μ i * J * Dmat μ i) := by
    rw [show P2 * (J * Dmat μ i * J * Dmat μ i * J) = (P2 * J * Dmat μ i * J * Dmat μ i) * J by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have t1 : Matrix.trace (P1 * (J * Dmat μ i * J * Dmat μ i * J)) =
      Matrix.trace (J * P1 * J * Dmat μ i * J * Dmat μ i) := by
    rw [show P1 * (J * Dmat μ i * J * Dmat μ i * J) = (P1 * J * Dmat μ i * J * Dmat μ i) * J by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have f1 : x ⬝ᵥ ((P1 * (J * Dmat μ i * J * Dmat μ i * J) * P2 * J) *ᵥ y) =
      dpair (x ᵥ* (P1 * J)) ((J * Dmat μ i * J * P2 * J) *ᵥ y) μ i := by
    rw [← form_dpair]; simp only [Matrix.mul_assoc]
  have f2 : x ⬝ᵥ ((P2 * (J * Dmat μ i * J * Dmat μ i * J) * P1 * J) *ᵥ y) =
      dpair (x ᵥ* (P2 * J)) ((J * Dmat μ i * J * P1 * J) *ᵥ y) μ i := by
    rw [← form_dpair]; simp only [Matrix.mul_assoc]
  rw [Gam_eq_proj, hT, t1, t2]
  simp only [Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [f1, f2]

/-! ### The deterministic bounds -/

variable (J : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p)

/-- The bound on `𝓔`. -/
noncomputable def Ebd : ℝ := ‖ninv n‖ * (nlab (J * P2 * J) μ i * ‖x ⬝ᵥ ((P1 * J) *ᵥ y)‖ +
  nlab (J * P1 * J) μ i * ‖x ⬝ᵥ ((P2 * J) *ᵥ y)‖ +
  lsum (x ᵥ* (P1 * J)) μ i * lsum ((J * P2 * J) *ᵥ y) μ i +
  lsum (x ᵥ* (P2 * J)) μ i * lsum ((J * P1 * J) *ᵥ y) μ i)

theorem E_le (hJ : Jᵀ = J) : ‖x ⬝ᵥ ((Gam (J * Dmat μ i * J) * J) *ᵥ y)‖ ≤ Ebd J x y μ i := by
  rw [E_eq J hJ, norm_mul, Ebd]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (dpair_le _ _ μ i))) (dpair_le _ _ μ i))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (trace_MD _ μ i) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (trace_MD _ μ i) (norm_nonneg _)

/-- The bound on the two `Γ` terms of the second derivative. -/
noncomputable def Rbd : ℝ := 2 * ‖ninv n‖ *
  ((nlab (J * P2 * J) μ i * (lsum (x ᵥ* (P1 * J)) μ i * lsum (J *ᵥ y) μ i) +
    nlab (J * P1 * J) μ i * (lsum (x ᵥ* (P2 * J)) μ i * lsum (J *ᵥ y) μ i) +
    lsum (x ᵥ* (P1 * J)) μ i * (2 * (nlab (J * P2 * J) μ i * lsum (J *ᵥ y) μ i)) +
    lsum (x ᵥ* (P2 * J)) μ i * (2 * (nlab (J * P1 * J) μ i * lsum (J *ᵥ y) μ i))) +
  (2 * (nlab (J * P2 * J) μ i * nlab J μ i) * ‖x ⬝ᵥ ((P1 * J) *ᵥ y)‖ +
    2 * (nlab (J * P1 * J) μ i * nlab J μ i) * ‖x ⬝ᵥ ((P2 * J) *ᵥ y)‖ +
    lsum (x ᵥ* (P1 * J)) μ i * (2 * (nlab J μ i * lsum ((J * P2 * J) *ᵥ y) μ i)) +
    lsum (x ᵥ* (P2 * J)) μ i * (2 * (nlab J μ i * lsum ((J * P1 * J) *ᵥ y) μ i))))

theorem nlab_MDN_le (M N : Matrix (Idx p n) (Idx p n) ℂ) :
    ‖Matrix.trace (M * Dmat μ i * N * Dmat μ i)‖ ≤ 2 * (nlab M μ i * nlab N μ i) := by
  rw [trace_mul_single']
  have h : ∀ a c : Idx p n, (a = lab2 μ ∨ a = lab1 i) → (c = lab2 μ ∨ c = lab1 i) →
      ‖(M * Dmat μ i * N) a c‖ ≤ nlab M μ i * nlab N μ i := by
    intro a c ha hc
    rw [entry_form (M * Dmat μ i * N) a c, form_dpair]
    exact (dpair_le _ _ μ i).trans (mul_le_mul (lsum_row_le M μ i ha) (lsum_col_le N μ i hc)
      (lsum_nonneg _ μ i) (nlab_nonneg M μ i))
  refine (norm_add_le _ _).trans ?_
  linarith [h (lab1 i) (lab2 μ) (Or.inr rfl) (Or.inl rfl), h (lab2 μ) (lab1 i) (Or.inl rfl) (Or.inr rfl)]

theorem Gam_terms_le (hJ : Jᵀ = J) :
    ‖(2 : ℂ) * x ⬝ᵥ ((Gam (J * Dmat μ i * J) * J * Dmat μ i * J) *ᵥ y) +
      (2 : ℂ) * x ⬝ᵥ ((Gam (J * Dmat μ i * J * Dmat μ i * J) * J) *ᵥ y)‖ ≤ Rbd J x y μ i := by
  rw [G1_eq J hJ, G2_eq J hJ]
  have e3 : J * Dmat μ i * J * P2 * J = J * Dmat μ i * (J * P2 * J) := by
    simp only [Matrix.mul_assoc]
  have e4 : J * Dmat μ i * J * P1 * J = J * Dmat μ i * (J * P1 * J) := by
    simp only [Matrix.mul_assoc]
  rw [e3, e4]
  have X1 : ‖Matrix.trace (J * P2 * J * Dmat μ i) * dpair (x ᵥ* (P1 * J)) (J *ᵥ y) μ i +
      Matrix.trace (J * P1 * J * Dmat μ i) * dpair (x ᵥ* (P2 * J)) (J *ᵥ y) μ i +
      dpair (x ᵥ* (P1 * J)) ((J * P2 * J * Dmat μ i * J) *ᵥ y) μ i +
      dpair (x ᵥ* (P2 * J)) ((J * P1 * J * Dmat μ i * J) *ᵥ y) μ i‖ ≤
      nlab (J * P2 * J) μ i * (lsum (x ᵥ* (P1 * J)) μ i * lsum (J *ᵥ y) μ i) +
      nlab (J * P1 * J) μ i * (lsum (x ᵥ* (P2 * J)) μ i * lsum (J *ᵥ y) μ i) +
      lsum (x ᵥ* (P1 * J)) μ i * (2 * (nlab (J * P2 * J) μ i * lsum (J *ᵥ y) μ i)) +
      lsum (x ᵥ* (P2 * J)) μ i * (2 * (nlab (J * P1 * J) μ i * lsum (J *ᵥ y) μ i)) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul (trace_MD _ μ i) (dpair_le _ _ μ i) (norm_nonneg _) (nlab_nonneg _ μ i)
    · rw [norm_mul]
      exact mul_le_mul (trace_MD _ μ i) (dpair_le _ _ μ i) (norm_nonneg _) (nlab_nonneg _ μ i)
    · exact (dpair_le _ _ μ i).trans (mul_le_mul_of_nonneg_left (lsum_MDN_le _ _ y μ i)
        (lsum_nonneg _ μ i))
    · exact (dpair_le _ _ μ i).trans (mul_le_mul_of_nonneg_left (lsum_MDN_le _ _ y μ i)
        (lsum_nonneg _ μ i))
  have X2 : ‖Matrix.trace (J * P2 * J * Dmat μ i * J * Dmat μ i) * x ⬝ᵥ ((P1 * J) *ᵥ y) +
      Matrix.trace (J * P1 * J * Dmat μ i * J * Dmat μ i) * x ⬝ᵥ ((P2 * J) *ᵥ y) +
      dpair (x ᵥ* (P1 * J)) ((J * Dmat μ i * (J * P2 * J)) *ᵥ y) μ i +
      dpair (x ᵥ* (P2 * J)) ((J * Dmat μ i * (J * P1 * J)) *ᵥ y) μ i‖ ≤
      2 * (nlab (J * P2 * J) μ i * nlab J μ i) * ‖x ⬝ᵥ ((P1 * J) *ᵥ y)‖ +
      2 * (nlab (J * P1 * J) μ i * nlab J μ i) * ‖x ⬝ᵥ ((P2 * J) *ᵥ y)‖ +
      lsum (x ᵥ* (P1 * J)) μ i * (2 * (nlab J μ i * lsum ((J * P2 * J) *ᵥ y) μ i)) +
      lsum (x ᵥ* (P2 * J)) μ i * (2 * (nlab J μ i * lsum ((J * P1 * J) *ᵥ y) μ i)) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (nlab_MDN_le μ i _ _) (norm_nonneg _)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (nlab_MDN_le μ i _ _) (norm_nonneg _)
    · exact (dpair_le _ _ μ i).trans (mul_le_mul_of_nonneg_left (lsum_MDN_le _ _ y μ i)
        (lsum_nonneg _ μ i))
    · exact (dpair_le _ _ μ i).trans (mul_le_mul_of_nonneg_left (lsum_MDN_le _ _ y μ i)
        (lsum_nonneg _ μ i))
  rw [Rbd]
  have hn := norm_nonneg (ninv n)
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h2]
  nlinarith [mul_le_mul_of_nonneg_left X1 hn, mul_le_mul_of_nonneg_left X2 hn]

end Det

end AnisotropicLocalLaws
