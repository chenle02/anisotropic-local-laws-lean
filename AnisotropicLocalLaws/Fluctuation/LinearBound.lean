import AnisotropicLocalLaws.Resolvent.ModelBounds

/-! # Derivative bounds for quadratic fluctuations

`qf_hasDerivAt` expresses an entry derivative through resolvent and fluctuation products.
`qf_succ_bound` gives a recursive derivative bound.
`Standing.Q_zero` bounds the undifferentiated bilinear fluctuation using product estimates.
`Q_bounds_i` extends the bound to every fixed derivative order at scale `(1 + φ)^(l + 1) rho2`.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

omit [Fintype p] [Fintype n] in
theorem replace_replace (Z : Matrix n p ℝ) (μ : n) (i : p) (t s : ℝ) :
    replaceRealEntry (replaceRealEntry Z μ i t) μ i s = replaceRealEntry Z μ i s := by
  ext a b
  by_cases h : μ = a ∧ i = b
  · obtain ⟨rfl, rfl⟩ := h
    rw [replaceRealEntry_at, replaceRealEntry_at]
  · have h' : a ≠ μ ∨ b ≠ i := by
      by_contra hc
      push Not at hc
      exact h ⟨hc.1.symm, hc.2.symm⟩
    rw [replaceRealEntry_other _ _ _ _ _ _ h', replaceRealEntry_other _ _ _ _ _ _ h',
      replaceRealEntry_other _ _ _ _ _ _ h']

/-- `Q` between labels, along the entry `(μ, i)`. -/
noncomputable def qf (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (a b : Fin 4) (t : ℝ) : ℂ :=
  Lab x y μ i a ⬝ᵥ (Qmat B A z F (replaceRealEntry Z μ i t) *ᵥ Lab x y μ i b)

/-- `J` between labels, along the entry `(μ, i)`. -/
noncomputable def jf (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Matrix n p ℝ)
    (x y : Idx p n → ℂ) (μ : n) (i : p) (a b : Fin 4) (t : ℝ) : ℂ :=
  Lab x y μ i a ⬝ᵥ (Jmat B A z (replaceRealEntry Z μ i t) *ᵥ Lab x y μ i b)

/-- `R` between labels, along the entry `(μ, i)`. -/
noncomputable def rf (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (a b : Fin 4) (t : ℝ) : ℂ :=
  Lab x y μ i a ⬝ᵥ (Rmat B A z F (replaceRealEntry Z μ i t) μ i *ᵥ Lab x y μ i b)

/-- At every entry-replacement value, the derivative of the quadratic
fluctuation form is the negative sum of four resolvent–fluctuation products
plus the remainder form. -/
theorem qf_hasDerivAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (a b : Fin 4) (t : ℝ) :
    HasDerivAt (qf B A z F Z x y μ i a b)
      (-(jf B A z Z x y μ i a 3 t * qf B A z F Z x y μ i 2 b t) -
        jf B A z Z x y μ i a 2 t * qf B A z F Z x y μ i 3 b t -
        qf B A z F Z x y μ i a 3 t * jf B A z Z x y μ i 2 b t -
        qf B A z F Z x y μ i a 2 t * jf B A z Z x y μ i 3 b t + rf B A z F Z x y μ i a b t) t := by
  have h := Q_derivative_form F hB hA hz (replaceRealEntry Z μ i t) μ i (Lab x y μ i a)
    (Lab x y μ i b)
  rw [replaceRealEntry_at] at h
  simp only [replace_replace] at h
  rw [entry_right, entry_right, entry_right, entry_right, entry_left _ (Lab x y μ i b),
    entry_left _ (Lab x y μ i b), entry_left _ (Lab x y μ i b),
    entry_left _ (Lab x y μ i b)] at h
  exact h

theorem jf_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (x y : Idx p n → ℂ) (μ : n) (i : p) (a b : Fin 4) (m : ℕ) :
    ContDiff ℝ m (jf B A z Z x y μ i a b) :=
  (matrixBilinearCLM (Lab x y μ i a) (Lab x y μ i b)).contDiff.comp (J_contDiff hB hA hz Z μ i m)

/-- For symmetric deterministic matrices and positive spectral height,
the quadratic fluctuation matrix is smooth in each entry. -/
theorem Q_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (μ : n) (i : p) (m : ℕ) :
    ContDiff ℝ m (fun t => Qmat B A z F (replaceRealEntry Z μ i t)) := by
  have hJ := J_contDiff hB hA hz Z μ i m
  have hG : ∀ {f : ℝ → Matrix (Idx p n) (Idx p n) ℂ}, ContDiff ℝ m f →
      ContDiff ℝ m (fun t => Gam (f t)) := fun hf => (GamL (p := p) (n := n)).contDiff.comp hf
  have e : (fun t => Qmat B A z F (replaceRealEntry Z μ i t)) = fun t => ninv n •
      (Jmat B A z (replaceRealEntry Z μ i t) * F -
        Jmat B A z (replaceRealEntry Z μ i t) * F * L0 B A z *
          Jmat B A z (replaceRealEntry Z μ i t) +
        Jmat B A z (replaceRealEntry Z μ i t) * F * Gam (Jmat B A z (replaceRealEntry Z μ i t)) *
          Jmat B A z (replaceRealEntry Z μ i t) +
        Jmat B A z (replaceRealEntry Z μ i t) *
          Gam (Jmat B A z (replaceRealEntry Z μ i t) * F) *
          Jmat B A z (replaceRealEntry Z μ i t)) := funext fun t => Q_J_only F hB hA hz _
  rw [e]
  have hJF := hJ.mul (contDiff_const (c := F))
  have h := ((hJF.sub ((hJF.mul (contDiff_const (c := L0 B A z))).mul hJ)).add
    ((hJF.mul (hG hJ)).mul hJ)).add ((hJ.mul (hG hJF)).mul hJ)
  exact ContDiff.const_smul (ninv n) h

theorem qf_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (a b : Fin 4) (m : ℕ) : ContDiff ℝ m (qf B A z F Z x y μ i a b) :=
  (matrixBilinearCLM (Lab x y μ i a) (Lab x y μ i b)).contDiff.comp
    (Q_contDiff hB hA hz F Z μ i m)

theorem R_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (μ : n) (i : p) (m : ℕ) :
    ContDiff ℝ m (fun t => Rmat B A z F (replaceRealEntry Z μ i t) μ i) := by
  have hJ := J_contDiff hB hA hz Z μ i m
  have hG : ∀ {f : ℝ → Matrix (Idx p n) (Idx p n) ℂ}, ContDiff ℝ m f →
      ContDiff ℝ m (fun t => Gam (f t)) := fun hf => (GamL (p := p) (n := n)).contDiff.comp hf
  have h1 := (hJ.mul (contDiff_const (c := (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)))).mul hJ
  have h := (hJ.mul ((contDiff_const (c := F * Dmat μ i)).sub
    ((contDiff_const (c := F)).mul (hG h1)) |>.sub (hG (h1.mul (contDiff_const (c := F)))))).mul hJ
  exact ContDiff.const_smul (ninv n) h

theorem rf_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (a b : Fin 4) (m : ℕ) : ContDiff ℝ m (rf B A z F Z x y μ i a b) :=
  (matrixBilinearCLM (Lab x y μ i a) (Lab x y μ i b)).contDiff.comp
    (R_contDiff hB hA hz F Z μ i m)

/-- One product in the Leibniz rule, with sums over labels as bounds. -/
theorem leib_two {f g : ℝ → ℂ} (l : ℕ) (hf : ContDiff ℝ l f) (hg : ContDiff ℝ l g) (t : ℝ)
    {P Q : ℕ → ℝ} (hP : ∀ j, ‖iteratedDeriv j f t‖ ≤ P j) (hQ : ∀ j, ‖iteratedDeriv j g t‖ ≤ Q j) :
    ‖iteratedDeriv l (fun t => f t * g t) t‖ ≤
      ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (P j * Q (l - j)) := by
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hP j) (hQ _) (norm_nonneg _)
    ((norm_nonneg _).trans (hP j))) (Nat.cast_nonneg _)

/-- The recursion for the derivatives of `Q` between labels. -/
theorem qf_succ_bound (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (l : ℕ) (t : ℝ) {P Q R : ℕ → ℝ}
    (hP : ∀ a b j, ‖iteratedDeriv j (jf B A z Z x y μ i a b) t‖ ≤ P j)
    (hQ : ∀ a b j, ‖iteratedDeriv j (qf B A z F Z x y μ i a b) t‖ ≤ Q j)
    (hR : ∀ a b j, ‖iteratedDeriv j (rf B A z F Z x y μ i a b) t‖ ≤ R j) (a b : Fin 4) :
    ‖iteratedDeriv (l + 1) (qf B A z F Z x y μ i a b) t‖ ≤
      4 * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (P j * Q (l - j)) + R l := by
  have hj := fun a b => jf_contDiff hB hA hz Z x y μ i a b l
  have hq := fun a b => qf_contDiff hB hA hz F Z x y μ i a b l
  have hr := rf_contDiff hB hA hz F Z x y μ i a b l
  have hd : deriv (qf B A z F Z x y μ i a b) = fun t =>
      -(jf B A z Z x y μ i a 3 t * qf B A z F Z x y μ i 2 b t) -
        jf B A z Z x y μ i a 2 t * qf B A z F Z x y μ i 3 b t -
        jf B A z Z x y μ i 2 b t * qf B A z F Z x y μ i a 3 t -
        jf B A z Z x y μ i 3 b t * qf B A z F Z x y μ i a 2 t + rf B A z F Z x y μ i a b t := by
    funext t
    rw [(qf_hasDerivAt hB hA hz F Z x y μ i a b t).deriv]
    ring
  rw [iteratedDeriv_succ', hd]
  have m1 := (hj a 3).mul (hq 2 b)
  have m2 := (hj a 2).mul (hq 3 b)
  have m3 := (hj 2 b).mul (hq a 3)
  have m4 := (hj 3 b).mul (hq a 2)
  rw [iteratedDeriv_fun_add (((m1.neg.sub m2).sub m3).sub m4).contDiffAt hr.contDiffAt,
    iteratedDeriv_fun_sub ((m1.neg.sub m2).sub m3).contDiffAt m4.contDiffAt,
    iteratedDeriv_fun_sub (m1.neg.sub m2).contDiffAt m3.contDiffAt,
    iteratedDeriv_fun_sub m1.neg.contDiffAt m2.contDiffAt, iteratedDeriv_fun_neg]
  have b1 := leib_two l (hj a 3) (hq 2 b) t (hP a 3) (hQ 2 b)
  have b2 := leib_two l (hj a 2) (hq 3 b) t (hP a 2) (hQ 3 b)
  have b3 := leib_two l (hj 2 b) (hq a 3) t (hP 2 b) (hQ a 3)
  have b4 := leib_two l (hj 3 b) (hq a 2) t (hP 3 b) (hQ a 2)
  refine (norm_add_le _ _).trans (add_le_add ?_ (hR a b l))
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ?_
  rw [norm_neg]
  linarith

theorem pair_le_sum (f : Fin 4 → Fin 4 → ℝ) (hf : ∀ a b, 0 ≤ f a b) (a b : Fin 4) :
    f a b ≤ ∑ k : Fin 4 × Fin 4, f k.1 k.2 :=
  Finset.single_le_sum (f := fun k : Fin 4 × Fin 4 => f k.1 k.2) (fun k _ => hf k.1 k.2)
    (Finset.mem_univ (a, b))

/-- The recursion for the sums over the labels. -/
theorem qf_succ_sum (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (l : ℕ) (t : ℝ) {P Q R : ℕ → ℝ}
    (hP : ∀ j, ∑ k : Fin 4 × Fin 4, ‖iteratedDeriv j (jf B A z Z x y μ i k.1 k.2) t‖ = P j)
    (hQ : ∀ j, ∑ k : Fin 4 × Fin 4, ‖iteratedDeriv j (qf B A z F Z x y μ i k.1 k.2) t‖ = Q j)
    (hR : ∀ j, ∑ k : Fin 4 × Fin 4, ‖iteratedDeriv j (rf B A z F Z x y μ i k.1 k.2) t‖ = R j) :
    Q (l + 1) ≤ 64 * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) * (P j * Q (l - j)) +
      16 * R l := by
  have hb := fun k : Fin 4 × Fin 4 => qf_succ_bound hB hA hz F Z x y μ i l t (P := P) (Q := Q)
    (R := R)
    (fun a b j => (pair_le_sum (fun a b => ‖iteratedDeriv j (jf B A z Z x y μ i a b) t‖)
      (fun _ _ => norm_nonneg _) a b).trans (hP j).le)
    (fun a b j => (pair_le_sum (fun a b => ‖iteratedDeriv j (qf B A z F Z x y μ i a b) t‖)
      (fun _ _ => norm_nonneg _) a b).trans (hQ j).le)
    (fun a b j => (pair_le_sum (fun a b => ‖iteratedDeriv j (rf B A z F Z x y μ i a b) t‖)
      (fun _ _ => norm_nonneg _) a b).trans (hR j).le) k.1 k.2
  rw [← hQ (l + 1)]
  refine (Finset.sum_le_sum fun k _ => hb k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- `‖D_{μ i}‖ ≤ 1`. -/
theorem norm_Dmat_le (μ : n) (i : p) : ‖(Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ 1 := by
  refine matrix_norm_le_of_energy _ 1 zero_le_one fun v => ?_
  have e : (Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ v =
      fun a => if a = lab1 i then v (lab2 μ) else if a = lab2 μ then v (lab1 i) else 0 := by
    ext a
    rcases a with a | a | a <;>
      simp [realEntryPerturbation, Matrix.mulVec, dotProduct, Matrix.single_apply,
        eq_comm, ite_and]
  have hne : (lab2 μ : Idx p n) ≠ lab1 i := by simp
  rw [e, one_pow, one_mul]
  unfold vectorEnergy
  have h1 : ∑ a : Idx p n, ‖(if a = lab1 i then v (lab2 μ) else if a = lab2 μ then v (lab1 i)
      else 0 : ℂ)‖ ^ 2 = ‖v (lab2 μ)‖ ^ 2 + ‖v (lab1 i)‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({lab1 i, lab2 μ} : Finset (Idx p n)))]
    · rw [Finset.sum_pair hne.symm]; simp
    · intro a _ ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      simp [ha.1, ha.2]
  rw [h1]
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({lab1 i, lab2 μ} : Finset (Idx p n)))
    (f := fun a => ‖v a‖ ^ 2) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_pair hne.symm] at h2
  linarith

/-- A bilinear quadratic fluctuation is bounded by the displayed
resolvent products and normalized block traces. -/
theorem Q_form_bound (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (x y : Idx p n → ℂ) :
    let J := Jmat B A z Z
    ‖x ⬝ᵥ (Qmat B A z F Z *ᵥ y)‖ ≤ (Fintype.card n : ℝ)⁻¹ *
      (‖x ⬝ᵥ ((J * F) *ᵥ y)‖ + ‖x ⬝ᵥ ((J * (F * L0 B A z) * J) *ᵥ y)‖) +
      ((Fintype.card n : ℝ)⁻¹) ^ 2 *
      ((‖Matrix.trace (P2 * J)‖ * ‖x ⬝ᵥ ((J * (F * P1) * J) *ᵥ y)‖ +
        ‖Matrix.trace (P1 * J)‖ * ‖x ⬝ᵥ ((J * (F * P2) * J) *ᵥ y)‖ +
        ‖Matrix.trace (F * P2 * J)‖ * ‖x ⬝ᵥ ((J * P1 * J) *ᵥ y)‖ +
        ‖Matrix.trace (F * P1 * J)‖ * ‖x ⬝ᵥ ((J * P2 * J) *ᵥ y)‖) +
       (‖x ⬝ᵥ ((J * (F * P1) * J * P2 * J) *ᵥ y)‖ + ‖x ⬝ᵥ ((J * (F * P2) * J * P1 * J) *ᵥ y)‖ +
        ‖x ⬝ᵥ ((J * (P1 * Fᵀ) * J * P2 * J) *ᵥ y)‖ +
        ‖x ⬝ᵥ ((J * (P2 * Fᵀ) * J * P1 * J) *ᵥ y)‖)) := by
  intro J
  have hJ : Jᵀ = J := J_symm hB hA hz Z
  have t1 : Matrix.trace (P2 * (J * F)) = Matrix.trace (F * P2 * J) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  have t2 : Matrix.trace (P1 * (J * F)) = Matrix.trace (F * P1 * J) := by
    rw [← mul_assoc, Matrix.trace_mul_comm, mul_assoc]
  have key : Qmat B A z F Z = ninv n • (J * F - J * (F * L0 B A z) * J) + (ninv n ^ 2) •
      ((Matrix.trace (P2 * J) • (J * (F * P1) * J) + Matrix.trace (P1 * J) • (J * (F * P2) * J) +
        Matrix.trace (F * P2 * J) • (J * P1 * J) + Matrix.trace (F * P1 * J) • (J * P2 * J)) +
       (J * (F * P1) * J * P2 * J + J * (F * P2) * J * P1 * J + J * (P1 * Fᵀ) * J * P2 * J +
        J * (P2 * Fᵀ) * J * P1 * J)) := by
    rw [Q_J_only F hB hA hz Z]
    change ninv n • (J * F - J * F * L0 B A z * J + J * F * Gam J * J + J * Gam (J * F) * J) = _
    rw [Gam_eq_proj, Gam_eq_proj, Matrix.transpose_mul, hJ, t1, t2, pow_two, ← smul_smul,
      ← smul_add]
    congr 1
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, smul_add, mul_assoc]
    abel
  have hn1 : ‖ninv n‖ = (Fintype.card n : ℝ)⁻¹ := by
    rw [ninv, norm_inv, Complex.norm_natCast]
  rw [key, Matrix.add_mulVec, dotProduct_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Matrix.smul_mulVec, dotProduct_smul, norm_smul, hn1, Matrix.sub_mulVec, dotProduct_sub]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
  · rw [Matrix.smul_mulVec, dotProduct_smul, norm_smul, norm_pow, hn1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_) <;> rw [norm_smul]
    · exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) le_rfl)) le_rfl)

end Det

/-! ### Domination rules -/

section Rules
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*} {ζ : ∀ n, U n → Ω n → ℝ}

theorem SDom.mono_right_ev {ξ ζ' : ∀ n, U n → Ω n → ℝ} (h : SDom μ ξ ζ)
    (hle : ∀ᶠ n in atTop, ∀ u ω, ζ n u ω ≤ ζ' n u ω) : SDom μ ξ ζ' := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD, hle] with n hn hl u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hl u ω)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)) hω

theorem SDom.finset_sum {ι : Type*} (I : Finset ι) {ξ : ι → ∀ n, U n → Ω n → ℝ}
    (hζ : ∀ n u ω, 0 ≤ ζ n u ω) (h : ∀ i ∈ I, SDom μ (ξ i) ζ) :
    SDom μ (fun n u ω => ∑ i ∈ I, ξ i n u ω) ζ := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using SDom.of_le hζ hζ
  | insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    refine SDom.of_const_mul 2 hζ (((h i (Finset.mem_insert_self i I)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).mono_right fun n u ω => ?_)
    linarith

end Rules

/-! ### Stochastic derivative bounds -/

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} [∀ n, IsProbabilityMeasure (μ n)]

/-- `ϱ_φ² = (Im m + φ)/(n η)`. -/
noncomputable def rho2 (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  (n : ℝ)⁻¹ * nrho z im_m φ n u

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Standing.rho2_nonneg (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (u : U n) :
    0 ≤ rho2 z im_m φ n u :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (H.nrho_pos n u).le

/-- `|Tr(G J)| ≺ (1+φ) n`. -/
theorem Standing.trace_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => U n × MBall p n)
      (fun n u ω => ‖Matrix.trace (u.2.1 * Jmat (B n) (A n) (z n u.1) (Z n ω))‖)
      (fun n u _ => (1 + φ n u.1) * n) := by
  have hK := H.one_le
  have h1 := H.entry_bound.comap (V := fun n => (U n × MBall p n) × Ix p n)
    fun n u => (u.1.1, Standing.mB (Standing.tB u.1.2) (Standing.eB u.2), Standing.eB u.2)
  have hc : ∀ᶠ n : ℕ in atTop, (Fintype.card (Ix p n) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (Nat.ceil (K + 2))] with n hn
    have h2 : K + 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
    have h3 := H.aspect n
    have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h5 : (Fintype.card (Ix p n) : ℝ) = (p n : ℝ) + 2 * n := by
      simp [Fintype.card_sum]; ring
    rw [h5, Real.rpow_two]
    nlinarith
  have h2 := SDom.sum (μ := μ) (U := fun n => U n × MBall p n) (V := fun n => Ix p n)
    (ξ := fun n u a ω => ‖(Standing.mB (Standing.tB u.2) (Standing.eB a)).1 ⬝ᵥ
      (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ (Standing.eB a).1)‖)
    (ζ := fun n u _ _ => 1 + φ n u.1) 2 hc h1
  refine SDom.of_const_mul (K + 2) (fun n u _ => mul_nonneg
    (by linarith [H.phi_nonneg n u.1]) (Nat.cast_nonneg n))
    ((h2.mono_left fun n u ω => ?_).mono_right fun n u ω => ?_)
  · have e : Matrix.trace (u.2.1 * Jmat (B n) (A n) (z n u.1) (Z n ω)) =
        ∑ a, (Standing.mB (Standing.tB u.2) (Standing.eB a)).1 ⬝ᵥ
          (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ (Standing.eB a).1) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      change _ = (u.2.1ᵀ *ᵥ Pi.single a 1) ⬝ᵥ (_ *ᵥ Pi.single a 1)
      rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        single_dotProduct, one_mul, Matrix.mulVec_single_one]
      rfl
    rw [e]
    exact norm_sum_le _ _
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3 := H.aspect n
    have h5 : (Fintype.card (Ix p n) : ℝ) ≤ (K + 2) * n := by
      simp [Fintype.card_sum]; linarith
    calc (Fintype.card (Ix p n) : ℝ) * (1 + φ n u.1) ≤ (K + 2) * n * (1 + φ n u.1) :=
          mul_le_mul_of_nonneg_right h5 (by linarith [H.phi_nonneg n u.1])
      _ = _ := by ring

/-- Two vectors and the matrix `F`. -/
abbrev Tx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × (Ball p n × Ball p n) × MBall p n

/-- Under a bound on `L₀`, the bilinear quadratic fluctuation is dominated
by `(1 + φ) rho2`. -/
theorem Standing.Q_zero (H : Standing μ p B A Z z PiD im_m φ K) {KL : ℝ} (hKL : 1 ≤ KL)
    (hL : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL) :
    SDom μ (U := Tx U p) (fun n u ω => ‖u.2.1.1.1 ⬝ᵥ
      (Qmat (B n) (A n) (z n u.1) u.2.2.1 (Z n ω) *ᵥ u.2.1.2.1)‖)
      (fun n u _ => (1 + φ n u.1) * rho2 z im_m φ n u.1) := by
  have hK := H.one_le
  have hφ : ∀ n (u : Tx U p n), 0 ≤ 1 + φ n u.1 := fun n u => by
    linarith [H.phi_nonneg n u.1]
  have hN : ∀ n (u : Tx U p n), 0 ≤ nrho z im_m φ n u.1 := fun n u => (H.nrho_pos n u.1).le
  let p1 : ∀ n, MBall p n := fun n => ⟨P1, norm_P1_le⟩
  let p2 : ∀ n, MBall p n := fun n => ⟨P2, norm_P2_le⟩
  -- `F L₀ / KL` has norm at most one
  let fl : ∀ n (u : Tx U p n), MBall p n := fun n u =>
    ⟨((KL⁻¹ : ℝ) : ℂ) • (u.2.2.1 * L0 (B n) (A n) (z n u.1)), by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by linarith), mul_one]
      calc _ ≤ _ := Matrix.l2_opNorm_mul _ _
        _ ≤ 1 * KL := mul_le_mul u.2.2.2 (hL n u.1) (norm_nonneg _) zero_le_one
        _ = KL := one_mul _⟩
  have e0 : SDom μ (U := Tx U p) (fun n u ω => ‖u.2.1.1.1 ⬝ᵥ
      ((Jmat (B n) (A n) (z n u.1) (Z n ω) * u.2.2.1) *ᵥ u.2.1.2.1)‖)
      (fun n u _ => 1 + φ n u.1) := by
    refine (H.entry_bound.comap (V := Tx U p) fun n u =>
      (u.1, u.2.1.1, Standing.mB u.2.2 u.2.1.2)).mono_left fun n u ω => le_of_eq ?_
    rw [← Matrix.mulVec_mulVec]; rfl
  have two : ∀ (G : ∀ n, Tx U p n → MBall p n), SDom μ (U := Tx U p) (fun n u ω => ‖u.2.1.1.1 ⬝ᵥ
      ((Jmat (B n) (A n) (z n u.1) (Z n ω) * (G n u).1 * Jmat (B n) (A n) (z n u.1) (Z n ω)) *ᵥ
        u.2.1.2.1)‖) (fun n u _ => nrho z im_m φ n u.1) := fun G =>
    (H.product_two.comap (V := Tx U p) fun n u =>
      (u.1, (false, false), u.2.1.1, u.2.1.2, G n u)).mono_left fun n u ω => by simp [Standing.Jc]
  have three : ∀ (G G' : ∀ n, Tx U p n → MBall p n), SDom μ (U := Tx U p)
      (fun n u ω => ‖u.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n u.1) (Z n ω) * (G n u).1 *
        Jmat (B n) (A n) (z n u.1) (Z n ω) * (G' n u).1 * Jmat (B n) (A n) (z n u.1) (Z n ω)) *ᵥ
        u.2.1.2.1)‖) (fun n u _ => (1 + φ n u.1) * (n * nrho z im_m φ n u.1)) := fun G G' =>
    (H.product_three.comap (V := Tx U p) fun n u =>
      (u.1, (false, false, false), (u.2.1.1, u.2.1.2), (G n u, G' n u))).mono_left
        fun n u ω => by simp [Standing.Jc]
  have tr : ∀ (G : ∀ n, Tx U p n → MBall p n), SDom μ (U := Tx U p)
      (fun n u ω => ‖Matrix.trace ((G n u).1 * Jmat (B n) (A n) (z n u.1) (Z n ω))‖)
      (fun n u _ => (1 + φ n u.1) * n) := fun G =>
    H.trace_dom.comap (V := Tx U p) fun n u => (u.1, G n u)
  have tb : ∀ (G G' : ∀ n, Tx U p n → MBall p n), SDom μ (U := Tx U p) (fun n u ω =>
      ‖Matrix.trace ((G n u).1 * Jmat (B n) (A n) (z n u.1) (Z n ω))‖ * ‖u.2.1.1.1 ⬝ᵥ
      ((Jmat (B n) (A n) (z n u.1) (Z n ω) * (G' n u).1 * Jmat (B n) (A n) (z n u.1) (Z n ω)) *ᵥ
        u.2.1.2.1)‖) (fun n u _ => (1 + φ n u.1) * n * nrho z im_m φ n u.1) := fun G G' =>
    SDom.mul (fun _ _ _ => norm_nonneg _)
      (fun n u _ => mul_nonneg (hφ n u) (Nat.cast_nonneg n)) (tr G) (two G')
  let f1 : ∀ n, Tx U p n → MBall p n := fun n u => Standing.mulB u.2.2 (p1 n)
  let f2 : ∀ n, Tx U p n → MBall p n := fun n u => Standing.mulB u.2.2 (p2 n)
  let g1 : ∀ n, Tx U p n → MBall p n := fun n u => Standing.mulB (p1 n) (Standing.tB u.2.2)
  let g2 : ∀ n, Tx U p n → MBall p n := fun n u => Standing.mulB (p2 n) (Standing.tB u.2.2)
  have hsum := ((e0.add ((two fl).det_mul (fun _ _ => KL) fun _ _ => by linarith)).det_mul
      (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)).add
    (((((tb (fun n _ => p2 n) f1).add (tb (fun n _ => p1 n) f2)).add (tb f2 fun n _ => p1 n)).add
      (tb f1 fun n _ => p2 n)).add ((((three f1 fun n _ => p2 n).add (three f2 fun n _ => p1 n)).add
      (three g1 fun n _ => p2 n)).add (three g2 fun n _ => p1 n)) |>.det_mul
      (fun n _ => ((n : ℝ)⁻¹) ^ 2) fun _ _ => sq_nonneg _)
  refine SDom.of_const_mul (K + KL + 8)
    (fun n u _ => mul_nonneg (hφ n u) (H.rho2_nonneg n u.1))
    ((hsum.mono_left fun n u ω => ?_).mono_right fun n u ω => ?_)
  · have h := Q_form_bound (H.symm_B n) (H.symm_A n) (H.im_z n u.1) u.2.2.1 (Z n ω) u.2.1.1.1
      u.2.1.2.1
    simp only [Fintype.card_fin] at h
    refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
      (inv_nonneg.mpr (Nat.cast_nonneg n))) le_rfl)
    have hKL0 : (KL : ℂ) ≠ 0 := by exact_mod_cast (by linarith : KL ≠ 0)
    have e2 : Jmat (B n) (A n) (z n u.1) (Z n ω) * (u.2.2.1 * L0 (B n) (A n) (z n u.1)) *
        Jmat (B n) (A n) (z n u.1) (Z n ω) = (KL : ℂ) • (Jmat (B n) (A n) (z n u.1) (Z n ω) *
          (fl n u).1 * Jmat (B n) (A n) (z n u.1) (Z n ω)) := by
      simp only [fl, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      rw [Complex.ofReal_inv, mul_inv_cancel₀ hKL0, one_smul]
    rw [e2, Matrix.smul_mulVec, dotProduct_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  · -- the scalar estimate
    have hφ' := hφ n u
    have hφ1 : 1 ≤ 1 + φ n u.1 := by linarith [H.phi_nonneg n u.1]
    have hN' := hN n u
    have h1 : 1 ≤ K * nrho z im_m φ n u.1 := by
      have hz := H.im_z n u.1
      have h2 := H.im_lower n u.1
      have h3 := H.phi_nonneg n u.1
      unfold nrho
      rw [← mul_div_assoc, le_div_iff₀ hz, one_mul]
      nlinarith
    have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hnn : ((n : ℝ)⁻¹) ^ 2 * n = (n : ℝ)⁻¹ := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp
      · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
        field_simp
    have e3 : ((n : ℝ)⁻¹) ^ 2 * ((1 + φ n u.1) * n * nrho z im_m φ n u.1 +
        (1 + φ n u.1) * n * nrho z im_m φ n u.1 + (1 + φ n u.1) * n * nrho z im_m φ n u.1 +
        (1 + φ n u.1) * n * nrho z im_m φ n u.1 +
        ((1 + φ n u.1) * (n * nrho z im_m φ n u.1) + (1 + φ n u.1) * (n * nrho z im_m φ n u.1) +
        (1 + φ n u.1) * (n * nrho z im_m φ n u.1) + (1 + φ n u.1) * (n * nrho z im_m φ n u.1))) =
        8 * ((1 + φ n u.1) * ((n : ℝ)⁻¹ * nrho z im_m φ n u.1)) := by
      rw [show ∀ a N : ℝ, ((n : ℝ)⁻¹) ^ 2 * (a * n * N + a * n * N + a * n * N + a * n * N +
        (a * (n * N) + a * (n * N) + a * (n * N) + a * (n * N))) =
          8 * (a * ((((n : ℝ)⁻¹) ^ 2 * n) * N)) from fun a N => by ring, hnn]
    rw [e3]
    unfold rho2
    have h4 : (n : ℝ)⁻¹ * (1 + φ n u.1 + KL * nrho z im_m φ n u.1) ≤
        (K + KL) * ((1 + φ n u.1) * ((n : ℝ)⁻¹ * nrho z im_m φ n u.1)) := by
      have h5 : 1 + φ n u.1 ≤ (1 + φ n u.1) * (K * nrho z im_m φ n u.1) :=
        le_mul_of_one_le_right hφ' h1
      have h6 : KL * nrho z im_m φ n u.1 ≤ KL * ((1 + φ n u.1) * nrho z im_m φ n u.1) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN' hφ1) (by linarith)
      calc _ ≤ (n : ℝ)⁻¹ * ((1 + φ n u.1) * (K * nrho z im_m φ n u.1) +
            KL * ((1 + φ n u.1) * nrho z im_m φ n u.1)) :=
            mul_le_mul_of_nonneg_left (add_le_add h5 h6) hn0
        _ = _ := by ring
    linarith

/-- The sum over the sixteen pairs of test and site labels of the norms
of resolvent derivatives of order `l`. -/
noncomputable def jS (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (l n : ℕ) (u : Standing.Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ∑ k : Fin 4 × Fin 4, ‖iteratedDeriv l (jf (B n) (A n) (z n u.1.1) (Z n ω) u.1.2.1.1.1
    u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 k.1 k.2) (Z n ω u.1.2.2.1 u.1.2.2.2)‖

noncomputable def qS (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (l n : ℕ) (u : Standing.Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ∑ k : Fin 4 × Fin 4, ‖iteratedDeriv l (qf (B n) (A n) (z n u.1.1) u.2.1 (Z n ω) u.1.2.1.1.1
    u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 k.1 k.2) (Z n ω u.1.2.2.1 u.1.2.2.2)‖

noncomputable def rS (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (l n : ℕ) (u : Standing.Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ∑ k : Fin 4 × Fin 4, ‖iteratedDeriv l (rf (B n) (A n) (z n u.1.1) u.2.1 (Z n ω) u.1.2.1.1.1
    u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 k.1 k.2) (Z n ω u.1.2.2.1 u.1.2.2.2)‖

/-- The index of one pair of labels. -/
def lbIdx {n : ℕ} (u : Standing.Dx U p n × MBall p n) (k : Fin 4 × Fin 4) : Standing.Dx U p n :=
  (u.1.1, (Standing.LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 k.1,
    Standing.LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 k.2), u.1.2.2)

theorem jS_dom (H : Standing μ p B A Z z PiD im_m φ K) (l : ℕ) :
    SDom μ (jS B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ (l + 1)) := by
  refine SDom.fin_sum (fun n u _ => pow_nonneg (by linarith [H.phi_nonneg n u.1.1]) _) ?_
  refine ((H.derivative_one l).comap
    (V := fun n => (Standing.Dx U p n × MBall p n) × (Fin 4 × Fin 4))
    fun n u => lbIdx u.1 u.2).mono_left fun n u ω => le_of_eq ?_
  simp only [lbIdx, Standing.LabB_val]
  rfl

/-- `∂^l R` is `≺ (1+φ)^l (ϱ² + ϱ⁴)`. -/
theorem rS_dom (H : Standing μ p B A Z z PiD im_m φ K) (l : ℕ) :
    SDom μ (rS B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ l * (rho2 z im_m φ n u.1.1 + Standing.rho4 z im_m φ n u.1.1)) := by
  have hφ : ∀ n (u : U n), 0 ≤ 1 + φ n u := fun n u => by linarith [H.phi_nonneg n u]
  refine SDom.fin_sum (fun n u _ => mul_nonneg (pow_nonneg (hφ n _) _)
    (add_nonneg (H.rho2_nonneg n _) (sq_nonneg _))) ?_
  let V : ℕ → Type _ := fun n => (Standing.Dx U p n × MBall p n) × (Fin 4 × Fin 4)
  have h1 := ((H.derivative_two l).comap (V := V) fun n u => (lbIdx u.1 u.2,
    Standing.mulB u.1.2 ⟨Dmat u.1.1.2.2.1 u.1.1.2.2.2, norm_Dmat_le _ _⟩)).det_mul
    (fun n _ => (n : ℝ)⁻¹) fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)
  have h2 := (H.R_prime_all_orders l).comap (V := V) fun n u => (lbIdx u.1 u.2, u.1.2)
  refine ((h1.add h2).mono_left fun n u ω => ?_).mono_right fun n u ω => le_of_eq ?_
  · obtain ⟨⟨⟨v, ⟨x, y⟩, ⟨m, i⟩⟩, F⟩, ⟨a, b⟩⟩ := u
    have hB := H.symm_B n
    have hA := H.symm_A n
    have hz := H.im_z n v
    set t₀ := Z n ω m i
    let f1 : ℝ → ℂ := fun t => Lab x.1 y.1 m i a ⬝ᵥ
      ((Jmat (B n) (A n) (z n v) (replaceRealEntry (Z n ω) m i t) * (F.1 * Dmat m i) *
        Jmat (B n) (A n) (z n v) (replaceRealEntry (Z n ω) m i t)) *ᵥ Lab x.1 y.1 m i b)
    let f2 : ℝ → ℂ := fun t => Lab x.1 y.1 m i a ⬝ᵥ
      (Rprime (B n) (A n) (z n v) F.1 (replaceRealEntry (Z n ω) m i t) m i *ᵥ Lab x.1 y.1 m i b)
    have hJ := J_contDiff hB hA hz (Z n ω) m i l
    have c1 : ContDiff ℝ l f1 := (matrixBilinearCLM (Lab x.1 y.1 m i a) (Lab x.1 y.1 m i b)).contDiff.comp
      ((hJ.mul (contDiff_const (c := F.1 * Dmat m i))).mul hJ)
    have hrf : rf (B n) (A n) (z n v) F.1 (Z n ω) x.1 y.1 m i a b =
        fun t => ninv (Fin n) * f1 t + f2 t := by
      funext t
      simp only [rf, f1, f2]
      rw [R_split, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, mul_assoc (Jmat (B n) (A n) (z n v) _) F.1]
    have c2 : ContDiff ℝ l f2 := by
      have h := (rf_contDiff hB hA hz F.1 (Z n ω) x.1 y.1 m i a b l).sub
        ((contDiff_const (c := ninv (Fin n))).mul c1)
      have e : f2 = fun t => rf (B n) (A n) (z n v) F.1 (Z n ω) x.1 y.1 m i a b t -
          ninv (Fin n) * f1 t := by
        rw [hrf]; funext t; ring
      rw [e]; exact h
    change ‖iteratedDeriv l (rf (B n) (A n) (z n v) F.1 (Z n ω) x.1 y.1 m i a b) t₀‖ ≤ _
    rw [hrf, iteratedDeriv_fun_add ((contDiff_const.mul c1).contDiffAt) c2.contDiffAt,
      iteratedDeriv_const_mul _ c1.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
    · rw [norm_mul, ninv, norm_inv, Complex.norm_natCast, Fintype.card_fin]
      simp only [Standing.der2, lbIdx, Standing.LabB_val]
      rfl
    · simp only [Standing.derR, lbIdx, Standing.LabB_val]
      rfl
  · simp only [lbIdx, rho2]
    ring

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem qS_succ_le (H : Standing μ p B A Z z PiD im_m φ K) (l n : ℕ)
    (u : Standing.Dx U p n × MBall p n) (ω : Ω n) :
    qS B A Z z (l + 1) n u ω ≤ 64 * ∑ j ∈ Finset.range (l + 1), (l.choose j : ℝ) *
      (jS B A Z z j n u ω * qS B A Z z (l - j) n u ω) + 16 * rS B A Z z l n u ω :=
  qf_succ_sum (H.symm_B n) (H.symm_A n) (H.im_z n u.1.1) u.2.1 (Z n ω) u.1.2.1.1.1 u.1.2.1.2.1
    u.1.2.2.1 u.1.2.2.2 l (Z n ω u.1.2.2.1 u.1.2.2.2) (P := fun j => jS B A Z z j n u ω)
    (Q := fun j => qS B A Z z j n u ω) (R := fun j => rS B A Z z j n u ω)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `|∂^l Q_{xy}|` at the current value of the entry. -/
noncomputable def derQ (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (l n : ℕ) (u : Standing.Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv l (fun t => u.1.2.1.1.1 ⬝ᵥ (Qmat (B n) (A n) (z n u.1.1) u.2.1
    (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) *ᵥ u.1.2.1.2.1)) (Z n ω u.1.2.2.1 u.1.2.2.2)‖

omit [∀ n, MeasurableSpace (Ω n)] [∀ n, IsProbabilityMeasure (μ n)] in
theorem derQ_le (l n : ℕ) (u : Standing.Dx U p n × MBall p n) (ω : Ω n) :
    derQ B A Z z l n u ω ≤ qS B A Z z l n u ω :=
  pair_le_sum (fun a b => ‖iteratedDeriv l (qf (B n) (A n) (z n u.1.1) u.2.1 (Z n ω) u.1.2.1.1.1
    u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 a b) (Z n ω u.1.2.2.1 u.1.2.2.2)‖)
    (fun _ _ => norm_nonneg _) 0 1

/-- Under a bound on `L₀` and eventual `rho2 ≤ 1`, the sum of quadratic
fluctuation-derivative norms over the test and site labels is dominated
by `(1 + φ)^(l + 1) rho2`. -/
theorem qS_dom (H : Standing μ p B A Z z PiD im_m φ K) {KL : ℝ} (hKL : 1 ≤ KL)
    (hL : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1) (l : ℕ) :
    SDom μ (qS B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ (l + 1) * rho2 z im_m φ n u.1.1) := by
  have hφ : ∀ n (u : U n), 0 ≤ 1 + φ n u := fun n u => by linarith [H.phi_nonneg n u]
  have hR : ∀ j n (u : Standing.Dx U p n × MBall p n) (ω : Ω n),
      0 ≤ (1 + φ n u.1.1) ^ (j + 1) * rho2 z im_m φ n u.1.1 := fun j n u _ =>
    mul_nonneg (pow_nonneg (hφ n _) _) (H.rho2_nonneg n _)
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  rcases l with _ | l
  · refine SDom.fin_sum (hR 0) ?_
    refine (((H.Q_zero hKL hL).comap
      (V := fun n => (Standing.Dx U p n × MBall p n) × (Fin 4 × Fin 4)) fun n u =>
        (u.1.1.1, (lbIdx u.1 u.2).2.1, u.1.2)).mono_left fun n u ω => le_of_eq ?_).mono_right
      fun n u ω => le_of_eq (by simp)
    simp only [iteratedDeriv_zero, qf, replaceRealEntry_original, lbIdx, Standing.LabB_val]
  · have hq0 : ∀ j n (u : Standing.Dx U p n × MBall p n) (ω : Ω n), 0 ≤ qS B A Z z j n u ω :=
      fun j n u ω => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hterm : ∀ j ∈ Finset.range (l + 1), SDom μ (fun n u ω => (l.choose j : ℝ) *
        (jS B A Z z j n u ω * qS B A Z z (l - j) n u ω))
        (fun n (u : Standing.Dx U p n × MBall p n) _ =>
          (1 + φ n u.1.1) ^ (l + 1 + 1) * rho2 z im_m φ n u.1.1) := by
      intro j hj
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 := (SDom.mul (hq0 (l - j)) (fun n u _ => pow_nonneg (hφ n u.1.1) (j + 1))
        (jS_dom H j) (ih (l - j) (by omega))).det_mul (fun _ _ => (l.choose j : ℝ))
        fun _ _ => Nat.cast_nonneg _
      refine SDom.of_const_mul (l.choose j : ℝ) (hR (l + 1)) (h1.mono_right fun n u ω => le_of_eq ?_)
      have e : l + 1 + 1 = (j + 1) + (l - j + 1) := by omega
      rw [e, pow_add]; ring
    have hsum := (SDom.finset_sum (Finset.range (l + 1)) (hR (l + 1)) hterm).det_mul
      (fun _ _ => (64 : ℝ)) fun _ _ => by norm_num
    have hr := (rS_dom H l).det_mul (fun _ _ => (16 : ℝ)) fun _ _ => by norm_num
    refine SDom.of_const_mul 96 (hR (l + 1)) (((hsum.add hr).mono_left fun n u ω => ?_).mono_right_ev ?_)
    · exact qS_succ_le H l n u ω
    · filter_upwards [hρ] with n hn u ω
      have h1 := hφ n u.1.1
      have h2 : 1 ≤ 1 + φ n u.1.1 := by linarith [H.phi_nonneg n u.1.1]
      have h3 := H.rho2_nonneg n u.1.1
      have h4 : Standing.rho4 z im_m φ n u.1.1 ≤ rho2 z im_m φ n u.1.1 := by
        have e : Standing.rho4 z im_m φ n u.1.1 = rho2 z im_m φ n u.1.1 ^ 2 := by
          unfold Standing.rho4 rho2 nrho
          rw [div_mul_eq_div_div_swap, ← div_eq_inv_mul]
        rw [e, pow_two]
        exact mul_le_of_le_one_left h3 (hn u.1.1)
      have h5 : (1 + φ n u.1.1) ^ l ≤ (1 + φ n u.1.1) ^ (l + 1 + 1) :=
        pow_le_pow_right₀ h2 (by omega)
      have h6 : (1 + φ n u.1.1) ^ l * (rho2 z im_m φ n u.1.1 + Standing.rho4 z im_m φ n u.1.1) ≤
          (1 + φ n u.1.1) ^ (l + 1 + 1) * (2 * rho2 z im_m φ n u.1.1) :=
        mul_le_mul h5 (by linarith) (add_nonneg h3 (sq_nonneg _)) (pow_nonneg h1 _)
      linarith

/-- Under a bound on `L₀` and eventual `rho2 ≤ 1`, each bilinear
quadratic fluctuation derivative of order `l` has scale `(1 + φ)^(l + 1) rho2`. -/
theorem Q_bounds_i (H : Standing μ p B A Z z PiD im_m φ K) {KL : ℝ} (hKL : 1 ≤ KL)
    (hL : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1) (l : ℕ) :
    SDom μ (derQ B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ (l + 1) * rho2 z im_m φ n u.1.1) :=
  (qS_dom H hKL hL hρ l).mono_left (derQ_le l)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- The model norm and spectral bounds imply `‖L₀‖ ≤ 4K`. -/
theorem Model.norm_L0 (H : Model μ p B A Z z φ K) (n : ℕ) (u : U n) :
    ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ 4 * K := by
  have hK := H.one_le
  rw [L0_eq]
  refine blockDiagonal_norm_le _ _ _ (by linarith) ?_ ?_
  · have h1 := norm_sub_le (cx (B n)) (z n u • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ))
    have h2 : ‖z n u • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖ ≤ K := by
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) matrix_identity_norm_le_one).trans
        (H.norm_z n u)
    linarith [H.norm_B n]
  · have e : auxiliaryBlock (cx (A n)) =
        Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 1 0 +
          Matrix.fromBlocks 0 0 0 (cx (A n)) := by
      simp [auxiliaryBlock, Matrix.fromBlocks_add]
    rw [e]
    have h1 := blockDiagonal_norm_le (0 : Matrix (Fin n) (Fin n) ℂ) (cx (A n)) K (by linarith)
      (by simp; linarith) (H.norm_A n)
    have h2 := auxiliary_swap_norm_le_one (n := Fin n)
    linarith [norm_add_le (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 1 1 0)
      (Matrix.fromBlocks 0 0 0 (cx (A n)))]

/-- For a model with eventual `rho2 ≤ 1`, the quadratic fluctuation
derivative of order `l` has scale `(1 + φ)^(l + 1) rho2`. -/
theorem Model.Q_bounds_i (H : Model μ p B A Z z φ K)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1) (l : ℕ) :
    SDom μ (derQ B A Z z l) (fun n (u : Standing.Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ (l + 1) *
        rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u.1.1) :=
  AnisotropicLocalLaws.Q_bounds_i H.standing (KL := 4 * K) (by linarith [H.one_le]) H.norm_L0 hρ l

end Stoch

end AnisotropicLocalLaws
