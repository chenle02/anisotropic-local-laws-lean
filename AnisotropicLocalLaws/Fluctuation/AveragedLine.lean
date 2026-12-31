import AnisotropicLocalLaws.Fluctuation.AveragedFunctions

/-! # Entry derivatives of averaged fluctuations

`ycoef_forms` expresses the trace coefficient as two bilinear resolvent forms.
`T_line_deriv` gives the derivative of the normalized tested fluctuation trace.
`T_deriv_le` bounds its higher derivatives using resolvent and quadratic-fluctuation derivatives.
`y_two_le` gives a sharper second-derivative bound retaining a mixed-site entry.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {F : Matrix (Idx p n) (Idx p n) ℂ}

theorem entry_form (M : Matrix (Idx p n) (Idx p n) ℂ) (a b : Idx p n) :
    M a b = (Pi.single a 1 : Idx p n → ℂ) ⬝ᵥ (M *ᵥ Pi.single b 1) := by
  rw [← entry_left, Matrix.mulVec_single_one]
  rfl

theorem vecMul_single_entry (M : Matrix (Idx p n) (Idx p n) ℂ) (a c : Idx p n) :
    ((Pi.single a 1 : Idx p n → ℂ) ᵥ* M) c = M a c := by
  rw [entry_right, ← entry_form]

theorem mulVec_single_entry (M : Matrix (Idx p n) (Idx p n) ℂ) (b c : Idx p n) :
    (M *ᵥ (Pi.single b 1 : Idx p n → ℂ)) c = M c b := by
  rw [Matrix.mulVec_single_one]
  rfl

omit [DecidableEq p] [DecidableEq n] in
theorem sum_lab1_le (g : Idx p n → ℝ) (hg : ∀ a, 0 ≤ g a) : ∑ i : p, g (lab1 i) ≤ ∑ a, g a := by
  rw [Fintype.sum_sum_type]
  have := sum_nonneg fun x (_ : x ∈ (univ : Finset (n ⊕ n))) => hg (Sum.inr x)
  simp only [lab1]
  linarith

omit [DecidableEq p] [DecidableEq n] in
theorem sum_lab2_le (g : Idx p n → ℝ) (hg : ∀ a, 0 ≤ g a) : ∑ μ : n, g (lab2 μ) ≤ ∑ a, g a := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have := sum_nonneg fun x (_ : x ∈ (univ : Finset p)) => hg (Sum.inl x)
  have := sum_nonneg fun x (_ : x ∈ (univ : Finset n)) => hg (Sum.inr (Sum.inr x))
  simp only [lab2]
  linarith

omit [DecidableEq p] [DecidableEq n] in
/-- A sum over the sites of the two off-diagonal entries is at most twice the full sum. -/
theorem sum_sites_le (f : Idx p n → Idx p n → ℝ) (hf : ∀ a c, 0 ≤ f a c) :
    ∑ s : n × p, (f (lab1 s.2) (lab2 s.1) + f (lab2 s.1) (lab1 s.2)) ≤ 2 * ∑ a, ∑ c, f a c := by
  rw [sum_add_distrib, two_mul]
  have hrow : ∀ a, 0 ≤ ∑ c, f a c := fun a => sum_nonneg fun c _ => hf a c
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_prod_type, sum_comm]
    calc ∑ i : p, ∑ μ : n, f (lab1 i) (lab2 μ) ≤ ∑ i : p, ∑ c, f (lab1 i) c :=
          sum_le_sum fun i _ => sum_lab2_le _ (hf _)
      _ ≤ _ := sum_lab1_le (fun a => ∑ c, f a c) hrow
  · rw [Fintype.sum_prod_type]
    calc ∑ μ : n, ∑ i : p, f (lab2 μ) (lab1 i) ≤ ∑ μ : n, ∑ c, f (lab2 μ) c :=
          sum_le_sum fun μ _ => sum_lab1_le _ (hf _)
      _ ≤ _ := sum_lab2_le (fun a => ∑ c, f a c) hrow

theorem iteratedDeriv_cmul {f : ℝ → ℂ} (hf : ∀ k : ℕ, ContDiff ℝ k f) (c : ℂ) :
    ∀ k, iteratedDeriv k (fun r => c * f r) = fun t => c * iteratedDeriv k f t
  | 0 => by simp
  | k + 1 => by
    rw [iteratedDeriv_succ, iteratedDeriv_cmul hf c k, iteratedDeriv_succ]
    funext t
    exact deriv_const_mul _ (((hf (k + 1)).differentiable_iteratedDeriv' k) t)

/-- The trace coefficient is the sum of two bilinear forms of `J`,
with a standard basis vector on the left and an `F`-transformed basis vector on the right. -/
theorem ycoef_forms (Z : Matrix n p ℝ) (μ : n) (i : p) :
    ycoef B A z F Z μ i = (Pi.single (lab1 i) 1 : Idx p n → ℂ) ⬝ᵥ
        (Jmat B A z Z *ᵥ (F *ᵥ Pi.single (lab2 μ) 1)) +
      (Pi.single (lab2 μ) 1 : Idx p n → ℂ) ⬝ᵥ (Jmat B A z Z *ᵥ (F *ᵥ Pi.single (lab1 i) 1)) := by
  rw [ycoef_eq, entry_form (Jmat B A z Z * F) (lab1 i) (lab2 μ),
    entry_form (Jmat B A z Z * F) (lab2 μ) (lab1 i), ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

/-- An entry of `J` between two vectors, along the entry `(μ, i)`. -/
noncomputable def jl (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (x y : Idx p n → ℂ) (t : ℝ) : ℂ :=
  x ⬝ᵥ (Jmat B A z (replaceRealEntry Z μ i t) *ᵥ y)

/-- An entry of `Q` between two vectors, along the entry `(μ, i)`. -/
noncomputable def ql (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (μ : n) (i : p) (x y : Idx p n → ℂ)
    (t : ℝ) : ℂ :=
  x ⬝ᵥ (Qmat B A z F (replaceRealEntry Z μ i t) *ᵥ y)

theorem jl_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (x y : Idx p n → ℂ) (k : ℕ) : ContDiff ℝ k (jl B A z Z μ i x y) :=
  line_contDiff ((matrixBilinearCLM x y).contDiff.comp (J_contDiff_matrix hB hA hz)) Z μ i k

theorem ql_contDiff (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (x y : Idx p n → ℂ) (k : ℕ) : ContDiff ℝ k (ql B A z F Z μ i x y) :=
  line_contDiff (Q_contDiff_matrix F x y hB hA hz) Z μ i k

/-- `y` along the entry. -/
theorem ycoef_line (Z : Matrix n p ℝ) (μ : n) (i : p) :
    (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) = fun t =>
      jl B A z Z μ i (Pi.single (lab1 i) 1) (F *ᵥ Pi.single (lab2 μ) 1) t +
        jl B A z Z μ i (Pi.single (lab2 μ) 1) (F *ᵥ Pi.single (lab1 i) 1) t := by
  funext t
  rw [ycoef_forms]
  rfl

/-- Along an entry replacement, the averaged fluctuation derivative is
`n⁻¹ y` minus the two corresponding off-diagonal quadratic-fluctuation forms. -/
theorem T_line_deriv (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) : deriv (fun t => Tcal B A z F (replaceRealEntry Z μ i t)) = fun t =>
      ninv n * ycoef B A z F (replaceRealEntry Z μ i t) μ i +
        -ql B A z F Z μ i (Pi.single (lab1 i) 1) (Pi.single (lab2 μ) 1) t +
        -ql B A z F Z μ i (Pi.single (lab2 μ) 1) (Pi.single (lab1 i) 1) t := by
  funext t
  have h := T_derivative (F := F) hB hA hz (replaceRealEntry Z μ i t) μ i
  simp only [replace_replace, replaceRealEntry_at] at h
  rw [h.deriv, ql, ql, ← entry_form, ← entry_form]
  ring

/-- `∂^r (n⁻¹ y) ≤ n⁻¹ (|∂^r j₁| + |∂^r j₂|)`. -/
theorem a_deriv_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (r : ℕ) (t : ℝ) :
    ‖iteratedDeriv r (fun s => ninv n * ycoef B A z F (replaceRealEntry Z μ i s) μ i) t‖ ≤
      (Fintype.card n : ℝ)⁻¹ *
        (‖iteratedDeriv r (jl B A z Z μ i (Pi.single (lab1 i) 1) (F *ᵥ Pi.single (lab2 μ) 1)) t‖ +
          ‖iteratedDeriv r (jl B A z Z μ i (Pi.single (lab2 μ) 1) (F *ᵥ Pi.single (lab1 i) 1)) t‖) := by
  have h1 := jl_contDiff hB hA hz Z μ i (Pi.single (lab1 i) 1) (F *ᵥ Pi.single (lab2 μ) 1)
  have h2 := jl_contDiff hB hA hz Z μ i (Pi.single (lab2 μ) 1) (F *ᵥ Pi.single (lab1 i) 1)
  have hs : ∀ k : ℕ, ContDiff ℝ k (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) :=
    fun k => by rw [ycoef_line]; exact (h1 k).add (h2 k)
  rw [congrFun (iteratedDeriv_cmul hs (ninv n) r) t, norm_mul, ninv_norm, ycoef_line,
    iteratedDeriv_fun_add (h1 r).contDiffAt (h2 r).contDiffAt]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

/-- `∂^{l+1} 𝒯 = n⁻¹ ∂^l y - ∂^l Q_{iμ} - ∂^l Q_{μi}`, as a bound. -/
theorem T_deriv_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (l : ℕ) (t : ℝ) :
    ‖iteratedDeriv (l + 1) (fun s => Tcal B A z F (replaceRealEntry Z μ i s)) t‖ ≤
      (Fintype.card n : ℝ)⁻¹ *
        (‖iteratedDeriv l (jl B A z Z μ i (Pi.single (lab1 i) 1) (F *ᵥ Pi.single (lab2 μ) 1)) t‖ +
          ‖iteratedDeriv l (jl B A z Z μ i (Pi.single (lab2 μ) 1) (F *ᵥ Pi.single (lab1 i) 1)) t‖) +
      ‖iteratedDeriv l (ql B A z F Z μ i (Pi.single (lab1 i) 1) (Pi.single (lab2 μ) 1)) t‖ +
      ‖iteratedDeriv l (ql B A z F Z μ i (Pi.single (lab2 μ) 1) (Pi.single (lab1 i) 1)) t‖ := by
  have h1 := jl_contDiff hB hA hz Z μ i (Pi.single (lab1 i) 1) (F *ᵥ Pi.single (lab2 μ) 1)
  have h2 := jl_contDiff hB hA hz Z μ i (Pi.single (lab2 μ) 1) (F *ᵥ Pi.single (lab1 i) 1)
  have q1 := ql_contDiff (F := F) hB hA hz Z μ i (Pi.single (lab1 i) 1) (Pi.single (lab2 μ) 1)
  have q2 := ql_contDiff (F := F) hB hA hz Z μ i (Pi.single (lab2 μ) 1) (Pi.single (lab1 i) 1)
  have hs : ∀ k : ℕ, ContDiff ℝ k (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) :=
    fun k => by rw [ycoef_line]; exact (h1 k).add (h2 k)
  have ha : ∀ k : ℕ, ContDiff ℝ k (fun t => ninv n * ycoef B A z F (replaceRealEntry Z μ i t) μ i) :=
    fun k => contDiff_const.mul (hs k)
  rw [iteratedDeriv_succ', T_line_deriv hB hA hz,
    iteratedDeriv_fun_add ((ha l).add (q1 l).neg).contDiffAt (q2 l).neg.contDiffAt,
    iteratedDeriv_fun_add (ha l).contDiffAt (q1 l).neg.contDiffAt,
    iteratedDeriv_fun_neg, iteratedDeriv_fun_neg]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · exact a_deriv_le hB hA hz Z μ i l t
  · rw [norm_neg]
  · rw [norm_neg]

/-! ### Mixed-site factors in second derivatives -/

theorem prod3_le {x y w E m : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (h1 : x ≤ m)
    (h2 : y ≤ E) (h3 : w ≤ E) : x * y * w ≤ E ^ 2 * m := by
  have hm : 0 ≤ m := hx.trans h1
  have hE : 0 ≤ E := hy.trans h2
  calc x * y * w ≤ m * E * E := by gcongr
    _ = _ := by ring

theorem parity_poly (jii jim jmi jmm fii fim fmi fmm : ℂ) {E m : ℝ}
    (hE : ‖jii‖ + ‖jim‖ + ‖jmi‖ + ‖jmm‖ + ‖fii‖ + ‖fim‖ + ‖fmi‖ + ‖fmm‖ ≤ E)
    (hm : ‖jim‖ + ‖jmi‖ + ‖fim‖ + ‖fmi‖ ≤ m) :
    ‖jim * (jim * fim + jii * fmm) + jii * (jmm * fim + jmi * fmm)‖ ≤ 4 * (E ^ 2 * m) ∧
    ‖jmm * (jim * fii + jii * fmi) + jmi * (jmm * fii + jmi * fmi)‖ ≤ 4 * (E ^ 2 * m) := by
  have n1 := norm_nonneg jii; have n2 := norm_nonneg jim; have n3 := norm_nonneg jmi
  have n4 := norm_nonneg jmm; have n5 := norm_nonneg fii; have n6 := norm_nonneg fim
  have n7 := norm_nonneg fmi; have n8 := norm_nonneg fmm
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) n2)
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) n1)) ?_
    simp only [norm_mul]
    have t1 : ‖jim‖ * (‖jim‖ * ‖fim‖) ≤ E ^ 2 * m := by
      rw [← mul_assoc]; exact prod3_le (E := E) (m := m) n2 n2 n6 (by linarith) (by linarith) (by linarith)
    have t2 : ‖jim‖ * (‖jii‖ * ‖fmm‖) ≤ E ^ 2 * m := by
      rw [← mul_assoc]; exact prod3_le (E := E) (m := m) n2 n1 n8 (by linarith) (by linarith) (by linarith)
    have t3 : ‖jii‖ * (‖jmm‖ * ‖fim‖) ≤ E ^ 2 * m := by
      have := prod3_le (E := E) (m := m) n6 n1 n4 (by linarith) (by linarith) (by linarith); linarith [this,
        show ‖jii‖ * (‖jmm‖ * ‖fim‖) = ‖fim‖ * ‖jii‖ * ‖jmm‖ by ring]
    have t4 : ‖jii‖ * (‖jmi‖ * ‖fmm‖) ≤ E ^ 2 * m := by
      have := prod3_le (E := E) (m := m) n3 n1 n8 (by linarith) (by linarith) (by linarith); linarith [this,
        show ‖jii‖ * (‖jmi‖ * ‖fmm‖) = ‖jmi‖ * ‖jii‖ * ‖fmm‖ by ring]
    rw [mul_add, mul_add]
    linarith
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le _ _) n4)
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) n3)) ?_
    simp only [norm_mul]
    have t1 : ‖jmm‖ * (‖jim‖ * ‖fii‖) ≤ E ^ 2 * m := by
      have := prod3_le (E := E) (m := m) n2 n4 n5 (by linarith) (by linarith) (by linarith); linarith [this,
        show ‖jmm‖ * (‖jim‖ * ‖fii‖) = ‖jim‖ * ‖jmm‖ * ‖fii‖ by ring]
    have t2 : ‖jmm‖ * (‖jii‖ * ‖fmi‖) ≤ E ^ 2 * m := by
      have := prod3_le (E := E) (m := m) n7 n4 n1 (by linarith) (by linarith) (by linarith); linarith [this,
        show ‖jmm‖ * (‖jii‖ * ‖fmi‖) = ‖fmi‖ * ‖jmm‖ * ‖jii‖ by ring]
    have t3 : ‖jmi‖ * (‖jmm‖ * ‖fii‖) ≤ E ^ 2 * m := by
      rw [← mul_assoc]; exact prod3_le (E := E) (m := m) n3 n4 n5 (by linarith) (by linarith) (by linarith)
    have t4 : ‖jmi‖ * (‖jmi‖ * ‖fmi‖) ≤ E ^ 2 * m := by
      rw [← mul_assoc]; exact prod3_le (E := E) (m := m) n3 n3 n7 (by linarith) (by linarith) (by linarith)
    rw [mul_add, mul_add]
    linarith

/-- The sum of norms of the eight entries of `J` and `J F`
whose indices lie in the two-element site. -/
noncomputable def ent8 (J F : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) : ℝ :=
  ‖J (lab1 i) (lab1 i)‖ + ‖J (lab1 i) (lab2 μ)‖ + ‖J (lab2 μ) (lab1 i)‖ + ‖J (lab2 μ) (lab2 μ)‖ +
    ‖(J * F) (lab1 i) (lab1 i)‖ + ‖(J * F) (lab1 i) (lab2 μ)‖ + ‖(J * F) (lab2 μ) (lab1 i)‖ +
    ‖(J * F) (lab2 μ) (lab2 μ)‖

/-- The sum of norms of the four entries of `J` and `J F`
with one index in each block of the site. -/
noncomputable def mix4 (J F : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) : ℝ :=
  ‖J (lab1 i) (lab2 μ)‖ + ‖J (lab2 μ) (lab1 i)‖ + ‖(J * F) (lab1 i) (lab2 μ)‖ +
    ‖(J * F) (lab2 μ) (lab1 i)‖

/-- `∂² ⟨e_a, J(t) F e_b⟩ = 2 ⟨e_a, J D J D J F e_b⟩` at the current value, expanded. -/
theorem jl_two (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n) (i : p)
    (a b : Idx p n) :
    iteratedDeriv 2 (jl B A z Z μ i (Pi.single a 1) (F *ᵥ Pi.single b 1)) (Z μ i) =
      2 * (Jmat B A z Z a (lab2 μ) * (Jmat B A z Z (lab1 i) (lab2 μ) *
          (Jmat B A z Z * F) (lab1 i) b + Jmat B A z Z (lab1 i) (lab1 i) *
          (Jmat B A z Z * F) (lab2 μ) b) +
        Jmat B A z Z a (lab1 i) * (Jmat B A z Z (lab2 μ) (lab2 μ) *
          (Jmat B A z Z * F) (lab1 i) b + Jmat B A z Z (lab2 μ) (lab1 i) *
          (Jmat B A z Z * F) (lab2 μ) b)) := by
  have hf : ∀ k : ℕ, ContDiff ℝ k (fun t => Jmat B A z (replaceRealEntry Z μ i t)) :=
    fun k => J_contDiff hB hA hz Z μ i k
  have h := form_iteratedDeriv hf (Pi.single a 1) (F *ᵥ Pi.single b 1) 2 (Z μ i)
  rw [J_iteratedDeriv hB hA hz] at h
  change iteratedDeriv 2 (fun t => (Pi.single a 1 : Idx p n → ℂ) ⬝ᵥ
    (Jmat B A z (replaceRealEntry Z μ i t) *ᵥ (F *ᵥ Pi.single b 1))) (Z μ i) = _
  rw [h, form_real_smul]
  set J := Jmat B A z Z
  have e1 : J * (Dmat μ i * J) ^ 2 = J * Dmat μ i * (J * Dmat μ i * J) := by
    rw [sq]; simp only [mul_assoc]
  rw [e1, form_D, entry_left (J * Dmat μ i * J), entry_left (J * Dmat μ i * J), form_D, form_D]
  simp only [vecMul_single_entry, Matrix.mulVec_mulVec, mulVec_single_entry]
  rw [show ((-1 : ℝ) ^ 2 * ((Nat.factorial 2 : ℕ) : ℝ)) = 2 by norm_num [Nat.factorial],
    two_smul]
  ring

/-- **The parity bound**: `|∂² y| ≤ 16 E² m`. -/
theorem y_two_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n) (i : p) :
    ‖iteratedDeriv 2 (fun t => ycoef B A z F (replaceRealEntry Z μ i t) μ i) (Z μ i)‖ ≤
      16 * (ent8 (Jmat B A z Z) F μ i ^ 2 * mix4 (Jmat B A z Z) F μ i) := by
  have h1 := jl_contDiff hB hA hz Z μ i (Pi.single (lab1 i) 1) (F *ᵥ Pi.single (lab2 μ) 1)
  have h2 := jl_contDiff hB hA hz Z μ i (Pi.single (lab2 μ) 1) (F *ᵥ Pi.single (lab1 i) 1)
  rw [ycoef_line, iteratedDeriv_fun_add (h1 2).contDiffAt (h2 2).contDiffAt, jl_two hB hA hz,
    jl_two hB hA hz]
  obtain ⟨p1, p2⟩ := parity_poly (Jmat B A z Z (lab1 i) (lab1 i)) (Jmat B A z Z (lab1 i) (lab2 μ))
    (Jmat B A z Z (lab2 μ) (lab1 i)) (Jmat B A z Z (lab2 μ) (lab2 μ))
    ((Jmat B A z Z * F) (lab1 i) (lab1 i)) ((Jmat B A z Z * F) (lab1 i) (lab2 μ))
    ((Jmat B A z Z * F) (lab2 μ) (lab1 i)) ((Jmat B A z Z * F) (lab2 μ) (lab2 μ))
    (E := ent8 (Jmat B A z Z) F μ i) (m := mix4 (Jmat B A z Z) F μ i) (by unfold ent8; linarith)
    (by unfold mix4; linarith)
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, h2]
  linarith

end Det

end AnisotropicLocalLaws
