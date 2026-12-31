import AnisotropicLocalLaws.Resolvent.DerivativeGrowth

/-! # Resolvent comparison along a real entry

`cmpLine_entry_le` bounds entries after a small change of one real coordinate.
`cmpLine_im_le_sharp` controls the new diagonal imaginary parts.
`cmpLine_mn_sub_le` bounds the normalized trace change through projected Ward energies.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

/-! ### Entry replacement identities -/

omit [Fintype p] [Fintype n] in
/-- Replacing the same entry twice is replacing it once. -/
theorem cmpLine_replace_replace (Z : Matrix n p ℝ) (μ : n) (i : p) (t r : ℝ) :
    replaceRealEntry (replaceRealEntry Z μ i t) μ i r = replaceRealEntry Z μ i r := by
  rw [replaceRealEntry, replaceRealEntry_at, replaceRealEntry, replaceRealEntry, add_assoc,
    ← add_smul]
  congr 2
  ring

/-- The entries of `M D N`. -/
theorem cmpLine_mul_D_mul (M N : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) (a c : Idx p n) :
    (M * Dmat μ i * N) a c = M a (lab2 μ) * N (lab1 i) c + M a (lab1 i) * N (lab2 μ) c := by
  have h := form_D M N (Pi.single a 1) (Pi.single c 1) μ i
  simpa using h

/-- `J(Z_t) = J(Z) - δ J(Z_t) D J(Z)`, the resolvent identity in the other order. -/
theorem cmpLine_J_sub (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (t : ℝ) : Jmat B A z (replaceRealEntry Z μ i t) = Jmat B A z Z -
      (t - Z μ i) • (Jmat B A z (replaceRealEntry Z μ i t) * Dmat μ i * Jmat B A z Z) := by
  have h := J_sub hB hA hz (replaceRealEntry Z μ i t) μ i (Z μ i)
  rw [cmpLine_replace_replace, replaceRealEntry_original, replaceRealEntry_at] at h
  have e : (Z μ i - t) = -(t - Z μ i) := by ring
  rw [e, neg_smul, sub_neg_eq_add] at h
  exact eq_sub_of_add_eq h.symm

/-- `J(Z_t)_{ac} = J_{ac} - δ (J_{aμ} J(Z_t)_{ic} + J_{ai} J(Z_t)_{μc})`. -/
theorem cmpLine_entry (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (t : ℝ) (a c : Idx p n) : Jmat B A z (replaceRealEntry Z μ i t) a c =
      Jmat B A z Z a c - ((t - Z μ i : ℝ) : ℂ) *
        (Jmat B A z Z a (lab2 μ) * Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) c +
          Jmat B A z Z a (lab1 i) * Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) c) := by
  conv_lhs => rw [J_sub hB hA hz Z μ i t]
  rw [Matrix.sub_apply, Matrix.smul_apply, cmpLine_mul_D_mul, Complex.real_smul]

/-- `J(Z_t)_{ac} = J_{ac} - δ (J(Z_t)_{aμ} J_{ic} + J(Z_t)_{ai} J_{μc})`. -/
theorem cmpLine_entry' (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (t : ℝ) (a c : Idx p n) : Jmat B A z (replaceRealEntry Z μ i t) a c =
      Jmat B A z Z a c - ((t - Z μ i : ℝ) : ℂ) *
        (Jmat B A z (replaceRealEntry Z μ i t) a (lab2 μ) * Jmat B A z Z (lab1 i) c +
          Jmat B A z (replaceRealEntry Z μ i t) a (lab1 i) * Jmat B A z Z (lab2 μ) c) := by
  conv_lhs => rw [cmpLine_J_sub hB hA hz Z μ i t]
  rw [Matrix.sub_apply, Matrix.smul_apply, cmpLine_mul_D_mul, Complex.real_smul]

/-! ### Entry bounds after replacement -/

/-- If the resolvent entries are bounded by `b` and `4*|δ|*b ≤ 1`, then the resolvent
entries after the change are bounded by `2*b`. -/
theorem cmpLine_entry_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (t : ℝ) {b : ℝ} (hb : ∀ a c, ‖Jmat B A z Z a c‖ ≤ b) (h : 4 * |t - Z μ i| * b ≤ 1)
    (a c : Idx p n) : ‖Jmat B A z (replaceRealEntry Z μ i t) a c‖ ≤ 2 * b := by
  have : Nonempty (Idx p n × Idx p n) := ⟨(a, c)⟩
  obtain ⟨⟨a₀, c₀⟩, hmax⟩ := Finite.exists_max
    fun q : Idx p n × Idx p n => ‖Jmat B A z (replaceRealEntry Z μ i t) q.1 q.2‖
  refine (hmax (a, c)).trans ?_
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb a c)
  have h1 := hmax (lab1 i, c₀)
  have h2 := hmax (lab2 μ, c₀)
  have e := cmpLine_entry hB hA hz Z μ i t a₀ c₀
  dsimp only at h1 h2 ⊢
  set K := ‖Jmat B A z (replaceRealEntry Z μ i t) a₀ c₀‖
  have hK0 : 0 ≤ K := norm_nonneg _
  have key : K ≤ b + |t - Z μ i| * (b * K + b * K) := by
    refine (congrArg norm e).le.trans ((norm_sub_le _ _).trans (add_le_add (hb _ _) ?_))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (hb _ _) h1 (norm_nonneg _) hb0)
      (mul_le_mul (hb _ _) h2 (norm_nonneg _) hb0)
  nlinarith [mul_le_mul_of_nonneg_right h hK0]

/-! ### Diagonal imaginary parts -/

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
/-- The diagonal of `Im J`. -/
theorem cmpLine_imPart_diag (M : Matrix (Idx p n) (Idx p n) ℂ) (a : Idx p n) :
    matrixImaginaryPart M a a = ((M a a).im : ℂ) := by
  simp only [matrixImaginaryPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, RCLike.star_def, Complex.sub_conj]
  push_cast
  field_simp

/-! ### Comparison of diagonal energies -/

/-- Ward's identity for one row: `∑_{j ∈ I₁} |J_{aj}|² = v_a / η`. -/
theorem cmpLine_ward_row (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (a : Idx p n) :
    ∑ j : p, ‖Jmat B A z Z a (lab1 j)‖ ^ 2 = (Jmat B A z Z a a).im / z.im := by
  have h := (ward_general hB hA hz Z (Pi.single a 1)).1
  have e : (rv (Pi.single a (1 : ℝ)) : Idx p n → ℂ) = Pi.single a 1 := by
    ext c
    by_cases hc : c = a
    · subst hc; simp [rv]
    · simp [rv, hc]
  rw [e] at h
  simpa using h

/-- `Im J_{aa} ≥ 0`. -/
theorem cmpLine_im_nonneg (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (a : Idx p n) : 0 ≤ (Jmat B A z Z a a).im := by
  have h := cmpLine_ward_row hB hA hz Z a
  have h0 : 0 ≤ (Jmat B A z Z a a).im / z.im := h ▸ sum_nonneg fun _ _ => sq_nonneg _
  simpa [div_mul_cancel₀ _ hz.ne'] using mul_nonneg h0 hz.le

theorem cmpLine_sq_sub_le (x y w : ℂ) : ‖x - (y + w)‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖w‖ ^ 2) := by
  have h : ‖x - (y + w)‖ ≤ ‖x‖ + (‖y‖ + ‖w‖) :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  nlinarith [norm_nonneg (x - (y + w)), sq_nonneg (‖x‖ - ‖y‖), sq_nonneg (‖x‖ - ‖w‖),
    sq_nonneg (‖y‖ - ‖w‖)]

/-- A bound on the change times the new resolvent entries controls each new diagonal
imaginary part by the original diagonal imaginary parts. -/
theorem cmpLine_im_le_of (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n)
    (i : p) (t : ℝ) {κ : ℝ}
    (hκ : ∀ a c, |t - Z μ i| * ‖Jmat B A z (replaceRealEntry Z μ i t) a c‖ ≤ κ) (a : Idx p n) :
    (Jmat B A z (replaceRealEntry Z μ i t) a a).im ≤ 3 * (Jmat B A z Z a a).im +
      3 * κ ^ 2 * ((Jmat B A z Z (lab1 i) (lab1 i)).im + (Jmat B A z Z (lab2 μ) (lab2 μ)).im) := by
  have w := cmpLine_ward_row hB hA hz (replaceRealEntry Z μ i t) a
  have wa := cmpLine_ward_row hB hA hz Z a
  have wi := cmpLine_ward_row hB hA hz Z (lab1 i)
  have wm := cmpLine_ward_row hB hA hz Z (lab2 μ)
  have hterm : ∀ (c d : Idx p n) (j : p), ‖((t - Z μ i : ℝ) : ℂ) *
      (Jmat B A z (replaceRealEntry Z μ i t) a c * Jmat B A z Z d (lab1 j))‖ ^ 2 ≤
        κ ^ 2 * ‖Jmat B A z Z d (lab1 j)‖ ^ 2 := by
    intro c d j
    rw [← mul_pow, ← mul_assoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (hκ a c) (norm_nonneg _)) 2
  have key : ∑ j : p, ‖Jmat B A z (replaceRealEntry Z μ i t) a (lab1 j)‖ ^ 2 ≤
      ∑ j : p, (3 * ‖Jmat B A z Z a (lab1 j)‖ ^ 2 +
        (3 * κ ^ 2 * ‖Jmat B A z Z (lab1 i) (lab1 j)‖ ^ 2 +
          3 * κ ^ 2 * ‖Jmat B A z Z (lab2 μ) (lab1 j)‖ ^ 2)) := by
    refine sum_le_sum fun j _ => ?_
    rw [cmpLine_entry' hB hA hz Z μ i t a (lab1 j), mul_add]
    refine (cmpLine_sq_sub_le _ _ _).trans ?_
    linarith [hterm (lab2 μ) (lab1 i) j, hterm (lab1 i) (lab2 μ) j]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, w, wa, wi, wm] at key
  have h := mul_le_mul_of_nonneg_right key hz.le
  have e : ∀ x : ℝ, x / z.im * z.im = x := fun x => div_mul_cancel₀ x hz.ne'
  calc _ = (Jmat B A z (replaceRealEntry Z μ i t) a a).im / z.im * z.im := (e _).symm
    _ ≤ _ := h
    _ = 3 * ((Jmat B A z Z a a).im / z.im * z.im) + 3 * κ ^ 2 *
          ((Jmat B A z Z (lab1 i) (lab1 i)).im / z.im * z.im +
            (Jmat B A z Z (lab2 μ) (lab2 μ)).im / z.im * z.im) := by ring
    _ = _ := by rw [e, e, e]

/-- After a small entry change, `v_a` is at most `3*v_a + (3/4)*(v_i + v_μ)`
with the quantities on the right evaluated before the change. -/
theorem cmpLine_im_le_sharp (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) {b : ℝ} (hb : ∀ a c, ‖Jmat B A z Z a c‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) (a : Idx p n) :
    (Jmat B A z (replaceRealEntry Z μ i t) a a).im ≤ 3 * (Jmat B A z Z a a).im +
      3 / 4 * ((Jmat B A z Z (lab1 i) (lab1 i)).im + (Jmat B A z Z (lab2 μ) (lab2 μ)).im) := by
  have hκ : ∀ a c, |t - Z μ i| * ‖Jmat B A z (replaceRealEntry Z μ i t) a c‖ ≤ 1 / 2 := by
    intro a c
    have := mul_le_mul_of_nonneg_left (cmpLine_entry_le hB hA hz Z μ i t hb h a c)
      (abs_nonneg (t - Z μ i))
    linarith
  refine (cmpLine_im_le_of hB hA hz Z μ i t hκ a).trans (le_of_eq ?_)
  ring

/-- In the reverse direction, `v_a` is at most `3*v_a + (3/16)*(v_i + v_μ)`
with the quantities on the right evaluated after the change. -/
theorem cmpLine_im_le_back (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) {b : ℝ} (hb : ∀ a c, ‖Jmat B A z Z a c‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) (a : Idx p n) :
    (Jmat B A z Z a a).im ≤ 3 * (Jmat B A z (replaceRealEntry Z μ i t) a a).im +
      3 / 16 * ((Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im +
        (Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im) := by
  have hκ : ∀ a c, |Z μ i - replaceRealEntry Z μ i t μ i| * ‖Jmat B A z
      (replaceRealEntry (replaceRealEntry Z μ i t) μ i (Z μ i)) a c‖ ≤ 1 / 4 := by
    intro a c
    rw [cmpLine_replace_replace, replaceRealEntry_original, replaceRealEntry_at, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left (hb a c) (abs_nonneg (t - Z μ i))
    linarith
  have h1 := cmpLine_im_le_of hB hA hz (replaceRealEntry Z μ i t) μ i (Z μ i) hκ a
  rw [cmpLine_replace_replace, replaceRealEntry_original] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-! ### Projected products and trace differences -/

/-- Cauchy-Schwarz and Ward: `|(J P₁ J')_{ac}| ≤ √(v_a v'_c) / η` for `J = J(Z)`, `J' = J(Z')`. -/
theorem cmpLine_ward_cs (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z Z' : Matrix n p ℝ)
    (a c : Idx p n) : ‖(Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) * Jmat B A z Z') a c‖ ≤
      √((Jmat B A z Z a a).im * (Jmat B A z Z' c c).im) / z.im := by
  have e : (Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) * Jmat B A z Z') a c =
      ∑ j : p, Jmat B A z Z a (lab1 j) * Jmat B A z Z' (lab1 j) c := by
    simp [P1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hs : ∀ j : p, Jmat B A z Z' (lab1 j) c = Jmat B A z Z' c (lab1 j) := fun j =>
    congrFun (congrFun (J_symm hB hA hz Z') c) (lab1 j)
  have h1 : ‖(Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) * Jmat B A z Z') a c‖ ≤
      ∑ j : p, ‖Jmat B A z Z a (lab1 j)‖ * ‖Jmat B A z Z' c (lab1 j)‖ := by
    rw [e]
    refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun j _ => ?_))
    rw [norm_mul, hs]
  refine h1.trans ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_))
  rw [cmpLine_ward_row hB hA hz, cmpLine_ward_row hB hA hz, Real.sqrt_div' _ hz.le,
    Real.sqrt_div' _ hz.le, div_mul_div_comm, Real.mul_self_sqrt hz.le,
    Real.sqrt_mul (cmpLine_im_nonneg hB hA hz Z a)]

/-- `m_n(Z_t) - m_n(Z) = -(δ/n) ((J P₁ J(Z_t))_{iμ} + (J P₁ J(Z_t))_{μi})`. -/
theorem cmpLine_mn_sub_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) : mn B A z (replaceRealEntry Z μ i t) - mn B A z Z =
      -(ninv n * (((t - Z μ i : ℝ) : ℂ) *
        ((Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) *
          Jmat B A z (replaceRealEntry Z μ i t)) (lab2 μ) (lab1 i) +
          (Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) *
            Jmat B A z (replaceRealEntry Z μ i t)) (lab1 i) (lab2 μ)))) := by
  have hsum : ∀ a c : Idx p n,
      (Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) *
        Jmat B A z (replaceRealEntry Z μ i t)) a c =
        ∑ j : p, Jmat B A z Z a (lab1 j) * Jmat B A z (replaceRealEntry Z μ i t) (lab1 j) c := by
    intro a c
    simp [P1, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hmn : ∀ Z' : Matrix n p ℝ, mn B A z Z' = ninv n * ∑ j : p, Jmat B A z Z' (lab1 j) (lab1 j) :=
    fun _ => rfl
  rw [hmn, hmn, ← mul_sub, ← sum_sub_distrib, ← mul_neg, hsum, hsum, ← sum_add_distrib]
  congr 1
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [cmpLine_entry' hB hA hz Z μ i t (lab1 j) (lab1 j)]
  ring

/-- For any entry change, the normalized trace difference is at most twice the absolute
change times the geometric mean of the two endpoint normalized diagonal maxima. -/
theorem cmpLine_mn_sub_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) : ‖mn B A z (replaceRealEntry Z μ i t) - mn B A z Z‖ ≤
      2 * |t - Z μ i| * √(max ((Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im))
          ((Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im)) *
        max ((Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im / (Fintype.card n * z.im))
          ((Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im /
            (Fintype.card n * z.im))) := by
  have : Nonempty n := ⟨μ⟩
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hN : 0 < Fintype.card n * z.im := mul_pos hn hz
  set S := max ((Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im))
    ((Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im))
  set S' := max ((Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im /
    (Fintype.card n * z.im)) ((Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im /
      (Fintype.card n * z.im))
  have one : ∀ a c : Idx p n, (Jmat B A z Z a a).im / (Fintype.card n * z.im) ≤ S →
      (Jmat B A z (replaceRealEntry Z μ i t) c c).im / (Fintype.card n * z.im) ≤ S' →
      ‖(Jmat B A z Z * (P1 : Matrix (Idx p n) (Idx p n) ℂ) *
         Jmat B A z (replaceRealEntry Z μ i t)) a c‖ ≤
        Fintype.card n * √(S * S') := by
    intro a c h1 h2
    have v1 := cmpLine_im_nonneg hB hA hz Z a
    have v2 := cmpLine_im_nonneg hB hA hz (replaceRealEntry Z μ i t) c
    refine (cmpLine_ward_cs hB hA hz _ _ a c).trans ?_
    rw [div_le_iff₀ hz]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h1' := (div_le_iff₀ hN).mp h1
    have h2' := (div_le_iff₀ hN).mp h2
    have hS0 : 0 ≤ S := (div_nonneg v1 hN.le).trans h1
    have hS0' : 0 ≤ S' := (div_nonneg v2 hN.le).trans h2
    calc _ ≤ S * (Fintype.card n * z.im) * (S' * (Fintype.card n * z.im)) :=
          mul_le_mul h1' h2' v2 (mul_nonneg hS0 hN.le)
      _ = (Fintype.card n * z.im) ^ 2 * √(S * S') ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hS0 hS0')]; ring
      _ = _ := by ring
  have hb1 := one (lab2 μ) (lab1 i) (le_max_right _ _) (le_max_left _ _)
  have hb2 := one (lab1 i) (lab2 μ) (le_max_left _ _) (le_max_right _ _)
  have hninv : ‖ninv n‖ = (Fintype.card n : ℝ)⁻¹ := by simp [ninv]
  rw [cmpLine_mn_sub_eq hB hA hz, norm_neg, norm_mul, norm_mul, hninv, Complex.norm_real,
    Real.norm_eq_abs]
  calc _ ≤ (Fintype.card n : ℝ)⁻¹ * (|t - Z μ i| *
        (Fintype.card n * √(S * S') + Fintype.card n * √(S * S'))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          (inv_nonneg.mpr hn.le)
        exact (norm_add_le _ _).trans (add_le_add hb1 hb2)
    _ = _ := by field_simp; ring

/-! ### Comparison of derivative scales -/

/-- `(s_a + s_i + s_μ)(Z_t) ≤ 6 (s_a + s_i + s_μ)(Z)`, `s_a = Im J_{aa} / (n η)`. -/
theorem cmpLine_size_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) {b : ℝ} (hb : ∀ a c, ‖Jmat B A z Z a c‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) (a : Idx p n) :
    (Jmat B A z (replaceRealEntry Z μ i t) a a).im / (Fintype.card n * z.im) +
      (Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
      (Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im) ≤
      6 * ((Jmat B A z Z a a).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im)) := by
  have ha := cmpLine_im_le_sharp hB hA hz Z μ i t hb h a
  have hi := cmpLine_im_le_sharp hB hA hz Z μ i t hb h (lab1 i)
  have hm := cmpLine_im_le_sharp hB hA hz Z μ i t hb h (lab2 μ)
  have pa := cmpLine_im_nonneg hB hA hz Z a
  have pi := cmpLine_im_nonneg hB hA hz Z (lab1 i)
  have pm := cmpLine_im_nonneg hB hA hz Z (lab2 μ)
  rw [← add_div, ← add_div, ← add_div, ← add_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hz.le)
  linarith

/-- The data for the sizes with `|Y|`: the two one-sided bounds for `σ = s_i + s_μ`, and
`|m_n(Z_t) - m_n(Z)| ≤ (σ(Z) + σ(Z_t)) / 4`. -/
theorem cmpLine_sigma (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) {b : ℝ} (hb1 : 1 ≤ b) (hb : ∀ a c, ‖Jmat B A z Z a c‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) :
    ∃ σ σ' : ℝ, 0 ≤ σ ∧ 0 ≤ σ' ∧
      σ = (Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im) ∧
      σ' = (Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
        (Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im) ∧
      σ' ≤ 9 / 2 * σ ∧ σ ≤ 27 / 8 * σ' ∧
      ‖mn B A z (replaceRealEntry Z μ i t) - mn B A z Z‖ ≤ (σ + σ') / 4 := by
  have hi := cmpLine_im_le_sharp hB hA hz Z μ i t hb h (lab1 i)
  have hm := cmpLine_im_le_sharp hB hA hz Z μ i t hb h (lab2 μ)
  have ki := cmpLine_im_le_back hB hA hz Z μ i t hb h (lab1 i)
  have km := cmpLine_im_le_back hB hA hz Z μ i t hb h (lab2 μ)
  have hN : (0 : ℝ) ≤ Fintype.card n * z.im := mul_nonneg (Nat.cast_nonneg _) hz.le
  have pi := div_nonneg (cmpLine_im_nonneg hB hA hz Z (lab1 i)) hN
  have pm := div_nonneg (cmpLine_im_nonneg hB hA hz Z (lab2 μ)) hN
  have qi := div_nonneg (cmpLine_im_nonneg hB hA hz (replaceRealEntry Z μ i t) (lab1 i)) hN
  have qm := div_nonneg (cmpLine_im_nonneg hB hA hz (replaceRealEntry Z μ i t) (lab2 μ)) hN
  refine ⟨_, _, add_nonneg pi pm, add_nonneg qi qm, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← add_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hN
  · rw [← add_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hN
  · refine (cmpLine_mn_sub_le hB hA hz Z μ i t).trans ?_
    have hδ : |t - Z μ i| ≤ 1 / 4 := by nlinarith [abs_nonneg (t - Z μ i)]
    have hM := max_le_add_of_nonneg pi pm
    have hM' := max_le_add_of_nonneg qi qm
    have hs := Real.sqrt_le_sqrt (mul_le_mul hM hM' (le_max_of_le_left qi) (add_nonneg pi pm))
    refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
    generalize (Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
      (Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im) = σ at *
    generalize (Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im /
      (Fintype.card n * z.im) + (Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im /
        (Fintype.card n * z.im) = σ' at *
    have h0 : 0 ≤ σ := (le_max_of_le_left pi).trans hM
    have h0' : 0 ≤ σ' := (le_max_of_le_left qi).trans hM'
    have hr : √(σ * σ') ≤ (σ + σ') / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (σ - σ')]⟩
    calc _ ≤ 2 * (1 / 4) * ((σ + σ') / 2) := by gcongr
      _ = _ := by ring

/-- `(|Y| + s_i + s_μ)(Z_t) ≤ 6 (|Y| + s_i + s_μ)(Z)`, `Y = m_n - m`. -/
theorem cmpLine_Ysize_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (μ : n) (i : p) (t : ℝ) {b : ℝ} (hb1 : 1 ≤ b) (hb : ∀ a c, ‖Jmat B A z Z a c‖ ≤ b)
    (h : 4 * |t - Z μ i| * b ≤ 1) :
    ‖mn B A z (replaceRealEntry Z μ i t) - mdet B A z‖ +
      (Jmat B A z (replaceRealEntry Z μ i t) (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
      (Jmat B A z (replaceRealEntry Z μ i t) (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im) ≤
      6 * (‖mn B A z Z - mdet B A z‖ +
        (Jmat B A z Z (lab1 i) (lab1 i)).im / (Fintype.card n * z.im) +
        (Jmat B A z Z (lab2 μ) (lab2 μ)).im / (Fintype.card n * z.im)) := by
  obtain ⟨σ, σ', h0, h0', e, e', h1, _, h3⟩ := cmpLine_sigma hB hA hz Z μ i t hb1 hb h
  rw [add_assoc, add_assoc, ← e, ← e']
  have h4 := norm_sub_le_norm_sub_add_norm_sub (mn B A z (replaceRealEntry Z μ i t)) (mn B A z Z)
    (mdet B A z)
  linarith [norm_nonneg (mn B A z Z - mdet B A z)]

end AnisotropicLocalLaws
