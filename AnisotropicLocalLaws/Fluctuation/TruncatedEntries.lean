import AnisotropicLocalLaws.Fluctuation.MomentRecursion
import AnisotropicLocalLaws.Resolvent.EntryLine

/-! # Truncated entries and entrywise differentiation

`line_measurable` gives joint measurability of derivatives along an entry replacement.
`dropE_indep` separates the other entries from the replaced entry under independence.
`Entries` records pointwise truncation and normalized moments.
`Entries.kp_le` bounds the entry cumulants by the support-dependent scale.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### One matrix size -/

section Fixed
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- The matrix with given entries. -/
def matOf (r : n × p → ℝ) : Matrix n p ℝ := Matrix.of fun a b => r (a, b)

omit [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] in
theorem matOf_continuous : Continuous (matOf : (n × p → ℝ) → Matrix n p ℝ) :=
  continuous_matrix fun a b => continuous_apply (a, b)

omit [Fintype p] [Fintype n] in
theorem replace_matOf_continuous (s : n × p) :
    Continuous fun q : (n × p → ℝ) × ℝ => replaceRealEntry (matOf q.1) s.1 s.2 q.2 := by
  simp only [replace_affine]
  have h1 : Continuous fun q : (n × p → ℝ) × ℝ => matOf q.1 := matOf_continuous.comp continuous_fst
  have h2 : Continuous fun q : (n × p → ℝ) × ℝ => q.2 - matOf q.1 s.1 s.2 :=
    continuous_snd.sub ((continuous_apply s).comp continuous_fst)
  exact h1.add (h2.smul continuous_const)

open scoped ContDiff in
/-- Joint measurability of the derivatives in one entry. -/
theorem line_measurable {H : Matrix n p ℝ → ℂ} (hH : ContDiff ℝ ∞ H) (s : n × p) (k : ℕ) :
    Measurable fun q : (n × p → ℝ) × ℝ =>
      iteratedDeriv k (fun t => H (replaceRealEntry (matOf q.1) s.1 s.2 t)) q.2 := by
  simp only [iteratedDeriv_line hH]
  exact ((lineDk_contDiff hH s.1 s.2 k).continuous.comp (replace_matOf_continuous s)).measurable

/-- The entries with the entry `s` set to zero. -/
def dropE (Z : Matrix n p ℝ) (s q : n × p) : ℝ := if q = s then 0 else Z q.1 q.2

omit [Fintype p] [Fintype n] in
theorem replace_dropE (Z : Matrix n p ℝ) (s : n × p) (t : ℝ) :
    replaceRealEntry (matOf (dropE Z s)) s.1 s.2 t = replaceRealEntry Z s.1 s.2 t := by
  ext a b
  by_cases h : (a, b) = s
  · subst h; rw [replaceRealEntry_at, replaceRealEntry_at]
  · have h' : a ≠ s.1 ∨ b ≠ s.2 := by
      by_contra hc
      push Not at hc
      exact h (Prod.ext hc.1 hc.2)
    rw [replaceRealEntry_other _ _ _ _ _ _ h', replaceRealEntry_other _ _ _ _ _ _ h']
    simp [matOf, dropE, h]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

omit [Fintype p] [Fintype n] in
theorem dropE_measurable {Z : Ω → Matrix n p ℝ} (hZ : ∀ a b, Measurable fun ω => Z ω a b)
    (s : n × p) : Measurable fun ω => dropE (Z ω) s := by
  refine measurable_pi_iff.mpr fun q => ?_
  unfold dropE
  split_ifs
  · exact measurable_const
  · exact hZ q.1 q.2

omit [Fintype p] [Fintype n] in
/-- The other entries are independent of the entry `s`. -/
theorem dropE_indep [Fintype p] [Fintype n] {Z : Ω → Matrix n p ℝ}
    (hZ : ∀ a b, Measurable fun ω => Z ω a b)
    (hi : iIndepFun (fun (q : n × p) ω => Z ω q.1 q.2) P) (s : n × p) :
    IndepFun (fun ω => dropE (Z ω) s) (fun ω => Z ω s.1 s.2) P := by
  have h := hi.indepFun_finset (univ.erase s) {s} (by simp) fun q => hZ q.1 q.2
  let f : (univ.erase s → ℝ) → n × p → ℝ := fun w q => if hq : q ∈ univ.erase s then w ⟨q, hq⟩ else 0
  let g : (({s} : Finset (n × p)) → ℝ) → ℝ := fun w => w ⟨s, mem_singleton_self s⟩
  have hf : Measurable f := measurable_pi_iff.mpr fun q => by
    change Measurable fun w : (univ.erase s → ℝ) => if hq : q ∈ univ.erase s then w ⟨q, hq⟩ else 0
    split_ifs with hq
    · exact measurable_pi_apply _
    · exact measurable_const
  have h2 := h.comp hf (measurable_pi_apply (⟨s, mem_singleton_self s⟩ : ({s} : Finset (n × p))))
  refine h2.congr (Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => rfl)
  funext q
  by_cases hq : q = s
  · subst hq; simp [f, dropE]
  · simp [f, dropE, hq]

/-! ### Crude bounds -/

theorem norm_single_le (a : n) (b : p) : ‖(Matrix.single a b (1 : ℂ) : Matrix n p ℂ)‖ ≤ 1 := by
  refine matrix_norm_le_of_energy _ 1 zero_le_one fun v => ?_
  have e : (Matrix.single a b (1 : ℂ) : Matrix n p ℂ) *ᵥ v = Pi.single a (v b) := by
    ext c
    by_cases h : a = c
    · subst h; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
    · simp [Matrix.mulVec, dotProduct, h, Ne.symm h]
  rw [e, one_pow, one_mul]
  have h1 : vectorEnergy (Pi.single a (v b)) = ‖v b‖ ^ 2 := by
    unfold vectorEnergy
    rw [sum_eq_single a (fun c _ hc => by simp [hc]) (by simp)]; simp
  rw [h1]
  exact single_le_sum (f := fun b => ‖v b‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ b)

/-- `‖M‖ ≤ n p` if the entries are at most one. -/
theorem norm_le_card (M : Matrix n p ℝ) (hM : ∀ a b, |M a b| ≤ 1) :
    ‖M.map Complex.ofReal‖ ≤ Fintype.card n * Fintype.card p := by
  have e : M.map Complex.ofReal = ∑ a, ∑ b, (M a b : ℂ) • (Matrix.single a b (1 : ℂ)) := by
    ext c d
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => (norm_sum_le _ _).trans
    (sum_le_sum (g := fun _ => (1 : ℝ)) fun b _ => ?_)).trans (le_of_eq (by simp)))
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (hM a b) (norm_single_le a b) (norm_nonneg _) zero_le_one).trans (one_mul 1).le

theorem beta2_le_norm (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) :
    beta2 J μ i ≤ 16 * ‖J‖ := by
  have hE : ∀ a : Fin 4, vectorEnergy (Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i a :
      Idx p n → ℂ) ≤ 1 := by
    have h : ∀ c : Idx p n, vectorEnergy (Pi.single c (1 : ℂ)) ≤ 1 := fun c => by
      unfold vectorEnergy
      rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
    intro a
    fin_cases a <;> exact h _
  calc beta2 J μ i ≤ ∑ _k : Fin 4 × Fin 4, ‖J‖ := sum_le_sum fun k _ =>
        (norm_form_le (hE k.1) (hE k.2) J).trans (one_mul _).le
    _ = _ := by simp

/-- The constants of `a Y^{e-1} conj(Y)^e`. -/
def cF (e : ℕ) : ℕ → ℝ := cmul cS (cmul (cpow cQ (e - 1)) (cpow cQ e))

theorem cF_nonneg (e k : ℕ) : 0 ≤ cF e k :=
  cmul_nonneg cS_nonneg (cmul_nonneg (cpow_nonneg cQ_nonneg _) (cpow_nonneg cQ_nonneg _)) k

theorem Growth.Wpow {f g : ℝ → ℂ} {t b N N' : ℝ} (hf : Growth f t b N cS) (hg : Growth g t b N' cQ)
    (hb : 1 ≤ b) {e : ℕ} (he : 1 ≤ e) :
    Growth (fun r => f r * AnisotropicLocalLaws.Wpow e (g r)) t b (N * N' ^ (2 * e - 1)) (cF e) := by
  have hc : Growth (fun r => starRingEnd ℂ (g r)) t b N' cQ := by
    have h := hg.clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) (R := 1)
      (fun v => by rw [one_mul]; exact (RCLike.norm_conj v).le) zero_le_one
    rwa [one_mul] at h
  have h := hf.mul ((hg.pow hb (e - 1)).mul (hc.pow hb e))
  have e1 : N' ^ (e - 1) * N' ^ e = N' ^ (2 * e - 1) := by rw [← pow_add]; congr 1; omega
  rw [e1] at h
  exact h

end Fixed

/-! ### The random matrix -/

section Rand
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Measurable independent centered entries with second moment `1/n`,
fourth moment at most `C4/n²`, and pointwise support bound `χ`,
where `n^(-1/2) ≤ χ ≤ 1` and `cχ > 0`. -/
structure Entries (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (C4 cχ : ℝ) : Prop where
  C4_nonneg : 0 ≤ C4
  meas : ∀ n a b, Measurable fun ω => Z n ω a b
  law : ∀ n a b, EntryLaw (μ n) (fun ω => Z n ω a b) n (χ n) C4
  indep : ∀ n, iIndepFun (fun (q : Sx p n) ω => Z n ω q.1 q.2) (μ n)
  low : ∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n
  le_one : ∀ n, χ n ≤ 1
  c_pos : 0 < cχ

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ : ℝ}

theorem Entries.χ_nonneg (E : Entries μ p Z χ C4 cχ) (n : ℕ) : 0 ≤ χ n :=
  (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans (E.low n)

/-- `κ_{k+1}` of the entries. -/
noncomputable def kpZ (μ : ∀ n, Measure (Ω n)) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (k n : ℕ) (s : Sx p n) : ℝ := CumulantRecursion.cumulant (k + 1) (fun ω => Z n ω s.1 s.2) (μ n)

/-- `n^{-3/2} χ^{k-2}`. -/
noncomputable def cZ (χ : ℕ → ℝ) (k n : ℕ) : ℝ := ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 3 * χ n ^ (k - 2)

theorem half_le_one (n : ℕ) : (n : ℝ) ^ (-(1 / 2) : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; rw [Nat.cast_zero, Real.zero_rpow (by norm_num)]; exact zero_le_one
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h) (by norm_num)

theorem Entries.cZ_nonneg (E : Entries μ p Z χ C4 cχ) (k n : ℕ) : 0 ≤ cZ χ k n :=
  mul_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) _) (pow_nonneg (E.χ_nonneg n) _)

theorem Entries.cZ_le (E : Entries μ p Z χ C4 cχ) (k n : ℕ) : cZ χ k n ≤ 1 :=
  (mul_le_mul (pow_le_one₀ (Real.rpow_nonneg (Nat.cast_nonneg n) _) (half_le_one n))
    (pow_le_one₀ (E.χ_nonneg n) (E.le_one n)) (pow_nonneg (E.χ_nonneg n) _) zero_le_one).trans
    (one_mul 1).le

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem Entries.kp_one (E : Entries μ p Z χ C4 cχ) (n : ℕ) (s : Sx p n) :
    kpZ μ Z 1 n s = (n : ℝ)⁻¹ := by
  have L := E.law n s.1 s.2
  have hx := Lyapunov.zero_mem_interior_expSet L.meas L.bdd
  unfold kpZ
  rw [CumulantRecursion.cumulant_two_eq_moment_of_centered hx L.mean]
  exact L.var

theorem Entries.kp_le (E : Entries μ p Z χ C4 cχ) (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (s : Sx p n) :
    |kpZ μ Z k n s| ≤ Ccum C4 (k + 1) * cZ χ k n := by
  have hn : 1 ≤ n := by have := s.1.2; omega
  have h := kappa_used hn E.C4_nonneg (E.law n s.1 s.2) (E.low n) k hk
  have e : ((n : ℝ) ^ (-(1 / 2) : ℝ)) ^ 3 = (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  rw [cZ, e]
  exact h

end Rand

end AnisotropicLocalLaws
