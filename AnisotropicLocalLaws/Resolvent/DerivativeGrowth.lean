import AnisotropicLocalLaws.Fluctuation.SiteGamma

/-! # Deterministic growth bounds for entry derivatives

`Growth` records smoothness and bounds for all iterated derivatives at a point.
`Growth.mul` combines these bounds by the Leibniz rule.
`growth_J` and `growth_nQ` give growth estimates for the resolvent and its averaged expression.
-/


open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Derivative growth estimates -/

section Class
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` is smooth and `‖∂^k f(t)‖ ≤ c_k b^k N`. -/
def Growth (f : ℝ → E) (t b N : ℝ) (c : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, ContDiff ℝ k f) ∧ ∀ k, ‖iteratedDeriv k f t‖ ≤ c k * b ^ k * N

variable {f g : ℝ → E} {t b N N' : ℝ} {c d : ℕ → ℝ}

theorem Growth.mono (h : Growth f t b N c) (hb : 0 ≤ b) (hc : ∀ k, 0 ≤ c k) (hN : N ≤ N')
    (hcd : ∀ k, c k ≤ d k) (hN0 : 0 ≤ N') : Growth f t b N' d :=
  ⟨h.1, fun k => (h.2 k).trans ((mul_le_mul_of_nonneg_left hN (mul_nonneg (hc k)
    (pow_nonneg hb k))).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcd k)
      (pow_nonneg hb k)) hN0))⟩

theorem Growth.add (h : Growth f t b N c) (h' : Growth g t b N d) :
    Growth (fun r => f r + g r) t b N (fun k => c k + d k) := by
  refine ⟨fun k => (h.1 k).add (h'.1 k), fun k => ?_⟩
  rw [iteratedDeriv_fun_add (h.1 k).contDiffAt (h'.1 k).contDiffAt]
  refine (norm_add_le _ _).trans ((add_le_add (h.2 k) (h'.2 k)).trans (le_of_eq ?_))
  ring

theorem Growth.neg (h : Growth f t b N c) : Growth (fun r => -f r) t b N c := by
  refine ⟨fun k => (h.1 k).neg, fun k => ?_⟩
  rw [iteratedDeriv_fun_neg, norm_neg]
  exact h.2 k

theorem Growth.const (v : E) (hb : 1 ≤ b) (hv : ‖v‖ ≤ N) :
    Growth (fun _ => v) t b N (fun _ => 1) := by
  refine ⟨fun k => contDiff_const, fun k => ?_⟩
  have hN : 0 ≤ N := (norm_nonneg _).trans hv
  have h1 : (1 : ℝ) ≤ b ^ k := one_le_pow₀ hb
  rw [iteratedDeriv_const]
  split_ifs with h
  · subst h; simpa using hv
  · rw [norm_zero]; positivity

/-- A bounded real-linear map. -/
theorem Growth.clm {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] (h : Growth f t b N c)
    (T : E →L[ℝ] E') {R : ℝ} (hR : ∀ v, ‖T v‖ ≤ R * ‖v‖) (hR0 : 0 ≤ R) :
    Growth (fun r => T (f r)) t b (R * N) c := by
  refine ⟨fun k => T.contDiff.comp (h.1 k), fun k => ?_⟩
  have hd : ∀ k r, DifferentiableAt ℝ (iteratedDeriv k f) r := fun k r =>
    ((h.1 (k + 1)).differentiable_iteratedDeriv' k) r
  rw [congrFun (iteratedDeriv_continuousLinear_apply T f hd k) t]
  exact (hR _).trans ((mul_le_mul_of_nonneg_left (h.2 k) hR0).trans (le_of_eq (by ring)))

end Class

section Prod
variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] {f g : ℝ → E} {t b N N' : ℝ} {c d : ℕ → ℝ}

/-- The constants of a product. -/
def cmul (c d : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range (k + 1), (k.choose j : ℝ) * (c j * d (k - j))

theorem cmul_nonneg (hc : ∀ k, 0 ≤ c k) (hd : ∀ k, 0 ≤ d k) (k : ℕ) : 0 ≤ cmul c d k :=
  sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hc _) (hd _))

theorem Growth.mul (h : Growth f t b N c) (h' : Growth g t b N' d) :
    Growth (fun r => f r * g r) t b (N * N') (cmul c d) := by
  refine ⟨fun k => (h.1 k).mul (h'.1 k), fun k => ?_⟩
  rw [iteratedDeriv_fun_mul (h.1 k).contDiffAt (h'.1 k).contDiffAt, cmul, sum_mul, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have e : (k.choose j : E) * iteratedDeriv j f t * iteratedDeriv (k - j) g t =
      (k.choose j : ℝ) • (iteratedDeriv j f t * iteratedDeriv (k - j) g t) := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_assoc]
  rw [e, norm_smul, Real.norm_natCast]
  calc _ ≤ (k.choose j : ℝ) * ((c j * b ^ j * N) * (d (k - j) * b ^ (k - j) * N')) :=
        mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul (h.2 j) (h'.2 (k - j))
          (norm_nonneg _) ((norm_nonneg _).trans (h.2 j)))) (Nat.cast_nonneg _)
    _ = _ := by
        have : b ^ k = b ^ j * b ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hjk]
        rw [this]; ring

/-- The constants of a power. -/
def cpow (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fun _ => 1
  | m + 1 => cmul (cpow c m) c

theorem cpow_nonneg (hc : ∀ k, 0 ≤ c k) (m k : ℕ) : 0 ≤ cpow c m k := by
  induction m generalizing k with
  | zero => exact zero_le_one
  | succ m ih => exact cmul_nonneg ih hc k

theorem Growth.pow [NormOneClass E] (h : Growth f t b N c) (hb : 1 ≤ b) (m : ℕ) :
    Growth (fun r => f r ^ m) t b (N ^ m) (cpow c m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact Growth.const (t := t) (1 : E) hb (N := 1) norm_one.le
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul h

end Prod

/-! ### Resolvent words and averaged expressions -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

theorem energy_Dmat (r : Idx p n → ℂ) (μ : n) (i : p) :
    vectorEnergy (Dmat μ i *ᵥ r) = ‖r (lab1 i)‖ ^ 2 + ‖r (lab2 μ)‖ ^ 2 := by
  have e : Dmat μ i *ᵥ r = Pi.single (lab2 μ) (r (lab1 i)) + Pi.single (lab1 i) (r (lab2 μ)) := by
    ext a
    have h := form_D (1 : Matrix (Idx p n) (Idx p n) ℂ) 1 (Pi.single a 1) r μ i
    rw [one_mul, mul_one, ← entry_left, Matrix.vecMul_one, Matrix.one_mulVec] at h
    rw [h]
    simp only [Pi.add_apply, Pi.single_apply, eq_comm (a := a), ite_mul, one_mul, zero_mul]
  have hne : (lab2 μ : Idx p n) ≠ lab1 i := by simp
  rw [e]
  unfold vectorEnergy
  have e2 : ∀ a, ‖(Pi.single (lab2 μ) (r (lab1 i)) + Pi.single (lab1 i) (r (lab2 μ)) :
      Idx p n → ℂ) a‖ ^ 2 = (if a = lab2 μ then ‖r (lab1 i)‖ ^ 2 else 0) +
        if a = lab1 i then ‖r (lab2 μ)‖ ^ 2 else 0 := by
    intro a
    by_cases h1 : a = lab2 μ
    · subst h1; simp
    · by_cases h2 : a = lab1 i
      · subst h2; simp
      · simp [h1, h2]
  simp only [e2, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- The sum of the norms of resolvent entries between the four vectors `e_i, e_i, e_i, e_μ`. -/
noncomputable def beta2 (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) : ℝ :=
  ∑ k : Fin 4 × Fin 4, ‖Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i k.1 ⬝ᵥ
    (J *ᵥ Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i k.2)‖

theorem beta2_nonneg (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) : 0 ≤ beta2 J μ i :=
  sum_nonneg fun _ _ => norm_nonneg _

omit [DecidableEq p] [DecidableEq n] in
theorem coord_le_energy (v : Idx p n → ℂ) (a : Idx p n) : ‖v a‖ ^ 2 ≤ vectorEnergy v :=
  single_le_sum (f := fun a => ‖v a‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a)

theorem beta2_le (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) (a c : Fin 4) :
    ‖Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i a ⬝ᵥ
      (J *ᵥ Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i c)‖ ≤ beta2 J μ i :=
  pair_le_sum (fun a c => ‖Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i a ⬝ᵥ
    (J *ᵥ Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i c)‖) (fun _ _ => norm_nonneg _) a c

/-- The two coordinates of `J (D J)^k v`. -/
theorem word_coord (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) (k : ℕ) (v : Idx p n → ℂ)
    {m : ℝ} (hm : ∀ a, ‖(J *ᵥ v) a‖ ≤ m) :
    ‖((J * (Dmat μ i * J) ^ k) *ᵥ v) (lab1 i)‖ ≤ (2 * beta2 J μ i) ^ k * m ∧
    ‖((J * (Dmat μ i * J) ^ k) *ᵥ v) (lab2 μ)‖ ≤ (2 * beta2 J μ i) ^ k * m := by
  have h1 : ∀ a : Fin 4, ‖Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i a ⬝ᵥ (J *ᵥ v)‖ ≤ m := by
    have h0 := hm (lab1 i)
    have h2 := hm (lab2 μ)
    rw [entry_left J v] at h0 h2
    intro a
    fin_cases a
    · exact h0
    · exact h0
    · exact h0
    · exact h2
  have hw := word_bound (beta2_le J μ i) v h1 k
  rw [entry_left _ v (lab1 i), entry_left _ v (lab2 μ)]
  exact ⟨hw 2, hw 3⟩

/-- `‖J (D J)^{k+1}‖ ≤ 2 (2b)^k ‖J‖²`. -/
theorem word_norm (J : Matrix (Idx p n) (Idx p n) ℂ) (μ : n) (i : p) (k : ℕ) :
    ‖J * (Dmat μ i * J) ^ (k + 1)‖ ≤ 2 * (2 * beta2 J μ i) ^ k * ‖J‖ ^ 2 := by
  have hβ := beta2_nonneg J μ i
  refine matrix_norm_le_of_energy _ _ (by positivity) fun v => ?_
  have e : (J * (Dmat μ i * J) ^ (k + 1)) *ᵥ v =
      J *ᵥ (Dmat μ i *ᵥ ((J * (Dmat μ i * J) ^ k) *ᵥ v)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, pow_succ']; simp only [mul_assoc]
  have hE := vectorEnergy_nonneg v
  have hJv : ∀ a, ‖(J *ᵥ v) a‖ ≤ ‖J‖ * √(vectorEnergy v) := fun a => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hE]
    exact (coord_le_energy _ a).trans (vectorEnergy_mulVec_le J v ‖J‖ (norm_nonneg _) le_rfl)
  obtain ⟨h2, h3⟩ := word_coord J μ i k v hJv
  rw [e]
  refine (vectorEnergy_mulVec_le J _ ‖J‖ (norm_nonneg _) le_rfl).trans ?_
  rw [energy_Dmat]
  have q2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have q3 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  generalize (2 * beta2 J μ i) ^ k = P at q2 q3 ⊢
  have es : (P * (‖J‖ * √(vectorEnergy v))) ^ 2 = P ^ 2 * ‖J‖ ^ 2 * vectorEnergy v := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE]; ring
  rw [es] at q2 q3
  have hp : 0 ≤ P ^ 2 * ‖J‖ ^ 2 * vectorEnergy v := by positivity
  calc _ ≤ ‖J‖ ^ 2 * (4 * (P ^ 2 * ‖J‖ ^ 2 * vectorEnergy v)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

/-- The constants for `J`. -/
def cJ (k : ℕ) : ℝ := (k.factorial : ℝ) * 2 ^ k

theorem cJ_nonneg (k : ℕ) : 0 ≤ cJ k := by unfold cJ; positivity

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem growth_J (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n) (i : p)
    {b j : ℝ} (hb1 : 1 ≤ b) (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j)
    (hj : ‖Jmat B A z Z‖ ≤ j) :
    Growth (fun t => Jmat B A z (replaceRealEntry Z μ i t)) (Z μ i) b (j ^ 2) cJ := by
  refine ⟨fun k => J_contDiff hB hA hz Z μ i k, fun k => ?_⟩
  rw [J_iteratedDeriv hB hA hz, norm_smul, norm_sign_factorial, cJ]
  have hβ := beta2_nonneg (Jmat B A z Z) μ i
  have hb0 : 0 ≤ b := by linarith
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rcases k with _ | k
  · simp only [pow_zero, mul_one, one_mul]
    exact hj.trans (le_self_pow₀ hj1 two_ne_zero)
  · refine (word_norm _ μ i k).trans ?_
    calc _ ≤ 2 * (2 * b) ^ k * j ^ 2 := by gcongr
      _ = 2 ^ (k + 1) * (b ^ k * j ^ 2) := by rw [mul_pow]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ hb1 (Nat.le_succ k)) (by positivity)) (by positivity)

theorem norm_Gam_le (K : Matrix (Idx p n) (Idx p n) ℂ) : ‖Gam K‖ ≤ Fintype.card p * ‖K‖ := by
  rw [Gam_eq_sum, norm_smul, ninv_norm]
  have h1 : ‖∑ μ : n, ∑ i : p, Dmat μ i * K * Dmat μ i‖ ≤
      Fintype.card n * (Fintype.card p * ‖K‖) := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun μ _ => (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)).trans
      (le_of_eq (b := ∑ _μ : n, ∑ _i : p, ‖K‖) rfl |>.trans (by simp))
    calc _ ≤ ‖(Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)‖ * ‖K‖ *
          ‖(Dmat μ i : Matrix (Idx p n) (Idx p n) ℂ)‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖K‖ * 1 := by
          have := norm_Dmat_le (p := p) μ i
          gcongr
      _ = ‖K‖ := by ring
  have hc : (0 : ℝ) ≤ Fintype.card p * ‖K‖ := by positivity
  rcases eq_or_ne (Fintype.card n : ℝ) 0 with h0 | h0
  · rw [h0, inv_zero, zero_mul]; exact hc
  · calc _ ≤ (Fintype.card n : ℝ)⁻¹ * (Fintype.card n * (Fintype.card p * ‖K‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]

/-- The constants for `s` and for `Q`. -/
def cS : ℕ → ℝ := cmul (cmul cJ fun _ => 1) cJ
def cQ : ℕ → ℝ := fun k => cmul cJ (fun _ => 1) k + cmul (cmul cJ fun _ => 1) cJ k +
  cmul (cmul (cmul cJ fun _ => 1) cJ) cJ k + cmul (cmul cJ (cmul cJ fun _ => 1)) cJ k

theorem cS_nonneg : ∀ k, 0 ≤ cS k :=
  cmul_nonneg (cmul_nonneg cJ_nonneg fun _ => zero_le_one) cJ_nonneg

theorem cQ_nonneg (k : ℕ) : 0 ≤ cQ k := by
  have h1 := cmul_nonneg cJ_nonneg (fun _ : ℕ => zero_le_one (α := ℝ))
  exact add_nonneg (add_nonneg (add_nonneg (h1 k) (cmul_nonneg h1 cJ_nonneg k))
    (cmul_nonneg (cmul_nonneg h1 cJ_nonneg) cJ_nonneg k))
    (cmul_nonneg (cmul_nonneg cJ_nonneg h1) cJ_nonneg k)

variable {F : Matrix (Idx p n) (Idx p n) ℂ} {x y : Idx p n → ℂ}

theorem norm_form_le (hx : vectorEnergy x ≤ 1) (hy : vectorEnergy y ≤ 1)
    (M : Matrix (Idx p n) (Idx p n) ℂ) : ‖matrixBilinearCLM x y M‖ ≤ 1 * ‖M‖ := by
  rw [one_mul]
  change ‖x ⬝ᵥ (M *ᵥ y)‖ ≤ _
  have h2 : vectorEnergy (M *ᵥ y) ≤ ‖M‖ ^ 2 :=
    (vectorEnergy_mulVec_le M y ‖M‖ (norm_nonneg _) le_rfl).trans
      (mul_le_of_le_one_right (sq_nonneg _) hy)
  rcases eq_or_lt_of_le (norm_nonneg M) with h | h
  · have h0 : M = 0 := norm_eq_zero.mp h.symm
    subst h0; simp
  · have hm : (‖M‖ : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have e : x ⬝ᵥ (M *ᵥ y) = (‖M‖ : ℂ) * (x ⬝ᵥ ((‖M‖ : ℂ)⁻¹ • (M *ᵥ y))) := by
      rw [dotProduct_smul, smul_eq_mul, mul_inv_cancel_left₀ hm]
    have h3 : vectorEnergy ((‖M‖ : ℂ)⁻¹ • (M *ᵥ y)) ≤ 1 := by
      rw [vectorEnergy_smul, norm_inv, Complex.norm_real, norm_norm, inv_pow,
        inv_mul_le_iff₀ (by positivity), mul_one]
      exact h2
    rw [e, norm_mul, Complex.norm_real, norm_norm]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    have := norm_dotProduct_le_energy x ((‖M‖ : ℂ)⁻¹ • (M *ᵥ y))
    linarith

variable {b j : ℝ} {μ : n} {i : p}

/-- `s_{μi}`, without the factor `n⁻¹`. -/
theorem growth_s (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (hb1 : 1 ≤ b)
    (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j) (hj : ‖Jmat B A z Z‖ ≤ j) (hF : ‖F‖ ≤ 1)
    (hx : vectorEnergy x ≤ 1) (hy : vectorEnergy y ≤ 1) :
    Growth (fun t => x ⬝ᵥ ((Jmat B A z (replaceRealEntry Z μ i t) * (F * Dmat μ i) *
      Jmat B A z (replaceRealEntry Z μ i t)) *ᵥ y)) (Z μ i) b (j ^ 4) cS := by
  have hJ := growth_J hB hA hz Z μ i hb1 hb hj1 hj
  have hFD : ‖F * Dmat μ i‖ ≤ 1 := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hF (norm_Dmat_le μ i) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have h := ((hJ.mul (Growth.const (F * Dmat μ i) hb1 hFD)).mul hJ).clm (matrixBilinearCLM x y)
    (norm_form_le hx hy) zero_le_one
  have e : (1 : ℝ) * (j ^ 2 * 1 * j ^ 2) = j ^ 4 := by ring
  rw [e] at h
  exact h

/-- A growth estimate for `Q` with size `n⁻¹*j^6*q`, where `q` bounds the physical
dimension and the norm of the deterministic pencil. -/
theorem growth_nQ (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (hb1 : 1 ≤ b)
    (hb : beta2 (Jmat B A z Z) μ i ≤ b) (hj1 : 1 ≤ j) (hj : ‖Jmat B A z Z‖ ≤ j) (hF : ‖F‖ ≤ 1)
    (hx : vectorEnergy x ≤ 1) (hy : vectorEnergy y ≤ 1) {q : ℝ} (hq1 : 1 ≤ q)
    (hqp : (Fintype.card p : ℝ) ≤ q) (hqL : ‖(L0 B A z : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ q) :
    Growth (fun t => x ⬝ᵥ (Qmat B A z F (replaceRealEntry Z μ i t) *ᵥ y)) (Z μ i) b
      ((Fintype.card n : ℝ)⁻¹ * (j ^ 6 * q)) cQ := by
  have hJ := growth_J hB hA hz Z μ i hb1 hb hj1 hj
  have hb0 : 0 ≤ b := by linarith
  have hj0 : 0 ≤ j := by linarith
  have hq0 : 0 ≤ q := by linarith
  have h1c : ∀ _k : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have cJF := cmul_nonneg cJ_nonneg h1c
  have hGam : ∀ {f : ℝ → Matrix (Idx p n) (Idx p n) ℂ} {N : ℝ} {c : ℕ → ℝ},
      Growth f (Z μ i) b N c → Growth (fun t => Gam (f t)) (Z μ i) b (Fintype.card p * N) c :=
    fun hf => hf.clm GamL (fun v => norm_Gam_le v) (Nat.cast_nonneg _)
  have hJF := hJ.mul (Growth.const F hb1 hF)
  have hFL : ‖F * L0 B A z‖ ≤ q := (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul hF hqL (norm_nonneg _) zero_le_one).trans (one_mul q).le)
  have t2 := (hJ.mul (Growth.const (F * L0 B A z) hb1 hFL)).mul hJ
  have t3 := (hJF.mul (hGam hJ)).mul hJ
  have t4 := (hJ.mul (hGam hJF)).mul hJ
  have hN : 0 ≤ j ^ 6 * q := by positivity
  have p2 : j ^ 2 * 1 ≤ j ^ 6 * q :=
    mul_le_mul (pow_le_pow_right₀ hj1 (by norm_num)) hq1 zero_le_one (by positivity)
  have p4 : j ^ 2 * q * j ^ 2 ≤ j ^ 6 * q := by
    calc _ = j ^ 4 * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hj1 (by norm_num)) hq0
  have p6 : j ^ 2 * 1 * (Fintype.card p * j ^ 2) * j ^ 2 ≤ j ^ 6 * q := by
    calc _ = j ^ 6 * Fintype.card p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hqp (by positivity)
  have p6' : j ^ 2 * (Fintype.card p * (j ^ 2 * 1)) * j ^ 2 ≤ j ^ 6 * q :=
    (le_of_eq (by ring)).trans p6
  have u1 := hJF.mono hb0 cJF p2 (fun _ => le_rfl) hN
  have u2 := t2.neg.mono hb0 (cmul_nonneg cJF cJ_nonneg) p4 (fun _ => le_rfl) hN
  have u3 := t3.mono hb0 (cmul_nonneg (cmul_nonneg cJF cJ_nonneg) cJ_nonneg) p6
    (fun _ => le_rfl) hN
  have u4 := t4.mono hb0 (cmul_nonneg (cmul_nonneg cJ_nonneg cJF) cJ_nonneg) p6'
    (fun _ => le_rfl) hN
  have h := (((u1.add u2).add u3).add u4).clm
    ((Fintype.card n : ℝ)⁻¹ • matrixBilinearCLM x y) (R := (Fintype.card n : ℝ)⁻¹)
    (fun v => by
      rw [smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left ((norm_form_le hx hy v).trans (one_mul _).le) (by positivity))
    (by positivity)
  have e : (fun t => x ⬝ᵥ (Qmat B A z F (replaceRealEntry Z μ i t) *ᵥ y)) = fun t =>
      ((Fintype.card n : ℝ)⁻¹ • matrixBilinearCLM x y)
        (Jmat B A z (replaceRealEntry Z μ i t) * F +
          -(Jmat B A z (replaceRealEntry Z μ i t) * (F * L0 B A z) *
            Jmat B A z (replaceRealEntry Z μ i t)) +
          Jmat B A z (replaceRealEntry Z μ i t) * F * Gam (Jmat B A z (replaceRealEntry Z μ i t)) *
            Jmat B A z (replaceRealEntry Z μ i t) +
          Jmat B A z (replaceRealEntry Z μ i t) * Gam (Jmat B A z (replaceRealEntry Z μ i t) * F) *
            Jmat B A z (replaceRealEntry Z μ i t)) := by
    funext t
    rw [smul_apply, ninv_real_smul]
    change _ = ninv n • (x ⬝ᵥ (_ *ᵥ y))
    rw [Q_J_only F hB hA hz, Matrix.smul_mulVec, dotProduct_smul, sub_eq_add_neg]
    simp only [mul_assoc]
  rw [e]
  exact h

/-! ### Entry bounds along a replacement line -/

theorem J_sub (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n) (i : p)
    (t : ℝ) : Jmat B A z (replaceRealEntry Z μ i t) = Jmat B A z Z -
      (t - Z μ i) • (Jmat B A z Z * Dmat μ i * Jmat B A z (replaceRealEntry Z μ i t)) := by
  have u1 := (real_pencil_inverse_symmetric B A Z z hB hA hz).1
  have u2 := (real_pencil_inverse_symmetric B A (replaceRealEntry Z μ i t) z hB hA hz).1
  have h1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp u1)
  have h2 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u2)
  have ha := originalPencil_replace_affine B A Z z μ i t
  have h3 : Jmat B A z Z * (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      ((replaceRealEntry Z μ i t).map Complex.ofReal) z) = 1 + (t - Z μ i) • (Jmat B A z Z * Dmat μ i) := by
    rw [ha, mul_add, Matrix.mul_smul]
    exact congrArg (· + _) h1
  have h4 : Jmat B A z Z * (originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      ((replaceRealEntry Z μ i t).map Complex.ofReal) z) * Jmat B A z (replaceRealEntry Z μ i t) =
      (1 + (t - Z μ i) • (Jmat B A z Z * Dmat μ i)) * Jmat B A z (replaceRealEntry Z μ i t) := by
    rw [h3]
  rw [mul_assoc, add_mul, one_mul, Matrix.smul_mul] at h4
  have h5 : originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
      ((replaceRealEntry Z μ i t).map Complex.ofReal) z * Jmat B A z (replaceRealEntry Z μ i t) = 1 := h2
  rw [h5, mul_one] at h4
  exact eq_sub_of_add_eq h4.symm

/-- Along the entry the bound `b` at most doubles. -/
theorem beta2_line (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) (μ : n) (i : p)
    (t : ℝ) (h : 4 * |t - Z μ i| * beta2 (Jmat B A z Z) μ i ≤ 1) :
    beta2 (Jmat B A z (replaceRealEntry Z μ i t)) μ i ≤ 2 * beta2 (Jmat B A z Z) μ i := by
  set J := Jmat B A z Z
  set J' := Jmat B A z (replaceRealEntry Z μ i t) with hJ'
  let l : Fin 4 → Idx p n → ℂ := Lab (Pi.single (lab1 i) 1) (Pi.single (lab1 i) 1) μ i
  let f : Matrix (Idx p n) (Idx p n) ℂ → Fin 4 → Fin 4 → ℝ := fun M a c => ‖l a ⬝ᵥ (M *ᵥ l c)‖
  have hf0 : ∀ M a c, 0 ≤ f M a c := fun _ _ _ => norm_nonneg _
  have hpt : ∀ a c, f J' a c ≤ f J a c + |t - Z μ i| * (f J a 3 * f J' 2 c + f J a 2 * f J' 3 c) := by
    intro a c
    have e : l a ⬝ᵥ (J' *ᵥ l c) = l a ⬝ᵥ (J *ᵥ l c) -
        (t - Z μ i) • ((l a ⬝ᵥ (J *ᵥ l 3)) * (l 2 ⬝ᵥ (J' *ᵥ l c)) +
          (l a ⬝ᵥ (J *ᵥ l 2)) * (l 3 ⬝ᵥ (J' *ᵥ l c))) := by
      nth_rewrite 1 [hJ']
      rw [J_sub hB hA hz Z μ i t, Matrix.sub_mulVec, dotProduct_sub, form_real_smul, form_D,
        entry_right, entry_right, entry_left _ (l c), entry_left _ (l c)]
      rfl
    change ‖_‖ ≤ _
    rw [e]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    rw [norm_mul, norm_mul]
  have hs : ∀ M, beta2 M μ i = ∑ a, ∑ c, f M a c := fun M => Fintype.sum_prod_type _
  have row : ∀ M (d : Fin 4), ∑ a, f M a d ≤ beta2 M μ i := fun M d => by
    rw [hs]; exact sum_le_sum fun a _ => single_le_sum (fun c _ => hf0 M a c) (mem_univ d)
  have col : ∀ M (d : Fin 4), ∑ c, f M d c ≤ beta2 M μ i := fun M d => by
    rw [hs]
    exact single_le_sum (f := fun a => ∑ c, f M a c) (fun a _ => sum_nonneg fun c _ => hf0 M a c)
      (mem_univ d)
  have hβ := beta2_nonneg J μ i
  have hβ' := beta2_nonneg J' μ i
  have key : beta2 J' μ i ≤ beta2 J μ i + |t - Z μ i| * (2 * (beta2 J μ i * beta2 J' μ i)) := by
    calc beta2 J' μ i = ∑ a, ∑ c, f J' a c := hs J'
      _ ≤ ∑ a, ∑ c, (f J a c + |t - Z μ i| * (f J a 3 * f J' 2 c + f J a 2 * f J' 3 c)) :=
          sum_le_sum fun a _ => sum_le_sum fun c _ => hpt a c
      _ = beta2 J μ i + |t - Z μ i| * ((∑ a, f J a 3) * (∑ c, f J' 2 c) +
            (∑ a, f J a 2) * ∑ c, f J' 3 c) := by
          rw [hs J, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun a _ => ?_
          rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
          have h1 := mul_le_mul (row J 3) (col J' 2) (sum_nonneg fun c _ => hf0 J' 2 c) hβ
          have h2 := mul_le_mul (row J 2) (col J' 3) (sum_nonneg fun c _ => hf0 J' 3 c) hβ
          linarith
  nlinarith [mul_le_mul_of_nonneg_right h hβ']

end Det

end AnisotropicLocalLaws
