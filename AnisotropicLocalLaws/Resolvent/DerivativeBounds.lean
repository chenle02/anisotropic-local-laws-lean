import AnisotropicLocalLaws.Resolvent.ProductBounds

/-! # Stochastic bounds for resolvent and remainder derivatives

`Rprime_deriv_bound` bounds every entry derivative of the bilinear remainder.
`Standing.derivative_bound_i` and `Standing.derivative_bound_ii` give stochastic
derivative bounds for weighted resolvents and weighted resolvent products.
`Standing.R_prime_all_orders` controls the remainder derivatives at the fourth-power scale.
-/


open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-- Two dominated families `β ≺ b`, `γ ≺ g` and a deterministic polynomial bound. -/
theorem SDom.poly {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {U : ℕ → Type*} {ξ β γ : ∀ n, U n → Ω n → ℝ}
    {b g : ∀ n, U n → ℝ} (c : ∀ n, U n → ℝ) {C : ℝ} (hC : 0 ≤ C) (r s : ℕ)
    (hβ : ∀ n u ω, 0 ≤ β n u ω) (hγ : ∀ n u ω, 0 ≤ γ n u ω) (hb : ∀ n u, 0 ≤ b n u)
    (hg : ∀ n u, 0 ≤ g n u) (hc : ∀ n u, 0 ≤ c n u) (h1 : SDom μ β (fun n u _ => b n u))
    (h2 : SDom μ γ (fun n u _ => g n u))
    (hle : ∀ n u ω, ξ n u ω ≤ C * (c n u * (β n u ω ^ r * γ n u ω ^ s))) :
    SDom μ ξ (fun n u _ => c n u * (b n u ^ r * g n u ^ s)) := by
  have h3 := (SDom.mul (fun n u ω => pow_nonneg (hγ n u ω) s)
    (fun n u _ => pow_nonneg (hb n u) r) (h1.pow hβ (fun n u _ => hb n u) r)
    (h2.pow hγ (fun n u _ => hg n u) s)).det_mul (fun n u => C * c n u)
    (fun n u => mul_nonneg hC (hc n u))
  refine SDom.of_const_mul C (fun n u _ => mul_nonneg (hc n u)
    (mul_nonneg (pow_nonneg (hb n u) r) (pow_nonneg (hg n u) s)))
    ((h3.mono_left fun n u ω => ?_).mono_right fun n u ω => le_of_eq (by ring))
  exact (hle n u ω).trans (le_of_eq (by ring))

/-! ### Products in the derivative remainder -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- The two active block projections and their four weighted variants. -/
def Gsix (F : Matrix (Idx p n) (Idx p n) ℂ) : Fin 6 → Matrix (Idx p n) (Idx p n) ℂ :=
  ![P1, P2, F * P1, F * P2, P1 * Fᵀ, P2 * Fᵀ]

/-- Bilinear entries of `J*G*J` for the finite family of six matrices. -/
noncomputable def qent (J F : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p)
    (k : Fin 4 × Fin 4 × Fin 6) : ℂ :=
  Lab x y μ i k.1 ⬝ᵥ ((J * Gsix F k.2.2 * J) *ᵥ Lab x y μ i k.2.1)

/-- First factors of the sixteen products. -/
def facA : Fin 16 → Fin 4 × Fin 4 × Fin 6 :=
  ![(2, 3, 0), (3, 2, 0), (2, 3, 2), (3, 2, 2), (0, 3, 3), (0, 2, 3), (0, 3, 5), (0, 2, 5),
    (2, 3, 1), (3, 2, 1), (2, 3, 3), (3, 2, 3), (0, 3, 2), (0, 2, 2), (0, 3, 4), (0, 2, 4)]

/-- Second factors of the sixteen products. -/
def facB : Fin 16 → Fin 4 × Fin 4 × Fin 6 :=
  ![(0, 1, 3), (0, 1, 3), (0, 1, 1), (0, 1, 1), (2, 1, 0), (3, 1, 0), (2, 1, 0), (3, 1, 0),
    (0, 1, 2), (0, 1, 2), (0, 1, 0), (0, 1, 0), (2, 1, 1), (3, 1, 1), (2, 1, 1), (3, 1, 1)]

theorem rpair_sum (J F : Matrix (Idx p n) (Idx p n) ℂ) (x y : Idx p n → ℂ) (μ : n) (i : p) :
    rpair F P1 P2 J x y μ i + rpair F P2 P1 J x y μ i =
      ∑ k, qent J F x y μ i (facA k) * qent J F x y μ i (facB k) := by
  have h1 : ∀ (M : Matrix (Idx p n) (Idx p n) ℂ) (a b : Idx p n),
      M a b = Pi.single a 1 ⬝ᵥ (M *ᵥ Pi.single b 1) := by
    intro M a b
    rw [single_dotProduct, one_mul, Matrix.mulVec_single_one]; rfl
  simp only [rpair, entry_right, entry_left _ y]
  rw [h1 (J * P1 * J) (lab1 i) (lab2 μ), h1 (J * P1 * J) (lab2 μ) (lab1 i)]
  rw [h1 (J * F * P1 * J) (lab1 i) (lab2 μ), h1 (J * F * P1 * J) (lab2 μ) (lab1 i)]
  rw [h1 (J * P2 * J) (lab1 i) (lab2 μ), h1 (J * P2 * J) (lab2 μ) (lab1 i)]
  rw [h1 (J * F * P2 * J) (lab1 i) (lab2 μ), h1 (J * F * P2 * J) (lab2 μ) (lab1 i)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, qent, facA, facB, Gsix, Lab, mul_assoc]
  simp
  simp only [mul_assoc]
  ring

variable {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem Rprime_eq_sum (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (μ : n) (i : p) (x y : Idx p n → ℂ) :
    x ⬝ᵥ (Rprime B A z F Z μ i *ᵥ y) = -(ninv n ^ 2) *
      ∑ k, qent (Jmat B A z Z) F x y μ i (facA k) * qent (Jmat B A z Z) F x y μ i (facB k) := by
  have hn : (Fintype.card n : ℂ) ≠ 0 := by
    have : Nonempty n := ⟨μ⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [← rpair_sum, ← R_prime F hB hA hz Z μ i x y, ninv]
  field_simp

omit [DecidableEq n] in
theorem norm_ninv_sq : ‖-(ninv n ^ 2)‖ = ((Fintype.card n : ℝ)⁻¹) ^ 2 := by
  rw [norm_neg, norm_pow, ninv, norm_inv, Complex.norm_natCast]

/-- All orders of derivative of `R'`, deterministically. -/
theorem Rprime_deriv_bound (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im)
    (F : Matrix (Idx p n) (Idx p n) ℂ) (Z : Matrix n p ℝ) (μ : n) (i : p) (x y : Idx p n → ℂ)
    {β γ : ℝ}
    (hβ : ∀ a b, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i b)‖ ≤ β)
    (hγ : ∀ k, ‖qent (Jmat B A z Z) F x y μ i k‖ ≤ γ) (l : ℕ) :
    ‖iteratedDeriv l (fun t => x ⬝ᵥ (Rprime B A z F (replaceRealEntry Z μ i t) μ i *ᵥ y))
      (Z μ i)‖ ≤ ((Fintype.card n : ℝ)⁻¹) ^ 2 *
        (16 * (2 ^ l * ((l + 1).factorial ^ 2 * ((2 * β) ^ l * γ ^ 2)))) := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0 0)
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans (hγ (0, 0, 0))
  let q : Fin 4 × Fin 4 × Fin 6 → ℝ → ℂ := fun k t =>
    qent (Jmat B A z (replaceRealEntry Z μ i t)) F x y μ i k
  have hJc := J_contDiff hB hA hz Z μ i
  have hqc : ∀ k (m : ℕ), ContDiff ℝ m (q k) := fun k m => by
    have h1 : ContDiff ℝ m (fun t => Jmat B A z (replaceRealEntry Z μ i t) * Gsix F k.2.2 *
        Jmat B A z (replaceRealEntry Z μ i t)) := ((hJc m).mul contDiff_const).mul (hJc m)
    exact (matrixBilinearCLM (Lab x y μ i k.1) (Lab x y μ i k.2.1)).contDiff.comp h1
  have hqd : ∀ k (j : ℕ), j ≤ l → ‖iteratedDeriv j (q k) (Z μ i)‖ ≤
      (l + 1).factorial * ((2 * β) ^ j * γ) := by
    intro k j hj
    refine (deriv_bound_two hB hA hz Z x y μ i hβ (Gsix F k.2.2) (γ := γ)
      (fun a b => hγ (a, b, k.2.2)) j k.1 k.2.1).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : ((j + 1).factorial : ℝ) ≤ (l + 1).factorial := by
      exact_mod_cast Nat.factorial_le (by omega)
    rw [Nat.factorial_succ] at this
    push_cast at this ⊢
    exact this
  have hprod : ∀ k, ‖iteratedDeriv l (fun t => q (facA k) t * q (facB k) t) (Z μ i)‖ ≤
      2 ^ l * ((l + 1).factorial ^ 2 * ((2 * β) ^ l * γ ^ 2)) := by
    intro k
    rw [iteratedDeriv_fun_mul (hqc _ l).contDiffAt (hqc _ l).contDiffAt]
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ j ∈ Finset.range (l + 1), ‖(l.choose j : ℂ) *
        iteratedDeriv j (q (facA k)) (Z μ i) * iteratedDeriv (l - j) (q (facB k)) (Z μ i)‖ ≤
        (l.choose j : ℝ) * ((l + 1).factorial ^ 2 * ((2 * β) ^ l * γ ^ 2)) := by
      intro j hj
      have hjl : j ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [norm_mul, norm_mul, Complex.norm_natCast, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine (mul_le_mul (hqd _ j hjl) (hqd _ (l - j) (Nat.sub_le _ _)) (norm_nonneg _)
        (by positivity)).trans (le_of_eq ?_)
      have : (2 * β) ^ l = (2 * β) ^ j * (2 * β) ^ (l - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjl]
      rw [this]; ring
    refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
    rw [← Finset.sum_mul]
    congr 1
    exact_mod_cast Nat.sum_range_choose l
  have hfun : (fun t => x ⬝ᵥ (Rprime B A z F (replaceRealEntry Z μ i t) μ i *ᵥ y)) =
      fun t => -(ninv n ^ 2) * ∑ k, q (facA k) t * q (facB k) t :=
    funext fun t => Rprime_eq_sum hB hA hz F _ μ i x y
  have hpc : ∀ k, ContDiff ℝ l (fun t => q (facA k) t * q (facB k) t) :=
    fun k => (hqc _ l).mul (hqc _ l)
  rw [hfun, iteratedDeriv_const_mul _ (ContDiff.sum fun k _ => hpc k).contDiffAt, norm_mul,
    norm_ninv_sq, iteratedDeriv_fun_sum fun k _ => (hpc k).contDiffAt]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => hprod k).trans (le_of_eq ?_))
  simp

end Det

section StandingBounds

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} [∀ n, IsProbabilityMeasure (μ n)]

/-- Spectral parameter, two vectors, and an entry `(μ, i)`. -/
abbrev Standing.Dx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) :=
  U n × (Ball p n × Ball p n) × (Fin n × Fin (p n))

/-- The four labels as elements of the ball. -/
def Standing.LabB {n : ℕ} (x y : Ball p n) (e : Fin n × Fin (p n)) : Fin 4 → Ball p n :=
  ![x, y, eB (lab1 e.2), eB (lab2 e.1)]

theorem Standing.LabB_val {n : ℕ} (x y : Ball p n) (e : Fin n × Fin (p n)) (a : Fin 4) :
    (LabB x y e a).1 = Lab x.1 y.1 e.1 e.2 a := by
  fin_cases a <;> rfl

/-- The sum of the norms of the sixteen bilinear resolvent entries between the four vectors. -/
noncomputable def Standing.betaS (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (n : ℕ) (u : Dx U p n) (ω : Ω n) : ℝ :=
  ∑ k : Fin 4 × Fin 4, ‖(LabB u.2.1.1 u.2.1.2 u.2.2 k.1).1 ⬝ᵥ
    (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ (LabB u.2.1.1 u.2.1.2 u.2.2 k.2).1)‖

omit [∀ n, MeasurableSpace (Ω n)] in
theorem Standing.betaS_nonneg (n : ℕ) (u : Dx U p n) (ω : Ω n) : 0 ≤ betaS B A Z z n u ω :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [∀ n, MeasurableSpace (Ω n)] in
theorem Standing.betaS_le (n : ℕ) (u : Dx U p n) (ω : Ω n) (a b : Fin 4) :
    ‖Lab u.2.1.1.1 u.2.1.2.1 u.2.2.1 u.2.2.2 a ⬝ᵥ (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ
      Lab u.2.1.1.1 u.2.1.2.1 u.2.2.1 u.2.2.2 b)‖ ≤ betaS B A Z z n u ω := by
  have h := Finset.single_le_sum (f := fun k : Fin 4 × Fin 4 =>
    ‖(LabB u.2.1.1 u.2.1.2 u.2.2 k.1).1 ⬝ᵥ (Jmat (B n) (A n) (z n u.1) (Z n ω) *ᵥ
      (LabB u.2.1.1 u.2.1.2 u.2.2 k.2).1)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (a, b))
  simp only [LabB_val] at h
  simpa only [betaS, LabB_val] using h

theorem Standing.betaS_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (betaS B A Z z) (fun n (u : Dx U p n) _ => 1 + φ n u.1) :=
  SDom.fin_sum (fun n u _ => by have := H.phi_nonneg n u.1; linarith)
    (H.entry_bound.comap (V := fun n => Dx U p n × (Fin 4 × Fin 4)) fun n u =>
      (u.1.1, LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2.1, LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 u.2.2))

/-- The sum of the norms of bilinear `J*G*J` entries for a finite family of matrices `G`. -/
noncomputable def Standing.gammaS {κ : Type*} [Fintype κ] (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (n : ℕ) (u : Dx U p n × (κ → MBall p n)) (ω : Ω n) : ℝ :=
  ∑ k : Fin 4 × Fin 4 × κ, ‖(LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 k.1).1 ⬝ᵥ
    ((Jmat (B n) (A n) (z n u.1.1) (Z n ω) * (u.2 k.2.2).1 *
      Jmat (B n) (A n) (z n u.1.1) (Z n ω)) *ᵥ (LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 k.2.1).1)‖

omit [∀ n, MeasurableSpace (Ω n)] in
theorem Standing.gammaS_nonneg {κ : Type*} [Fintype κ] (n : ℕ) (u : Dx U p n × (κ → MBall p n))
    (ω : Ω n) : 0 ≤ gammaS B A Z z n u ω :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [∀ n, MeasurableSpace (Ω n)] in
theorem Standing.gammaS_le {κ : Type*} [Fintype κ] (n : ℕ) (u : Dx U p n × (κ → MBall p n)) (ω : Ω n)
    (a b : Fin 4) (g : κ) :
    ‖Lab u.1.2.1.1.1 u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 a ⬝ᵥ
      ((Jmat (B n) (A n) (z n u.1.1) (Z n ω) * (u.2 g).1 *
        Jmat (B n) (A n) (z n u.1.1) (Z n ω)) *ᵥ
        Lab u.1.2.1.1.1 u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 b)‖ ≤ gammaS B A Z z n u ω := by
  have h := Finset.single_le_sum (f := fun k : Fin 4 × Fin 4 × κ =>
    ‖(LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 k.1).1 ⬝ᵥ
    ((Jmat (B n) (A n) (z n u.1.1) (Z n ω) * (u.2 k.2.2).1 *
      Jmat (B n) (A n) (z n u.1.1) (Z n ω)) *ᵥ (LabB u.1.2.1.1 u.1.2.1.2 u.1.2.2 k.2.1).1)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (a, b, g))
  simp only [LabB_val] at h
  simpa only [gammaS, LabB_val] using h

theorem Standing.gammaS_dom {κ : Type*} [Fintype κ] (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (gammaS (κ := κ) B A Z z)
      (fun n (u : Dx U p n × (κ → MBall p n)) _ => nrho z im_m φ n u.1.1) :=
  SDom.fin_sum (fun n u _ => (H.nrho_pos n u.1.1).le)
    ((H.product_two.comap (V := fun n => (Dx U p n × (κ → MBall p n)) × (Fin 4 × Fin 4 × κ))
      fun n u => (u.1.1.1, (false, false), LabB u.1.1.2.1.1 u.1.1.2.1.2 u.1.1.2.2 u.2.1,
        LabB u.1.1.2.1.1 u.1.1.2.1.2 u.1.1.2.2 u.2.2.1, u.1.2 u.2.2.2)).mono_left
      fun n u ω => by simp [Jc])

/-- The derivative of order `r` of a bilinear resolvent entry is dominated by `(1+φ)^(r+1)`. -/
theorem Standing.derivative_one (H : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := Dx U p) (fun n u ω => ‖iteratedDeriv r (fun t => u.2.1.1.1 ⬝ᵥ
        (Jmat (B n) (A n) (z n u.1) (replaceRealEntry (Z n ω) u.2.2.1 u.2.2.2 t) *ᵥ u.2.1.2.1))
        (Z n ω u.2.2.1 u.2.2.2)‖) (fun n u _ => (1 + φ n u.1) ^ (r + 1)) := by
  have hφ : ∀ n (u : Dx U p n), 0 ≤ 1 + φ n u.1 := fun n u => by
    have := H.phi_nonneg n u.1; linarith
  have h1 := (H.betaS_dom.pow (fun n u ω => betaS_nonneg n u ω) (fun n u _ => hφ n u) (r + 1)).det_mul
    (fun _ _ => (r.factorial : ℝ) * 2 ^ r) (fun _ _ => by positivity)
  refine SDom.of_const_mul ((r.factorial : ℝ) * 2 ^ r) (fun n u _ => pow_nonneg (hφ n u) _)
    (h1.mono_left fun n u ω => ?_)
  refine (deriv_bound_one (H.symm_B n) (H.symm_A n) (H.im_z n u.1) (Z n ω) u.2.1.1.1 u.2.1.2.1
    u.2.2.1 u.2.2.2 (betaS_le n u ω) r 0 1).trans (le_of_eq ?_)
  rw [mul_pow, pow_succ]; ring

/-- The norm of an entry derivative of a bilinear weighted product of two resolvents. -/
noncomputable def Standing.der2 (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (r n : ℕ) (u : Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv r (fun t => u.1.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n u.1.1)
      (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.1 *
      Jmat (B n) (A n) (z n u.1.1) (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t)) *ᵥ
        u.1.2.1.2.1)) (Z n ω u.1.2.2.1 u.1.2.2.2)‖

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Standing.der2_point (H : Standing μ p B A Z z PiD im_m φ K) (r n : ℕ)
    (u : Dx U p n × MBall p n) (ω : Ω n) :
    der2 B A Z z r n u ω ≤ ((r + 1 : ℝ) * r.factorial) * 2 ^ r *
      (betaS B A Z z n u.1 ω ^ r * gammaS (κ := Unit) B A Z z n (u.1, fun _ => u.2) ω ^ 1) := by
  have hγ : ∀ a b, ‖Lab u.1.2.1.1.1 u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 a ⬝ᵥ
      ((Jmat (B n) (A n) (z n u.1.1) (Z n ω) * u.2.1 * Jmat (B n) (A n) (z n u.1.1) (Z n ω)) *ᵥ
        Lab u.1.2.1.1.1 u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 b)‖ ≤
      gammaS (κ := Unit) B A Z z n (u.1, fun _ => u.2) ω :=
    fun a b => gammaS_le (κ := Unit) n (u.1, fun _ => u.2) ω a b ()
  have h := deriv_bound_two (H.symm_B n) (H.symm_A n) (H.im_z n u.1.1) (Z n ω) u.1.2.1.1.1
    u.1.2.1.2.1 u.1.2.2.1 u.1.2.2.2 (betaS_le n u.1 ω) u.2.1 hγ r 0 1
  generalize betaS B A Z z n u.1 ω = β at h ⊢
  generalize gammaS (κ := Unit) B A Z z n (u.1, fun _ => u.2) ω = γ at h ⊢
  have e : ((r + 1 : ℝ) * r.factorial) * 2 ^ r * (β ^ r * γ ^ 1) =
      (r + 1) * r.factorial * ((2 * β) ^ r * γ) := by rw [mul_pow]; ring
  rw [e]
  exact h

theorem Standing.gamma_one_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => Dx U p n × MBall p n)
      (fun n u ω => gammaS (κ := Unit) B A Z z n (u.1, fun _ => u.2) ω)
      (fun n u _ => nrho z im_m φ n u.1.1) :=
  (H.gammaS_dom (κ := Unit)).comap (V := fun n => Dx U p n × MBall p n)
    fun _ u => (u.1, fun _ => u.2)

theorem Standing.beta_dom' (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => Dx U p n × MBall p n) (fun n u ω => betaS B A Z z n u.1 ω)
      (fun n u _ => 1 + φ n u.1.1) :=
  H.betaS_dom.comap (V := fun n => Dx U p n × MBall p n) fun _ u => u.1

/-- The derivative of order `r` of a bilinear `J*G*J` entry is dominated by `(1+φ)^r*nrho`. -/
theorem Standing.derivative_two (H : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (der2 B A Z z r) (fun n (u : Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ r * nrho z im_m φ n u.1.1) := by
  have hpt := H.der2_point r
  have hb := H.beta_dom'
  have hg := H.gamma_one_dom
  have hβ : ∀ n (u : Dx U p n × MBall p n) ω, 0 ≤ betaS B A Z z n u.1 ω :=
    fun n u ω => betaS_nonneg n u.1 ω
  have hγ : ∀ n (u : Dx U p n × MBall p n) ω,
      0 ≤ gammaS (κ := Unit) B A Z z n (u.1, fun _ => u.2) ω := fun n u ω => gammaS_nonneg n _ ω
  have key := SDom.poly (fun _ _ => 1) (C := ((r + 1 : ℝ) * r.factorial) * 2 ^ r) (by positivity)
    r 1 hβ hγ (fun n u => by have := H.phi_nonneg n u.1.1; linarith)
    (fun n u => (H.nrho_pos n u.1.1).le) (fun _ _ => zero_le_one) hb hg
    (fun n u ω => (hpt n u ω).trans (le_of_eq (by rw [one_mul])))
  exact key.mono_right fun n u ω => le_of_eq (by rw [one_mul, pow_one])

/-- Entry derivatives of a resolvent with bounded deterministic weights at both ends
are dominated by `(1+φ)^(r+1)`. -/
theorem Standing.derivative_bound_i (H : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := fun n => Dx U p n × (MBall p n × MBall p n)) (fun n u ω =>
      ‖iteratedDeriv r (fun t => u.1.2.1.1.1 ⬝ᵥ ((u.2.1.1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.2.1) *ᵥ u.1.2.1.2.1))
        (Z n ω u.1.2.2.1 u.1.2.2.2)‖) (fun n u _ => (1 + φ n u.1.1) ^ (r + 1)) := by
  refine ((H.derivative_one r).comap (V := fun n => Dx U p n × (MBall p n × MBall p n))
    fun n u => (u.1.1, (mB (tB u.2.1) u.1.2.1.1, mB u.2.2 u.1.2.1.2), u.1.2.2)).mono_left
    fun n u ω => le_of_eq ?_
  congr 2
  funext t
  generalize Jmat (B n) (A n) (z n u.1.1) _ = J
  change _ = (u.2.1.1ᵀ *ᵥ u.1.2.1.1.1) ⬝ᵥ (J *ᵥ (u.2.2.1 *ᵥ u.1.2.1.2.1))
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, mul_assoc]

/-- Entry derivatives of two resolvents with three bounded deterministic weights
are dominated by `(1+φ)^r*nrho`. -/
theorem Standing.derivative_bound_ii (H : Standing μ p B A Z z PiD im_m φ K) (r : ℕ) :
    SDom μ (U := fun n => Dx U p n × (MBall p n × MBall p n × MBall p n)) (fun n u ω =>
      ‖iteratedDeriv r (fun t => u.1.2.1.1.1 ⬝ᵥ ((u.2.1.1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.2.1.1 * Jmat (B n) (A n) (z n u.1.1)
        (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) * u.2.2.2.1) *ᵥ u.1.2.1.2.1))
        (Z n ω u.1.2.2.1 u.1.2.2.2)‖)
      (fun n u _ => (1 + φ n u.1.1) ^ r * nrho z im_m φ n u.1.1) := by
  refine ((H.derivative_two r).comap
    (V := fun n => Dx U p n × (MBall p n × MBall p n × MBall p n)) fun n u =>
      ((u.1.1, (mB (tB u.2.1) u.1.2.1.1, mB u.2.2.2 u.1.2.1.2), u.1.2.2), u.2.2.1)).mono_left
    fun n u ω => le_of_eq ?_
  congr 2
  funext t
  generalize Jmat (B n) (A n) (z n u.1.1) _ = J
  change _ = (u.2.1.1ᵀ *ᵥ u.1.2.1.1.1) ⬝ᵥ ((J * u.2.2.1.1 * J) *ᵥ (u.2.2.2.1 *ᵥ u.1.2.1.2.1))
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec]
  simp only [mul_assoc]

/-! ### Stochastic bounds for the remainder -/

/-- `ϱ_φ⁴`, with `ϱ_φ² = (Im m + φ)/(n η)`. -/
noncomputable def Standing.rho4 (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (n : ℕ) (u : U n) : ℝ :=
  ((im_m n u + φ n u) / (n * (z n u).im)) ^ 2

/-- The product of two elements of the matrix ball. -/
def Standing.mulB {n : ℕ} (F G : MBall p n) : MBall p n :=
  ⟨F.1 * G.1, (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_mul F.2 G.2 (norm_nonneg _) zero_le_one).trans (one_mul 1).le)⟩

/-- The six projection and weighted projection matrices in the operator norm unit ball. -/
def Standing.GsixB {n : ℕ} (F : MBall p n) : Fin 6 → MBall p n :=
  ![⟨P1, norm_P1_le⟩, ⟨P2, norm_P2_le⟩, mulB F ⟨P1, norm_P1_le⟩, mulB F ⟨P2, norm_P2_le⟩,
    mulB ⟨P1, norm_P1_le⟩ (tB F), mulB ⟨P2, norm_P2_le⟩ (tB F)]

theorem Standing.GsixB_val {n : ℕ} (F : MBall p n) (g : Fin 6) : (GsixB F g).1 = Gsix F.1 g := by
  fin_cases g <;> rfl

/-- The norm of an entry derivative of the bilinear remainder `Rprime`. -/
noncomputable def Standing.derR (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (z : ∀ n, U n → ℂ) (l n : ℕ) (u : Dx U p n × MBall p n) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv l (fun t => u.1.2.1.1.1 ⬝ᵥ (Rprime (B n) (A n) (z n u.1.1) u.2.1
      (replaceRealEntry (Z n ω) u.1.2.2.1 u.1.2.2.2 t) u.1.2.2.1 u.1.2.2.2 *ᵥ u.1.2.1.2.1))
    (Z n ω u.1.2.2.1 u.1.2.2.2)‖

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem Standing.derR_point (H : Standing μ p B A Z z PiD im_m φ K) (l n : ℕ)
    (u : Dx U p n × MBall p n) (ω : Ω n) :
    derR B A Z z l n u ω ≤ 16 * (2 ^ l * ((l + 1).factorial ^ 2 * 2 ^ l)) * (((n : ℝ)⁻¹) ^ 2 *
      (betaS B A Z z n u.1 ω ^ l * gammaS (κ := Fin 6) B A Z z n (u.1, GsixB u.2) ω ^ 2)) := by
  have hγ : ∀ k, ‖qent (Jmat (B n) (A n) (z n u.1.1) (Z n ω)) u.2.1 u.1.2.1.1.1 u.1.2.1.2.1
      u.1.2.2.1 u.1.2.2.2 k‖ ≤ gammaS (κ := Fin 6) B A Z z n (u.1, GsixB u.2) ω := by
    intro k
    have := gammaS_le (κ := Fin 6) (B := B) (A := A) (Z := Z) (z := z) n (u.1, GsixB u.2) ω
      k.1 k.2.1 k.2.2
    rw [GsixB_val] at this
    exact this
  have h := Rprime_deriv_bound (H.symm_B n) (H.symm_A n) (H.im_z n u.1.1) u.2.1 (Z n ω)
    u.1.2.2.1 u.1.2.2.2 u.1.2.1.1.1 u.1.2.1.2.1 (betaS_le n u.1 ω) hγ l
  generalize betaS B A Z z n u.1 ω = β at h ⊢
  generalize gammaS (κ := Fin 6) B A Z z n (u.1, GsixB u.2) ω = γ at h ⊢
  rw [Fintype.card_fin] at h
  have e : 16 * (2 ^ l * (((l + 1).factorial : ℝ) ^ 2 * 2 ^ l)) * (((n : ℝ)⁻¹) ^ 2 *
      (β ^ l * γ ^ 2)) = ((n : ℝ)⁻¹) ^ 2 * (16 * (2 ^ l * (((l + 1).factorial : ℝ) ^ 2 *
        ((2 * β) ^ l * γ ^ 2)))) := by rw [mul_pow]; ring
  rw [e]
  exact h

theorem Standing.gamma_six_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => Dx U p n × MBall p n)
      (fun n u ω => gammaS (κ := Fin 6) B A Z z n (u.1, GsixB u.2) ω)
      (fun n u _ => nrho z im_m φ n u.1.1) :=
  (H.gammaS_dom (κ := Fin 6)).comap (V := fun n => Dx U p n × MBall p n)
    fun _ u => (u.1, GsixB u.2)

/-- At every fixed order, bilinear remainder derivatives are dominated by
`(1+φ)^l*rho4`. -/
theorem Standing.R_prime_all_orders (H : Standing μ p B A Z z PiD im_m φ K) (l : ℕ) :
    SDom μ (derR B A Z z l) (fun n (u : Dx U p n × MBall p n) _ =>
      (1 + φ n u.1.1) ^ l * rho4 z im_m φ n u.1.1) := by
  have hpt := H.derR_point l
  have hb := H.beta_dom'
  have hg := H.gamma_six_dom
  have hβ : ∀ n (u : Dx U p n × MBall p n) ω, 0 ≤ betaS B A Z z n u.1 ω :=
    fun n u ω => betaS_nonneg n u.1 ω
  have hγ : ∀ n (u : Dx U p n × MBall p n) ω,
      0 ≤ gammaS (κ := Fin 6) B A Z z n (u.1, GsixB u.2) ω := fun n u ω => gammaS_nonneg n _ ω
  have key := SDom.poly (fun n _ => ((n : ℝ)⁻¹) ^ 2)
    (C := 16 * (2 ^ l * ((l + 1).factorial ^ 2 * 2 ^ l))) (by positivity)
    l 2 hβ hγ (fun n u => by have := H.phi_nonneg n u.1.1; linarith)
    (fun n u => (H.nrho_pos n u.1.1).le) (fun _ _ => sq_nonneg _) hb hg hpt
  refine key.mono_right fun n u ω => le_of_eq ?_
  have hz := (H.im_z n u.1.1).ne'
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0; exact u.1.2.2.1.elim0
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    unfold nrho rho4
    field_simp

end StandingBounds

end AnisotropicLocalLaws
