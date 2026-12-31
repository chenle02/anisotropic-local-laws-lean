import AnisotropicLocalLaws.Fluctuation.SiteSums
import AnisotropicLocalLaws.Probability.HigherCumulants

/-! # Counting inequalities and retained derivative factors

`Params` records the scalar scales for quadratic-fluctuation counting.
`count_low` and the extremal cases bound weighted powers by powers of the comparison scale.
`dQ_keep` and `ddQ_keep` bound the first two entry derivatives while retaining
site-coordinate factors from the resolvent.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Power counting: pure inequalities -/

section Counting

/-- If `ψ² = Ξ λ`, `0 ≤ Ξ ≤ λ`, and `ψ ≥ 0`, then `Ξ ≤ ψ`
and `Ξ^w λ ≤ ψ^(w + 1)` for every integer `w ≥ 1`. -/
theorem psi_pow {Xi lam ψ : ℝ} (hX : 0 ≤ Xi) (hXl : Xi ≤ lam) (hψ : 0 ≤ ψ) (h2 : ψ ^ 2 = Xi * lam) :
    Xi ≤ ψ ∧ ∀ w, 1 ≤ w → Xi ^ w * lam ≤ ψ ^ (w + 1) := by
  have h1 : Xi ≤ ψ := by
    refine le_of_sq_le_sq ?_ hψ
    rw [h2, pow_two]
    exact mul_le_mul_of_nonneg_left hXl hX
  refine ⟨h1, fun w hw => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, w = m + 1 := ⟨w - 1, by omega⟩
  calc Xi ^ (m + 1) * lam = Xi ^ m * (Xi * lam) := by rw [pow_succ]; ring
    _ = Xi ^ m * ψ ^ 2 := by rw [h2]
    _ ≤ ψ ^ m * ψ ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hX h1 m) (sq_nonneg _)
    _ = ψ ^ (m + 1 + 1) := by rw [← pow_add]

/-- The parameters of the counting at one size. `a = 1 + φ`, `N = n`, `h = n^{-1/2}`. -/
structure Params (N h χ ρ a Xi lam ψ : ℝ) : Prop where
  h_nonneg : 0 ≤ h
  hN : h ^ 2 * N = 1
  h_le : h ≤ χ
  ρ_nonneg : 0 ≤ ρ
  ρ_le : ρ ≤ 1
  a_ge : 1 ≤ a
  aχ : a * χ ≤ 1
  Xi_eq : Xi = a ^ 4 * (χ + ρ) ^ 3
  Xi_le : Xi ≤ lam
  ψ_nonneg : 0 ≤ ψ
  ψ_sq : ψ ^ 2 = Xi * lam

variable {N h χ ρ a Xi lam ψ : ℝ}

theorem Params.basic (P : Params N h χ ρ a Xi lam ψ) :
    0 ≤ χ ∧ 0 ≤ Xi ∧ a ^ 2 * (χ * ρ ^ 2) ≤ Xi ∧ ρ ^ 3 ≤ Xi ∧ χ ^ 2 * ρ ≤ Xi := by
  have hχ : 0 ≤ χ := P.h_nonneg.trans P.h_le
  have hρ := P.ρ_nonneg
  have ha := P.a_ge
  have h4 : (1 : ℝ) ≤ a ^ 4 := one_le_pow₀ ha
  have h2 : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha (by norm_num)
  have hT : 0 ≤ (χ + ρ) ^ 3 := by positivity
  have e1 : χ * ρ ^ 2 ≤ (χ + ρ) ^ 3 := by
    nlinarith [mul_nonneg hχ hρ, mul_nonneg (mul_nonneg hχ hρ) hρ, mul_nonneg (mul_nonneg hχ hχ) hρ,
      pow_nonneg hχ 3, pow_nonneg hρ 3]
  have e2 : ρ ^ 3 ≤ (χ + ρ) ^ 3 := pow_le_pow_left₀ hρ (by linarith) 3
  have e3 : χ ^ 2 * ρ ≤ (χ + ρ) ^ 3 := by
    nlinarith [mul_nonneg hχ hρ, mul_nonneg (mul_nonneg hχ hρ) hρ, mul_nonneg (mul_nonneg hχ hχ) hρ,
      pow_nonneg hχ 3, pow_nonneg hρ 3]
  have e4 : (χ + ρ) ^ 3 ≤ a ^ 4 * (χ + ρ) ^ 3 := le_mul_of_one_le_left hT h4
  rw [P.Xi_eq]
  refine ⟨hχ, by positivity, ?_, e2.trans e4, e3.trans e4⟩
  exact mul_le_mul h2 e1 (by positivity) (by positivity)

/-- `w ≤ k - 2`. -/
theorem count_low (P : Params N h χ ρ a Xi lam ψ) {k w : ℕ} (hw : w + 2 ≤ k) :
    h ^ 3 * χ ^ (k - 2) * (a ^ (k - w) * (a ^ 2 * ρ ^ 2) ^ w * (N * ρ ^ 2)) ≤ ψ ^ (w + 1) := by
  obtain ⟨hχ, hX, e1, -, -⟩ := P.basic
  have ha : 0 ≤ a := by linarith [P.a_ge]
  have hρ := P.ρ_nonneg
  obtain ⟨m, rfl⟩ : ∃ m, k = w + 2 + m := ⟨k - (w + 2), by omega⟩
  rw [show w + 2 + m - 2 = w + m by omega, show w + 2 + m - w = 2 + m by omega]
  calc _ = h * (h ^ 2 * N) * ((a * χ) ^ m * (χ ^ w * (a ^ 2) ^ (w + 1) * (ρ ^ 2) ^ (w + 1))) := by
        ring
    _ = h * ((a * χ) ^ m * (χ ^ w * (a ^ 2) ^ (w + 1) * (ρ ^ 2) ^ (w + 1))) := by rw [P.hN, mul_one]
    _ ≤ χ * (1 * (χ ^ w * (a ^ 2) ^ (w + 1) * (ρ ^ 2) ^ (w + 1))) := by
        refine mul_le_mul P.h_le (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity) hχ
        exact pow_le_one₀ (by positivity) P.aχ
    _ = (a ^ 2 * (χ * ρ ^ 2)) ^ (w + 1) := by ring
    _ ≤ Xi ^ (w + 1) := pow_le_pow_left₀ (by positivity) e1 _
    _ ≤ _ := pow_le_pow_left₀ hX (psi_pow hX P.Xi_le P.ψ_nonneg P.ψ_sq).1 _

/-- The common factor of the three cases with `w ≥ k - 1`. -/
theorem count_core (P : Params N h χ ρ a Xi lam ψ) {k : ℕ} (hk : 2 ≤ k) {G T : ℝ} (hT : 0 ≤ T)
    (hG : h ^ 3 * G ≤ χ * (a ^ 2 * ρ ^ 2) * T) :
    h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * G) ≤ Xi ^ (k - 1) * T := by
  obtain ⟨hχ, hX, e1, -, -⟩ := P.basic
  have ha : 0 ≤ a := by linarith [P.a_ge]
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  rw [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
  calc _ = (a ^ 2 * (χ * ρ ^ 2)) ^ m * (h ^ 3 * G) := by ring
    _ ≤ (a ^ 2 * (χ * ρ ^ 2)) ^ m * (χ * (a ^ 2 * ρ ^ 2) * T) :=
        mul_le_mul_of_nonneg_left hG (by positivity)
    _ = (a ^ 2 * (χ * ρ ^ 2)) ^ (m + 1) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e1 _) hT

/-- `(r, w) = (0, k)`, with `γ₀ = NΞλ`. -/
theorem count_zero (P : Params N h χ ρ a Xi lam ψ) {k : ℕ} (hk : 2 ≤ k) :
    h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 1) * (N * (Xi * lam))) ≤ ψ ^ (k + 1) := by
  obtain ⟨hχ, hX, -, -, -⟩ := P.basic
  have hl : 0 ≤ lam := hX.trans P.Xi_le
  have hb : 0 ≤ a ^ 2 * ρ ^ 2 := by positivity
  have h1 := count_core P hk (G := a ^ 2 * ρ ^ 2 * (N * (Xi * lam))) (T := Xi * lam)
    (mul_nonneg hX hl) (by
      calc _ = h * (h ^ 2 * N) * (a ^ 2 * ρ ^ 2 * (Xi * lam)) := by ring
        _ = h * (a ^ 2 * ρ ^ 2 * (Xi * lam)) := by rw [P.hN, mul_one]
        _ ≤ χ * (a ^ 2 * ρ ^ 2 * (Xi * lam)) :=
            mul_le_mul_of_nonneg_right P.h_le (mul_nonneg hb (mul_nonneg hX hl))
        _ = _ := by ring)
  have e : (a ^ 2 * ρ ^ 2) ^ (k - 1) * (N * (Xi * lam)) =
      (a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * ρ ^ 2 * (N * (Xi * lam))) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
  rw [e]
  refine h1.trans ?_
  have h2 := (psi_pow hX P.Xi_le P.ψ_nonneg P.ψ_sq).2 k (by omega)
  refine le_trans (le_of_eq ?_) h2
  rw [show k = (k - 1) + 1 by omega, pow_succ]
  simp only [Nat.add_sub_cancel]
  ring

/-- The allocation with first-factor order one and `k - 1` active factors
has weighted bound at most `2 ψ^k`. -/
theorem count_one (P : Params N h χ ρ a Xi lam ψ) {k : ℕ} (hk : 2 ≤ k) :
    h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * (N * ρ ^ 2 * lam + ρ ^ 3))) ≤
      2 * ψ ^ k := by
  obtain ⟨hχ, hX, -, -, e3⟩ := P.basic
  have hl : 0 ≤ lam := hX.trans P.Xi_le
  have hρ := P.ρ_nonneg
  have hh := P.h_nonneg
  have h1 := count_core P hk (G := a ^ 2 * (N * ρ ^ 2 * lam)) (T := lam) hl (by
      calc _ = h * (h ^ 2 * N) * (a ^ 2 * ρ ^ 2 * lam) := by ring
        _ = h * (a ^ 2 * ρ ^ 2 * lam) := by rw [P.hN, mul_one]
        _ ≤ χ * (a ^ 2 * ρ ^ 2 * lam) := mul_le_mul_of_nonneg_right P.h_le (by positivity)
        _ = _ := by ring)
  have h2 := count_core P hk (G := a ^ 2 * ρ ^ 3) (T := χ ^ 2 * ρ) (by positivity) (by
      calc h ^ 3 * (a ^ 2 * ρ ^ 3) ≤ χ ^ 3 * (a ^ 2 * ρ ^ 3) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh P.h_le 3) (by positivity)
        _ = _ := by ring)
  obtain ⟨p1, p2⟩ := psi_pow hX P.Xi_le P.ψ_nonneg P.ψ_sq
  have h3 := p2 (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at h3
  have h4 : Xi ^ (k - 1) * (χ ^ 2 * ρ) ≤ ψ ^ k := by
    calc _ ≤ Xi ^ (k - 1) * Xi := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = Xi ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
      _ ≤ _ := pow_le_pow_left₀ hX p1 _
  calc _ = h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * (N * ρ ^ 2 * lam))) +
        h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * ρ ^ 3)) := by ring
    _ ≤ _ := by linarith

/-- `(r, w) = (0, k-1)`, with `γ₂ = a²Nρ³(λ + ρ²) + aNρ⁶`. -/
theorem count_two (P : Params N h χ ρ a Xi lam ψ) {k : ℕ} (hk : 2 ≤ k) :
    h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) *
      (a ^ 2 * (N * ρ ^ 3 * (lam + ρ ^ 2)) + a * (N * ρ ^ 6))) ≤ 3 * ψ ^ k := by
  obtain ⟨hχ, hX, -, e2, -⟩ := P.basic
  have hl : 0 ≤ lam := hX.trans P.Xi_le
  have hρ := P.ρ_nonneg
  have ha : 0 ≤ a := by linarith [P.a_ge]
  have red : ∀ T : ℝ, 0 ≤ T → h ^ 3 * (a ^ 2 * (N * ρ ^ 2 * T)) ≤ χ * (a ^ 2 * ρ ^ 2) * T := by
    intro T hT
    calc _ = h * (h ^ 2 * N) * (a ^ 2 * ρ ^ 2 * T) := by ring
      _ = h * (a ^ 2 * ρ ^ 2 * T) := by rw [P.hN, mul_one]
      _ ≤ χ * (a ^ 2 * ρ ^ 2 * T) := mul_le_mul_of_nonneg_right P.h_le (by positivity)
      _ = _ := by ring
  have h1 := count_core P hk (T := ρ * lam) (by positivity) (red _ (by positivity))
  have h2 := count_core P hk (T := ρ ^ 3) (by positivity) (red _ (by positivity))
  have h3 := count_core P hk (T := ρ ^ 4) (by positivity) (red _ (by positivity))
  obtain ⟨p1, p2⟩ := psi_pow hX P.Xi_le P.ψ_nonneg P.ψ_sq
  have q1 := p2 (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at q1
  have hXk : 0 ≤ Xi ^ (k - 1) := by positivity
  have q2 : Xi ^ (k - 1) * Xi ≤ ψ ^ k := by
    rw [← pow_succ, show k - 1 + 1 = k by omega]; exact pow_le_pow_left₀ hX p1 _
  have t1 : Xi ^ (k - 1) * (ρ * lam) ≤ ψ ^ k :=
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hl P.ρ_le) hXk).trans q1
  have t2 : Xi ^ (k - 1) * ρ ^ 3 ≤ ψ ^ k := (mul_le_mul_of_nonneg_left e2 hXk).trans q2
  have t3 : Xi ^ (k - 1) * ρ ^ 4 ≤ ψ ^ k :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ P.ρ_le (by norm_num)) hXk).trans t2
  have hN0 : 0 ≤ N := by
    by_contra hc
    have : h ^ 2 * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (not_le.mp hc).le
    linarith [P.hN]
  have hc0 : 0 ≤ h ^ 3 * χ ^ (k - 2) * (a ^ 2 * ρ ^ 2) ^ (k - 2) := by
    have := P.h_nonneg; positivity
  have ha2 : a * (N * ρ ^ 6) ≤ a ^ 2 * (N * ρ ^ 6) :=
    mul_le_mul_of_nonneg_right (le_self_pow₀ P.a_ge two_ne_zero) (by positivity)
  calc _ = h ^ 3 * χ ^ (k - 2) * (a ^ 2 * ρ ^ 2) ^ (k - 2) *
        (a ^ 2 * (N * ρ ^ 3 * (lam + ρ ^ 2)) + a * (N * ρ ^ 6)) := by ring
    _ ≤ h ^ 3 * χ ^ (k - 2) * (a ^ 2 * ρ ^ 2) ^ (k - 2) *
        (a ^ 2 * (N * ρ ^ 3 * (lam + ρ ^ 2)) + a ^ 2 * (N * ρ ^ 6)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc0
    _ = h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * (N * ρ ^ 2 * (ρ * lam)))) +
        h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * (N * ρ ^ 2 * ρ ^ 3))) +
        h ^ 3 * χ ^ (k - 2) * ((a ^ 2 * ρ ^ 2) ^ (k - 2) * (a ^ 2 * (N * ρ ^ 2 * ρ ^ 4))) := by ring
    _ ≤ _ := by linarith

end Counting

/-! ### The derivatives of `Q`, keeping one factor -/

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ} {F : Matrix (Idx p n) (Idx p n) ℂ}
  {x y : Idx p n → ℂ} {μ : n} {i : p} {b q0 q1 r0 r1 : ℝ}

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
theorem ninv_norm : ‖ninv n‖ = (Fintype.card n : ℝ)⁻¹ := by
  rw [ninv, norm_inv, Complex.norm_natCast]

/-- The four entries of `J` in `ν`. -/
theorem jf_entries (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ) :
    jf B A z Z x y μ i 0 3 (Z μ i) = (Jmat B A z Z *ᵥ x) (lab2 μ) ∧
    jf B A z Z x y μ i 0 2 (Z μ i) = (Jmat B A z Z *ᵥ x) (lab1 i) ∧
    jf B A z Z x y μ i 2 1 (Z μ i) = (Jmat B A z Z *ᵥ y) (lab1 i) ∧
    jf B A z Z x y μ i 3 1 (Z μ i) = (Jmat B A z Z *ᵥ y) (lab2 μ) := by
  have hx : x ᵥ* Jmat B A z Z = Jmat B A z Z *ᵥ x := J_vecMul hB hA hz Z x
  simp only [jf, replaceRealEntry_original]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hx, entry_right]; rfl
  · rw [← hx, entry_right]; rfl
  · rw [entry_left _ y]; rfl
  · rw [entry_left _ y]; rfl

/-- `|∂Q_{xy}| ≤ ν q₀ + n⁻¹|s| + r₀`. -/
theorem dQ_keep (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (hq0 : ∀ a c, ‖qf B A z F Z x y μ i a c (Z μ i)‖ ≤ q0)
    (hr0 : ‖x ⬝ᵥ (Rprime B A z F Z μ i *ᵥ y)‖ ≤ r0) :
    ‖iteratedDeriv 1 (qf B A z F Z x y μ i 0 1) (Z μ i)‖ ≤
      nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i * q0 +
        (Fintype.card n : ℝ)⁻¹ * sV (x ᵥ* (Jmat B A z Z * F)) (Jmat B A z Z *ᵥ y) μ i + r0 := by
  rw [iteratedDeriv_one, (qf_hasDerivAt hB hA hz F Z x y μ i 0 1 (Z μ i)).deriv]
  obtain ⟨j1, j2, j3, j4⟩ := jf_entries (x := x) (y := y) (μ := μ) (i := i) hB hA hz Z
  rw [j1, j2, j3, j4]
  have hR : ‖rf B A z F Z x y μ i 0 1 (Z μ i)‖ ≤
      (Fintype.card n : ℝ)⁻¹ * sV (x ᵥ* (Jmat B A z Z * F)) (Jmat B A z Z *ᵥ y) μ i + r0 := by
    simp only [rf, replaceRealEntry_original]
    change ‖x ⬝ᵥ (Rmat B A z F Z μ i *ᵥ y)‖ ≤ _
    rw [R_split, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      mul_assoc (Jmat B A z Z) F]
    refine (norm_add_le _ _).trans (add_le_add ?_ hr0)
    rw [norm_smul, ninv_norm]
    exact mul_le_mul_of_nonneg_left (s_le_sV _ _ _ _ _ _) (by positivity)
  have n1 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab2 μ))
  have n2 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab1 i))
  have n3 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab1 i))
  have n4 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab2 μ))
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_sub_le _ _) le_rfl)) le_rfl)) hR).trans ?_
  rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul]
  unfold nuV
  nlinarith [mul_le_mul_of_nonneg_left (hq0 2 1) n1, mul_le_mul_of_nonneg_left (hq0 3 1) n2,
    mul_le_mul_of_nonneg_right (hq0 0 3) n3, mul_le_mul_of_nonneg_right (hq0 0 2) n4]

/-- The derivative of the entries of `J` in `ν` keeps a factor of `ν`. -/
theorem djf_keep (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i c)‖ ≤ b) :
    (∀ c, ‖iteratedDeriv 1 (jf B A z Z x y μ i 0 c) (Z μ i)‖ ≤
      nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i * b) ∧
    ∀ c, ‖iteratedDeriv 1 (jf B A z Z x y μ i c 1) (Z μ i)‖ ≤
      nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i * b := by
  have hx : x ᵥ* Jmat B A z Z = Jmat B A z Z *ᵥ x := J_vecMul hB hA hz Z x
  have hd : ∀ a c, iteratedDeriv 1 (jf B A z Z x y μ i a c) (Z μ i) =
      -(Lab x y μ i a ⬝ᵥ ((Jmat B A z Z * Dmat μ i * Jmat B A z Z) *ᵥ Lab x y μ i c)) := by
    intro a c
    unfold jf
    rw [form_iteratedDeriv (J_contDiff hB hA hz Z μ i), J_iteratedDeriv hB hA hz, form_real_smul]
    simp [mul_assoc]
  have n1 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab2 μ))
  have n2 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab1 i))
  have n3 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab1 i))
  have n4 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab2 μ))
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  constructor <;> intro c <;> rw [hd, norm_neg, form_D] <;>
    refine (norm_add_le _ _).trans ?_ <;> rw [norm_mul, norm_mul]
  · have e0 : Lab x y μ i 0 = x := rfl
    rw [e0, hx, entry_left _ (Lab x y μ i c), entry_left _ (Lab x y μ i c)]
    have h2 := hb 2 c
    have h3 := hb 3 c
    calc _ ≤ ‖(Jmat B A z Z *ᵥ x) (lab2 μ)‖ * b + ‖(Jmat B A z Z *ᵥ x) (lab1 i)‖ * b :=
          add_le_add (mul_le_mul_of_nonneg_left h2 n1) (mul_le_mul_of_nonneg_left h3 n2)
      _ ≤ _ := by unfold nuV; nlinarith
  · have e0 : Lab x y μ i 1 = y := rfl
    rw [e0, entry_right, entry_right]
    have h2 := hb c 2
    have h3 := hb c 3
    calc _ ≤ b * ‖(Jmat B A z Z *ᵥ y) (lab1 i)‖ + b * ‖(Jmat B A z Z *ᵥ y) (lab2 μ)‖ :=
          add_le_add (mul_le_mul_of_nonneg_right h3 n3) (mul_le_mul_of_nonneg_right h2 n4)
      _ ≤ _ := by unfold nuV; nlinarith

/-- `σ ≤ 4 b ν` when all entries are at most `b`. -/
theorem sigV_le_nuV (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i c)‖ ≤ b)
    (hbF : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ (F *ᵥ Lab x y μ i c))‖ ≤ b) :
    sigV (x ᵥ* (Jmat B A z Z * F)) (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i ≤
      4 * b * nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i ∧
    nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i ≤ 4 * b := by
  have hx : x ᵥ* Jmat B A z Z = Jmat B A z Z *ᵥ x := J_vecMul hB hA hz Z x
  have f1 : ‖(x ᵥ* (Jmat B A z Z * F)) (lab2 μ)‖ ≤ b := by
    have := hbF 0 3
    rw [Matrix.mulVec_mulVec] at this
    rw [entry_right]; exact this
  have f2 : ‖(x ᵥ* (Jmat B A z Z * F)) (lab1 i)‖ ≤ b := by
    have := hbF 0 2
    rw [Matrix.mulVec_mulVec] at this
    rw [entry_right]; exact this
  have x1 : ‖(Jmat B A z Z *ᵥ x) (lab2 μ)‖ ≤ b := by
    rw [← hx, entry_right]; exact hb 0 3
  have x2 : ‖(Jmat B A z Z *ᵥ x) (lab1 i)‖ ≤ b := by
    rw [← hx, entry_right]; exact hb 0 2
  have y1 : ‖(Jmat B A z Z *ᵥ y) (lab2 μ)‖ ≤ b := by rw [entry_left _ y]; exact hb 3 1
  have y2 : ‖(Jmat B A z Z *ᵥ y) (lab1 i)‖ ≤ b := by rw [entry_left _ y]; exact hb 2 1
  have hb0 : 0 ≤ b := (norm_nonneg _).trans f1
  have n1 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab2 μ))
  have n2 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab1 i))
  have n3 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab1 i))
  have n4 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab2 μ))
  constructor
  · unfold sigV nuV
    refine mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  · unfold nuV; linarith

/-- `|∂²Q_{xy}| ≤ ν(4 b q₀ + 4 q₁ + 32 b² n⁻¹) + r₁`. -/
theorem ddQ_keep (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (Z : Matrix n p ℝ)
    (hb : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ Lab x y μ i c)‖ ≤ b)
    (hbF : ∀ a c, ‖Lab x y μ i a ⬝ᵥ (Jmat B A z Z *ᵥ (F *ᵥ Lab x y μ i c))‖ ≤ b)
    (hq0 : ∀ a c, ‖qf B A z F Z x y μ i a c (Z μ i)‖ ≤ q0)
    (hq1 : ∀ a c, ‖iteratedDeriv 1 (qf B A z F Z x y μ i a c) (Z μ i)‖ ≤ q1)
    (hr1 : ‖iteratedDeriv 1 (fun t => x ⬝ᵥ (Rprime B A z F (replaceRealEntry Z μ i t) μ i *ᵥ y))
      (Z μ i)‖ ≤ r1) :
    ‖iteratedDeriv 2 (qf B A z F Z x y μ i 0 1) (Z μ i)‖ ≤
      nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i *
        (4 * b * q0 + 4 * q1 + 32 * b ^ 2 * (Fintype.card n : ℝ)⁻¹) + r1 := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
  have hq00 : 0 ≤ q0 := (norm_nonneg _).trans (hq0 0 0)
  have hq10 : 0 ≤ q1 := (norm_nonneg _).trans (hq1 0 0)
  set ν := nuV (Jmat B A z Z *ᵥ x) (Jmat B A z Z *ᵥ y) μ i with hν
  have hν0 : 0 ≤ ν := by rw [hν]; unfold nuV; positivity
  obtain ⟨j1, j2, j3, j4⟩ := jf_entries (x := x) (y := y) (μ := μ) (i := i) hB hA hz Z
  obtain ⟨d1, d2⟩ := djf_keep hB hA hz Z hb
  have n1 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab2 μ))
  have n2 := norm_nonneg ((Jmat B A z Z *ᵥ x) (lab1 i))
  have n3 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab1 i))
  have n4 := norm_nonneg ((Jmat B A z Z *ᵥ y) (lab2 μ))
  have k1 : ‖jf B A z Z x y μ i 0 3 (Z μ i)‖ ≤ ν := by rw [j1, hν]; unfold nuV; linarith
  have k2 : ‖jf B A z Z x y μ i 0 2 (Z μ i)‖ ≤ ν := by rw [j2, hν]; unfold nuV; linarith
  have k3 : ‖jf B A z Z x y μ i 2 1 (Z μ i)‖ ≤ ν := by rw [j3, hν]; unfold nuV; linarith
  have k4 : ‖jf B A z Z x y μ i 3 1 (Z μ i)‖ ≤ ν := by rw [j4, hν]; unfold nuV; linarith
  have hj := fun a c => jf_contDiff hB hA hz Z x y μ i a c 1
  have hq := fun a c => qf_contDiff hB hA hz F Z x y μ i a c 1
  have hr := rf_contDiff hB hA hz F Z x y μ i 0 1 1
  have prod : ∀ {f g : ℝ → ℂ}, ContDiff ℝ (1 : ℕ) f → ContDiff ℝ (1 : ℕ) g → ‖f (Z μ i)‖ ≤ ν →
      ‖iteratedDeriv 1 f (Z μ i)‖ ≤ ν * b → ‖g (Z μ i)‖ ≤ q0 → ‖iteratedDeriv 1 g (Z μ i)‖ ≤ q1 →
      ‖iteratedDeriv 1 (fun t => f t * g t) (Z μ i)‖ ≤ ν * (b * q0 + q1) := by
    intro f g hf hg h1 h2 h3 h4
    rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul h1 h4 (norm_nonneg _) hν0
    have e2 := mul_le_mul h2 h3 (norm_nonneg _) (mul_nonneg hν0 hb0)
    linarith
  have hd : deriv (qf B A z F Z x y μ i 0 1) = fun t =>
      -(jf B A z Z x y μ i 0 3 t * qf B A z F Z x y μ i 2 1 t) -
        jf B A z Z x y μ i 0 2 t * qf B A z F Z x y μ i 3 1 t -
        jf B A z Z x y μ i 2 1 t * qf B A z F Z x y μ i 0 3 t -
        jf B A z Z x y μ i 3 1 t * qf B A z F Z x y μ i 0 2 t + rf B A z F Z x y μ i 0 1 t := by
    funext t
    rw [(qf_hasDerivAt hB hA hz F Z x y μ i 0 1 t).deriv]
    ring
  have m1 := (hj 0 3).mul (hq 2 1)
  have m2 := (hj 0 2).mul (hq 3 1)
  have m3 := (hj 2 1).mul (hq 0 3)
  have m4 := (hj 3 1).mul (hq 0 2)
  -- the derivative of `R`
  have hR : ‖iteratedDeriv 1 (rf B A z F Z x y μ i 0 1) (Z μ i)‖ ≤
      ν * (32 * b ^ 2 * (Fintype.card n : ℝ)⁻¹) + r1 := by
    let f1 : ℝ → ℂ := fun t => x ⬝ᵥ ((Jmat B A z (replaceRealEntry Z μ i t) * (F * Dmat μ i) *
      Jmat B A z (replaceRealEntry Z μ i t)) *ᵥ y)
    let f2 : ℝ → ℂ := fun t => x ⬝ᵥ (Rprime B A z F (replaceRealEntry Z μ i t) μ i *ᵥ y)
    have hJ := J_contDiff hB hA hz Z μ i 1
    have c1 : ContDiff ℝ (1 : ℕ) f1 := (matrixBilinearCLM x y).contDiff.comp
      ((hJ.mul (contDiff_const (c := F * Dmat μ i))).mul hJ)
    have hrf : rf B A z F Z x y μ i 0 1 = fun t => ninv n * f1 t + f2 t := by
      funext t
      change x ⬝ᵥ (Rmat B A z F (replaceRealEntry Z μ i t) μ i *ᵥ y) = _
      simp only [f1, f2]
      rw [R_split, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, mul_assoc (Jmat B A z _) F]
    have c2 : ContDiff ℝ (1 : ℕ) f2 := by
      have h := hr.sub ((contDiff_const (c := ninv n)).mul c1)
      have e : f2 = fun t => rf B A z F Z x y μ i 0 1 t - ninv n * f1 t := by
        rw [hrf]; funext t; ring
      rw [e]; exact h
    rw [hrf, iteratedDeriv_fun_add ((contDiff_const.mul c1).contDiffAt) c2.contDiffAt,
      iteratedDeriv_const_mul _ c1.contDiffAt]
    refine (norm_add_le _ _).trans (add_le_add ?_ hr1)
    rw [norm_mul, ninv_norm]
    have h1 := s_deriv_bound hB hA hz Z hb hbF 1
    have h2 := (sigV_le_nuV hB hA hz Z hb hbF).1
    rw [← hν] at h2
    have h3 : ‖iteratedDeriv 1 f1 (Z μ i)‖ ≤ 32 * b ^ 2 * ν := by
      refine h1.trans ?_
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left h2 hb0]
    calc _ ≤ (Fintype.card n : ℝ)⁻¹ * (32 * b ^ 2 * ν) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have p1 := prod (hj 0 3) (hq 2 1) k1 (d1 3) (hq0 2 1) (hq1 2 1)
  have p2 := prod (hj 0 2) (hq 3 1) k2 (d1 2) (hq0 3 1) (hq1 3 1)
  have p3 := prod (hj 2 1) (hq 0 3) k3 (d2 2) (hq0 0 3) (hq1 0 3)
  have p4 := prod (hj 3 1) (hq 0 2) k4 (d2 3) (hq0 0 2) (hq1 0 2)
  change ‖iteratedDeriv (1 + 1) (qf B A z F Z x y μ i 0 1) (Z μ i)‖ ≤ _
  rw [iteratedDeriv_succ', hd,
    iteratedDeriv_fun_add (((m1.neg.sub m2).sub m3).sub m4).contDiffAt hr.contDiffAt,
    iteratedDeriv_fun_sub ((m1.neg.sub m2).sub m3).contDiffAt m4.contDiffAt,
    iteratedDeriv_fun_sub (m1.neg.sub m2).contDiffAt m3.contDiffAt,
    iteratedDeriv_fun_sub m1.neg.contDiffAt m2.contDiffAt, iteratedDeriv_fun_neg]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_sub_le _ _) le_rfl)) le_rfl)) hR).trans ?_
  rw [norm_neg]
  linarith

end Det

end AnisotropicLocalLaws
