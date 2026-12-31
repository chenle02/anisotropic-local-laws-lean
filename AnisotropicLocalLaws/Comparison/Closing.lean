import AnisotropicLocalLaws.Comparison.InterpolationFamily
import AnisotropicLocalLaws.Comparison.Moments

/-! # Closing uniform moment comparison

`CmpStepS` and `CmpStepY` specify bounds for changing one entry of a matrix family.
`CmpFam.close_im` controls the largest diagonal imaginary-part moment by the reference family.
`CmpFam.comparison` deduces comparison of averaged resolvent moments from these bounds.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Close
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A uniform one-entry bound for the change of a diagonal imaginary-part moment. -/
def CmpStepS (μ : ∀ n, Measure (Ω n)) {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (N : ℕ)
    (S : ℕ → Set ℂ) (l : ℕ) (ε D : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) (a : Ix p n) (T : Finset (Sx p n)), ∀ q ∉ T,
    |cmpMomS μ B A W l n u.1 a (insert q T) - cmpMomS μ B A W l n u.1 a T| ≤
      C * (n : ℝ) ^ (5 * ε) * χ n * ((n : ℝ) ^ 2)⁻¹ * (cmpM₂ μ B A W l n u.1 + (n : ℝ) ^ (-D))

/-- A uniform one-entry bound for the change of an averaged resolvent error moment. -/
def CmpStepY (μ : ∀ n, Measure (Ω n)) {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (N : ℕ)
    (S : ℕ → Set ℂ) (l : ℕ) (ε D : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) (T : Finset (Sx p n)), ∀ q ∉ T,
    |cmpMomY μ B A W l n u.1 (insert q T) - cmpMomY μ B A W l n u.1 T| ≤
      C * (n : ℝ) ^ (5 * ε) * χ n * ((n : ℝ) ^ 2)⁻¹ *
        (cmpM₁ μ B A W l n u.1 + cmpM₂ μ B A W l n u.1 + (n : ℝ) ^ (-D))

variable {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {W : ∀ n, Finset (Sx p n) → Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {ξ : ∀ n, Sx p n → Ω n → ℝ}
  {χ : ℕ → ℝ} {C4 c K : ℝ} {N : ℕ} {S : ℕ → Set ℂ}

theorem cmpMain_momS_nonneg (l n : ℕ) (z : ℂ) (a : Ix p n) (T : Finset (Sx p n)) :
    0 ≤ cmpMomS μ B A W l n z a T :=
  integral_nonneg fun _ => (even_two_mul l).pow_nonneg _

theorem cmpMain_momY_nonneg (l n : ℕ) (z : ℂ) (T : Finset (Sx p n)) : 0 ≤ cmpMomY μ B A W l n z T :=
  integral_nonneg fun _ => (even_two_mul l).pow_nonneg _

theorem cmpMain_M₂_nonneg (l n : ℕ) (z : ℂ) : 0 ≤ cmpM₂ μ B A W l n z := by
  by_cases h : Nonempty (Ix p n)
  · obtain ⟨a⟩ := h
    exact (cmpMain_momS_nonneg l n z a ∅).trans (cmpMomS_le_cmpM₂ μ B A W l n z a ∅)
  · rw [cmpM₂, dite_eq_right h]

/-- For sufficiently large sizes, the absolute replacement coefficient is nonnegative
and its product with the number of entries is at most `1/2`. -/
theorem CmpFam.theta_small [∀ n, IsProbabilityMeasure (μ n)] (F : CmpFam μ p W ξ χ C4 c)
    (hp : ∀ n, (p n : ℝ) ≤ K * n) {ε : ℝ} (hε : ε ≤ c / 10) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ |C| * (n : ℝ) ^ (5 * ε) * χ n * ((n : ℝ) ^ 2)⁻¹ ∧
      |C| * (n : ℝ) ^ (5 * ε) * χ n * ((n : ℝ) ^ 2)⁻¹ * Fintype.card (Sx p n) ≤ 1 / 2 := by
  have E := F.entries fun _ => ∅
  filter_upwards [theta_card_small (K := K) (K1 := 1) E.c_pos hε (abs_nonneg C), F.level]
    with n h hl
  have h0 := E.χ_nonneg n
  exact ⟨by positivity, h (χ n) (p n) h0 (by rwa [one_mul]) (hp n)⟩

/-- The supremum of the diagonal moments over replacements is at most twice the
reference supremum plus `n^(-D)`, uniformly for sufficiently large sizes. -/
theorem CmpFam.close_im [∀ n, IsProbabilityMeasure (μ n)] (F : CmpFam μ p W ξ χ C4 c)
    (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K) {l : ℕ} {ε D : ℝ}
    (hε : ε ≤ c / 10) (h : CmpStepS μ B A W χ N S l ε D) :
    ∀ᶠ n : ℕ in atTop, ∀ u : DomLab N S n, cmpM₂ μ B A W l n u.1 ≤
      2 * (⨆ a, cmpMomS μ B A W l n u.1 a ∅) + (n : ℝ) ^ (-D) := by
  obtain ⟨C, hC⟩ := h
  filter_upwards [hC, F.theta_small M.aspect hε C] with n h1 ⟨h2, h3⟩ u
  have hn : Nonempty (Fin n) := ⟨⟨0, M.pos n u⟩⟩
  have hne : Nonempty (Ix p n) := inferInstance
  have hD : 0 ≤ (n : ℝ) ^ (-D) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h0 := (F.entries fun _ => ∅).χ_nonneg n
  have hM := cmpMain_M₂_nonneg (μ := μ) (B := B) (A := A) (W := W) l n u.1
  have key := close_famMax (cmpMain_momS_nonneg (μ := μ) (B := B) (A := A) (W := W) l n u.1) hD h2 h3
    fun a T q hq => by
      rw [← cmpM₂_eq]
      refine (h1 u a T q hq).trans ?_
      gcongr
      exact le_abs_self C
  rwa [← cmpM₂_eq, sup'_univ_eq_ciSup] at key

/-- The supremum of averaged error moments is bounded by twice the reference moment
plus the diagonal-moment supremum and `n^(-D)` for sufficiently large sizes. -/
theorem CmpFam.close_mn [∀ n, IsProbabilityMeasure (μ n)] (F : CmpFam μ p W ξ χ C4 c)
    (hp : ∀ n, (p n : ℝ) ≤ K * n) {l : ℕ} {ε D : ℝ} (hε : ε ≤ c / 10)
    (h : CmpStepY μ B A W χ N S l ε D) :
    ∀ᶠ n : ℕ in atTop, ∀ u : DomLab N S n, cmpM₁ μ B A W l n u.1 ≤
      2 * cmpMomY μ B A W l n u.1 ∅ + (cmpM₂ μ B A W l n u.1 + (n : ℝ) ^ (-D)) := by
  obtain ⟨C, hC⟩ := h
  filter_upwards [hC, F.theta_small hp hε C] with n h1 ⟨h2, h3⟩ u
  have hD : 0 ≤ (n : ℝ) ^ (-D) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h0 := (F.entries fun _ => ∅).χ_nonneg n
  have hM := cmpMain_M₂_nonneg (μ := μ) (B := B) (A := A) (W := W) l n u.1
  have hM1 := (cmpMain_momY_nonneg (μ := μ) (B := B) (A := A) (W := W) l n u.1 ∅).trans
    (cmpMomY_le_cmpM₁ μ B A W l n u.1 ∅)
  have key := close_famMax (L := Unit) (f := fun _ T => cmpMomY μ B A W l n u.1 T)
    (e := cmpM₂ μ B A W l n u.1 + (n : ℝ) ^ (-D)) (fun _ => cmpMain_momY_nonneg l n u.1)
    (add_nonneg hM hD) h2 h3 fun _ T q hq => by
      change _ ≤ _ * (cmpM₁ μ B A W l n u.1 + _)
      refine (h1 u T q hq).trans ?_
      rw [← add_assoc]
      gcongr
      exact le_abs_self C
  simpa [cmpM₁] using key

/-- `n^{-(2l+1)} ≤ (ϱ_𝖩²)^{2l}` for large `n`, uniformly: `ϱ_𝖩² ≥ 1/(9K⁵n)`. -/
theorem ModelDet.rpow_le_rho2_pow (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    {J : ∀ n, DomLab N S n → ℝ} (hJ : ∀ n u, 0 ≤ J n u) (l : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : DomLab N S n, (n : ℝ) ^ (-(2 * l + 1 : ℝ)) ≤
      rho2 (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im) J n u ^
        (2 * l) := by
  have hK : 0 < K := zero_lt_one.trans_le M.one_le
  filter_upwards [eventually_le_rpow ((9 * K ^ 5) ^ (2 * l)) one_pos, eventually_natCast_pos]
    with n h1 hn u
  rw [Real.rpow_one] at h1
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (cmpMom_rho2_ge M hJ n u) (2 * l))
  rw [Real.rpow_neg hn.le, inv_pow]
  refine inv_anti₀ (by positivity) ?_
  rw [show (2 * l + 1 : ℝ) = ((2 * l + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow,
    pow_succ (n : ℝ), mul_comm ((n : ℝ) ^ (2 * l))]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

/-- One-entry comparison bounds and reference diagonal-moment control imply uniform
comparison of the averaged resolvent error moments. -/
theorem CmpFam.comparison [∀ n, IsProbabilityMeasure (μ n)] (F : CmpFam μ p W ξ χ C4 c)
    (M : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K) {J : ∀ n, DomLab N S n → ℝ}
    (hJ : ∀ n u, 0 ≤ J n u) {l : ℕ} {ε : ℝ} (hε : ε ≤ c / 10)
    (h1 : CmpStepS μ B A W χ N S l ε (2 * l + 1)) (h2 : CmpStepY μ B A W χ N S l ε (2 * l + 1))
    (h0 : DDom (fun n (u : DomLab N S n) => ⨆ a, cmpMomS μ B A W l n u.1 a ∅)
      (fun n u => rho2 (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) J n u ^ (2 * l))) :
    DDom (U := fun n => DomLab N S n × Finset (Sx p n))
      (fun n v => cmpMomY μ B A W l n v.1.1 v.2)
      (fun n v => cmpMomY μ B A W l n v.1.1 ∅ + rho2 (fun n (u : DomLab N S n) => u.1)
        (fun n u => (mdet (B n) (A n) u.1).im) J n v.1 ^ (2 * l)) := by
  intro δ hδ
  filter_upwards [F.close_im M hε h1, F.close_mn M.aspect hε h2, h0 (δ / 2) (half_pos hδ),
    M.rpow_le_rho2_pow hJ l, eventually_le_rpow 4 (half_pos hδ), eventually_natCast_pos]
    with n e1 e2 e3 e4 e5 hn ⟨u, T⟩
  have f1 := e1 u
  have f2 := e2 u
  have f3 := e3 u
  have f4 := e4 u
  have f5 := cmpMomY_le_cmpM₁ μ B A W l n u.1 T
  have f6 := cmpMain_momY_nonneg (μ := μ) (B := B) (A := A) (W := W) l n u.1 ∅
  have e : (n : ℝ) ^ δ = (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2) := by
    rw [← Real.rpow_add hn]; congr 1; ring
  simp only at f3 ⊢
  set r := rho2 (fun n (u : DomLab N S n) => u.1) (fun n u => (mdet (B n) (A n) u.1).im) J n u ^
    (2 * l)
  set x := (n : ℝ) ^ (δ / 2)
  have hr : 0 ≤ r := (even_two_mul l).pow_nonneg _
  have g1 : 4 * (x * r) ≤ x * (x * r) := mul_le_mul_of_nonneg_right e5 (by positivity)
  have g2 : 4 * r ≤ x * r := mul_le_mul_of_nonneg_right e5 hr
  have g3 : 4 * cmpMomY μ B A W l n u.1 ∅ ≤ x * x * cmpMomY μ B A W l n u.1 ∅ :=
    mul_le_mul_of_nonneg_right (by nlinarith) f6
  rw [e, mul_add, mul_assoc x x r]
  linarith

end Close

end AnisotropicLocalLaws
