import AnisotropicLocalLaws.Ridge.CauchyFormula
import AnisotropicLocalLaws.Ridge.Continuation

/-! # From circle estimates to ridge errors

`arc_to_center` and `SDom.of_arc` transfer analytic bounds from an upper circle arc to zero.
`cx_ridgeQ_sub` expresses the ridge error as a conjugated resolvent error at zero.
`ridge_aniso_of_reduced` transfers stochastic bounds for bilinear forms to the ridge inverse.
-/

open MeasureTheory Filter Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate

namespace AnisotropicLocalLaws

/-! ### From the arc to the centre -/

/-- For f analytic on a disk containing the circle of radius r, assume conjugation symmetry,
`|f| ≤ C` on the circle and `|f(z)| ≤ a + b/Im z` where `Im z ≥ η₀`.
For nonnegative a and b and positive η₀, `|f(0)| ≤ 2(a + b/r) + 2C(η₀/r)²`. -/
theorem arc_to_center {f : ℂ → ℂ} {r R a b C η₀ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hη : 0 < η₀) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsym : ∀ z, ‖z‖ = r → ‖f (conj z)‖ = ‖f z‖) (hC : ∀ z, ‖z‖ = r → ‖f z‖ ≤ C)
    (hE : ∀ z, ‖z‖ = r → η₀ ≤ z.im → ‖f z‖ ≤ a + b / z.im) :
    ‖f 0‖ ≤ 2 * (a + b / r) + 2 * C * (η₀ / r) ^ 2 := by
  have hn : ∀ θ : ℝ, ‖circleMap 0 r θ‖ = r := fun θ => by
    rw [norm_circleMap_zero, abs_of_pos hr]
  have him : ∀ θ : ℝ, (circleMap 0 r θ).im = r * Real.sin θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  refine norm_center_le hr hrR hf (by positivity) (by positivity) (fun θ => hC _ (hn θ))
    fun θ hθ => ?_
  have hs : 0 < |Real.sin θ| := lt_of_lt_of_le (by positivity) hθ
  rw [div_le_iff₀ hr] at hθ
  have key : ‖f (circleMap 0 r θ)‖ ≤ a + b / (r * |Real.sin θ|) := by
    rcases le_total 0 (Real.sin θ) with h | h
    · rw [abs_of_nonneg h] at hθ ⊢
      rw [← him]
      exact hE _ (hn θ) (by rw [him]; linarith)
    · rw [abs_of_nonpos h] at hθ ⊢
      have e : (conj (circleMap 0 r θ)).im = r * -Real.sin θ := by
        rw [Complex.conj_im, him]; ring
      rw [← hsym _ (hn θ), ← e]
      exact hE _ (by rw [Complex.norm_conj, hn]) (by rw [e]; linarith)
  calc _ ≤ (a + b / (r * |Real.sin θ|)) * |Real.sin θ| :=
        mul_le_mul_of_nonneg_right key hs.le
    _ = a * |Real.sin θ| + b / r := by field_simp
    _ ≤ a * 1 + b / r := by gcongr; exact Real.abs_sin_le_one θ
    _ = _ := by rw [mul_one]

section Prob
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]

/-- The part `{|z| = r, Im z ≥ n^{-1+τ}}` of the circle. -/
def ridgeArc (r τ : ℝ) (n : ℕ) : Set ℂ := {z | ‖z‖ = r ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im}

/-- For analytic functions with conjugation symmetry and a uniform circle bound on an event
of high probability, stochastic bounds on the upper arc imply bounds at zero.
The error scale ζ dominates `a_n + n⁻¹`, and the arc height exponent satisfies `τ ≤ 1/2`. -/
theorem SDom.of_arc {W : ℕ → Type*} {f : ∀ n, W n → Ω n → ℂ → ℂ} {L : ∀ n, W n → ℝ}
    {a ζ : ℕ → ℝ} {r R τ C C' : ℝ} (hr : 0 < r) (hrR : r < R) (hτ : τ ≤ 1 / 2) (hC : 0 ≤ C)
    (ha : ∀ n, 0 ≤ a n) (hL : ∀ n v, 0 ≤ L n v) (hζ : ∀ n, 0 ≤ ζ n)
    (hle : ∀ᶠ n : ℕ in atTop, a n + (n : ℝ)⁻¹ ≤ C' * ζ n)
    {Ξ : ∀ n, Set (Ω n)} (hΞ : WHP μ Ξ)
    (hdet : ∀ᶠ n : ℕ in atTop, ∀ v : W n, ∀ ω ∈ Ξ n, DifferentiableOn ℂ (f n v ω) (ball 0 R) ∧
      ∀ z, ‖z‖ = r → ‖f n v ω (conj z)‖ = ‖f n v ω z‖ ∧ ‖f n v ω z‖ ≤ C * L n v)
    (harc : SDomAll μ (V := W) (fun n _ => ridgeArc r τ n) (fun n v z ω => ‖f n v ω z‖)
      (fun n v z _ => (a n + ((n : ℝ) * z.im)⁻¹) * L n v)) :
    SDom μ (U := W) (fun n v ω => ‖f n v ω 0‖) (fun n v _ => ζ n * L n v) := by
  intro ε hε D hD
  set C₃ := 2 + 2 / r + 2 * C / r ^ 2 with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  filter_upwards [harc (ε / 2) (half_pos hε) (D + 1) (by linarith), hΞ (D + 1) (by linarith),
    hdet, hle, eventually_le_rpow (C₃ * C') (half_pos hε), eventually_one_le_natCast,
    two_mul_rpow_le (D := D)] with n h1 h2 h3 h4 h5 hn h6 v
  have h0 : (0 : ℝ) < n := by linarith
  refine le_trans ?_ ((add_le_add (h1 v) h2).trans h6)
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
  by_contra hc
  rw [mem_union, not_or, notMem_compl_iff] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hc1' : ∀ z ∈ ridgeArc r τ n,
      ‖f n v ω z‖ ≤ (n : ℝ) ^ (ε / 2) * ((a n + ((n : ℝ) * z.im)⁻¹) * L n v) := by
    intro z hz
    by_contra hlt
    exact hc1 ⟨z, hz, not_le.mp hlt⟩
  obtain ⟨d1, d2⟩ := h3 v ω hc2
  have hη : 0 < (n : ℝ) ^ (-1 + τ) := Real.rpow_pos_of_pos h0 _
  set N := (n : ℝ) ^ (ε / 2) with hN
  have hN1 : 1 ≤ N := Real.one_le_rpow hn (half_pos hε).le
  have hLv := hL n v
  have han := ha n
  have key := arc_to_center (a := N * (a n * L n v)) (b := N * ((n : ℝ)⁻¹ * L n v)) hr hrR d1 hη
    (by positivity) (by positivity) (fun z hz => (d2 z hz).1) (fun z hz => (d2 z hz).2)
    fun z hz hz' => (hc1' z ⟨hz, hz'⟩).trans (le_of_eq (by rw [mul_inv]; ring))
  -- `(n^{-1+τ})² ≤ n⁻¹`
  have hsq : ((n : ℝ) ^ (-1 + τ)) ^ 2 ≤ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    push_cast; linarith
  have hi : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have k1 : 2 * (N * (a n * L n v) + N * ((n : ℝ)⁻¹ * L n v) / r) +
      2 * (C * L n v) * ((n : ℝ) ^ (-1 + τ) / r) ^ 2 ≤ C₃ * (N * ((a n + (n : ℝ)⁻¹) * L n v)) := by
    have k2 : 2 * (C * L n v) * ((n : ℝ) ^ (-1 + τ) / r) ^ 2 ≤
        2 * C / r ^ 2 * (N * ((a n + (n : ℝ)⁻¹) * L n v)) := by
      calc _ = 2 * C / r ^ 2 * (((n : ℝ) ^ (-1 + τ)) ^ 2 * L n v) := by ring
        _ ≤ 2 * C / r ^ 2 * (1 * ((a n + (n : ℝ)⁻¹) * L n v)) := by
            rw [one_mul]; gcongr; linarith
        _ ≤ _ := by gcongr
    have k3 : N * (a n * L n v) ≤ N * ((a n + (n : ℝ)⁻¹) * L n v) := by gcongr; linarith
    have k4 : N * ((n : ℝ)⁻¹ * L n v) / r ≤ N * ((a n + (n : ℝ)⁻¹) * L n v) / r := by
      gcongr; linarith
    calc _ ≤ 2 * (N * ((a n + (n : ℝ)⁻¹) * L n v) + N * ((a n + (n : ℝ)⁻¹) * L n v) / r) +
          2 * C / r ^ 2 * (N * ((a n + (n : ℝ)⁻¹) * L n v)) := by gcongr
      _ = _ := by rw [hC₃]; ring
  have k5 : C₃ * (N * ((a n + (n : ℝ)⁻¹) * L n v)) ≤ (n : ℝ) ^ ε * (ζ n * L n v) := by
    have e : (n : ℝ) ^ ε = N * N := by rw [hN, ← Real.rpow_add h0]; congr 1; ring
    have hz := hζ n
    calc _ ≤ C₃ * (N * ((C' * ζ n) * L n v)) := by gcongr
      _ = (C₃ * C') * (N * (ζ n * L n v)) := by ring
      _ ≤ N * (N * (ζ n * L n v)) := by gcongr
      _ = _ := by rw [e]; ring
  have hω' : (n : ℝ) ^ ε * (ζ n * L n v) < ‖f n v ω 0‖ := hω
  linarith

end Prob

/-! ### The matrices at `z = 0` -/

section Alg
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B Sg Sh V : Matrix p p ℝ} {A : Matrix n n ℝ}

omit [DecidableEq n] in
/-- `G(z) = (H - z)⁻¹` with the real matrix `H = B + ZᵀAZ`. -/
theorem Gres_eq_cx (z : ℂ) (Z : Matrix n p ℝ) :
    Gres B A z Z = (cx (B + Zᵀ * A * Z) - z • (1 : Matrix p p ℂ))⁻¹ := by
  have e : cx B + (cx Z)ᵀ * cx A * cx Z = cx (B + Zᵀ * A * Z) := by
    ext i j
    simp [Matrix.mul_apply]
  rw [Gres, physicalShift, e]

omit [DecidableEq n] in
theorem Gres_zero (Z : Matrix n p ℝ) : Gres B A 0 Z = cx (B + Zᵀ * A * Z)⁻¹ := by
  rw [Gres_eq_cx, zero_smul, sub_zero, cx_nonsing_inv]

omit [DecidableEq p] in
theorem cx_mul {κ : Type*} (M : Matrix κ p ℝ) (N : Matrix p κ ℝ) : cx (M * N) = cx M * cx N :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- `Q_V - Q̄_V = Σ^{-1/2} (G(0) - M(0)) Σ^{-1/2}` after complexification. -/
theorem cx_ridgeQ_sub (h : IsRoot Sg Sh) (Z : Matrix n p ℝ) :
    cx (ridgeQ Sh V A Z - ridgeQbar Sg V (ridgeQ0 (ridgeB Sh V) A)) =
      cx Sh⁻¹ * (Gres (ridgeB Sh V) A 0 Z - MExt (ridgeB Sh V) A 0) * cx Sh⁻¹ := by
  rw [ridgeQ_eq h, ridgeQbar_eq h, ← sub_mul, ← mul_sub, cx_mul, cx_mul, Gres_zero, MExt_zero]
  congr 2
  ext i j
  simp

/-- `Tr[(Q_V - Q̄_V) Σ] = Tr[G(0) - M(0)]`. -/
theorem trace_ridgeQ_sub (h : IsRoot Sg Sh) (Z : Matrix n p ℝ) :
    ((Matrix.trace ((ridgeQ Sh V A Z - ridgeQbar Sg V (ridgeQ0 (ridgeB Sh V) A)) * Sg) : ℝ) : ℂ) =
      Matrix.trace (Gres (ridgeB Sh V) A 0 Z - MExt (ridgeB Sh V) A 0) := by
  have e1 : cx Sh * cx Sh⁻¹ = 1 := by rw [← cx_mul, h.mul_inv]; simp
  have e2 : cx Sh⁻¹ * cx Sh = 1 := by rw [← cx_mul, h.inv_mul]; simp
  set K := Gres (ridgeB Sh V) A 0 Z - MExt (ridgeB Sh V) A 0 with hK
  rw [← trace_cx, cx_mul, cx_ridgeQ_sub h, ← hK, ← h.sq, cx_mul]
  calc Matrix.trace (cx Sh⁻¹ * K * cx Sh⁻¹ * (cx Sh * cx Sh))
      = Matrix.trace (cx Sh⁻¹ * (K * ((cx Sh⁻¹ * cx Sh) * cx Sh))) := by simp only [mul_assoc]
    _ = _ := by rw [e2, one_mul, Matrix.trace_mul_comm, mul_assoc, e1, mul_one]

/-- `x·x = Σ x_i²`. -/
theorem dot_self_eq_sum_sq {κ : Type*} [Fintype κ] (y : κ → ℝ) : y ⬝ᵥ y = ∑ i, y i ^ 2 :=
  Finset.sum_congr rfl fun _ _ => (sq _).symm

/-- `|Mx| ≤ ‖M‖ |x|` with the Euclidean norms written as in `ODomMat`. -/
theorem sqrt_mulVec_le {κ : Type*} [Fintype κ] (M : Matrix κ p ℝ) (x : p → ℝ) :
    √(∑ i, (M *ᵥ x) i ^ 2) ≤ ‖cx M‖ * √(∑ i, x i ^ 2) := by
  have h := mulVec_sq_le M x
  rw [dot_self_eq_sum_sq, dot_self_eq_sum_sq] at h
  refine (Real.sqrt_le_sqrt h).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [DecidableEq p] in
/-- The bilinear form of `S K S`, `S` real symmetric. -/
theorem bilin_conj {S : Matrix p p ℝ} (hS : Sᵀ = S) (K : Matrix p p ℂ) (u v : p → ℝ) :
    (fun a => (u a : ℂ)) ⬝ᵥ ((cx S * K * cx S) *ᵥ fun a => (v a : ℂ)) =
      (fun a => ((S *ᵥ u) a : ℂ)) ⬝ᵥ (K *ᵥ fun a => ((S *ᵥ v) a : ℂ)) := by
  have e : ∀ w : p → ℝ, (fun a => ((S *ᵥ w) a : ℂ)) = cx S *ᵥ fun a => (w a : ℂ) := fun w => by
    ext i; simp [Matrix.mulVec, dotProduct]
  have hS' : (cx S)ᵀ = cx S := by rw [show (cx S)ᵀ = cx Sᵀ from rfl, hS]
  rw [e, e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (cx S),
    ← Matrix.mulVec_transpose, hS']

end Alg

/-! ### Transfer of stochastic bounds -/

section Red
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {Sg Sh V : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {τ₀ : ℝ}

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- A nonnegative deterministic factor on both sides. -/
theorem SDom.scale [∀ n, IsFiniteMeasure (μ n)] {U : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ}
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (h : SDom μ ξ ζ) :
    SDom μ (fun n u ω => c n * ξ n u ω) (fun n u ω => c n * ζ n u ω) := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn u
  refine (measureReal_mono fun ω hω => ?_).trans (hn u)
  have hω' : (n : ℝ) ^ ε * (c n * ζ n u ω) < c n * ξ n u ω := hω
  rw [mul_left_comm] at hω'
  exact lt_of_mul_lt_mul_left hω' (hc n)

/-- An anisotropic bound for `G(0) - M(0)` gives the same stochastic error scale
for the ridge inverse, assuming a uniform inverse covariance bound. -/
theorem ridge_aniso_of_reduced (hR : ∀ n, IsRoot (Sg n) (Sh n))
    (hS : ∀ n, ‖cx (Sg n)⁻¹‖ ≤ τ₀⁻¹) {ζ : ℕ → ℝ} (hζ : ∀ n, 0 ≤ ζ n)
    (h : ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω =>
      Gres (ridgeB (Sh n) (V n)) (A n) 0 (Z n ω) - MExt (ridgeB (Sh n) (V n)) (A n) 0)
      (fun n _ _ => ζ n)) :
    ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω =>
      cx (ridgeQ (Sh n) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (Sh n) (V n)) (A n)))) (fun n _ _ => ζ n) := by
  unfold ODomMat at h ⊢
  have h2 := SDom.comp (U' := fun n => Unit × (Fin (p n) → ℝ) × (Fin (p n) → ℝ)) h
    fun n u => ((), (Sh n)⁻¹ *ᵥ u.2.1, (Sh n)⁻¹ *ᵥ u.2.2)
  refine SDom.of_const_mul τ₀⁻¹ (fun n u ω => mul_nonneg (hζ n) (by positivity)) ?_
  refine (h2.mono_left fun n u ω => le_of_eq ?_).mono_right fun n u ω => ?_
  · dsimp only
    rw [cx_ridgeQ_sub (hR n), bilin_conj (hR n).inv_symm]
  · have a1 := sqrt_mulVec_le (Sh n)⁻¹ u.2.1
    have a2 := sqrt_mulVec_le (Sh n)⁻¹ u.2.2
    have a3 := (hR n).norm_inv_sq.le.trans (hS n)
    have hz := hζ n
    calc _ ≤ ζ n * ((‖cx (Sh n)⁻¹‖ * √(∑ i, u.2.1 i ^ 2)) *
          (‖cx (Sh n)⁻¹‖ * √(∑ i, u.2.2 i ^ 2))) := by gcongr
      _ = ‖cx (Sh n)⁻¹‖ ^ 2 * (ζ n * (√(∑ i, u.2.1 i ^ 2) * √(∑ i, u.2.2 i ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a3 (by positivity)

/-- For real matrices of dimension at most a constant times n, an anisotropic bound
`K = O_≺(ζ)` implies `p⁻¹ Tr(KW) ≺ ζ`, uniformly over deterministic `‖W‖ ≤ 1`. -/
theorem trace_of_ODomMat {K : ∀ n, Ω n → Matrix (Fin (p n)) (Fin (p n)) ℝ} {ζ : ℕ → ℝ}
    (hζ : ∀ n, 0 ≤ ζ n) {C : ℝ} (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ C * n)
    (h : ODomMat μ (U := fun _ => Unit) (I := fun n => Fin (p n)) (fun n _ ω => cx (K n ω))
      (fun n _ _ => ζ n)) :
    SDom μ (U := fun n => {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1})
      (fun n W ω => |(p n : ℝ)⁻¹ * Matrix.trace (K n ω * W.1)|) (fun n _ _ => ζ n) := by
  unfold ODomMat at h
  have h2 := SDom.comp (U' := fun n =>
    {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1} × Fin (p n)) h
    fun n u => ((), Pi.single u.2 1, u.1.1 *ᵥ Pi.single u.2 1)
  have h3 : SDom μ (U := fun n => {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1} × Fin (p n))
      (fun n u ω => |(K n ω * u.1.1) u.2 u.2|) (fun n _ _ => ζ n) := by
    refine (h2.mono_left fun n u ω => le_of_eq ?_).mono_right fun n u ω => ?_
    · have e : (fun a => ((Pi.single u.2 (1 : ℝ) : Fin (p n) → ℝ) a : ℂ)) ⬝ᵥ (cx (K n ω) *ᵥ
          fun a => ((u.1.1 *ᵥ Pi.single u.2 1) a : ℂ)) = (((K n ω * u.1.1) u.2 u.2 : ℝ) : ℂ) := by
        have e1 : (fun a => ((Pi.single u.2 (1 : ℝ) : Fin (p n) → ℝ) a : ℂ)) =
            Pi.single u.2 1 := by
          ext a; by_cases ha : a = u.2
          · subst ha; simp
          · simp [ha]
        rw [e1, single_one_dotProduct, Matrix.mulVec_single_one]
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [e, Complex.norm_real, Real.norm_eq_abs]
    · have e1 : √(∑ a, (Pi.single u.2 (1 : ℝ) : Fin (p n) → ℝ) a ^ 2) = 1 := by
        rw [Finset.sum_eq_single u.2 (fun b _ hb => by simp [hb]) (by simp)]; simp
      have e2 := sqrt_mulVec_le u.1.1 (Pi.single u.2 1)
      rw [e1, mul_one] at e2
      rw [e1, one_mul]
      exact mul_le_of_le_one_right (hζ n) (e2.trans u.1.2)
  have hcard : ∀ᶠ n : ℕ in atTop, (Fintype.card (Fin (p n)) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    filter_upwards [hp, eventually_le_rpow C one_pos, eventually_natCast_pos] with n h4 h5 h0
    rw [Real.rpow_one] at h5
    rw [Fintype.card_fin, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith
  have h4 := (SDom.sum (V := fun n => Fin (p n))
    (ξ := fun n (W : {W : Matrix (Fin (p n)) (Fin (p n)) ℝ // ‖cx W‖ ≤ 1}) i ω =>
      |(K n ω * W.1) i i|) (ζ := fun n _ _ _ => ζ n) 2 hcard h3).scale (fun n => (p n : ℝ)⁻¹)
    fun n => by positivity
  refine (h4.mono_left fun n W ω => ?_).mono_right fun n W ω => ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p n : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (hζ n) (inv_mul_le_one_of_le₀ le_rfl (Nat.cast_nonneg _))

/-- A stochastic bound for the normalized trace of `G(0) - M(0)` gives the same scale
for `p⁻¹ Tr[(Q_V - Q̄_V)Σ]`, assuming a positive lower aspect ratio bound. -/
theorem ridge_trace_Sigma_of_reduced (hR : ∀ n, IsRoot (Sg n) (Sh n)) (h00 : 0 < τ₀)
    (hy1 : ∀ n : ℕ, 1 ≤ n → τ₀ ≤ (p n : ℝ) / n) {ζ : ℕ → ℝ} (hζ : ∀ n, 0 ≤ ζ n)
    (h : SDom μ (U := fun _ => Unit) (fun n _ ω =>
      ‖ninv (Fin n) * Matrix.trace (Gres (ridgeB (Sh n) (V n)) (A n) 0 (Z n ω) -
        MExt (ridgeB (Sh n) (V n)) (A n) 0)‖) (fun n _ _ => ζ n)) :
    SDom μ (U := fun _ => Unit) (fun n _ ω => |(p n : ℝ)⁻¹ * Matrix.trace
      ((ridgeQ (Sh n) (V n) (A n) (Z n ω) -
        ridgeQbar (Sg n) (V n) (ridgeQ0 (ridgeB (Sh n) (V n)) (A n))) * Sg n)|)
      (fun n _ _ => ζ n) := by
  refine SDom.of_const_mul τ₀⁻¹ (fun n _ _ => hζ n) ?_
  intro ε hε D hD
  filter_upwards [h.scale (fun _ => τ₀⁻¹) (fun _ => by positivity) ε hε D hD,
    eventually_ge_atTop 1] with n h1 hn u
  refine (measureReal_mono fun ω hω => ?_).trans (h1 u)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p n := by
    have := h00.trans_le (hy1 n hn)
    rcases (Nat.cast_nonneg (α := ℝ) (p n)).eq_or_lt with h' | h'
    · rw [← h', zero_div] at this; exact absurd this (lt_irrefl _)
    · exact h'
  simp only [mem_ofPred_eq] at hω ⊢
  refine hω.trans_le ?_
  rw [← trace_ridgeQ_sub (hR n), norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hp0), ← mul_assoc, ninv, norm_inv, Fintype.card_fin,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [← mul_inv]
  refine inv_anti₀ (by positivity) ?_
  have := hy1 n hn
  rwa [le_div_iff₀ hn0] at this

end Red
end AnisotropicLocalLaws
