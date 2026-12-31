import AnisotropicLocalLaws.Component.LineAboveGap
import AnisotropicLocalLaws.Edge.AtomSeparation
import AnisotropicLocalLaws.Probability.NetArguments

/-! # Derivatives and vertical increments of the deterministic equivalent

`Pi_hasDerivAt` computes the derivative of Π through its block projections.
`Pi_derivative` bounds its norm using the scalar derivative of m and resolvent bounds.
`norm_Pi_vert_le` integrates this estimate along a vertical segment.
The explicit constant is `piDerC`.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- The constant for the derivative bound on Π, in terms of τ₀ and a resolvent bound b. -/
noncomputable def piDerC (τ₀ b : ℝ) : ℝ :=
  (b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2) ^ 2 * (1 + τ₀⁻¹ ^ 2 * b ^ 2)

theorem piDerC_nonneg (τ₀ b : ℝ) : 0 ≤ piDerC τ₀ b := by unfold piDerC; positivity

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {w : ℂ} {τ₀ b : ℝ}

omit [Fintype p] in
/-- `L₀(w) = L₀(0) - w P₁`. -/
theorem L0_eq_sub_smul (B : Matrix p p ℝ) (A : Matrix n n ℝ) (w : ℂ) :
    (L0 B A w : Matrix (Idx p n) (Idx p n) ℂ) = L0 B A 0 - w • P1 := by
  rw [L0, L0, originalPencil, originalPencil]
  ext (i | i | i) (j | j | j) <;> simp [P1, Matrix.smul_apply]

/-- `φ'(m) = -n⁻¹ Tr(A R A R)`. -/
noncomputable def phiDer (A : Matrix n n ℝ) (u : ℂ) : ℂ :=
  -(ninv n * Matrix.trace (cx A * Rof A u * (cx A * Rof A u)))

theorem norm_phiDer_le [Nonempty n] {u : ℂ} {a : ℝ} (ha : ‖cx A‖ ≤ a) (hb : ‖Rof A u‖ ≤ b) :
    ‖phiDer A u‖ ≤ a ^ 2 * b ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have ha0 := (norm_nonneg _).trans ha
  have h1 : ‖cx A * Rof A u‖ ≤ a * b :=
    (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ha0)
  have hb0 := (norm_nonneg _).trans hb
  rw [phiDer, norm_neg, norm_mul, ninv, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hn]
  refine (norm_trace_le _).trans (mul_le_mul_of_nonneg_left ?_ hn.le)
  calc _ ≤ (a * b) * (a * b) :=
        (norm_mul_le _ _).trans (mul_le_mul h1 h1 (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- **The derivative of `Π`**: `∂_w Π = Π (h' P₁ + m' P₂) Π` with `h' = 1 - φ'(m) m'`. -/
theorem Pi_hasDerivAt [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hw : 0 < w.im) :
    HasDerivAt (fun v => (Pimat B A v (mdet B A v) : Matrix (Idx p n) (Idx p n) ℂ))
      (Pimat B A w (mdet B A w) * ((1 - phiDer A (mdet B A w) * deriv (mdet B A) w) • P1 +
        deriv (mdet B A) w • P2) * Pimat B A w (mdet B A w)) w := by
  have hm := mdet_hasDerivAt hB hA hw
  have hφ : HasDerivAt (fun v => phi A (mdet B A v))
      (phiDer A (mdet B A w) * deriv (mdet B A) w) w :=
    (phi_hasDerivAt A (isUnit_one_add_smul hA (mdet_spec hB hA hw).1)).comp w hm
  set N : ℂ → Matrix (Idx p n) (Idx p n) ℂ :=
    fun v => L0 B A 0 - v • P1 + phi A (mdet B A v) • P1 - mdet B A v • P2 with hN
  have eN : ∀ v, N v = L0 B A v - diag3 (-phi A (mdet B A v)) (mdet B A v) := fun v => by
    rw [hN, L0_eq_sub_smul B A v, diag3_eq_proj]; module
  have hNd : HasDerivAt N (-((1 : ℂ) • P1) + (phiDer A (mdet B A w) * deriv (mdet B A) w) • P1 -
      deriv (mdet B A) w • P2) w := by
    have h1 := (hasDerivAt_id w).smul_const (P1 : Matrix (Idx p n) (Idx p n) ℂ)
    exact ((h1.const_sub (L0 B A 0)).add (hφ.smul_const P1)).sub (hm.smul_const P2)
  have hinv : ∀ v : ℂ, 0 < v.im → N v * Pimat B A v (mdet B A v) = 1 := fun v hv => by
    rw [eN]
    exact L0_sub_mul_PiOf hB hA (mdet_spec hB hA hv).1
      (im_sub_phi_pos hA hv (mdet_spec hB hA hv).1)
  have hP : ∀ v : ℂ, 0 < v.im → (N v)⁻¹ = Pimat B A v (mdet B A v) := fun v hv =>
    Matrix.inv_eq_right_inv (hinv v hv)
  have h2 := matrix_inverse_hasDerivAt hNd (IsUnit.of_mul_eq_one _ (hinv w hw))
  have hev : (fun v => (Pimat B A v (mdet B A v) : Matrix (Idx p n) (Idx p n) ℂ)) =ᶠ[𝓝 w]
      fun v => (N v)⁻¹ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw] with v hv
    exact (hP v hv).symm
  refine (h2.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hP w hw, neg_mul, neg_mul, ← neg_mul, ← mul_neg]
  congr 2
  module

/-- `‖Π‖ ≤ b + τ₀⁻¹b + τ₀⁻¹b²` if `‖A‖, p/n ≤ τ₀⁻¹` and `‖M‖, ‖R‖ ≤ b`. -/
theorem norm_Pi_le_explicit [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hw : 0 < w.im) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hM : ‖Mof B w (phi A (mdet B A w))‖ ≤ b) (hR : ‖Rof A (mdet B A w)‖ ≤ b) :
    ‖(Pimat B A w (mdet B A w) : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤
      b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2 := by
  have h0 : 0 ≤ τ₀⁻¹ := (norm_nonneg _).trans hnA
  have hb : 0 ≤ b := (norm_nonneg _).trans hM
  set m := mdet B A w
  have hm : ‖m‖ ≤ τ₀⁻¹ * b := (norm_mdet_le_M hB hA hw).trans
    (mul_le_mul hy hM (norm_nonneg _) h0)
  have hAR : ‖-(cx A * Rof A m)‖ ≤ τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2 := by
    rw [norm_neg]
    refine (Matrix.l2_opNorm_mul _ _).trans ((mul_le_mul hnA hR (norm_nonneg _) h0).trans ?_)
    linarith [mul_nonneg h0 (sq_nonneg b)]
  have hmR : ‖m • Rof A m‖ ≤ τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2 := by
    rw [norm_smul]
    refine (mul_le_mul hm hR (norm_nonneg _) (by positivity)).trans ?_
    nlinarith [mul_nonneg h0 hb]
  have hoff : ‖(Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ b := by
    have e : (Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 : Matrix (n ⊕ n) (n ⊕ n) ℂ) =
        Matrix.fromBlocks (Rof A m) 0 0 (Rof A m) * Matrix.fromBlocks 0 1 1 0 := by
      simp [Matrix.fromBlocks_multiply]
    rw [e]
    calc _ ≤ _ := Matrix.l2_opNorm_mul _ _
      _ ≤ b * 1 := mul_le_mul (blockDiagonal_norm_le _ _ b hb hR hR)
          auxiliary_swap_norm_le_one (norm_nonneg _) hb
      _ = b := mul_one b
  have e : (Matrix.fromBlocks (-(cx A * Rof A m)) (Rof A m) (Rof A m) (m • Rof A m) :
      Matrix (n ⊕ n) (n ⊕ n) ℂ) = Matrix.fromBlocks (-(cx A * Rof A m)) 0 0 (m • Rof A m) +
        Matrix.fromBlocks 0 (Rof A m) (Rof A m) 0 := by
    simp [Matrix.fromBlocks_add]
  have hlow : ‖(Matrix.fromBlocks (-(cx A * Rof A m)) (Rof A m) (Rof A m) (m • Rof A m) :
      Matrix (n ⊕ n) (n ⊕ n) ℂ)‖ ≤ b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2 := by
    rw [e]
    have h1 := blockDiagonal_norm_le (-(cx A * Rof A m)) (m • Rof A m) _ (by positivity) hAR hmR
    refine (norm_add_le _ _).trans ((add_le_add h1 hoff).trans (le_of_eq (by ring)))
  have hle : b ≤ b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2 := by
    linarith [mul_nonneg h0 hb, mul_nonneg h0 (sq_nonneg b)]
  exact blockDiagonal_norm_le _ _ _ (hb.trans hle) (hM.trans hle) hlow

/-- If `‖A‖, p/n ≤ τ₀⁻¹` and `‖M(w)‖ + ‖R(w)‖ ≤ b`, then Π is differentiable at
an upper half-plane point w, its derivative is bounded by `piDerC τ₀ b (1 + |m′(w)|)`,
and `|m′(w)| ≤ Im m(w) / Im w`. -/
theorem Pi_derivative [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (hw : 0 < w.im)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hMR : ‖Mof B w (phi A (mdet B A w))‖ + ‖Rof A (mdet B A w)‖ ≤ b) :
    DifferentiableAt ℂ
        (fun v => (Pimat B A v (mdet B A v) : Matrix (Idx p n) (Idx p n) ℂ)) w ∧
      ‖deriv (fun v => (Pimat B A v (mdet B A v) : Matrix (Idx p n) (Idx p n) ℂ)) w‖ ≤
        piDerC τ₀ b * (1 + ‖deriv (mdet B A) w‖) ∧
      ‖deriv (mdet B A) w‖ ≤ (mdet B A w).im / w.im := by
  have hd := Pi_hasDerivAt hB hA hw
  refine ⟨hd.differentiableAt, ?_, norm_deriv_mdet_le hB hA hw⟩
  rw [hd.deriv]
  have hM : ‖Mof B w (phi A (mdet B A w))‖ ≤ b := by linarith [norm_nonneg (Rof A (mdet B A w))]
  have hR : ‖Rof A (mdet B A w)‖ ≤ b := by
    linarith [norm_nonneg (Mof B w (phi A (mdet B A w)))]
  have hP := norm_Pi_le_explicit hB hA hw hnA hy hM hR
  have hφ := norm_phiDer_le (A := A) hnA hR
  set P : Matrix (Idx p n) (Idx p n) ℂ := Pimat B A w (mdet B A w)
  set m' := deriv (mdet B A) w
  set f := phiDer A (mdet B A w)
  set Q := b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2
  have hQ : 0 ≤ Q := (norm_nonneg _).trans hP
  have hD : ‖(1 - f * m') • (P1 : Matrix (Idx p n) (Idx p n) ℂ) + m' • P2‖ ≤
      (1 + τ₀⁻¹ ^ 2 * b ^ 2) * (1 + ‖m'‖) := by
    have h1 : ‖(1 - f * m') • (P1 : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤
        1 + τ₀⁻¹ ^ 2 * b ^ 2 * ‖m'‖ := by
      refine (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) norm_P1_le).trans
        ((norm_sub_le _ _).trans ?_))
      rw [norm_one, norm_mul]
      gcongr
    have h2 : ‖m' • (P2 : Matrix (Idx p n) (Idx p n) ℂ)‖ ≤ ‖m'‖ :=
      (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) norm_P2_le)
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    nlinarith [mul_nonneg (sq_nonneg τ₀⁻¹) (sq_nonneg b)]
  calc _ ≤ ‖P‖ * ‖(1 - f * m') • (P1 : Matrix (Idx p n) (Idx p n) ℂ) + m' • P2‖ * ‖P‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Q * ((1 + τ₀⁻¹ ^ 2 * b ^ 2) * (1 + ‖m'‖)) * Q := by gcongr
    _ = _ := by rw [piDerC]; ring

/-- If `‖M‖ + ‖R‖ ≤ b` and `Im m(E + is) / s ≤ q` on a positive vertical segment,
then `‖Π(E + ic) - Π(E + ia)‖ ≤ piDerC τ₀ b (1 + q) (c - a)`. -/
theorem norm_Pi_vert_le [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hy : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹) {E a c q : ℝ}
    (ha : 0 < a) (hac : a ≤ c)
    (hMR : ∀ s ∈ Icc a c, ‖Mof B ⟨E, s⟩ (phi A (mdet B A ⟨E, s⟩))‖ +
      ‖Rof A (mdet B A ⟨E, s⟩)‖ ≤ b)
    (hq : ∀ s ∈ Icc a c, (mdet B A ⟨E, s⟩).im / s ≤ q) :
    ‖(Pimat B A ⟨E, c⟩ (mdet B A ⟨E, c⟩) : Matrix (Idx p n) (Idx p n) ℂ) -
      Pimat B A ⟨E, a⟩ (mdet B A ⟨E, a⟩)‖ ≤ piDerC τ₀ b * (1 + q) * (c - a) := by
  set f : ℂ → Matrix (Idx p n) (Idx p n) ℂ := fun v => Pimat B A v (mdet B A v) with hf
  have key : ∀ s ∈ Icc a c, HasDerivWithinAt (fun s : ℝ => f ⟨E, s⟩)
      (Complex.I • deriv f ⟨E, s⟩) (Icc a c) s := fun s hs => by
    have hs0 : 0 < (⟨E, s⟩ : ℂ).im := ha.trans_le hs.1
    have h1 := (Pi_derivative hB hA hs0 hnA hy (hMR s hs)).1.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (⟨E, s⟩ : ℂ)) Complex.I s := by
      have h3 := ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).const_add (E : ℂ)
      rw [Complex.ofReal_one, one_mul] at h3
      refine h3.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      apply Complex.ext <;> simp
    exact (h1.scomp s h2).hasDerivWithinAt
  have hbd : ∀ s ∈ Icc a c, ‖Complex.I • deriv f ⟨E, s⟩‖ ≤ piDerC τ₀ b * (1 + q) := fun s hs => by
    have hs0 : 0 < (⟨E, s⟩ : ℂ).im := ha.trans_le hs.1
    obtain ⟨-, h1, h2⟩ := Pi_derivative hB hA hs0 hnA hy (hMR s hs)
    rw [norm_smul, Complex.norm_I, one_mul]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (piDerC_nonneg _ _))
    linarith [h2.trans (hq s hs)]
  have h := (convex_Icc a c).norm_image_sub_le_of_norm_hasDerivWithin_le key hbd
    (left_mem_Icc.mpr hac) (right_mem_Icc.mpr hac)
  rwa [Real.norm_of_nonneg (sub_nonneg.mpr hac)] at h

end Matrix

end AnisotropicLocalLaws
