import AnisotropicLocalLaws.BoundedSupport.Bootstrap
import AnisotropicLocalLaws.Fluctuation.Anisotropic

/-! # Improving resolvent errors through scalar stability

`Model.residual_whp` bounds scalar residuals from polynomially small resolvent errors.
`Model.ups_term` controls the forcing between vectors in the Euclidean unit ball.
`Model.self_improving` improves the scalar and bilinear resolvent errors using stability.
-/


open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Scalars
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The difference between the linearized resolvent and its deterministic equivalent. -/
noncomputable def JmP (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (n : ℕ) (u : U n) (ω : Ω n) :
    Matrix (Ix p n) (Ix p n) ℂ :=
  Jmat (B n) (A n) (z n u) (Z n ω) - Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))

theorem entry_single {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℂ) (a : I) :
    (fun b => (((Pi.single a (1 : ℝ) : I → ℝ) b : ℝ) : ℂ)) ⬝ᵥ M.mulVec (fun b => (((Pi.single a (1 : ℝ) : I → ℝ) b : ℝ) : ℂ))
      = M a a := by
  have e : (fun b => (((Pi.single a (1 : ℝ) : I → ℝ) b : ℝ) : ℂ)) = Pi.single a (1 : ℂ) := by
    ext b; by_cases h : b = a
    · subst h; simp
    · simp [h]
  rw [e, Matrix.mulVec_single_one, single_one_dotProduct]
  rfl

theorem norm_single_sq {I : Type*} [Fintype I] [DecidableEq I] (a : I) :
    √(∑ b, ((Pi.single a (1 : ℝ) : I → ℝ) b) ^ 2) = 1 := by
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **The diagonal entries:** `|(J - Π)_{aa}| ≺ φ`, uniformly in `a` and the spectral
parameter. -/
theorem Model.diag_dom (H : Model μ p B A Z z φ K) :
    SDom μ (U := fun n => U n × Ix p n) (fun n v ω => ‖JmP B A z Z n v.1 ω v.2 v.2‖)
      (fun n v _ => φ n v.1) := by
  have h := H.close.comp (U' := fun n => U n × Ix p n)
    (fun n v => (v.1, Pi.single v.2 (1 : ℝ), Pi.single v.2 (1 : ℝ)))
  refine (h.mono_left fun n v ω => le_of_eq ?_).mono_right fun n v ω => le_of_eq ?_
  · simp only
    rw [entry_single]
    rfl
  · simp only
    rw [norm_single_sq, mul_one, mul_one]

/-- A normalized trace over a block with at most `n^C` labels: `c Σ_v |(J - Π)_{vv}| ≺ c |V| φ`. -/
theorem Model.blk_dom (H : Model μ p B A Z z φ K) {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (lab : ∀ n, V n → Ix p n) {C : ℝ}
    (hV : ∀ᶠ n : ℕ in atTop, (Fintype.card (V n) : ℝ) ≤ (n : ℝ) ^ C)
    (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    SDom μ (fun n u ω => c n * ∑ v, ‖JmP B A z Z n u ω (lab n v) (lab n v)‖)
      (fun n u _ => c n * ((Fintype.card (V n) : ℝ) * φ n u)) := by
  have h1 := H.diag_dom.comp (U' := fun n => U n × V n) (fun n w => (w.1, lab n w.2))
  have h2 := SDom.sum (μ := μ) (U := U) (V := V)
    (ξ := fun n u v ω => ‖JmP B A z Z n u ω (lab n v) (lab n v)‖)
    (ζ := fun n u _ _ => φ n u) C hV h1
  have h3 := h2.det_mul (fun n _ => c n) (fun n _ => hc n)
  refine h3.mono_right fun n u ω => le_of_eq ?_
  simp [Finset.sum_const, nsmul_eq_mul]

theorem norm_ninv_trace_sub_le {I J : Type*} [Fintype I] [Fintype J] (M : Matrix I I ℂ) :
    ‖ninv J * Matrix.trace M‖ ≤ (Fintype.card J : ℝ)⁻¹ * ∑ i, ‖M i i‖ := by
  rw [norm_mul, ninv, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `m_n - m = n⁻¹ Tr (J - Π)_{[11]}`. -/
theorem mn_sub_eq (H : Model μ p B A Z z φ K) (n : ℕ) (u : U n) (ω : Ω n) :
    mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u) =
      ninv (Fin n) * Matrix.trace (blk11 (JmP B A z Z n u ω)) := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  have hs := mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n u)
  conv_lhs => rw [hs.2]
  rw [mn, JmP, show blk11 (Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) =
      blk11 (Jmat (B n) (A n) (z n u) (Z n ω)) -
      blk11 (Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) from rfl, Matrix.trace_sub, mul_sub]
  rfl

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `q_n - φ(m) = -n⁻¹ Tr (J - Π)_{[22]}`. -/
theorem qn_sub_eq (n : ℕ) (u : U n) (ω : Ω n) :
    qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u)) =
      -(ninv (Fin n) * Matrix.trace (blk22 (JmP B A z Z n u ω))) := by
  have e : blk22 (Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) =
      -(cx (A n) * Rof (A n) (mdet (B n) (A n) (z n u))) := rfl
  rw [qn, JmP, show blk22 (Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) =
      blk22 (Jmat (B n) (A n) (z n u) (Z n ω)) -
      blk22 (Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) from rfl, Matrix.trace_sub, mul_sub, phi, e, Matrix.trace_neg]
  ring

/-- The averaged resolvent error is stochastically dominated by the initial profile. -/
theorem Model.mn_dom (H : Model μ p B A Z z φ K) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => φ n u) := by
  have hV : ∀ᶠ n : ℕ in atTop, (Fintype.card (Fin (p n)) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
    filter_upwards [eventually_le_rpow K one_pos, eventually_one_le_natCast] with n hK hn
    rw [Fintype.card_fin, Real.rpow_one] at *
    have e : (n : ℝ) ^ (2 : ℝ) = n * n := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [e]
    have := H.aspect n
    nlinarith
  have h := H.blk_dom (V := fun n => Fin (p n)) (fun n (i : Fin (p n)) => (lab1 i : Ix p n)) hV
    (fun n => ((n : ℝ))⁻¹) (fun n => by positivity)
  refine SDom.of_const_mul K (fun n u _ => H.phi_nonneg n u) ?_
  refine (h.mono_left fun n u ω => ?_).mono_right fun n u ω => ?_
  · rw [mn_sub_eq H n u ω]
    refine (norm_ninv_trace_sub_le _).trans (le_of_eq ?_)
    simp [Fintype.card_fin]
  · simp only [Fintype.card_fin]
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h0 | h0
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (H.phi_nonneg n u)
      rw [inv_mul_le_iff₀ h0]; linarith [H.aspect n]
    · rw [← h0]; simp [mul_nonneg (by linarith [H.one_le] : (0:ℝ) ≤ K) (H.phi_nonneg n u)]

/-- The auxiliary scalar error is stochastically dominated by the initial profile. -/
theorem Model.qn_dom (H : Model μ p B A Z z φ K) :
    SDom μ (fun n u ω => ‖qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u))‖)
      (fun n u _ => φ n u) := by
  have hV : ∀ᶠ n : ℕ in atTop, (Fintype.card (Fin n) : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
    Eventually.of_forall fun n => by rw [Fintype.card_fin, Real.rpow_one]
  have h := H.blk_dom (V := fun n => Fin n) (fun n (i : Fin n) => (lab2 i : Ix p n)) hV
    (fun n => ((n : ℝ))⁻¹) (fun n => by positivity)
  refine (h.mono_left fun n u ω => ?_).mono_right fun n u ω => ?_
  · rw [qn_sub_eq n u ω, norm_neg]
    refine (norm_ninv_trace_sub_le _).trans (le_of_eq ?_)
    simp [Fintype.card_fin]
  · simp only [Fintype.card_fin]
    rcases (Nat.cast_nonneg n : (0 : ℝ) ≤ n).lt_or_eq with h0 | h0
    · rw [← mul_assoc, inv_mul_cancel₀ h0.ne', one_mul]
    · rw [← h0]; simp [H.phi_nonneg n u]

/-! ### Perturbed inverse bounds from scalar errors -/

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- An auxiliary scalar error at most `1/(2*K)` bounds the perturbed physical inverse by `2*K`. -/
theorem Model.MtT_le (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (h : ‖qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u))‖ ≤ 1 / (2 * K)) :
    ‖MtT B A z Z n u ω‖ ≤ 2 * K := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  have hs := mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n u)
  set m := mdet (B n) (A n) (z n u)
  set q := qn (B n) (A n) (z n u) (Z n ω)
  have hX : IsUnit (cx (B n) + (phi (A n) m - z n u) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)) :=
    isUnit_shift (H.symm_B n) (im_sub_phi_pos (H.symm_A n) (H.im_z n u) hs.1)
  have hE : ‖(q - phi (A n) m) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ)‖ ≤ 1 / (2 * K) := by
    refine (norm_smul_le _ _).trans ?_
    rw [norm_one, mul_one]; exact h
  have hK : 0 < K := by linarith [H.one_le]
  obtain ⟨-, hb, -⟩ := inv_perturb hX hK (H.norm_M n u) hE
  have e : cx (B n) + (phi (A n) m - z n u) • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ) +
      (q - phi (A n) m) • 1 = cx (B n) + (q - z n u) • 1 := by
    rw [add_assoc, ← add_smul]; congr 2; ring
  rw [e] at hb
  exact hb

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- If the averaged error times `K` is at most `1/(2*K)`, the perturbed auxiliary
inverse has norm at most `2*K`. -/
theorem Model.RtT_le (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (h : ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ * K ≤ 1 / (2 * K)) :
    ‖RtT B A z Z n u ω‖ ≤ 2 * K := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  have hs := mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n u)
  set m := mdet (B n) (A n) (z n u)
  set x := mn (B n) (A n) (z n u) (Z n ω)
  have hX : IsUnit (1 + m • cx (A n)) := isUnit_one_add_smul (H.symm_A n) hs.1
  have hE : ‖(x - m) • cx (A n)‖ ≤ 1 / (2 * K) := by
    refine (norm_smul_le _ _).trans (le_trans ?_ h)
    exact mul_le_mul_of_nonneg_left (H.norm_A n) (norm_nonneg _)
  have hK : 0 < K := by linarith [H.one_le]
  obtain ⟨-, hb, -⟩ := inv_perturb hX hK (H.norm_R n u) hE
  have e : 1 + m • cx (A n) + (x - m) • cx (A n) = 1 + x • cx (A n) := by
    rw [add_assoc, ← add_smul]; congr 2; ring
  rw [e] at hb
  exact hb

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- If `K*‖x - m‖ ≤ 1/(2*K)`, then the auxiliary scalar map changes by at most
`2*K^4*‖x - m‖`. -/
theorem Model.phi_lip (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) {x : ℂ}
    (h : ‖x - mdet (B n) (A n) (z n u)‖ * K ≤ 1 / (2 * K)) :
    ‖phi (A n) x - phi (A n) (mdet (B n) (A n) (z n u))‖ ≤
      2 * K ^ 4 * ‖x - mdet (B n) (A n) (z n u)‖ := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  have hs := mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n u)
  set m := mdet (B n) (A n) (z n u)
  have hK : 0 < K := by linarith [H.one_le]
  have hX : IsUnit (1 + m • cx (A n)) := isUnit_one_add_smul (H.symm_A n) hs.1
  have hEn : ‖(x - m) • cx (A n)‖ ≤ ‖x - m‖ * K :=
    (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (H.norm_A n) (norm_nonneg _))
  obtain ⟨-, -, hd⟩ := inv_perturb hX hK (H.norm_R n u) (hEn.trans h)
  have e : 1 + m • cx (A n) + (x - m) • cx (A n) = 1 + x • cx (A n) := by
    rw [add_assoc, ← add_smul]; congr 2; ring
  rw [e] at hd
  have hD : ‖Rof (A n) x - Rof (A n) m‖ ≤ 2 * K ^ 3 * ‖x - m‖ := by
    refine hd.trans ?_
    have : 2 * K ^ 2 * ‖(x - m) • cx (A n)‖ ≤ 2 * K ^ 2 * (‖x - m‖ * K) :=
      mul_le_mul_of_nonneg_left hEn (by positivity)
    nlinarith
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast H.pos n u
  have e2 : phi (A n) x - phi (A n) m =
      ninv (Fin n) * Matrix.trace (cx (A n) * (Rof (A n) x - Rof (A n) m)) := by
    rw [phi, phi, mul_sub, Matrix.trace_sub, mul_sub]
  rw [e2, norm_mul, ninv, norm_inv, Complex.norm_natCast, Fintype.card_fin]
  have hn0 : (0 : ℝ) < n := by linarith
  calc (n : ℝ)⁻¹ * ‖Matrix.trace (cx (A n) * (Rof (A n) x - Rof (A n) m))‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * ‖cx (A n) * (Rof (A n) x - Rof (A n) m)‖) := by
        gcongr
        simpa using norm_trace_le (cx (A n) * (Rof (A n) x - Rof (A n) m))
    _ = ‖cx (A n) * (Rof (A n) x - Rof (A n) m)‖ := by field_simp
    _ ≤ K * (2 * K ^ 3 * ‖x - m‖) :=
        (norm_mul_le _ _).trans (mul_le_mul (H.norm_A n) hD (norm_nonneg _) hK.le)
    _ = 2 * K ^ 4 * ‖x - m‖ := by ring

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `|q_n - q| ≤ |φ(m_n) - q_n| + 2K⁴ |m_n - m|` where `|m_n - m| ≤ 1/(2K²)`. -/
theorem Model.qn_le (H : Model μ p B A Z z φ K) {n : ℕ} (u : U n) (ω : Ω n)
    (h : ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ ≤ 1 / (2 * K ^ 2)) :
    ‖qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u))‖ ≤
      ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖ +
        2 * K ^ 4 * ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ := by
  have hK : 0 < K := by linarith [H.one_le]
  have h' : ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ * K ≤ 1 / (2 * K) := by
    calc _ ≤ 1 / (2 * K ^ 2) * K := mul_le_mul_of_nonneg_right h hK.le
      _ = 1 / (2 * K) := by field_simp
  have hl := H.phi_lip u h'
  set x := mn (B n) (A n) (z n u) (Z n ω)
  set q := qn (B n) (A n) (z n u) (Z n ω)
  set m := mdet (B n) (A n) (z n u)
  calc ‖q - phi (A n) m‖ = ‖-(phi (A n) x - q) + (phi (A n) x - phi (A n) m)‖ := by ring_nf
    _ ≤ ‖phi (A n) x - q‖ + ‖phi (A n) x - phi (A n) m‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ ‖phi (A n) x - q‖ + 2 * K ^ 4 * ‖x - m‖ := by gcongr

/-! ### Stochastic residual bounds -/

/-- Polynomially small anisotropic control gives stochastic domination of the sum
of the scalar equation and auxiliary scalar residuals by the squared improved profile. -/
theorem Model.residual_whp {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hφs : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ (-c₁)) :
    SDom μ (fun n u ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2) := by
  have hK : 1 ≤ K := H.one_le
  have hK0 : 0 < K := by linarith
  have hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [hφs, eventually_one_le_natCast] with n h hn u
    exact (h u).trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have hR := H.residual_bounds E hρ hs hη1 hδ₀ hδ hCm hη hm hχ hφ (K' := 2 * K) (by linarith)
  have h2 := H.mn_dom.add H.qn_dom
  set a : ℝ := 1 / (2 * K * K) with ha
  have ha0 : 0 < a := by positivity
  have hψ : ∀ᶠ n : ℕ in atTop, ∀ u (_ : Ω n), (n : ℝ) ^ (c₁ / 2) * (φ n u + φ n u) ≤ a := by
    filter_upwards [hφs, eventually_le_rpow (2 / a) (half_pos hc₁), eventually_natCast_pos]
      with n h hA h0 u _
    have hp : 0 < (n : ℝ) ^ (c₁ / 2) := Real.rpow_pos_of_pos h0 _
    have e : (n : ℝ) ^ (c₁ / 2) * (n : ℝ) ^ (-c₁) = ((n : ℝ) ^ (c₁ / 2))⁻¹ := by
      rw [← Real.rpow_add h0, ← Real.rpow_neg h0.le]; congr 1; ring
    have h3 : (n : ℝ) ^ (c₁ / 2) * (φ n u + φ n u) ≤ 2 * ((n : ℝ) ^ (c₁ / 2))⁻¹ := by
      rw [← e]; nlinarith [h u, H.phi_nonneg n u]
    refine h3.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hp]
    rw [div_le_iff₀ ha0] at hA
    linarith
  refine SDom.of_le_off hR h2 (half_pos hc₁) hψ fun n u ω hb => ?_
  have hq : ‖qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u))‖ ≤
      1 / (2 * K) := by
    have : a ≤ 1 / (2 * K) := by
      rw [ha]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith [norm_nonneg (mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u))]
  have hmK : ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ * K ≤ 1 / (2 * K) := by
    have h0 : ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ ≤ a := by
      linarith [norm_nonneg (qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u)))]
    calc ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖ * K ≤ a * K :=
          mul_le_mul_of_nonneg_right h0 hK0.le
      _ = 1 / (2 * K) := by rw [ha]; field_simp
  have hev : ‖MtT B A z Z n u ω‖ ≤ 2 * K ∧ ‖RtT B A z Z n u ω‖ ≤ 2 * K :=
    ⟨H.MtT_le u ω hq, H.RtT_le u ω hmK⟩
  simp only [hev, and_self, ite_true, le_refl]

/-! ### Vectors in the Euclidean unit ball -/

theorem energy_inv_smul {ι : Type*} [Fintype ι] (C : ℝ) (w : ι → ℂ) :
    vectorEnergy ((C : ℂ)⁻¹ • w) = (C ^ 2)⁻¹ * vectorEnergy w := by
  simp only [vectorEnergy, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]

/-- `w/C` as a vector of the unit ball (`0` if it is not in it). -/
noncomputable def toBall {p : ℕ → ℕ} {n : ℕ} (C : ℝ) (w : Ix p n → ℂ) : Ball p n :=
  if h : vectorEnergy ((C : ℂ)⁻¹ • w) ≤ 1 then ⟨_, h⟩ else ⟨0, by simp [vectorEnergy]⟩

theorem toBall_eq {p : ℕ → ℕ} {n : ℕ} {C : ℝ} (hC : 0 < C) {w : Ix p n → ℂ}
    (hw : vectorEnergy w ≤ C ^ 2) : (C : ℂ) • (toBall C w).1 = w := by
  have h : vectorEnergy ((C : ℂ)⁻¹ • w) ≤ 1 := by
    rw [energy_inv_smul, inv_mul_le_iff₀ (by positivity), mul_one]; exact hw
  simp only [toBall, h, ↓reduceDIte]
  rw [smul_inv_smul₀ (by exact_mod_cast hC.ne')]

/-- `x Π` has energy at most `K_Π²` for `x` in the unit ball. -/
theorem energy_vecMul_ball {ι : Type*} [Fintype ι] [DecidableEq ι] (F : Matrix ι ι ℂ) {C : ℝ}
    (hC : 0 ≤ C) (hF : ‖F‖ ≤ C) {x : ι → ℂ} (hx : vectorEnergy x ≤ 1) :
    vectorEnergy (x ᵥ* F) ≤ C ^ 2 :=
  (vectorEnergy_vecMul_le F x hC hF).trans (mul_le_of_le_one_right (sq_nonneg _) hx)

end Scalars

section Vectors
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ}

/-- The deterministic equivalent evaluated at the deterministic scalar solution. -/
noncomputable abbrev PiM (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ) (n : ℕ) (u : U n) :
    Matrix (Ix p n) (Ix p n) ℂ :=
  Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))

/-- The deterministic equivalent times the forcing has bilinear size dominated by
the improved profile, uniformly over the complex Euclidean unit ball. -/
theorem Model.ups_term {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Ux U p n) ω => ‖v.2.1.1 ⬝ᵥ
        ((PiM B A z n v.1 * Ups (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun n v _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1) := by
  have S := H.standing (μ := μ)
  set KP : ℝ := 40 * K ^ 11
  have hKP : 0 < KP := by have := H.one_le; positivity
  have hU := H.aniso_Ups E hρ hs hη1
  have h1 := hU.comp (U' := Ux U p) (fun n v => (v.1, toBall KP (v.2.1.1 ᵥ* PiM B A z n v.1), v.2.2))
  have h2 := h1.det_mul (fun _ _ => KP) (fun _ _ => hKP.le)
  refine SDom.of_const_mul KP (fun n v _ => PhiT_nonneg z _ φ χ n v.1 (H.phi_nonneg n v.1)
    (E.χ_nonneg n)) (h2.mono_left fun n v ω => le_of_eq ?_)
  have hw := energy_vecMul_ball (PiM B A z n v.1) hKP.le (S.norm_Pi n v.1) v.2.1.2
  have e := toBall_eq hKP hw
  simp only [UpsU]
  conv_lhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← e]
  rw [smul_dotProduct, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hKP.le]

/-- A projected product of the deterministic equivalent and resolvent has bounded
bilinear stochastic size on the unit ball when the initial profile is at most one. -/
theorem Model.j_term (H : Model μ p B A Z z φ K) (P : ∀ n, Matrix (Ix p n) (Ix p n) ℂ)
    (hP : ∀ n, ‖P n‖ ≤ 1) (hφ1 : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ 1) :
    SDom μ (fun n (v : Ux U p n) ω => ‖v.2.1.1 ⬝ᵥ
        ((PiM B A z n v.1 * P n * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun _ _ _ => 1) := by
  have S := H.standing (μ := μ)
  set KP : ℝ := 40 * K ^ 11
  have hKP : 0 < KP := by have := H.one_le; positivity
  have hc := S.close_complex.comp (U' := Ux U p)
    (fun n v => (v.1, toBall KP (v.2.1.1 ᵥ* (PiM B A z n v.1 * P n)), v.2.2))
  have hc2 := (hc.det_mul (fun _ _ => KP) (fun _ _ => hKP.le)).mono_right_ev
    (ζ' := fun _ _ _ => KP) (by
      filter_upwards [hφ1] with n h v _
      have := h v.1
      nlinarith)
  have hd : SDom μ (U := Ux U p) (fun _ _ _ => KP * KP) (fun _ _ _ => KP * KP) :=
    SDom.refl fun _ _ _ => by positivity
  have hsum := hc2.add hd
  refine SDom.of_const_mul (KP + KP * KP) (fun _ _ _ => zero_le_one) ?_
  refine (hsum.mono_left fun n v ω => ?_).mono_right fun _ _ _ => by simp
  have hPP : ‖PiM B A z n v.1 * P n‖ ≤ KP :=
    (norm_mul_le _ _).trans (by
      have := S.norm_Pi n v.1; have := hP n; have := norm_nonneg (P n)
      nlinarith [norm_nonneg (PiM B A z n v.1)])
  have hw := energy_vecMul_ball (PiM B A z n v.1 * P n) hKP.le hPP v.2.1.2
  have e := toBall_eq hKP hw
  set b := toBall KP (v.2.1.1 ᵥ* (PiM B A z n v.1 * P n))
  set J := Jmat (B n) (A n) (z n v.1) (Z n ω)
  have hb : vectorEnergy b.1 ≤ 1 := b.2
  have e1 : v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P n * J) *ᵥ v.2.2.1) =
      (KP : ℂ) * (b.1 ⬝ᵥ ((J - PiM B A z n v.1) *ᵥ v.2.2.1)) +
        (KP : ℂ) * (b.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← e, smul_dotProduct, smul_eq_mul,
      ← mul_add, ← dotProduct_add, ← Matrix.add_mulVec, sub_add_cancel]
  have hf := norm_form_le hb v.2.2.2 (PiM B A z n v.1)
  change ‖b.1 ⬝ᵥ (PiM B A z n v.1 *ᵥ v.2.2.1)‖ ≤ 1 * ‖PiM B A z n v.1‖ at hf
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hKP.le]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hKP.le]
    refine mul_le_mul_of_nonneg_left (hf.trans ?_) hKP.le
    rw [one_mul]; exact S.norm_Pi n v.1

/-! ### Improvement through scalar stability -/

/-- Scalar stability and the residual bounds improve the averaged error to `Φ^2/(g + Φ)`,
the auxiliary scalar error to `Φ`, and the bilinear resolvent error on the unit ball to `Φ`. -/
theorem Model.self_improving {χ : ℕ → ℝ} {C4 cχ : ℝ}
    (H : Model μ p B A Z z φ K) (E : Entries μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη1 : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {τ c δ₀ Cm : ℝ} (hδ₀ : 0 < δ₀) (hδ : 4 * δ₀ < min c (τ / 2)) (hCm : 0 ≤ Cm)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hm : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ Cm)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    {c₁ : ℝ} (hc₁ : 0 < c₁) (hφs : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ (-c₁))
    {L : ∀ n, U n → Finset (U n)} {g : ∀ n, U n → ℝ} {C0 Cl : ℝ}
    (hS : GStab L (AdmS z) (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n w ω => ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖) g C0)
    (hC0 : 0 ≤ C0) (hL : ∀ᶠ n : ℕ in atTop, ∀ u, ((L n u).card : ℝ) ≤ (n : ℝ) ^ Cl)
    (hg : ∀ n u, 0 ≤ g n u) {cm : ℝ} (hcm : 0 < cm)
    (him : ∀ n u, cm * (z n u).im ≤ (mdet (B n) (A n) (z n u)).im)
    (hmono : ∀ n w w', (z n w).re = (z n w').re → (z n w).im ≤ (z n w').im →
      (mdet (B n) (A n) (z n w')).im / (z n w').im ≤ (mdet (B n) (A n) (z n w)).im / (z n w).im ∧
        φ n w' ≤ φ n w) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2 /
          (g n u + PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u)) ∧
      SDom μ (fun n u ω =>
          ‖qn (B n) (A n) (z n u) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n u))‖)
        (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u) ∧
      SDom μ (fun n (v : Ux U p n) ω => ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖)
        (fun n v _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1) := by
  set im_m : ∀ n, U n → ℝ := fun n u => (mdet (B n) (A n) (z n u)).im
  have S := H.standing (μ := μ)
  have hK : 0 < K := by linarith [H.one_le]
  have hR := H.residual_whp E hρ hs hη1 hδ₀ hδ hCm hη hm hχ hc₁ hφs
  -- The improved profile is polynomially small.
  have hχ' : ∀ᶠ n : ℕ in atTop, 0 ≤ χ n ∧ χ n ≤ (n : ℝ) ^ (-c) := by
    filter_upwards [hχ] with n h using ⟨E.χ_nonneg n, h⟩
  have hφ' : ∀ᶠ n : ℕ in atTop, ∀ u, 0 ≤ φ n u ∧ φ n u ≤ (n : ℝ) ^ δ₀ := by
    filter_upwards [hφs, eventually_one_le_natCast] with n h hn u
    exact ⟨H.phi_nonneg n u, (h u).trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))⟩
  have hΦs := Phi_le_of_domain z im_m φ χ hδ₀ hCm hη
    (fun n u => ⟨(S.im_m_pos n u).le, hm n u⟩) hχ' hφ'
  have hc₂ : 0 < min c (τ / 2) - 4 * δ₀ := by linarith
  have hAdm := adm_PhiT z im_m φ χ hcm hc₂ him H.im_z H.phi_nonneg E.χ_nonneg hmono hΦs
  have hΦ0 : ∀ n u, 0 ≤ PhiT z im_m φ χ n u :=
    fun n u => PhiT_nonneg z im_m φ χ n u (H.phi_nonneg n u) (E.χ_nonneg n)
  have hD := hR.mono_left (ξ' := fun n w ω =>
    ‖Resid (B n) (A n) (mn (B n) (A n) (z n w) (Z n ω)) (z n w)‖)
    fun n w ω => le_add_of_nonneg_right (norm_nonneg _)
  have hRq := hR.mono_left (ξ' := fun n w ω =>
    ‖phi (A n) (mn (B n) (A n) (z n w) (Z n ω)) - qn (B n) (A n) (z n w) (Z n ω)‖)
    fun n w ω => le_add_of_nonneg_left (norm_nonneg _)
  have hφ1 : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ 1 := by
    filter_upwards [hφs, eventually_one_le_natCast] with n h hn u
    exact (h u).trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith))
  have hUps := H.ups_term E hρ hs hη1
  have hJ1 := H.j_term (fun n => P1) (fun n => norm_P1_le) hφ1
  have hJ2 := H.j_term (fun n => P2) (fun n => norm_P2_le) hφ1
  have hJb := SDom.of_const_mul 2 (fun _ _ _ => zero_le_one)
    ((hJ1.add hJ2).mono_right fun _ _ _ => le_of_eq (by norm_num))
  have hE : ∀ n (v : Ux U p n) ω,
      ‖v.2.1.1 ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ v.2.2.1)‖ ≤
        ‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * Ups (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖ +
          (‖qn (B n) (A n) (z n v.1) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n v.1))‖ +
            ‖mn (B n) (A n) (z n v.1) (Z n ω) - mdet (B n) (A n) (z n v.1)‖) *
          (‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖ +
            ‖v.2.1.1 ⬝ᵥ ((PiM B A z n v.1 * P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
              v.2.2.1)‖) := by
    intro n v ω
    obtain ⟨i1, i2⟩ := H.nonempty v.1
    have hd := perturbed_dyson_iii (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω)
      (mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n v.1))
    set x := v.2.1.1
    set y := v.2.2.1
    set a := phi (A n) (mdet (B n) (A n) (z n v.1)) - qn (B n) (A n) (z n v.1) (Z n ω)
    set b := mn (B n) (A n) (z n v.1) (Z n ω) - mdet (B n) (A n) (z n v.1)
    set M1 := PiM B A z n v.1 * Ups (B n) (A n) (z n v.1) (Z n ω)
    set M2 := PiM B A z n v.1 * P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)
    set M3 := PiM B A z n v.1 * P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)
    have e : x ⬝ᵥ (JmP B A z Z n v.1 ω *ᵥ y) =
        -(x ⬝ᵥ (M1 *ᵥ y)) + a * (x ⬝ᵥ (M2 *ᵥ y)) + b * (x ⬝ᵥ (M3 *ᵥ y)) := by
      rw [JmP, hd]
      simp only [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_neg, dotProduct_smul, smul_eq_mul]
    have ha : ‖a‖ = ‖qn (B n) (A n) (z n v.1) (Z n ω) - phi (A n) (mdet (B n) (A n) (z n v.1))‖ :=
      norm_sub_rev _ _
    rw [e, ← ha]
    have h1 := norm_nonneg (x ⬝ᵥ (M2 *ᵥ y))
    have h2 := norm_nonneg (x ⬝ᵥ (M3 *ᵥ y))
    have h3 := norm_nonneg a
    have h4 := norm_nonneg b
    calc ‖-(x ⬝ᵥ (M1 *ᵥ y)) + a * (x ⬝ᵥ (M2 *ᵥ y)) + b * (x ⬝ᵥ (M3 *ᵥ y))‖
        ≤ ‖x ⬝ᵥ (M1 *ᵥ y)‖ + ‖a‖ * ‖x ⬝ᵥ (M2 *ᵥ y)‖ + ‖b‖ * ‖x ⬝ᵥ (M3 *ᵥ y)‖ := by
          refine (norm_add_le _ _).trans ?_
          refine add_le_add ((norm_add_le _ _).trans ?_) (norm_mul_le _ _)
          rw [norm_neg]; exact add_le_add le_rfl (norm_mul_le _ _)
      _ ≤ _ := by nlinarith
  exact self_improving_abstract (V := Ux U p) hS hC0 hL hg hΦ0 hAdm hD hRq
    (a := 1 / (2 * K ^ 2)) (CL := 2 * K ^ 4) (by positivity) (by positivity)
    (fun n u ω hb => H.qn_le u ω hb) hc₂ hΦs (fun n v => v.1) hE hUps hJb
    (fun n v ω => add_nonneg (norm_nonneg _) (norm_nonneg _))

end Vectors


end AnisotropicLocalLaws
