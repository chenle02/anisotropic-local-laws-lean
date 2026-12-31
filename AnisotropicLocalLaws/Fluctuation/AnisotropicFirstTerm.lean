import AnisotropicLocalLaws.Fluctuation.FirstOrderBound

/-! # Factors in the first anisotropic cumulant term

`aU_at` and `yU_deriv` identify the coefficient and derivative at the current entry.
The energy estimates and blockwise Cauchy-Schwarz bounds control their factors.
`QAss.fo1` and `QAss.fo2` bound the ordinary and conjugated first-order majorants
at scale `(1 + φ)⁴ nrho`.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

omit [∀ n, MeasurableSpace (Ω n)] in
/-- `w_s` at the current value of the entry. -/
theorem aU_at (n : ℕ) (v : Ux U p n) (s : Sx p n) (ω : Ω n) :
    aU B A z Z n v s ω (Z n ω s.1 s.2) =
      dpair v.2.1.1 (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.2.1) s.1 s.2 := by
  simp only [aU, HAU, replaceRealEntry_original]
  exact w_eq _ _ _ _ _

/-- `∂_s Υ°_{xy}` at the current value of the entry. -/
theorem yU_deriv (S : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Ux U p n) (s : Sx p n)
    (ω : Ω n) : deriv (yU B A z Z n v s ω) (Z n ω s.1 s.2) =
      foTerm (Jmat (B n) (A n) (z n v.1) (Z n ω)) (Kmat (B n) (A n) (z n v.1) (Z n ω)) v.2.1.1
        v.2.2.1 (ninv (Fin n)) s.1 s.2 := by
  have hJ := J_symm (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω)
  have h := U_deriv_one (S.symm_B n) (S.symm_A n) (S.im_z n v.1) (Z n ω) s.1 s.2 v.2.1.1 v.2.2.1
  rw [iteratedDeriv_one] at h
  change deriv (fun t => v.2.1.1 ⬝ᵥ (Upso (B n) (A n) (z n v.1)
    (replaceRealEntry (Z n ω) s.1 s.2 t) *ᵥ v.2.2.1)) (Z n ω s.1 s.2) = _
  rw [h, E_eq _ hJ, trace_mul_single', trace_mul_single']
  rfl

variable [∀ n, IsProbabilityMeasure (μ n)]

/-! ### Energies and Cauchy-Schwarz -/

theorem QAss.eA (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (G : ∀ n, U n → MBall p n) :
    SDom μ (U := Ux U p) (fun n v ω => vectorEnergy (v.2.1.1 ᵥ* ((G n v.1).1 *
      Jmat (B n) (A n) (z n v.1) (Z n ω)))) (fun n v _ => nrho z im_m φ n v.1) :=
  (H.ward_gen (W := Ux U p) (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => G n v.1) (fun n (_ : Ux U p n) => oneB n)).mono_left fun n v ω =>
      le_of_eq (by simp only [oneB, Matrix.mul_one])

theorem QAss.eJPJ (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) (G : ∀ n, U n → MBall p n)
    (hG : ∀ n u, (G n u).1ᵀ = (G n u).1) (w : ∀ n, Ux U p n → Ball p n) :
    SDom μ (U := Ux U p) (fun n v ω => vectorEnergy ((Jmat (B n) (A n) (z n v.1) (Z n ω) *
      (G n v.1).1 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ (w n v).1))
      (fun n v _ => (K + 2) * n * nrho z im_m φ n v.1 ^ 2) := by
  have S := H.std
  refine (H.row2_dom (W := Ux U p) (fun n (v : Ux U p n) => v.1) w
    (fun n (_ : Ux U p n) => oneB n) (fun n (v : Ux U p n) => G n v.1)
    (fun n (_ : Ux U p n) => oneB n)).mono_left fun n v ω => le_of_eq ?_
  rw [← Matrix.vecMul_transpose, symm_JPJ _ (J_symm (S.symm_B n) (S.symm_A n) (S.im_z n v.1)
    (Z n ω)) _ (hG n v.1)]
  simp only [oneB, Matrix.one_mul, Matrix.mul_one]

theorem cs1_dom {f g : ∀ n, Ux U p n → Ω n → Ix p n → ℂ} {a b : ∀ n, Ux U p n → ℝ}
    (hf : SDom μ (fun n v ω => vectorEnergy (f n v ω)) (fun n v _ => a n v))
    (hg : SDom μ (fun n v ω => vectorEnergy (g n v ω)) (fun n v _ => b n v)) :
    SDom μ (fun n v ω => ‖S1 (f n v ω) (g n v ω)‖) (fun n v _ => √(a n v) * √(b n v)) :=
  (SDom.mul (fun _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ => Real.sqrt_nonneg _)
    (hf.sqrt fun _ _ _ => vectorEnergy_nonneg _) (hg.sqrt fun _ _ _ => vectorEnergy_nonneg _)).mono_left
      fun _ _ _ => norm_S1_le _ _

theorem cs2_dom {f g : ∀ n, Ux U p n → Ω n → Ix p n → ℂ} {a b : ∀ n, Ux U p n → ℝ}
    (hf : SDom μ (fun n v ω => vectorEnergy (f n v ω)) (fun n v _ => a n v))
    (hg : SDom μ (fun n v ω => vectorEnergy (g n v ω)) (fun n v _ => b n v)) :
    SDom μ (fun n v ω => ‖S2 (f n v ω) (g n v ω)‖) (fun n v _ => √(a n v) * √(b n v)) :=
  (SDom.mul (fun _ _ _ => Real.sqrt_nonneg _) (fun _ _ _ => Real.sqrt_nonneg _)
    (hf.sqrt fun _ _ _ => vectorEnergy_nonneg _) (hg.sqrt fun _ _ _ => vectorEnergy_nonneg _)).mono_left
      fun _ _ _ => norm_S2_le _ _

theorem star_energy_dom {f : ∀ n, Ux U p n → Ω n → Ix p n → ℂ} {a : ∀ n, Ux U p n → ℝ}
    (hf : SDom μ (fun n v ω => vectorEnergy (f n v ω)) (fun n v _ => a n v)) :
    SDom μ (fun n v ω => vectorEnergy (star (f n v ω))) (fun n v _ => a n v) :=
  hf.mono_left fun _ _ _ => le_of_eq (energy_star' _)

/-! ### Comparison scales -/

theorem QAss.toW (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {ξ : ∀ n, Ux U p n → Ω n → ℝ}
    (h : SDom μ ξ (fun n v _ => √(nrho z im_m φ n v.1) * √(nrho z im_m φ n v.1))) :
    SDom μ ξ (fun n v _ => foW z im_m φ n v) :=
  h.mono_right fun n v ω => by
    rw [Real.mul_self_sqrt (H.std.nrho_pos n v.1).le, foW]
    exact le_mul_of_one_le_left (H.std.nrho_pos n v.1).le
      (one_le_pow₀ (by linarith [H.std.phi_nonneg n v.1]))

theorem QAss.toWK (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {ξ : ∀ n, Ux U p n → Ω n → ℝ}
    (h : SDom μ ξ (fun n v _ => √(nrho z im_m φ n v.1) *
      √((1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1))) :
    SDom μ ξ (fun n v _ => foW z im_m φ n v) :=
  h.mono_right fun n v ω => by
    have h0 := (H.std.nrho_pos n v.1).le
    have h1 : 1 ≤ 1 + φ n v.1 := by linarith [H.std.phi_nonneg n v.1]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), foW]
    calc √(nrho z im_m φ n v.1) * ((1 + φ n v.1) * √(nrho z im_m φ n v.1))
        = (1 + φ n v.1) * nrho z im_m φ n v.1 := by
          rw [mul_left_comm, Real.mul_self_sqrt h0]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) h0

theorem QAss.toB (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {ξ : ∀ n, Ux U p n → Ω n → ℝ}
    (h : SDom μ ξ (fun n v _ => √(nrho z im_m φ n v.1) *
      √((K + 2) * n * nrho z im_m φ n v.1 ^ 2))) :
    SDom μ ξ (fun n v _ => foB z im_m φ K n v) :=
  h.mono_right fun n v ω => le_of_eq (by
    have h0 := (H.std.nrho_pos n v.1).le
    have hK : 0 ≤ K + 2 := by linarith [H.std.one_le]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hK, Real.sqrt_sq h0, foB]
    ring)

theorem QAss.toS (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {ξ : ∀ n, Ux U p n → Ω n → ℝ}
    (h : SDom μ ξ (fun n v _ => 1 + φ n v.1)) : SDom μ ξ (fun n v _ => foS φ n v) :=
  h.mono_right fun n v ω => by
    have h1 : 1 ≤ 1 + φ n v.1 := by linarith [H.std.phi_nonneg n v.1]
    rw [foS]; nlinarith

theorem QAss.toWn (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) {ξ : ∀ n, Ux U p n → Ω n → ℝ}
    (h : SDom μ ξ (fun n v _ => nrho z im_m φ n v.1)) : SDom μ ξ (fun n v _ => foW z im_m φ n v) :=
  h.mono_right fun n v ω => by
    rw [foW]
    exact le_mul_of_one_le_left (H.std.nrho_pos n v.1).le
      (one_le_pow₀ (by linarith [H.std.phi_nonneg n v.1]))

/-! ### Ordinary and conjugated first-order factors -/

/-- The first-order sum, by factors. -/
theorem QAss.fo1 (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω =>
      let x := v.2.1.1
      let J := Jmat (B n) (A n) (z n v.1) (Z n ω)
      let Y := YU B A Z z n v ω
      let k := KU B A Z z n v ω
      let a₁ := x ᵥ* (P1 * J)
      let c₂ := (J * P2 * J) *ᵥ v.2.2.1
      let a₂ := x ᵥ* (P2 * J)
      let c₁ := (J * P1 * J) *ᵥ v.2.2.1
      (‖S2 x k‖ * ‖S1 Y Y‖ + ‖S2 x Y‖ * ‖S1 Y k‖ + ‖S2 Y Y‖ * ‖S1 x k‖ + ‖S2 Y k‖ * ‖S1 x Y‖) +
      ‖ninv (Fin n)‖ * (2 * ‖x ⬝ᵥ ((P1 * J) *ᵥ v.2.2.1)‖ * (‖S1 Y ((J * P2 * J) *ᵥ (P2 *ᵥ x))‖ +
          ‖S2 Y ((J * P2 * J) *ᵥ (P1 *ᵥ x))‖) +
        2 * ‖x ⬝ᵥ ((P2 * J) *ᵥ v.2.2.1)‖ * (‖S1 Y ((J * P1 * J) *ᵥ (P2 *ᵥ x))‖ +
          ‖S2 Y ((J * P1 * J) *ᵥ (P1 *ᵥ x))‖) +
        (‖S2 x a₁‖ * ‖S1 Y c₂‖ + ‖S2 x c₂‖ * ‖S1 Y a₁‖ + ‖S2 Y c₂‖ * ‖S1 x a₁‖ +
          ‖S2 Y a₁‖ * ‖S1 x c₂‖) +
        (‖S2 x a₂‖ * ‖S1 Y c₁‖ + ‖S2 x c₁‖ * ‖S1 Y a₂‖ + ‖S2 Y c₁‖ * ‖S1 x a₂‖ +
          ‖S2 Y a₂‖ * ‖S1 x c₁‖)))
      (fun n v _ => (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1) := by
  have S := H.std
  have uu : ∀ n, Ux U p n → U n := fun n v => v.1
  have eY := H.EY_dom (B := B) (A := A) (Z := Z)
  have eK := H.EK_dom
  have ent := fun (F₁ F₂ : ∀ n, U n → MBall p n) => H.ent_gen (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => F₁ n v.1) (fun n (v : Ux U p n) => F₂ n v.1)
  have prd := fun (F₁ F₂ : ∀ n, U n → MBall p n) => H.prod_gen (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1) (fun n (v : Ux U p n) => v.2.2)
    (fun n (v : Ux U p n) => F₁ n v.1) (fun n (v : Ux U p n) => F₂ n v.1)
    (fun n (_ : Ux U p n) => oneB n)
  have frm := fun (G : ∀ n, U n → MBall p n) => H.form_xGJy (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1) (fun n (v : Ux U p n) => v.2.2)
    (fun n (v : Ux U p n) => G n v.1)
  have kent := fun (G : ∀ n, U n → MBall p n) => H.Kent_dom (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => Standing.mB (G n v.1) v.2.1)
  have jpj := fun (G : ∀ n, U n → MBall p n) (hG : ∀ n u, (G n u).1ᵀ = (G n u).1)
    (w : ∀ n, Ux U p n → Ball p n) => H.eJPJ (B := B) (A := A) (Z := Z) G hG w
  refine H.fo_dom (xF := fun n (v : Ux U p n) _ => v.2.1.1) (YF := fun n v ω => YU B A Z z n v ω)
    (k := fun n v ω => KU B A Z z n v ω) (Y' := fun n v ω => YU B A Z z n v ω)
    (a₁ := fun n v ω => v.2.1.1 ᵥ* (P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)))
    (c₂ := fun n v ω => (Jmat (B n) (A n) (z n v.1) (Z n ω) * P2 *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)
    (a₂ := fun n v ω => v.2.1.1 ᵥ* (P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)))
    (c₁ := fun n v ω => (Jmat (B n) (A n) (z n v.1) (Z n ω) * P1 *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)
    (G₁ := fun n v ω => Jmat (B n) (A n) (z n v.1) (Z n ω) * P1 * Jmat (B n) (A n) (z n v.1) (Z n ω))
    (G₂ := fun n v ω => Jmat (B n) (A n) (z n v.1) (Z n ω) * P2 * Jmat (B n) (A n) (z n v.1) (Z n ω))
    (e := fun n _ _ => ninv (Fin n))
    (α₁ := fun n v ω => v.2.1.1 ⬝ᵥ ((P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1))
    (α₂ := fun n v ω => v.2.1.1 ⬝ᵥ ((P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1))
    (fun n _ _ => by rw [ninv_norm, Fintype.card_fin]) ?_ (H.toW (cs1_dom eY eY)) ?_
    (H.toWK (cs1_dom eY eK)) (H.toW (cs2_dom eY eY)) ?_ (H.toWK (cs2_dom eY eK)) ?_
    (H.toS (frm fun n _ => P1B n)) (H.toS (frm fun n _ => P2B n))
    (H.toB (cs1_dom eY (jpj (fun n _ => P2B n) (fun _ _ => P2_symm) fun n v => Standing.mB (P2B n) v.2.1)))
    (H.toB (cs2_dom eY (jpj (fun n _ => P2B n) (fun _ _ => P2_symm) fun n v => Standing.mB (P1B n) v.2.1)))
    (H.toB (cs1_dom eY (jpj (fun n _ => P1B n) (fun _ _ => P1_symm) fun n v => Standing.mB (P2B n) v.2.1)))
    (H.toB (cs2_dom eY (jpj (fun n _ => P1B n) (fun _ _ => P1_symm) fun n v => Standing.mB (P1B n) v.2.1)))
    ?_ (H.toB (cs1_dom eY (jpj (fun n _ => P2B n) (fun _ _ => P2_symm) fun n v => v.2.2))) ?_
    (H.toW (cs1_dom eY (H.eA fun n _ => P1B n)))
    (H.toB (cs2_dom eY (jpj (fun n _ => P2B n) (fun _ _ => P2_symm) fun n v => v.2.2))) ?_
    (H.toW (cs2_dom eY (H.eA fun n _ => P1B n))) ?_
    ?_ (H.toB (cs1_dom eY (jpj (fun n _ => P1B n) (fun _ _ => P1_symm) fun n v => v.2.2))) ?_
    (H.toW (cs1_dom eY (H.eA fun n _ => P2B n)))
    (H.toB (cs2_dom eY (jpj (fun n _ => P1B n) (fun _ _ => P1_symm) fun n v => v.2.2))) ?_
    (H.toW (cs2_dom eY (H.eA fun n _ => P2B n))) ?_
  · exact (kent fun n _ => P2B n).mono_left fun n v ω => le_of_eq (congrArg norm (S2_row _ _ _))
  · exact H.toS ((frm fun n _ => P2B n).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S2_col _ _).trans (by rw [YU, Matrix.mulVec_mulVec]; rfl))))
  · exact (kent fun n _ => P1B n).mono_left fun n v ω => le_of_eq (congrArg norm (S1_row _ _ _))
  · exact H.toS ((frm fun n _ => P1B n).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S1_col _ _).trans (by rw [YU, Matrix.mulVec_mulVec]; rfl))))
  · exact H.toS ((ent (fun n _ => P1B n) (fun n _ => P2B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S2_row _ _ _).trans (by rw [Matrix.mulVec_mulVec]; rfl))))
  · exact H.toWn ((prd (fun n _ => P2B n) (fun n _ => P2B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S2_col _ _).trans (by
        rw [Matrix.mulVec_mulVec]; simp only [oneB, P2B, Matrix.mul_one, Matrix.mul_assoc]))))
  · exact H.toS ((ent (fun n _ => P1B n) (fun n _ => P1B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S1_row _ _ _).trans (by rw [Matrix.mulVec_mulVec]; rfl))))
  · exact H.toWn ((prd (fun n _ => P1B n) (fun n _ => P2B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S1_col _ _).trans (by
        rw [Matrix.mulVec_mulVec]; simp only [oneB, P1B, P2B, Matrix.mul_one, Matrix.mul_assoc]))))
  · exact H.toS ((ent (fun n _ => P2B n) (fun n _ => P2B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S2_row _ _ _).trans (by rw [Matrix.mulVec_mulVec]; rfl))))
  · exact H.toWn ((prd (fun n _ => P2B n) (fun n _ => P1B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S2_col _ _).trans (by
        rw [Matrix.mulVec_mulVec]; simp only [oneB, P1B, P2B, Matrix.mul_one, Matrix.mul_assoc]))))
  · exact H.toS ((ent (fun n _ => P2B n) (fun n _ => P1B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S1_row _ _ _).trans (by rw [Matrix.mulVec_mulVec]; rfl))))
  · exact H.toWn ((prd (fun n _ => P1B n) (fun n _ => P1B n)).mono_left fun n v ω =>
      le_of_eq (congrArg norm ((S1_col _ _).trans (by
        rw [Matrix.mulVec_mulVec]; simp only [oneB, P1B, Matrix.mul_one, Matrix.mul_assoc]))))

/-- The conjugate first-order sum, by factors. -/
theorem QAss.fo2 (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω =>
      let x := v.2.1.1
      let J := Jmat (B n) (A n) (z n v.1) (Z n ω)
      let Jc := J.map (starRingEnd ℂ)
      let Y := YU B A Z z n v ω
      let k := star (KU B A Z z n v ω)
      let Y' := star Y
      let a₁ := star (x ᵥ* (P1 * J))
      let c₂ := star ((J * P2 * J) *ᵥ v.2.2.1)
      let a₂ := star (x ᵥ* (P2 * J))
      let c₁ := star ((J * P1 * J) *ᵥ v.2.2.1)
      (‖S2 x k‖ * ‖S1 Y Y'‖ + ‖S2 x Y'‖ * ‖S1 Y k‖ + ‖S2 Y Y'‖ * ‖S1 x k‖ + ‖S2 Y k‖ * ‖S1 x Y'‖) +
      ‖starRingEnd ℂ (ninv (Fin n))‖ *
        (2 * ‖starRingEnd ℂ (x ⬝ᵥ ((P1 * J) *ᵥ v.2.2.1))‖ *
          (‖S1 Y ((Jc * P2 * Jc) *ᵥ (P2 *ᵥ x))‖ + ‖S2 Y ((Jc * P2 * Jc) *ᵥ (P1 *ᵥ x))‖) +
        2 * ‖starRingEnd ℂ (x ⬝ᵥ ((P2 * J) *ᵥ v.2.2.1))‖ *
          (‖S1 Y ((Jc * P1 * Jc) *ᵥ (P2 *ᵥ x))‖ + ‖S2 Y ((Jc * P1 * Jc) *ᵥ (P1 *ᵥ x))‖) +
        (‖S2 x a₁‖ * ‖S1 Y c₂‖ + ‖S2 x c₂‖ * ‖S1 Y a₁‖ + ‖S2 Y c₂‖ * ‖S1 x a₁‖ +
          ‖S2 Y a₁‖ * ‖S1 x c₂‖) +
        (‖S2 x a₂‖ * ‖S1 Y c₁‖ + ‖S2 x c₁‖ * ‖S1 Y a₂‖ + ‖S2 Y c₁‖ * ‖S1 x a₂‖ +
          ‖S2 Y a₂‖ * ‖S1 x c₁‖)))
      (fun n v _ => (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1) := by
  have S := H.std
  have eY := H.EY_dom (B := B) (A := A) (Z := Z)
  have eK := H.EK_dom
  have ent := fun (F₁ F₂ : ∀ n, U n → MBall p n) => H.ent_gen (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => Standing.conjB v.2.1)
    (fun n (v : Ux U p n) => F₁ n v.1) (fun n (v : Ux U p n) => F₂ n v.1)
  have prd := fun (F₁ F₂ : ∀ n, U n → MBall p n) => H.prod_gen (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => Standing.conjB v.2.1)
    (fun n (v : Ux U p n) => v.2.2)
    (fun n (v : Ux U p n) => F₁ n v.1) (fun n (v : Ux U p n) => F₂ n v.1)
    (fun n (_ : Ux U p n) => oneB n)
  have frm := fun (G : ∀ n, U n → MBall p n) => H.form_xGJy (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => Standing.conjB v.2.1)
    (fun n (v : Ux U p n) => v.2.2) (fun n (v : Ux U p n) => G n v.1)
  have frm0 := fun (G : ∀ n, U n → MBall p n) => H.form_xGJy (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => v.2.2) (fun n (v : Ux U p n) => G n v.1)
  have kent := fun (G : ∀ n, U n → MBall p n) => H.Kent_dom (W := Ux U p)
    (fun n (v : Ux U p n) => v.1) (fun n (v : Ux U p n) => v.2.1)
    (fun n (v : Ux U p n) => Standing.mB (G n v.1) (Standing.conjB v.2.1))
  have jpj := fun (G : ∀ n, U n → MBall p n) (hG : ∀ n u, (G n u).1ᵀ = (G n u).1)
    (w : ∀ n, Ux U p n → Ball p n) => H.eJPJ (B := B) (A := A) (Z := Z) G hG w
  -- energies of `J̄ P J̄ v`
  have jpjc : ∀ (G : ∀ n, U n → MBall p n) (hG : ∀ n u, (G n u).1ᵀ = (G n u).1)
      (hGc : ∀ n u, (G n u).1.map (starRingEnd ℂ) = (G n u).1) (w : ∀ n, Ux U p n → Ball p n),
      SDom μ (U := Ux U p) (fun n v ω => vectorEnergy (((Jmat (B n) (A n) (z n v.1) (Z n ω)).map
        (starRingEnd ℂ) * (G n v.1).1 * (Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ)) *ᵥ
          (w n v).1)) (fun n v _ => (K + 2) * n * nrho z im_m φ n v.1 ^ 2) := by
    intro G hG hGc w
    refine (jpj G hG fun n v => Standing.conjB (w n v)).mono_left fun n v ω => le_of_eq ?_
    rw [← JPJ_map_conj _ _ (hGc n v.1), map_conj_mulVec, energy_star']
    rfl
  have p1c : ∀ n (u : U n), ((P1B n : MBall p n).1).map (starRingEnd ℂ) = (P1B n : MBall p n).1 :=
    fun _ _ => P1_map_conj
  have p2c : ∀ n (u : U n), ((P2B n : MBall p n).1).map (starRingEnd ℂ) = (P2B n : MBall p n).1 :=
    fun _ _ => P2_map_conj
  refine H.fo_dom (xF := fun n (v : Ux U p n) _ => v.2.1.1) (YF := fun n v ω => YU B A Z z n v ω)
    (k := fun n v ω => star (KU B A Z z n v ω)) (Y' := fun n v ω => star (YU B A Z z n v ω))
    (a₁ := fun n v ω => star (v.2.1.1 ᵥ* (P1 * Jmat (B n) (A n) (z n v.1) (Z n ω))))
    (c₂ := fun n v ω => star ((Jmat (B n) (A n) (z n v.1) (Z n ω) * P2 *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1))
    (a₂ := fun n v ω => star (v.2.1.1 ᵥ* (P2 * Jmat (B n) (A n) (z n v.1) (Z n ω))))
    (c₁ := fun n v ω => star ((Jmat (B n) (A n) (z n v.1) (Z n ω) * P1 *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1))
    (G₁ := fun n v ω => (Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ) * P1 *
      (Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ))
    (G₂ := fun n v ω => (Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ) * P2 *
      (Jmat (B n) (A n) (z n v.1) (Z n ω)).map (starRingEnd ℂ))
    (e := fun n _ _ => starRingEnd ℂ (ninv (Fin n)))
    (α₁ := fun n v ω => starRingEnd ℂ (v.2.1.1 ⬝ᵥ ((P1 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
      v.2.2.1)))
    (α₂ := fun n v ω => starRingEnd ℂ (v.2.1.1 ⬝ᵥ ((P2 * Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ
      v.2.2.1)))
    (fun n _ _ => by rw [RCLike.norm_conj, ninv_norm, Fintype.card_fin]) ?_
    (H.toW (cs1_dom eY (star_energy_dom eY))) ?_ (H.toWK (cs1_dom eY (star_energy_dom eK)))
    (H.toW (cs2_dom eY (star_energy_dom eY))) ?_ (H.toWK (cs2_dom eY (star_energy_dom eK))) ?_
    (H.toS ((frm0 fun n _ => P1B n).mono_left fun n v ω => le_of_eq (RCLike.norm_conj _)))
    (H.toS ((frm0 fun n _ => P2B n).mono_left fun n v ω => le_of_eq (RCLike.norm_conj _)))
    (H.toB (cs1_dom eY (jpjc (fun n _ => P2B n) (fun _ _ => P2_symm) p2c
      fun n v => Standing.mB (P2B n) v.2.1)))
    (H.toB (cs2_dom eY (jpjc (fun n _ => P2B n) (fun _ _ => P2_symm) p2c
      fun n v => Standing.mB (P1B n) v.2.1)))
    (H.toB (cs1_dom eY (jpjc (fun n _ => P1B n) (fun _ _ => P1_symm) p1c
      fun n v => Standing.mB (P2B n) v.2.1)))
    (H.toB (cs2_dom eY (jpjc (fun n _ => P1B n) (fun _ _ => P1_symm) p1c
      fun n v => Standing.mB (P1B n) v.2.1)))
    ?_ (H.toB (cs1_dom eY (star_energy_dom (jpj (fun n _ => P2B n) (fun _ _ => P2_symm)
      fun n v => v.2.2)))) ?_
    (H.toW (cs1_dom eY (star_energy_dom (H.eA fun n _ => P1B n))))
    (H.toB (cs2_dom eY (star_energy_dom (jpj (fun n _ => P2B n) (fun _ _ => P2_symm)
      fun n v => v.2.2)))) ?_
    (H.toW (cs2_dom eY (star_energy_dom (H.eA fun n _ => P1B n)))) ?_
    ?_ (H.toB (cs1_dom eY (star_energy_dom (jpj (fun n _ => P1B n) (fun _ _ => P1_symm)
      fun n v => v.2.2)))) ?_
    (H.toW (cs1_dom eY (star_energy_dom (H.eA fun n _ => P2B n))))
    (H.toB (cs2_dom eY (star_energy_dom (jpj (fun n _ => P1B n) (fun _ _ => P1_symm)
      fun n v => v.2.2)))) ?_
    (H.toW (cs2_dom eY (star_energy_dom (H.eA fun n _ => P2B n)))) ?_
  · exact (kent fun n _ => P2B n).mono_left fun n v ω => le_of_eq (by
      rw [S2_star, norm_star, KU, S2_row]; rfl)
  · exact H.toS ((frm fun n _ => P2B n).mono_left fun n v ω => le_of_eq (by
      rw [S2_star, norm_star, S2_col, YU, Matrix.mulVec_mulVec]; rfl))
  · exact (kent fun n _ => P1B n).mono_left fun n v ω => le_of_eq (by
      rw [S1_star, norm_star, KU, S1_row]; rfl)
  · exact H.toS ((frm fun n _ => P1B n).mono_left fun n v ω => le_of_eq (by
      rw [S1_star, norm_star, S1_col, YU, Matrix.mulVec_mulVec]; rfl))
  · exact H.toS ((ent (fun n _ => P1B n) (fun n _ => P2B n)).mono_left fun n v ω => le_of_eq (by
      rw [S2_star, norm_star, S2_row, Matrix.mulVec_mulVec]; rfl))
  · exact H.toWn ((prd (fun n _ => P2B n) (fun n _ => P2B n)).mono_left fun n v ω => le_of_eq (by
      rw [S2_star, norm_star, S2_col, Matrix.mulVec_mulVec]
      simp only [oneB, P2B, Standing.conjB, Matrix.mul_one, Matrix.mul_assoc]))
  · exact H.toS ((ent (fun n _ => P1B n) (fun n _ => P1B n)).mono_left fun n v ω => le_of_eq (by
      rw [S1_star, norm_star, S1_row, Matrix.mulVec_mulVec]; rfl))
  · exact H.toWn ((prd (fun n _ => P1B n) (fun n _ => P2B n)).mono_left fun n v ω => le_of_eq (by
      rw [S1_star, norm_star, S1_col, Matrix.mulVec_mulVec]
      simp only [oneB, P1B, P2B, Standing.conjB, Matrix.mul_one, Matrix.mul_assoc]))
  · exact H.toS ((ent (fun n _ => P2B n) (fun n _ => P2B n)).mono_left fun n v ω => le_of_eq (by
      rw [S2_star, norm_star, S2_row, Matrix.mulVec_mulVec]; rfl))
  · exact H.toWn ((prd (fun n _ => P2B n) (fun n _ => P1B n)).mono_left fun n v ω => le_of_eq (by
      rw [S2_star, norm_star, S2_col, Matrix.mulVec_mulVec]
      simp only [oneB, P1B, P2B, Standing.conjB, Matrix.mul_one, Matrix.mul_assoc]))
  · exact H.toS ((ent (fun n _ => P2B n) (fun n _ => P1B n)).mono_left fun n v ω => le_of_eq (by
      rw [S1_star, norm_star, S1_row, Matrix.mulVec_mulVec]; rfl))
  · exact H.toWn ((prd (fun n _ => P1B n) (fun n _ => P1B n)).mono_left fun n v ω => le_of_eq (by
      rw [S1_star, norm_star, S1_col, Matrix.mulVec_mulVec]
      simp only [oneB, P1B, Standing.conjB, Matrix.mul_one, Matrix.mul_assoc]))

end Fam

end AnisotropicLocalLaws
