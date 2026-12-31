import AnisotropicLocalLaws.Dyson.ImageOffSupport

/-! # Support of the auxiliary covariance law

`auxMu` and `auxX` define the scalar parametrization for a projection weight.
`auxX_deriv_pos` gives a region of positive derivative.
`aux_support` places the deterministic support above `2 covLam τ₀ θ₀`
when the projection rank exceeds the number of orthonormal columns by at least θ₀n.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### The scalar function -/

/-- The reciprocal sum `μ(h) = ρ₁/(-h) + (1 - ρ₁)/(L - h)`. -/
noncomputable def auxMu (ρ₁ L h : ℝ) : ℝ := ρ₁ / (-h) + (1 - ρ₁) / (L - h)

/-- The auxiliary scalar map `x(h) = h + ρ₂/(1 + auxMu ρ₁ L h)`. -/
noncomputable def auxX (ρ₁ ρ₂ L h : ℝ) : ℝ := h + ρ₂ / (1 + auxMu ρ₁ L h)

section Scalar
variable {ρ₁ ρ₂ L h : ℝ}

theorem auxMu_nonneg (h0 : 0 ≤ ρ₁) (h1 : ρ₁ ≤ 1) (hL : 0 < L) (hh : h < 0) : 0 ≤ auxMu ρ₁ L h :=
  add_nonneg (div_nonneg h0 (by linarith)) (div_nonneg (by linarith) (by linarith))

theorem auxX_hasDerivAt (h0 : 0 ≤ ρ₁) (h1 : ρ₁ ≤ 1) (hL : 0 < L) (hh : h < 0) :
    HasDerivAt (auxX ρ₁ ρ₂ L) (1 - ρ₂ * (ρ₁ / h ^ 2 + (1 - ρ₁) / (L - h) ^ 2) /
      (1 + auxMu ρ₁ L h) ^ 2) h := by
  have hμ := auxMu_nonneg h0 h1 hL hh
  have e1 : HasDerivAt (fun h : ℝ => ρ₁ / (-h)) (ρ₁ / h ^ 2) h := by
    refine ((hasDerivAt_const h ρ₁).div (hasDerivAt_id h).neg (by simpa using hh.ne)).congr_deriv ?_
    simp
  have e2 : HasDerivAt (fun h : ℝ => (1 - ρ₁) / (L - h)) ((1 - ρ₁) / (L - h) ^ 2) h := by
    refine ((hasDerivAt_const h (1 - ρ₁)).div ((hasDerivAt_id h).const_sub L)
      (by simp only [id]; linarith)).congr_deriv ?_
    simp
  have e3 : HasDerivAt (fun h : ℝ => 1 + auxMu ρ₁ L h)
      (ρ₁ / h ^ 2 + (1 - ρ₁) / (L - h) ^ 2) h := (e1.add e2).const_add 1
  refine ((hasDerivAt_id h).add ((hasDerivAt_const h ρ₂).div e3 (by linarith))).congr_deriv ?_
  ring

/-- For `0 ≤ ρ₁ ≤ 1`, `ρ₁ < ρ₂` and `L² ≥ 4ρ₂`, the auxiliary derivative is positive
when `h ≤ -(ρ₂ - ρ₁)/2`. -/
theorem auxX_deriv_pos (h0 : 0 ≤ ρ₁) (h1 : ρ₁ ≤ 1) (h12 : ρ₁ < ρ₂) (hL : 0 < L)
    (hL2 : 4 * ρ₂ ≤ L ^ 2) (hh : h ≤ -((ρ₂ - ρ₁) / 2)) :
    0 < 1 - ρ₂ * (ρ₁ / h ^ 2 + (1 - ρ₁) / (L - h) ^ 2) / (1 + auxMu ρ₁ L h) ^ 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, h = -s := ⟨-h, by ring⟩
  have hs : 0 < s := by linarith
  have hμ := auxMu_nonneg h0 h1 hL (h := -s) (by linarith)
  rw [sub_pos, div_lt_one (by positivity)]
  have hρ₂ : 0 < ρ₂ := h0.trans_lt h12
  have k1 : (s + ρ₁) / s ≤ 1 + auxMu ρ₁ L (-s) := by
    have : 0 ≤ (1 - ρ₁) / (L - -s) := div_nonneg (by linarith) (by linarith)
    rw [auxMu, neg_neg, add_div, div_self hs.ne']; linarith
  have k2 : (1 - ρ₁) / (L - -s) ^ 2 ≤ 1 / L ^ 2 :=
    div_le_div₀ zero_le_one (by linarith) (by positivity) (pow_le_pow_left₀ hL.le (by linarith) 2)
  have k3 : ρ₂ * (1 / L ^ 2) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have k4 : ρ₂ * ρ₁ + s ^ 2 / 4 < (s + ρ₁) ^ 2 := by
    nlinarith [sq_nonneg (s - (ρ₂ - ρ₁) / 2), mul_nonneg h0 hs.le,
      mul_nonneg (by linarith : 0 ≤ s - (ρ₂ - ρ₁) / 2) h0, sq_pos_of_pos hs,
      mul_nonneg (by linarith : 0 ≤ s - (ρ₂ - ρ₁) / 2) hρ₂.le]
  calc ρ₂ * (ρ₁ / (-s) ^ 2 + (1 - ρ₁) / (L - -s) ^ 2)
      ≤ ρ₂ * (ρ₁ / s ^ 2) + ρ₂ * (1 / L ^ 2) := by
        rw [neg_sq, mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left k2 hρ₂.le)
    _ ≤ (ρ₂ * ρ₁ + s ^ 2 / 4) / s ^ 2 := by
        rw [add_div, mul_div_assoc]
        refine add_le_add le_rfl (k3.trans (le_of_eq ?_))
        field_simp
    _ < (s + ρ₁) ^ 2 / s ^ 2 := by gcongr
    _ = ((s + ρ₁) / s) ^ 2 := by rw [div_pow]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) k1 2

/-- For `0 ≤ ρ₁ ≤ 1`, `ρ₁ < ρ₂` and `L ≥ 2`,
`auxX ρ₁ ρ₂ L (-(ρ₂ - ρ₁)/2) ≥ (ρ₂ - ρ₁)²/(10ρ₂)`. -/
theorem auxX_lower (h0 : 0 ≤ ρ₁) (h1 : ρ₁ ≤ 1) (h12 : ρ₁ < ρ₂) (hL : 2 ≤ L) :
    (ρ₂ - ρ₁) ^ 2 / (10 * ρ₂) ≤ auxX ρ₁ ρ₂ L (-((ρ₂ - ρ₁) / 2)) := by
  set θ := ρ₂ - ρ₁ with hθ
  have hθ0 : 0 < θ := by linarith
  have hρ₂ : 0 < ρ₂ := by linarith
  have hμ := auxMu_nonneg h0 h1 (by linarith : 0 < L) (h := -(θ / 2)) (by linarith)
  have k1 : 1 + auxMu ρ₁ L (-(θ / 2)) ≤ (2 * ρ₂ - θ / 2) / θ := by
    have h3 : (1 - ρ₁) / (L - -(θ / 2)) ≤ 1 / 2 :=
      div_le_div₀ zero_le_one (by linarith) two_pos (by linarith)
    have e : ρ₁ / (- -(θ / 2)) = 2 * ρ₁ / θ := by rw [neg_neg]; field_simp
    have e2 : (2 * ρ₂ - θ / 2) / θ = 2 * ρ₁ / θ + 3 / 2 := by
      rw [show ρ₂ = ρ₁ + θ by rw [hθ]; ring]; field_simp; ring
    rw [auxMu, e, e2]
    linarith
  have hd : 0 < 2 * ρ₂ - θ / 2 := by linarith
  have k2 : ρ₂ * θ / (2 * ρ₂ - θ / 2) ≤ ρ₂ / (1 + auxMu ρ₁ L (-(θ / 2))) := by
    calc ρ₂ * θ / (2 * ρ₂ - θ / 2) = ρ₂ / ((2 * ρ₂ - θ / 2) / θ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left hρ₂.le (by linarith) k1
  have k3 : θ ^ 2 / (10 * ρ₂) ≤ -(θ / 2) + ρ₂ * θ / (2 * ρ₂ - θ / 2) := by
    have e : -(θ / 2) + ρ₂ * θ / (2 * ρ₂ - θ / 2) = θ ^ 2 / (4 * (2 * ρ₂ - θ / 2)) := by
      have h4 : ρ₂ * θ / (2 * ρ₂ - θ / 2) * (4 * (2 * ρ₂ - θ / 2)) = 4 * (ρ₂ * θ) := by
        rw [mul_left_comm, div_mul_cancel₀ _ hd.ne']
      rw [eq_div_iff (by positivity), add_mul, h4]
      ring
    rw [e]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
  exact k3.trans (add_le_add le_rfl k2)

theorem auxX_tendsto (h0 : 0 ≤ ρ₁) (h1 : ρ₁ ≤ 1) (h2 : 0 ≤ ρ₂) (hL : 0 < L) :
    Tendsto (auxX ρ₁ ρ₂ L) atBot atBot := by
  refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right atBot ρ₂ tendsto_id)
  filter_upwards [eventually_lt_atBot 0] with h hh
  have hμ := auxMu_nonneg h0 h1 hL hh
  exact add_le_add le_rfl (div_le_self h2 (by linarith))

end Scalar

/-! ### The auxiliary matrices -/

section Matrices
variable {κ p n : Type*} [Fintype κ] [Fintype p] [Fintype n] [DecidableEq κ] [DecidableEq p]
  [DecidableEq n]

/-- `B° = L (I_n - U Uᵀ)`. -/
def auxB (U : Matrix n κ ℝ) (L : ℝ) : Matrix n n ℝ := L • (1 - U * Uᵀ)

/-- `A° = y P`, `y = p/n`. -/
noncomputable def auxA (n : Type*) [Fintype n] (P : Matrix p p ℝ) : Matrix p p ℝ :=
  ((Fintype.card p : ℝ) / Fintype.card n) • P

/-- `L = 2 τ₀^{-1/2}`. -/
noncomputable def auxL (τ₀ : ℝ) : ℝ := 2 / √τ₀

/-- `λ₀ = τ₀ θ₀² / 20`. -/
noncomputable def covLam (τ₀ θ₀ : ℝ) : ℝ := τ₀ * θ₀ ^ 2 / 20

/-- The inverse of `a Q + b (I - Q)` for an idempotent `Q`. -/
theorem idem_mul_inv {Q : Matrix p p ℝ} (hQ : Q * Q = Q) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a • Q + b • (1 - Q)) * (a⁻¹ • Q + b⁻¹ • (1 - Q)) = 1 := by
  have h1 : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  have h2 : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
  have h3 : (1 - Q) * (1 - Q) = 1 - Q := by rw [mul_sub, h2, mul_one, sub_zero]
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, h1, h2, h3, hQ, smul_zero, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb,
    one_smul, add_zero, zero_add, add_sub_cancel]

/-- The trace of an idempotent real matrix is its rank. -/
theorem idem_trace_eq_rank {P : Matrix p p ℝ} (hP : P * P = P) : P.trace = P.rank := by
  have h1 : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P ∘ₗ Matrix.toLin' P = _
    rw [← Matrix.toLin'_mul, hP]
  have h2 := (LinearMap.IsIdempotentElem.isProj_range _ h1).trace
  rw [Matrix.trace_toLin'_eq] at h2
  rw [h2, Matrix.rank]
  rfl

variable {U : Matrix n κ ℝ} {P : Matrix p p ℝ}

omit [DecidableEq n] in
theorem isom_idem (hU : Uᵀ * U = 1) : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one]

omit [DecidableEq n] in
theorem isom_card_le (hU : Uᵀ * U = 1) : Fintype.card κ ≤ Fintype.card n := by
  calc Fintype.card κ = (Uᵀ * U).rank := by rw [hU, Matrix.rank_one]
    _ ≤ Uᵀ.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card n := Matrix.rank_le_card_width _

/-- For negative h, the auxiliary matrices are in the admissible domain and their scalar
map equals auxX with parameters given by the column dimension and projection rank divided by n. -/
theorem xReal_aux [Nonempty n] [Nonempty p] (hU : Uᵀ * U = 1) (hP : P * P = P) {L h : ℝ}
    (hL : 0 < L) (hh : h < 0) :
    h ∈ admD (auxB U L) (auxA n P) ∧ xReal (auxB U L) (auxA n P) h =
      auxX ((Fintype.card κ : ℝ) / Fintype.card n) ((P.rank : ℝ) / Fintype.card n) L h := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hκ : (Fintype.card κ : ℝ) ≤ Fintype.card n := by exact_mod_cast isom_card_le hU
  have hμ := auxMu_nonneg (ρ₁ := (Fintype.card κ : ℝ) / Fintype.card n) (by positivity)
    (by rwa [div_le_one hn]) hL hh
  set μ := auxMu ((Fintype.card κ : ℝ) / Fintype.card n) L h with hμd
  have hQ := isom_idem hU
  have eB : auxB U L - h • 1 = (-h) • (U * Uᵀ) + (L - h) • (1 - U * Uᵀ) := by
    rw [auxB]; module
  have iB := idem_mul_inv hQ (a := -h) (b := L - h) (by linarith) (by linarith)
  rw [← eB] at iB
  have hm : mtilde p (auxB U L) h = (Fintype.card n : ℝ) / Fintype.card p * μ := by
    rw [mtilde, Matrix.inv_eq_right_inv iB, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_sub, Matrix.trace_mul_comm U, hU, Matrix.trace_one, Matrix.trace_one, hμd, auxMu,
      smul_eq_mul, smul_eq_mul]
    have h1 : L - h ≠ 0 := by linarith
    have h2 : -h ≠ 0 := by linarith
    field_simp
  have eA : 1 + mtilde p (auxB U L) h • auxA n P = (1 + μ) • P + (1 : ℝ) • (1 - P) := by
    have : (Fintype.card n : ℝ) / Fintype.card p * μ * ((Fintype.card p : ℝ) / Fintype.card n) = μ := by
      field_simp
    rw [hm, auxA, smul_smul, this]; module
  have iA := idem_mul_inv hP (a := 1 + μ) (b := 1) (by linarith) one_ne_zero
  rw [← eA] at iA
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, ← IsUnit.neg_iff, neg_sub]
    exact IsUnit.of_mul_eq_one _ iB
  · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.of_mul_eq_one _ iA))
  · have e1 : auxA n P * ((1 + μ)⁻¹ • P + (1 : ℝ)⁻¹ • (1 - P)) =
        ((Fintype.card p : ℝ) / Fintype.card n * (1 + μ)⁻¹) • P := by
      rw [auxA, Matrix.smul_mul, mul_add, Matrix.mul_smul, Matrix.mul_smul, hP, mul_sub, mul_one, hP,
        sub_self, smul_zero, add_zero, smul_smul]
    rw [xReal, phiReal, Matrix.inv_eq_right_inv iA, e1, Matrix.trace_smul, idem_trace_eq_rank hP,
      auxX, ← hμd, smul_eq_mul]
    have h1 : 1 + μ ≠ 0 := by linarith
    field_simp

omit [Fintype n] [DecidableEq κ] in
theorem auxB_symm (U : Matrix n κ ℝ) (L : ℝ) : (auxB U L)ᵀ = auxB U L := by
  simp [auxB, Matrix.transpose_mul]

omit [DecidableEq p] [DecidableEq n] in
theorem auxA_symm (hPs : Pᵀ = P) : (auxA n P)ᵀ = auxA n P := by
  rw [auxA, Matrix.transpose_smul, hPs]

theorem auxL_sq {τ₀ : ℝ} (h0 : 0 < τ₀) : auxL τ₀ ^ 2 = 4 * τ₀⁻¹ := by
  rw [auxL, div_pow, Real.sq_sqrt h0.le]; ring

theorem two_le_auxL {τ₀ : ℝ} (h0 : 0 < τ₀) (h1 : τ₀ ≤ 1) : 2 ≤ auxL τ₀ := by
  rw [auxL, le_div_iff₀ (Real.sqrt_pos.mpr h0)]
  have := Real.sqrt_le_one.mpr h1
  linarith

/-- For orthonormal columns U and an orthogonal projection P with
`rank P - number of columns of U ≥ θ₀n`, the auxiliary support lies above `2 covLam τ₀ θ₀`
under the stated aspect ratio and parameter bounds. -/
theorem aux_support [Nonempty n] [Nonempty κ] {τ₀ θ₀ : ℝ} (h0 : 0 < τ₀) (h1 : τ₀ ≤ 1)
    (hθ : 0 < θ₀) (hy : (Fintype.card p : ℝ) ≤ τ₀⁻¹ * Fintype.card n) (hU : Uᵀ * U = 1)
    (hPs : Pᵀ = P) (hP : P * P = P)
    (hk : θ₀ * Fintype.card n ≤ (P.rank : ℝ) - Fintype.card κ) :
    (detLaw (auxB U (auxL τ₀)) (auxA n P)).support ⊆ Ici (2 * covLam τ₀ θ₀) := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hκ0 : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  have hκ : (Fintype.card κ : ℝ) ≤ Fintype.card n := by exact_mod_cast isom_card_le hU
  have hkp : (P.rank : ℝ) ≤ Fintype.card p := by exact_mod_cast Matrix.rank_le_card_width P
  have hp : Nonempty p := by
    rw [← Fintype.card_pos_iff]
    have : (0 : ℝ) < Fintype.card p := by nlinarith [mul_pos hθ hn]
    exact_mod_cast this
  set ρ₁ : ℝ := (Fintype.card κ : ℝ) / Fintype.card n with h₁
  set ρ₂ : ℝ := (P.rank : ℝ) / Fintype.card n with h₂
  have a0 : 0 ≤ ρ₁ := by positivity
  have a1 : ρ₁ ≤ 1 := by rwa [h₁, div_le_one hn]
  have a2 : θ₀ ≤ ρ₂ - ρ₁ := by rwa [h₁, h₂, ← sub_div, le_div_iff₀ hn]
  have a3 : ρ₂ ≤ τ₀⁻¹ := by rw [h₂, div_le_iff₀ hn]; exact hkp.trans hy
  have hL2 := two_le_auxL h0 h1
  have hL : 0 < auxL τ₀ := by linarith
  have hx : ∀ h < 0, xReal (auxB U (auxL τ₀)) (auxA n P) h = auxX ρ₁ ρ₂ (auxL τ₀) h := fun h hh =>
    (xReal_aux hU hP hL hh).2
  have hD : Iic (-((ρ₂ - ρ₁) / 2)) ⊆ DomPlus (auxB U (auxL τ₀)) (auxA n P) := by
    intro h hh
    have hh' : h ≤ -((ρ₂ - ρ₁) / 2) := hh
    have hneg : h < 0 := by linarith
    refine ⟨(xReal_aux hU hP hL hneg).1, ?_⟩
    have e : xReal (auxB U (auxL τ₀)) (auxA n P) =ᶠ[𝓝 h] auxX ρ₁ ρ₂ (auxL τ₀) := by
      filter_upwards [Iio_mem_nhds hneg] with t ht using hx t ht
    rw [e.deriv_eq, (auxX_hasDerivAt a0 a1 hL hneg).deriv]
    exact auxX_deriv_pos a0 a1 (by linarith) hL (by rw [auxL_sq h0]; linarith) hh'
  have hlim : Tendsto (xReal (auxB U (auxL τ₀)) (auxA n P)) atBot atBot := by
    refine (auxX_tendsto a0 a1 (by linarith : 0 ≤ ρ₂) hL).congr' ?_
    filter_upwards [eventually_lt_atBot 0] with t ht using (hx t ht).symm
  intro E hE
  by_contra hc
  rw [mem_Ici, not_le] at hc
  refine halfline_notMem_support (auxB_symm U _) (auxA_symm hPs) hD hlim ?_ hE
  rw [hx _ (by linarith)]
  refine le_trans ?_ (auxX_lower a0 a1 (by linarith) hL2)
  have hρ₂ : 0 < ρ₂ := by linarith
  refine hc.le.trans ?_
  rw [covLam, le_div_iff₀ (by positivity)]
  have b1 : θ₀ ^ 2 ≤ (ρ₂ - ρ₁) ^ 2 := pow_le_pow_left₀ hθ.le a2 2
  have b2 : τ₀ * ρ₂ ≤ 1 := by
    calc τ₀ * ρ₂ ≤ τ₀ * τ₀⁻¹ := mul_le_mul_of_nonneg_left a3 h0.le
      _ = 1 := mul_inv_cancel₀ h0.ne'
  calc 2 * (τ₀ * θ₀ ^ 2 / 20) * (10 * ρ₂) = τ₀ * ρ₂ * θ₀ ^ 2 := by ring
    _ ≤ 1 * θ₀ ^ 2 := mul_le_mul_of_nonneg_right b2 (sq_nonneg _)
    _ ≤ _ := by rwa [one_mul]

end Matrices

end AnisotropicLocalLaws
