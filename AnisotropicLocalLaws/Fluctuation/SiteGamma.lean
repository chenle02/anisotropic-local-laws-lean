import AnisotropicLocalLaws.Fluctuation.SiteQuantities

/-! # Site data for quadratic fluctuations

`aF` and `yF` define the coefficient and quadratic fluctuation along an entry replacement.
`qsite` supplies pointwise and stochastic site bounds under an assumed fluctuation bound.
`siteBounds_Q` gives the coefficient, derivative, and mixed-sum bounds
used to estimate higher-cumulant contributions.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Stoch
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ}

/-- `(z, (x, y), F)`. -/
abbrev Vx (U : ℕ → Type*) (p : ℕ → ℕ) (n : ℕ) := U n × (Ball p n × Ball p n) × MBall p n

/-- The sites `(μ, i)`. -/
abbrev Sx (p : ℕ → ℕ) (n : ℕ) := Fin n × Fin (p n)

/-- `(z, (x, y), F)` and a site, in the order used by `derQ`. -/
def dxV {n : ℕ} (v : Vx U p n) (t : Sx p n) : Standing.Dx U p n × MBall p n :=
  ((v.1, v.2.1, t), v.2.2)

section Defs
variable (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
  (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ)

/-- The row vector `x J F` at the current random matrix. -/
noncomputable def vF (n : ℕ) (v : Vx U p n) (ω : Ω n) : Ix p n → ℂ :=
  v.2.1.1.1 ᵥ* (Jmat (B n) (A n) (z n v.1) (Z n ω) * v.2.2.1)
noncomputable def vX (n : ℕ) (v : Vx U p n) (ω : Ω n) : Ix p n → ℂ :=
  Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.1.1.1
noncomputable def vY (n : ℕ) (v : Vx U p n) (ω : Ω n) : Ix p n → ℂ :=
  Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ v.2.1.2.1

/-- `n⁻¹ s_{μi}` along the entry `(μ, i)`. -/
noncomputable def aF (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  ninv (Fin n) * (v.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) t.1 t.2 r) *
    (v.2.2.1 * Dmat t.1 t.2) *
    Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) t.1 t.2 r)) *ᵥ v.2.1.2.1))

/-- The bilinear quadratic fluctuation along replacement of one matrix entry. -/
noncomputable def yF (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) (r : ℝ) : ℂ :=
  v.2.1.1.1 ⬝ᵥ (Qmat (B n) (A n) (z n v.1) v.2.2.1 (replaceRealEntry (Z n ω) t.1 t.2 r) *ᵥ
    v.2.1.2.1)
noncomputable def Qxy (n : ℕ) (v : Vx U p n) (ω : Ω n) : ℂ :=
  v.2.1.1.1 ⬝ᵥ (Qmat (B n) (A n) (z n v.1) v.2.2.1 (Z n ω) *ᵥ v.2.1.2.1)

/-- The norm of the derivative of order `r` of the coefficient `n⁻¹ s`
at the current entry value. -/
noncomputable def dAQ (n : ℕ) (v : Vx U p n) (t : Sx p n) (r : ℕ) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv r (aF B A Z z n v t ω) (Z n ω t.1 t.2)‖
noncomputable def dYQ (n : ℕ) (v : Vx U p n) (t : Sx p n) (l : ℕ) (ω : Ω n) : ℝ :=
  ‖iteratedDeriv l (yF B A Z z n v t ω) (Z n ω t.1 t.2)‖

noncomputable def sigP (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : ℝ :=
  sigV (vF B A Z z n v ω) (vX B A Z z n v ω) (vY B A Z z n v ω) t.1 t.2
noncomputable def sP (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : ℝ :=
  sV (vF B A Z z n v ω) (vY B A Z z n v ω) t.1 t.2
noncomputable def nuP (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : ℝ :=
  nuV (vX B A Z z n v ω) (vY B A Z z n v ω) t.1 t.2

/-- The sum of norms of the bilinear forms of `J F` between the four test and site vectors. -/
noncomputable def betaF (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : ℝ :=
  ∑ k : Fin 4 × Fin 4, ‖(Standing.LabB v.2.1.1 v.2.1.2 t k.1).1 ⬝ᵥ
    (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ
      (Standing.mB v.2.2 (Standing.LabB v.2.1.1 v.2.1.2 t k.2)).1)‖
noncomputable def bP (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : ℝ :=
  Standing.betaS B A Z z n (dxV v t).1 ω + betaF B A Z z n v t ω

/-- The sum of the energies of `x J F`, `J x`, and `J y`. -/
noncomputable def EP (n : ℕ) (v : Vx U p n) (ω : Ω n) : ℝ :=
  vectorEnergy (vF B A Z z n v ω) + vectorEnergy (vX B A Z z n v ω) + vectorEnergy (vY B A Z z n v ω)
end Defs

/-! ### Pointwise bounds -/

section Point
omit [∀ n, MeasurableSpace (Ω n)]

theorem EP_nonneg (n : ℕ) (v : Vx U p n) (ω : Ω n) : 0 ≤ EP B A Z z n v ω :=
  add_nonneg (add_nonneg (vectorEnergy_nonneg _) (vectorEnergy_nonneg _)) (vectorEnergy_nonneg _)

theorem EP_parts (n : ℕ) (v : Vx U p n) (ω : Ω n) :
    vectorEnergy (vF B A Z z n v ω) ≤ EP B A Z z n v ω ∧
    vectorEnergy (vX B A Z z n v ω) ≤ EP B A Z z n v ω ∧
    vectorEnergy (vY B A Z z n v ω) ≤ EP B A Z z n v ω := by
  have h1 := vectorEnergy_nonneg (vF B A Z z n v ω)
  have h2 := vectorEnergy_nonneg (vX B A Z z n v ω)
  have h3 := vectorEnergy_nonneg (vY B A Z z n v ω)
  unfold EP
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem betaF_nonneg (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : 0 ≤ betaF B A Z z n v t ω :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem bP_le (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) :
    (∀ a c, ‖Lab v.2.1.1.1 v.2.1.2.1 t.1 t.2 a ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ
      Lab v.2.1.1.1 v.2.1.2.1 t.1 t.2 c)‖ ≤ bP B A Z z n v t ω) ∧
    ∀ a c, ‖Lab v.2.1.1.1 v.2.1.2.1 t.1 t.2 a ⬝ᵥ (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ
      (v.2.2.1 *ᵥ Lab v.2.1.1.1 v.2.1.2.1 t.1 t.2 c))‖ ≤ bP B A Z z n v t ω := by
  refine ⟨fun a c => (Standing.betaS_le n (dxV v t).1 ω a c).trans
    (le_add_of_nonneg_right (betaF_nonneg n v t ω)), fun a c => ?_⟩
  have h := pair_le_sum (fun a c => ‖(Standing.LabB v.2.1.1 v.2.1.2 t a).1 ⬝ᵥ
    (Jmat (B n) (A n) (z n v.1) (Z n ω) *ᵥ
      (Standing.mB v.2.2 (Standing.LabB v.2.1.1 v.2.1.2 t c)).1)‖) (fun _ _ => norm_nonneg _) a c
  simp only [Standing.LabB_val, Standing.mB] at h
  have h2 : betaF B A Z z n v t ω ≤ bP B A Z z n v t ω :=
    le_add_of_nonneg_left (Standing.betaS_nonneg n _ ω)
  refine le_trans ?_ h2
  simpa only [betaF, Standing.LabB_val, Standing.mB] using h

theorem bP_nonneg (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) : 0 ≤ bP B A Z z n v t ω :=
  add_nonneg (Standing.betaS_nonneg n _ ω) (betaF_nonneg n v t ω)

theorem qS_entry (l n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) (a c : Fin 4) :
    ‖iteratedDeriv l (qf (B n) (A n) (z n v.1) v.2.2.1 (Z n ω) v.2.1.1.1 v.2.1.2.1 t.1 t.2 a c)
      (Z n ω t.1 t.2)‖ ≤ qS B A Z z l n (dxV v t) ω :=
  pair_le_sum (fun a c => ‖iteratedDeriv l (qf (B n) (A n) (z n v.1) v.2.2.1 (Z n ω) v.2.1.1.1
    v.2.1.2.1 t.1 t.2 a c) (Z n ω t.1 t.2)‖) (fun _ _ => norm_nonneg _) a c

theorem qS_entry_zero (n : ℕ) (v : Vx U p n) (t : Sx p n) (ω : Ω n) (a c : Fin 4) :
    ‖qf (B n) (A n) (z n v.1) v.2.2.1 (Z n ω) v.2.1.1.1 v.2.1.2.1 t.1 t.2 a c (Z n ω t.1 t.2)‖ ≤
      qS B A Z z 0 n (dxV v t) ω := by
  have h := qS_entry (B := B) (A := A) (Z := Z) (z := z) 0 n v t ω a c
  rwa [iteratedDeriv_zero] at h

end Point

/-- `|∂^r (n⁻¹ s)| ≤ C_r n⁻¹ b^r σ`. -/
theorem dAQ_le (H : Standing μ p B A Z z PiD im_m φ K) (r n : ℕ) (v : Vx U p n) (t : Sx p n)
    (ω : Ω n) : dAQ B A Z z n v t r ω ≤ ((r + 1) * r.factorial * (2 * 2 ^ r)) *
      ((n : ℝ)⁻¹ * (bP B A Z z n v t ω ^ r * sigP B A Z z n v t ω)) := by
  obtain ⟨h1, h2⟩ := bP_le (B := B) (A := A) (Z := Z) (z := z) n v t ω
  have hJ := J_contDiff (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω) t.1 t.2 r
  have c1 : ContDiff ℝ r (fun q => v.2.1.1.1 ⬝ᵥ ((Jmat (B n) (A n) (z n v.1)
      (replaceRealEntry (Z n ω) t.1 t.2 q) * (v.2.2.1 * Dmat t.1 t.2) *
      Jmat (B n) (A n) (z n v.1) (replaceRealEntry (Z n ω) t.1 t.2 q)) *ᵥ v.2.1.2.1)) :=
    (matrixBilinearCLM v.2.1.1.1 v.2.1.2.1).contDiff.comp ((hJ.mul contDiff_const).mul hJ)
  have h := s_deriv_bound (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω) h1 h2 r
  unfold dAQ aF
  rw [iteratedDeriv_const_mul _ c1.contDiffAt, norm_mul, ninv_norm, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg n))).trans (le_of_eq ?_)
  unfold sigP vF vX vY
  rw [mul_pow]
  ring

omit [∀ n, MeasurableSpace (Ω n)] in
theorem dAQ_zero_le (n : ℕ) (v : Vx U p n) (t : Sx p n)
    (ω : Ω n) : dAQ B A Z z n v t 0 ω ≤ (n : ℝ)⁻¹ * sP B A Z z n v t ω := by
  unfold dAQ aF
  rw [iteratedDeriv_zero, norm_mul, ninv_norm, Fintype.card_fin, replaceRealEntry_original]
  exact mul_le_mul_of_nonneg_left (s_le_sV _ _ _ _ _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem dYQ_one_le (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Vx U p n) (t : Sx p n)
    (ω : Ω n) : dYQ B A Z z n v t 1 ω ≤ nuP B A Z z n v t ω * qS B A Z z 0 n (dxV v t) ω +
      (n : ℝ)⁻¹ * sP B A Z z n v t ω + Standing.derR B A Z z 0 n (dxV v t) ω := by
  have h := dQ_keep (F := v.2.2.1) (x := v.2.1.1.1) (y := v.2.1.2.1) (μ := t.1) (i := t.2)
    (q0 := qS B A Z z 0 n (dxV v t) ω) (r0 := Standing.derR B A Z z 0 n (dxV v t) ω)
    (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω)
    (qS_entry_zero n v t ω)
    (by simp only [Standing.derR, iteratedDeriv_zero, dxV, replaceRealEntry_original]; exact le_rfl)
  rw [Fintype.card_fin] at h
  exact h

theorem dYQ_two_le (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (v : Vx U p n) (t : Sx p n)
    (ω : Ω n) : dYQ B A Z z n v t 2 ω ≤ nuP B A Z z n v t ω *
      (4 * bP B A Z z n v t ω * qS B A Z z 0 n (dxV v t) ω + 4 * qS B A Z z 1 n (dxV v t) ω +
        32 * bP B A Z z n v t ω ^ 2 * (n : ℝ)⁻¹) + Standing.derR B A Z z 1 n (dxV v t) ω := by
  obtain ⟨h1, h2⟩ := bP_le (B := B) (A := A) (Z := Z) (z := z) n v t ω
  have h := ddQ_keep (F := v.2.2.1) (x := v.2.1.1.1) (y := v.2.1.2.1) (μ := t.1) (i := t.2)
    (q0 := qS B A Z z 0 n (dxV v t) ω) (q1 := qS B A Z z 1 n (dxV v t) ω)
    (r1 := Standing.derR B A Z z 1 n (dxV v t) ω)
    (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω) h1 h2
    (qS_entry_zero n v t ω)
    (qS_entry 1 n v t ω) le_rfl
  rw [Fintype.card_fin] at h
  exact h

/-! ### Stochastic bounds -/

variable [∀ n, IsProbabilityMeasure (μ n)]

theorem EP_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (EP B A Z z) (fun n v _ => nrho z im_m φ n v.1) := by
  have h1 := H.ward_type_core.comap (V := Vx U p) fun n v => (v.1, v.2.1.1)
  have h2 := H.ward_type_core.comap (V := Vx U p) fun n v => (v.1, v.2.1.2)
  refine SDom.of_const_mul 3 (fun n v _ => (H.nrho_pos n v.1).le)
    ((((h1.add h1).add h2).mono_left fun n v ω => ?_).mono_right fun n v ω => le_of_eq (by ring))
  have h := vectorEnergy_vecMul_le v.2.2.1
    (v.2.1.1.1 ᵥ* Jmat (B n) (A n) (z n v.1) (Z n ω)) zero_le_one v.2.2.2
  rw [Matrix.vecMul_vecMul, J_vecMul (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω), one_pow,
    one_mul] at h
  exact add_le_add (add_le_add h le_rfl) le_rfl

theorem bP_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (U := fun n => Vx U p n × Sx p n) (fun n u ω => bP B A Z z n u.1 u.2 ω)
      (fun n u _ => 1 + φ n u.1.1) := by
  have hφ : ∀ n (u : Vx U p n × Sx p n) (_ : Ω n), 0 ≤ 1 + φ n u.1.1 := fun n u _ => by
    linarith [H.phi_nonneg n u.1.1]
  have h1 := H.betaS_dom.comap (V := fun n => Vx U p n × Sx p n) fun n u => (dxV u.1 u.2).1
  have h2 : SDom μ (U := fun n => Vx U p n × Sx p n) (fun n u ω => betaF B A Z z n u.1 u.2 ω)
      (fun n u _ => 1 + φ n u.1.1) :=
    SDom.fin_sum hφ (H.entry_bound.comap
      (V := fun n => (Vx U p n × Sx p n) × (Fin 4 × Fin 4)) fun n u =>
        (u.1.1.1, Standing.LabB u.1.1.2.1.1 u.1.1.2.1.2 u.1.2 u.2.1,
          Standing.mB u.1.1.2.2 (Standing.LabB u.1.1.2.1.1 u.1.1.2.1.2 u.1.2 u.2.2)))
  exact SDom.of_const_mul 2 hφ ((h1.add h2).mono_right fun n u ω => le_of_eq (by
    simp only [dxV]; ring))

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem card_sites (H : Standing μ p B A Z z PiD im_m φ K) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Sx p n) : ℝ) ≤ (n : ℝ) ^ (3 : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil K), eventually_natCast_pos] with n hn hpos
  have h1 : K ≤ n := (Nat.le_ceil K).trans (by exact_mod_cast hn)
  have h2 := H.aspect n
  have e : (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ 3 := by norm_cast
  rw [e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  calc (n : ℝ) * p n ≤ n * (K * n) := mul_le_mul_of_nonneg_left h2 hpos.le
    _ ≤ n * (n * n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hpos.le) hpos.le
    _ = _ := by ring

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem nrho_eq (H : Standing μ p B A Z z PiD im_m φ K) {n : ℕ} (hn : (0 : ℝ) < n) (u : U n) :
    nrho z im_m φ n u = n * √(rho2 z im_m φ n u) ^ 2 := by
  rw [Real.sq_sqrt (H.rho2_nonneg n u), rho2]
  field_simp

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem rho4_eq (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (u : U n) :
    Standing.rho4 z im_m φ n u = √(rho2 z im_m φ n u) ^ 4 := by
  have e : Standing.rho4 z im_m φ n u = rho2 z im_m φ n u ^ 2 := by
    unfold Standing.rho4 rho2 nrho
    rw [div_mul_eq_div_div_swap, ← div_eq_inv_mul]
  rw [e, show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (H.rho2_nonneg n u)]

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- `n⁻¹ ≤ K ϱ²`. -/
theorem ninv_le_rho (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) (u : U n) :
    (n : ℝ)⁻¹ ≤ K * √(rho2 z im_m φ n u) ^ 2 := by
  rw [Real.sq_sqrt (H.rho2_nonneg n u), rho2]
  have hz := H.im_z n u
  have hK := H.one_le
  have h : 1 ≤ K * nrho z im_m φ n u := by
    unfold nrho
    rw [← mul_div_assoc, le_div_iff₀ hz, one_mul]
    nlinarith [H.im_lower n u, H.phi_nonneg n u]
  calc (n : ℝ)⁻¹ = (n : ℝ)⁻¹ * 1 := (mul_one _).symm
    _ ≤ (n : ℝ)⁻¹ * (K * nrho z im_m φ n u) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = _ := by ring

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem card_n_le (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) :
    (Fintype.card (Fin n) : ℝ) ≤ K * n := by
  have hK := H.one_le
  rw [Fintype.card_fin]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem card_p_le (H : Standing μ p B A Z z PiD im_m φ K) (n : ℕ) :
    (Fintype.card (Fin (p n)) : ℝ) ≤ K * n := by
  rw [Fintype.card_fin]; exact H.aspect n

theorem sum_sig_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (fun n v ω => ∑ t, sigP B A Z z n v t ω)
      (fun n v _ => (n : ℝ) ^ 2 * √(rho2 z im_m φ n v.1) ^ 2) := by
  have hK := H.one_le
  have hK0 : 0 ≤ K := by linarith
  have hE := EP_dom H
  have hρ0 : ∀ n (u : U n), 0 ≤ √(rho2 z im_m φ n u) := fun n u => Real.sqrt_nonneg _
  have cn := card_n_le H
  have cp := card_p_le H
  have hn0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  refine SDom.of_const_mul (6 * K) (fun n v _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (((hE.det_mul (fun n _ => 6 * (K * n)) fun n _ => by have := hn0 n; positivity).mono_left
      fun n v ω => ?_).mono_right_ev ?_)
  · obtain ⟨e1, e2, e3⟩ := EP_parts (B := B) (A := A) (Z := Z) (z := z) n v ω
    rw [Fintype.sum_prod_type]
    exact (sum_sigV e1 e2 e3 (cn n) (cp n)).trans (le_of_eq (by ring))
  · filter_upwards [eventually_natCast_pos] with n hn v _
    rw [nrho_eq H hn]
    exact le_of_eq (by ring)

theorem sum_snu_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (fun n v ω => ∑ t, sP B A Z z n v t ω * nuP B A Z z n v t ω)
      (fun n v _ => (n : ℝ) ^ 2 * √(rho2 z im_m φ n v.1) ^ 3) := by
  have hK := H.one_le
  have hK0 : 0 ≤ K := by linarith
  have hE := EP_dom H
  have hρ0 : ∀ n (u : U n), 0 ≤ √(rho2 z im_m φ n u) := fun n u => Real.sqrt_nonneg _
  have cn := card_n_le H
  have cp := card_p_le H
  have hn0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have hs := SDom.sqrt hE fun n v ω => EP_nonneg n v ω
  have h1 : SDom μ (fun n (v : Vx U p n) ω => EP B A Z z n v ω * √(EP B A Z z n v ω))
      (fun n v _ => nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)) :=
    SDom.mul (ξ := EP B A Z z) (ξ' := fun n v ω => √(EP B A Z z n v ω))
      (ζ := fun n v _ => nrho z im_m φ n v.1) (ζ' := fun n v _ => √(nrho z im_m φ n v.1))
      (fun n v ω => Real.sqrt_nonneg _) (fun n v _ => (H.nrho_pos n v.1).le) hE hs
  have h2 := h1.det_mul (fun n _ => 8 * √(K * n)) fun n _ => by positivity
  refine SDom.of_const_mul (8 * √K) (fun n v _ => mul_nonneg (sq_nonneg _)
    (pow_nonneg (hρ0 n v.1) 3)) ((h2.mono_left fun n v ω => ?_).mono_right_ev ?_)
  · obtain ⟨e1, e2, e3⟩ := EP_parts (B := B) (A := A) (Z := Z) (z := z) n v ω
    rw [Fintype.sum_prod_type]
    refine (sum_sV_nuV e1 e2 e3 (cn n) (cp n)).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (mul_nonneg hK0 (hn0 n))]
    ring
  · filter_upwards [eventually_natCast_pos] with n hn v _
    have hr := hρ0 n v.1
    rw [nrho_eq H hn, Real.sqrt_mul hK0, Real.sqrt_mul hn.le, Real.sqrt_sq hr]
    refine le_of_eq ?_
    have := Real.mul_self_sqrt hn.le
    calc _ = 8 * √K * (√(n : ℝ) * √(n : ℝ)) * n * √(rho2 z im_m φ n v.1) ^ 3 := by ring
      _ = _ := by rw [this]; ring

theorem sum_sq_dom (H : Standing μ p B A Z z PiD im_m φ K) :
    SDom μ (fun n v ω => ∑ t, sP B A Z z n v t ω ^ 2)
      (fun n v _ => (n : ℝ) ^ 2 * √(rho2 z im_m φ n v.1) ^ 4) := by
  have hK := H.one_le
  have hK0 : 0 ≤ K := by linarith
  have hE := EP_dom H
  have hρ0 : ∀ n (u : U n), 0 ≤ √(rho2 z im_m φ n u) := fun n u => Real.sqrt_nonneg _
  have cn := card_n_le H
  have cp := card_p_le H
  have hn0 : ∀ n : ℕ, (0 : ℝ) ≤ n := fun n => Nat.cast_nonneg n
  have h1 : SDom μ (fun n (v : Vx U p n) ω => EP B A Z z n v ω ^ 2)
      (fun n v _ => nrho z im_m φ n v.1 ^ 2) :=
    SDom.pow (ξ := EP B A Z z) (ζ := fun n v _ => nrho z im_m φ n v.1)
      (fun n v ω => EP_nonneg n v ω) (fun n v _ => (H.nrho_pos n v.1).le) hE 2
  refine SDom.of_const_mul 4 (fun n v _ => mul_nonneg (sq_nonneg _) (pow_nonneg (hρ0 n v.1) 4))
    (((h1.det_mul
      (fun _ _ => (4 : ℝ)) fun _ _ => by norm_num).mono_left fun n v ω => ?_).mono_right_ev ?_)
  · obtain ⟨e1, e2, e3⟩ := EP_parts (B := B) (A := A) (Z := Z) (z := z) n v ω
    rw [Fintype.sum_prod_type]
    exact sum_sV_sq e1 e3
  · filter_upwards [eventually_natCast_pos] with n hn v _
    rw [nrho_eq H hn]
    exact le_of_eq (by ring)

/-- `Q ≺ λ` for all vectors gives the same bound for all pairs of labels. -/
theorem qS_zero_dom {lam : ∀ n, U n → ℝ} (hl : ∀ n u, 0 ≤ lam n u)
    (hQ : SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖) (fun n v _ => lam n v.1)) :
    SDom μ (U := fun n => Vx U p n × Sx p n) (fun n u ω => qS B A Z z 0 n (dxV u.1 u.2) ω)
      (fun n u _ => lam n u.1.1) := by
  refine SDom.fin_sum (fun n u _ => hl n u.1.1) ((hQ.comap
    (V := fun n => (Vx U p n × Sx p n) × (Fin 4 × Fin 4)) fun n u =>
      (u.1.1.1, (lbIdx (dxV u.1.1 u.1.2) u.2).2.1, u.1.1.2.2)).mono_left fun n u ω => le_of_eq ?_)
  simp only [iteratedDeriv_zero, qf, replaceRealEntry_original, lbIdx, dxV, Standing.LabB_val, Qxy]

/-- The site data of `Q` under `Q ≺ λ`. -/
theorem qsite (H : Standing μ p B A Z z PiD im_m φ K) {KL : ℝ} (hKL : 1 ≤ KL)
    (hL : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1) {lam : ∀ n, U n → ℝ}
    (hl : ∀ n u, 0 ≤ lam n u)
    (hQ : SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖) (fun n v _ => lam n v.1)) :
    QSite μ 3 (sigP B A Z z) (sP B A Z z) (nuP B A Z z) (bP B A Z z)
      (fun n v t ω => qS B A Z z 0 n (dxV v t) ω) (fun n v t ω => qS B A Z z 1 n (dxV v t) ω)
      (fun n v t ω => Standing.derR B A Z z 0 n (dxV v t) ω)
      (fun n v t ω => Standing.derR B A Z z 1 n (dxV v t) ω)
      (fun n (v : Vx U p n) => 1 + φ n v.1) (fun n v => √(rho2 z im_m φ n v.1))
      (fun n v => lam n v.1) where
  card := card_sites H
  s_nonneg _ _ _ _ := by unfold sP sV; positivity
  ν_nonneg _ _ _ _ := by unfold nuP nuV; positivity
  b_nonneg := bP_nonneg
  q0_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  q1_nonneg _ _ _ _ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  r0_nonneg _ _ _ _ := norm_nonneg _
  r1_nonneg _ _ _ _ := norm_nonneg _
  a_ge n v := by linarith [H.phi_nonneg n v.1]
  r_nonneg _ _ := Real.sqrt_nonneg _
  l_nonneg n v := hl n v.1
  s_le n v t ω := by
    unfold sP sigP sV sigV
    generalize ‖vF B A Z z n v ω (lab2 t.1)‖ = a, (norm_nonneg (vF B A Z z n v ω (lab2 t.1))) = ha
    have h1 := norm_nonneg (vF B A Z z n v ω (lab1 t.2))
    have h2 := norm_nonneg (vX B A Z z n v ω (lab2 t.1))
    have h3 := norm_nonneg (vX B A Z z n v ω (lab1 t.2))
    have h4 := norm_nonneg (vY B A Z z n v ω (lab2 t.1))
    have h5 := norm_nonneg (vY B A Z z n v ω (lab1 t.2))
    nlinarith [mul_nonneg ha h4, mul_nonneg h1 h5, mul_nonneg h2 h4, mul_nonneg h2 h5,
      mul_nonneg h3 h4, mul_nonneg h3 h5]
  sig_le n v t ω := by
    obtain ⟨h1, h2⟩ := bP_le (B := B) (A := A) (Z := Z) (z := z) n v t ω
    exact (sigV_le_nuV (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω) h1 h2).1
  ν_le n v t ω := by
    obtain ⟨h1, h2⟩ := bP_le (B := B) (A := A) (Z := Z) (z := z) n v t ω
    exact (sigV_le_nuV (H.symm_B n) (H.symm_A n) (H.im_z n v.1) (Z n ω) h1 h2).2
  b_dom := bP_dom H
  q0_dom := qS_zero_dom hl hQ
  q1_dom := ((qS_dom H hKL hL hρ 1).comap (V := fun n => Vx U p n × Sx p n)
    fun n u => dxV u.1 u.2).mono_right fun n u ω => le_of_eq (by
      rw [Real.sq_sqrt (H.rho2_nonneg n u.1.1)]; rfl)
  r0_dom := ((H.R_prime_all_orders 0).comap (V := fun n => Vx U p n × Sx p n)
    fun n u => dxV u.1 u.2).mono_right fun n u ω => le_of_eq (by
      rw [← rho4_eq H, pow_zero, one_mul]; rfl)
  r1_dom := ((H.R_prime_all_orders 1).comap (V := fun n => Vx U p n × Sx p n)
    fun n u => dxV u.1 u.2).mono_right fun n u ω => le_of_eq (by
      rw [← rho4_eq H, pow_one]; rfl)
  sum_sig := sum_sig_dom H
  sum_sν := sum_snu_dom H
  sum_sq := sum_sq_dom H

/-- `Ξ = (1+φ)⁴ (χ+ϱ)³`. -/
noncomputable def XiQ (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (χ : ℕ → ℝ) (n : ℕ) (u : U n) : ℝ :=
  (1 + φ n u) ^ 4 * (χ n + √(rho2 z im_m φ n u)) ^ 3

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem rho_cube_le_Xi (H : Standing μ p B A Z z PiD im_m φ K) {χ : ℕ → ℝ} (hχ : ∀ n, 0 ≤ χ n)
    (n : ℕ) (u : U n) : √(rho2 z im_m φ n u) ^ 3 ≤ XiQ z im_m φ χ n u := by
  have h1 : 1 ≤ (1 + φ n u) ^ 4 := one_le_pow₀ (by linarith [H.phi_nonneg n u])
  have h2 : √(rho2 z im_m φ n u) ^ 3 ≤ (χ n + √(rho2 z im_m φ n u)) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith [hχ n]) 3
  exact h2.trans (le_mul_of_one_le_left
    (pow_nonneg (add_nonneg (hχ n) (Real.sqrt_nonneg _)) 3) h1)

/-- Under `Q ≺ λ` with `λ ≥ XiQ`, the quadratic-fluctuation coefficient
and its derivatives satisfy `SiteBounds` with the displayed comparison scales. -/
theorem siteBounds_Q (H : Standing μ p B A Z z PiD im_m φ K) {KL : ℝ} (hKL : 1 ≤ KL)
    (hL : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL)
    (hρ : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1) {χ : ℕ → ℝ} (hχ : ∀ n, 0 ≤ χ n)
    {lam : ∀ n, U n → ℝ} (hl : ∀ n u, XiQ z im_m φ χ n u ≤ lam n u)
    (hQ : SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖) (fun n v _ => lam n v.1)) :
    SiteBounds μ (dAQ B A Z z) (dYQ B A Z z) (fun n (v : Vx U p n) => φ n v.1)
      (fun n v => n * √(rho2 z im_m φ n v.1) ^ 2)
      (fun n v => (1 + φ n v.1) ^ 2 * √(rho2 z im_m φ n v.1) ^ 2)
      (fun n v => n * (XiQ z im_m φ χ n v.1 * lam n v.1))
      (fun n v => (1 + φ n v.1) ^ 2 *
        (n * √(rho2 z im_m φ n v.1) ^ 2 * lam n v.1 + √(rho2 z im_m φ n v.1) ^ 3))
      (fun n v => (1 + φ n v.1) ^ 2 * (n * √(rho2 z im_m φ n v.1) ^ 3 *
        (lam n v.1 + √(rho2 z im_m φ n v.1) ^ 2)) +
        (1 + φ n v.1) * (n * √(rho2 z im_m φ n v.1) ^ 6)) := by
  have hX := rho_cube_le_Xi H hχ
  have hρ0 : ∀ n (u : U n), 0 ≤ √(rho2 z im_m φ n u) := fun n u => Real.sqrt_nonneg _
  have hl0 : ∀ n u, 0 ≤ lam n u := fun n u =>
    ((pow_nonneg (hρ0 n u) 3).trans (hX n u)).trans (hl n u)
  have S := qsite H hKL hL hρ hl0 hQ
  have hK0 : 0 ≤ K := by linarith [H.one_le]
  have hr1 : ∀ᶠ n : ℕ in atTop, ∀ v : Vx U p n, √(rho2 z im_m φ n v.1) ≤ 1 := by
    filter_upwards [hρ] with n hn v
    exact Real.sqrt_le_one.mpr (hn v.1)
  have hY0 : ∀ l n (v : Vx U p n) (t : Sx p n) (ω : Ω n), 0 ≤ dYQ B A Z z n v t l ω :=
    fun _ _ _ _ _ => norm_nonneg _
  refine S.siteBounds (Xi := fun n v => XiQ z im_m φ χ n v.1) (K := K)
    (c := fun r => (r + 1) * r.factorial * (2 * 2 ^ r))
    (fun n v => H.phi_nonneg n v.1) hK0 (fun n v => hX n v.1) (fun n v => hl n v.1) hr1
    (Eventually.of_forall fun n v => ninv_le_rho H n v.1) (fun n v t j ω => hY0 j n v t ω)
    (fun k => by positivity) (fun k n v t ω => dAQ_le H k n v t ω)
    (fun n v t ω => dAQ_zero_le n v t ω) (fun n v t ω => dYQ_one_le H n v t ω)
    (fun n v t ω => dYQ_two_le H n v t ω) fun l hl1 => ?_
  refine ((Q_bounds_i H hKL hL hρ l).comap (V := fun n => Vx U p n × Sx p n)
    fun n u => dxV u.1 u.2).mono_right fun n u ω => le_of_eq ?_
  rw [Real.sq_sqrt (H.rho2_nonneg n u.1.1), ← mul_assoc, ← pow_add,
    show l - 1 + 2 = l + 1 by omega]
  rfl

end Stoch

end AnisotropicLocalLaws
