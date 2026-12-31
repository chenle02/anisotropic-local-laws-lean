import AnisotropicLocalLaws.Eigenvalues.AuxiliarySupport
import AnisotropicLocalLaws.LocalLaw.AssumptionsExample

/-! # Transposed auxiliary covariance models

`ModelZ` collects entry, aspect ratio and tail assumptions at one size.
`transposed_hmat` identifies the auxiliary random matrix after transposition and rescaling.
`transposed_modelAt` verifies its standing assumptions with adjusted constants.
`transposed_chi` controls the rescaled entry support parameter.
-/

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-- Measurable independent identically distributed centred entries with variance 1/n,
a fourth moment bound, two-sided aspect ratio bounds and stochastic entry support control. -/
structure ModelZ {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) (r : ℝ → ℝ → ℕ) : Prop where
  meas : ∀ a b, Measurable fun ω => M.Z ω a b
  int4 : ∀ a b, Integrable (fun ω => M.Z ω a b ^ 4) M.μ
  mean : ∀ a b, ∫ ω, M.Z ω a b ∂M.μ = 0
  var : ∀ a b, ∫ ω, M.Z ω a b ^ 2 ∂M.μ = (n : ℝ)⁻¹
  fourth : ∀ a b, ∫ ω, M.Z ω a b ^ 4 ∂M.μ ≤ C4 / (n : ℝ) ^ 2
  indep : iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ
  ident : ∀ q q' : Fin n × Fin M.p,
    IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ
  aspect_low : τ₀ * n ≤ M.p
  aspect : (M.p : ℝ) ≤ τ₀⁻¹ * n
  chi_low : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ
  chi_high : M.χ ≤ (n : ℝ) ^ (-cχ)
  supp : SDomAt M.μ (U := Unit) (fun _ ω => ⨆ q : Fin n × Fin M.p, |M.Z ω q.1 q.2|)
    (fun _ _ => M.χ) r n

theorem ModelAt.toZ {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}
    (H : ModelAt M τ₀ C4 cχ r) : ModelZ M τ₀ C4 cχ r :=
  ⟨H.meas, H.int4, H.mean, H.var, H.fourth, H.indep, H.ident, H.aspect_low, H.aspect, H.chi_low,
    H.chi_high, H.supp⟩

/-- The tail threshold function for the transposed and rescaled entries. -/
noncomputable def covThr (τ₀ : ℝ) (r : ℝ → ℝ → ℕ) (ε D : ℝ) : ℕ :=
  sizeThr τ₀⁻¹ (r (ε / 2) (2 * D))

/-- An orthogonal projection has norm `0` or `1`. -/
theorem norm_proj {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} (hs : Pᵀ = P)
    (hP : P * P = P) : ‖cx P‖ ≤ 1 ∧ (P ≠ 0 → ‖cx P‖ = 1) := by
  have h1 : (cx P)ᴴ * cx P = cx P := by
    rw [show (cx P)ᴴ = cx P from real_symmetric_matrix_hermitian P hs]
    calc cx P * cx P = cx (P * P) := (Matrix.map_mul (f := Complex.ofRealHom)).symm
      _ = _ := by rw [hP]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (cx P)
  rw [h1] at h2
  have h0 := norm_nonneg (cx P)
  refine ⟨by nlinarith, fun hne => ?_⟩
  have h3 : ‖cx P‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h
    refine hne (Matrix.ext fun i j => ?_)
    have := congrFun (congrFun h i) j
    simpa using this
  exact (mul_right_cancel₀ h3 (by rw [one_mul]; exact h2)).symm

theorem norm_cx_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ℝ) (P : Matrix ι ι ℝ) :
    ‖cx (a • P)‖ = |a| * ‖cx P‖ := by
  have e : cx (a • P) = (a : ℂ) • cx P := by ext i j; simp
  rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs]

section Transposed
variable {n : ℕ} {M : RowModel.{u} n} {τ₀ C4 cχ : ℝ} {r : ℝ → ℝ → ℕ}
  {κ : Type*} [Fintype κ] [DecidableEq κ] {U : Matrix (Fin n) κ ℝ}
  {P : Matrix (Fin M.p) (Fin M.p) ℝ}

omit [DecidableEq κ] in
/-- The transposed and rescaled auxiliary model equals `ZPZᵀ + L(I - UUᵀ)`. -/
theorem transposed_hmat (hn : 1 ≤ n) (hp : 1 ≤ M.p) (L : ℝ) (ω : M.Ω) :
    ((M.transposed (auxA (Fin n) P) (auxB U L)).Z ω)ᵀ *
        (M.transposed (auxA (Fin n) P) (auxB U L)).A *
        (M.transposed (auxA (Fin n) P) (auxB U L)).Z ω +
      (M.transposed (auxA (Fin n) P) (auxB U L)).B = M.Z ω * P * (M.Z ω)ᵀ + auxB U L := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < M.p := by exact_mod_cast hp
  change (√((n : ℝ) / M.p) • (M.Z ω)ᵀ)ᵀ * auxA (Fin n) P * (√((n : ℝ) / M.p) • (M.Z ω)ᵀ) +
    auxB U L = _
  congr 1
  have e : √((n : ℝ) / M.p) * (((M.p : ℝ) / n) * √((n : ℝ) / M.p)) = 1 := by
    rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]; field_simp
  rw [auxA, Matrix.transpose_smul, Matrix.transpose_transpose, Fintype.card_fin, Fintype.card_fin]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [show √((n : ℝ) / M.p) * (((M.p : ℝ) / n) * √((n : ℝ) / M.p)) = 1 from e, one_smul]

/-- Stochastic entry support control passes to the transposed and rescaled matrix. -/
theorem transposed_supp (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hn : 1 ≤ n) (hp : 1 ≤ M.p)
    (H : ModelZ M τ₀ C4 cχ r) (A' : Matrix (Fin M.p) (Fin M.p) ℝ) (B' : Matrix (Fin n) (Fin n) ℝ) :
    SDomAt M.μ (U := Unit)
      (fun _ ω => ⨆ q : Fin M.p × Fin n, |(M.transposed A' B').Z ω q.1 q.2|)
      (fun _ _ => (M.transposed A' B').χ) (covThr τ₀ r) M.p := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < M.p := by exact_mod_cast hp
  have hc : 0 < √((n : ℝ) / M.p) := Real.sqrt_pos.mpr (by positivity)
  have hχ : 0 ≤ M.χ := (Real.rpow_nonneg hn'.le _).trans H.chi_low
  have h := H.supp.size ((one_le_inv₀ hτ).mpr hτ1) (fun _ _ => hχ) H.aspect
    ((le_inv_mul_iff₀ hτ).mpr H.aspect_low)
  intro ε hε D hD hr v
  refine le_trans (le_of_eq ?_) (h ε hε D hD hr v)
  congr 1
  ext ω
  have e : ⨆ q : Fin M.p × Fin n, |(M.transposed A' B').Z ω q.1 q.2| =
      √((n : ℝ) / M.p) * ⨆ q : Fin n × Fin M.p, |M.Z ω q.1 q.2| := by
    rw [Real.mul_iSup_of_nonneg hc.le, ← (Equiv.prodComm (Fin M.p) (Fin n)).iSup_comp]
    refine iSup_congr fun q => ?_
    change |√((n : ℝ) / M.p) * M.Z ω q.2 q.1| = _
    rw [abs_mul, abs_of_pos hc]
    rfl
  change (M.p : ℝ) ^ ε * (√((n : ℝ) / M.p) * M.χ) < _ ↔ (M.p : ℝ) ^ ε * M.χ < _
  have key : ∀ S T : ℝ, S = √((n : ℝ) / M.p) * T →
      ((M.p : ℝ) ^ ε * (√((n : ℝ) / M.p) * M.χ) < S ↔ (M.p : ℝ) ^ ε * M.χ < T) := fun S T h => by
    rw [h, mul_left_comm, mul_lt_mul_iff_right₀ hc]
  exact key _ _ e

/-- At sufficiently large size, the rescaled support parameter lies between
`p^{-1/2}` and `p^{-cχ/2}`. -/
theorem transposed_chi (hτ : 0 < τ₀) (hc : 0 < cχ) (hn : 1 ≤ n) (hp : 1 ≤ M.p)
    (H : ModelZ M τ₀ C4 cχ r) (hbig : √τ₀⁻¹ * τ₀⁻¹ ^ (cχ / 2) ≤ (n : ℝ) ^ (cχ / 2)) :
    (M.p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ √((n : ℝ) / M.p) * M.χ ∧
      √((n : ℝ) / M.p) * M.χ ≤ (M.p : ℝ) ^ (-(cχ / 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < M.p := by exact_mod_cast hp
  have hi : 0 < τ₀⁻¹ := inv_pos.mpr hτ
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left H.chi_low (Real.sqrt_nonneg _))
    rw [Real.sqrt_eq_rpow, Real.div_rpow hn'.le hp'.le, Real.rpow_neg hn'.le, Real.rpow_neg hp'.le]
    have : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
    field_simp
  · have h1 : √((n : ℝ) / M.p) ≤ √τ₀⁻¹ := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ hp']; exact (le_inv_mul_iff₀ hτ).mpr H.aspect_low)
    have h2 : (τ₀⁻¹ * n) ^ (-(cχ / 2)) ≤ (M.p : ℝ) ^ (-(cχ / 2)) :=
      Real.rpow_le_rpow_of_nonpos hp' H.aspect (by linarith)
    have hχ : 0 ≤ M.χ := (Real.rpow_nonneg hn'.le _).trans H.chi_low
    refine ((mul_le_mul h1 H.chi_high hχ (Real.sqrt_nonneg _)).trans ?_).trans h2
    rw [Real.mul_rpow hi.le hn'.le, Real.rpow_neg hi.le, Real.rpow_neg hn'.le, Real.rpow_neg hn'.le,
      show (n : ℝ) ^ cχ = (n : ℝ) ^ (cχ / 2) * (n : ℝ) ^ (cχ / 2) by
        rw [← Real.rpow_add hn']; congr 1; ring]
    have a1 := Real.rpow_pos_of_pos hn' (cχ / 2)
    have a2 := Real.rpow_pos_of_pos hi (cχ / 2)
    rw [← div_eq_mul_inv, ← mul_inv, ← one_div (_ * _), div_le_div_iff₀ (by positivity) (by positivity)]
    calc √τ₀⁻¹ * (τ₀⁻¹ ^ (cχ / 2) * (n : ℝ) ^ (cχ / 2))
        = √τ₀⁻¹ * τ₀⁻¹ ^ (cχ / 2) * (n : ℝ) ^ (cχ / 2) := by ring
      _ ≤ (n : ℝ) ^ (cχ / 2) * (n : ℝ) ^ (cχ / 2) := mul_le_mul_of_nonneg_right hbig a1.le
      _ = _ := by ring

/-- Transposition and rescaling with the auxiliary weight and additive matrix give
ModelAt with constants τ₀/2, C4 and cχ/2 under the explicit size bound. -/
theorem transposed_modelAt (hτ : 0 < τ₀) (hτ1 : τ₀ ≤ 1) (hc : 0 < cχ) (hn : 1 ≤ n)
    (H : ModelZ M τ₀ C4 cχ r) (hbig : √τ₀⁻¹ * τ₀⁻¹ ^ (cχ / 2) ≤ (n : ℝ) ^ (cχ / 2))
    (hU : Uᵀ * U = 1) (hPs : Pᵀ = P) (hP : P * P = P) (hP0 : P ≠ 0) :
    ModelAt (M.transposed (auxA (Fin n) P) (auxB U (auxL τ₀))) (τ₀ / 2) C4 (cχ / 2)
      (covThr τ₀ r) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < M.p := (mul_pos hτ hn').trans_le H.aspect_low
  have hp : 1 ≤ M.p := by exact_mod_cast hp'
  have hi : 1 ≤ τ₀⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  have hi2 : (τ₀ / 2)⁻¹ = 2 * τ₀⁻¹ := by rw [inv_div]; ring
  set c : ℝ := √((n : ℝ) / M.p) with hcd
  have hc2 : c ^ 2 = (n : ℝ) / M.p := Real.sq_sqrt (by positivity)
  have hc4 : c ^ 4 = ((n : ℝ) / M.p) ^ 2 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]
  have hy1 : τ₀ ≤ (M.p : ℝ) / n := (le_div_iff₀ hn').mpr H.aspect_low
  have hy2 : (M.p : ℝ) / n ≤ τ₀⁻¹ := (div_le_iff₀ hn').mpr H.aspect
  have hnA : ‖cx (auxA (Fin n) P)‖ = (M.p : ℝ) / n := by
    rw [auxA, norm_cx_smul, (norm_proj hPs hP).2 hP0, mul_one, Fintype.card_fin, Fintype.card_fin,
      abs_of_pos (by positivity)]
  have hL := two_le_auxL hτ hτ1
  have hL2 : auxL τ₀ ≤ 2 * τ₀⁻¹ := by
    have := auxL_sq hτ
    nlinarith
  have hQs : (1 - U * Uᵀ)ᵀ = 1 - U * Uᵀ := by simp [Matrix.transpose_mul]
  have hQ : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [mul_sub, mul_one, sub_mul, one_mul, isom_idem hU, sub_self, sub_zero]
  have hnB : ‖cx (auxB U (auxL τ₀))‖ ≤ 2 * τ₀⁻¹ := by
    rw [auxB, norm_cx_smul, abs_of_pos (by linarith)]
    exact (mul_le_of_le_one_right (by linarith) (norm_proj hQs hQ).1).trans hL2
  have hχ := transposed_chi hτ hc hn hp H hbig
  have m4 : ∀ (a : Fin M.p) (b : Fin n), Integrable (fun ω => (c * M.Z ω b a) ^ 4) M.μ :=
    fun a b => by
      simp only [mul_pow]
      exact (H.int4 b a).const_mul _
  have m1 : ∀ (a : Fin M.p) (b : Fin n), ∫ ω, c * M.Z ω b a ∂M.μ = 0 := fun a b => by
    rw [integral_const_mul, H.mean, mul_zero]
  have m2 : ∀ (a : Fin M.p) (b : Fin n), ∫ ω, (c * M.Z ω b a) ^ 2 ∂M.μ = (M.p : ℝ)⁻¹ :=
    fun a b => by
      simp only [mul_pow]
      rw [integral_const_mul, H.var, hc2]
      field_simp
  have m4' : ∀ (a : Fin M.p) (b : Fin n), ∫ ω, (c * M.Z ω b a) ^ 4 ∂M.μ ≤ C4 / (M.p : ℝ) ^ 2 :=
    fun a b => by
      simp only [mul_pow]
      rw [integral_const_mul, hc4]
      refine (mul_le_mul_of_nonneg_left (H.fourth b a) (by positivity)).trans (le_of_eq ?_)
      field_simp
  refine
    { symm_B := auxB_symm U _
      symm_A := auxA_symm hPs
      meas := fun a b => (H.meas b a).const_mul c
      int4 := m4
      mean := m1
      var := m2
      fourth := m4'
      indep := ?_
      ident := fun q q' => (H.ident (q.2, q.1) (q'.2, q'.1)).comp (measurable_const_mul c)
      norm_A_low := fun _ => ?_
      norm_A := ?_
      norm_B := ?_
      aspect_low := ?_
      aspect := ?_
      chi_low := hχ.1
      chi_high := hχ.2
      supp := transposed_supp hτ hτ1 hn hp H _ _ }
  · have h1 := H.indep.precomp (Equiv.prodComm (Fin M.p) (Fin n)).injective
    exact h1.comp (fun _ x => c * x) fun _ => measurable_const_mul c
  · exact (by linarith : τ₀ / 2 ≤ (M.p : ℝ) / n).trans hnA.ge
  · rw [hi2]; exact hnA.le.trans (by linarith)
  · rw [hi2]; exact hnB
  · change τ₀ / 2 * (M.p : ℝ) ≤ n
    have h1 : τ₀ * (M.p : ℝ) ≤ n := (le_inv_mul_iff₀ hτ).mp H.aspect
    nlinarith
  · change (n : ℝ) ≤ (τ₀ / 2)⁻¹ * M.p
    have h1 : (n : ℝ) ≤ τ₀⁻¹ * M.p := (le_inv_mul_iff₀ hτ).mpr H.aspect_low
    rw [hi2]
    nlinarith [mul_pos (inv_pos.mpr hτ) hp']

end Transposed

end AnisotropicLocalLaws
