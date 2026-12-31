import AnisotropicLocalLaws.Component.ExteriorBounds
import AnisotropicLocalLaws.Dyson.SupportData
import AnisotropicLocalLaws.Ridge.Linearization

/-! # Analytic continuation near zero

`mExt` extends the deterministic Stieltjes integral to complex arguments.
`ext_disk` gives inverse identities and norm bounds on a disk separated from the support.
`MExt_differentiableAt` proves complex differentiability there, and `ridge_equations`
gives real scalar equations and the deterministic ridge inverse at zero.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexConjugate
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]

/-- `m(z) = (p/n) ∫ (t - z)⁻¹ F(dt)` for every complex `z`, `F = detLaw B A`. -/
noncomputable def mExt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ :=
  (yr p n : ℂ) * stieltjes (detLaw B A) z

/-- `q(z) = n⁻¹ Tr[A (I + m(z) A)⁻¹]`. -/
noncomputable def qExt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : ℂ := phi A (mExt B A z)

/-- `M(z) = (B + (q(z) - z) I)⁻¹`. -/
noncomputable def MExt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) : Matrix p p ℂ :=
  Mof B z (qExt B A z)

/-! ### Conjugation -/

theorem Rof_conj {A : Matrix n n ℝ} (hA : Aᵀ = A) (u : ℂ) : Rof A (conj u) = (Rof A u)ᴴ := by
  have hAH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  rw [Rof, Rof, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hAH]
  rfl

theorem phi_conj {A : Matrix n n ℝ} (hA : Aᵀ = A) (u : ℂ) : phi A (conj u) = conj (phi A u) := by
  have hAH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  have h1 : cx A * (Rof A u)ᴴ = (Rof A u * cx A)ᴴ := by rw [Matrix.conjTranspose_mul, hAH]
  have h2 : conj (ninv n) = ninv n := by simp [ninv]
  rw [phi, phi, Rof_conj hA, h1, Matrix.trace_conjTranspose, map_mul, h2, Matrix.trace_mul_comm]
  rfl

theorem Mof_conj {B : Matrix p p ℝ} (hB : Bᵀ = B) (z q : ℂ) :
    Mof B (conj z) (conj q) = (Mof B z q)ᴴ := by
  have hBH : (cx B)ᴴ = cx B := real_symmetric_matrix_hermitian B hB
  rw [Mof, Mof, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hBH, ← map_sub]
  rfl

/-- `m(z̄) = conj m(z)`. -/
theorem mExt_conj (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) :
    mExt B A (conj z) = conj (mExt B A z) := by
  rw [mExt, mExt, map_mul, Complex.conj_ofReal]
  congr 1
  change ∫ t : ℝ, ((t : ℂ) - conj z)⁻¹ ∂(detLaw B A) = conj (∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂(detLaw B A))
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp

theorem qExt_conj (B : Matrix p p ℝ) {A : Matrix n n ℝ} (hA : Aᵀ = A) (z : ℂ) :
    qExt B A (conj z) = conj (qExt B A z) := by
  rw [qExt, mExt_conj, phi_conj hA, qExt]

/-- `M(z̄) = M(z)*`. -/
theorem MExt_conj {B : Matrix p p ℝ} (hB : Bᵀ = B) {A : Matrix n n ℝ} (hA : Aᵀ = A) (z : ℂ) :
    MExt B A (conj z) = (MExt B A z)ᴴ := by
  rw [MExt, qExt_conj B hA, Mof_conj hB, MExt]

section Main
variable [Nonempty p] [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z : ℂ}

theorem detLaw_isLimitLaw (hB : Bᵀ = B) (hA : Aᵀ = A) : IsLimitLaw B A (detLaw B A) :=
  ⟨inferInstance, fun _ hz => mdet_eq_detLaw hB hA hz⟩

/-- `mExt = mdet` on the upper half plane. -/
theorem mExt_eq_mdet (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) : mExt B A z = mdet B A z :=
  (mdet_rep hB hA z hz).symm

/-- In the upper half plane, MExt equals the matrix obtained from the scalar Dyson solution. -/
theorem MExt_eq (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) :
    MExt B A z = Mof B z (phi A (mdet B A z)) := by rw [MExt, qExt, mExt_eq_mdet hB hA hz]

omit [Nonempty p] [Nonempty n] in
/-- At a real point `m` is real. -/
theorem mExt_ofReal (x : ℝ) : mExt B A (x : ℂ) = (mReal p n (detLaw B A) x : ℂ) := by
  rw [mExt, stieltjes_ofReal_eq_stj, mReal]; push_cast; rfl

omit [Nonempty p] [Nonempty n] in
theorem mExt_differentiableAt {τ : ℝ} (h0 : τ ≤ Metric.infDist 0 (detLaw B A).support)
    (hz : ‖z‖ < τ) : DifferentiableAt ℂ (mExt B A) z := by
  have h1 := stieltjes_differentiableOn_ball (detLaw B A) (E := 0) (ae_dist_of_infDist h0)
  rw [Complex.ofReal_zero] at h1
  exact (h1.differentiableAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))).const_mul _

omit [Nonempty p] [Nonempty n] in
theorem qExt_differentiableAt (hm : DifferentiableAt ℂ (mExt B A) z)
    (hR : IsUnit (1 + mExt B A z • cx A)) : DifferentiableAt ℂ (qExt B A) z :=
  (phi_hasDerivAt A hR).differentiableAt.comp z hm

omit [Nonempty p] [Nonempty n] in
theorem MExt_differentiableAt_of (hm : DifferentiableAt ℂ (mExt B A) z)
    (hR : IsUnit (1 + mExt B A z • cx A))
    (hM : IsUnit (cx B + (qExt B A z - z) • (1 : Matrix p p ℂ))) :
    DifferentiableAt ℂ (MExt B A) z := by
  have h1 := (qExt_differentiableAt hm hR).hasDerivAt
  exact (matrix_inverse_hasDerivAt
    (((h1.sub (hasDerivAt_id z)).smul_const (1 : Matrix p p ℂ)).const_add (cx B)) hM).differentiableAt

variable {τ τ₀ : ℝ}

omit [Nonempty p] [Nonempty n] in
/-- `dist(x, supp F) ≥ τ/2` for `|x| ≤ τ/2`. -/
theorem infDist_half (h0 : τ ≤ Metric.infDist 0 (detLaw B A).support) {x : ℝ} (hx : |x| ≤ τ / 2) :
    τ / 2 ≤ Metric.infDist x (detLaw B A).support := by
  have h := Metric.infDist_le_infDist_add_dist (s := (detLaw B A).support) (x := 0) (y := x)
  rw [Real.dist_eq, zero_sub, abs_neg] at h
  linarith

omit [Nonempty p] [Nonempty n] in
/-- The part of the disk above the axis lies in `Θ̃^out(τ, τ/2)`. -/
theorem disk_mem_ThetaOut (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (h0 : τ ≤ Metric.infDist 0 (detLaw B A).support) (hz : ‖z‖ ≤ τ / 2) (hi : 0 < z.im) :
    z ∈ ThetaOut (detLaw B A) τ (τ / 2) := by
  have h1 : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hτ1
  have hr := (Complex.abs_re_le_norm z).trans hz
  have h2 := ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans hz
  exact ⟨by linarith, infDist_half h0 hr, hi, by linarith⟩

/-- For real `|x| ≤ τ/2` separated from the support, `I + m(x)A` and `B + (q(x) - x)I`
are invertible and `m(x) = n⁻¹ Tr M(x)`. -/
theorem ext_real (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (h00 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (h0 : τ ≤ Metric.infDist 0 (detLaw B A).support) {x : ℝ} (hx : |x| ≤ τ / 2) :
    IsUnit (1 + mExt B A x • cx A) ∧
      IsUnit (cx B + (qExt B A x - x) • (1 : Matrix p p ℂ)) ∧
      mExt B A x = ninv n * Matrix.trace (MExt B A x) := by
  obtain ⟨h1, h2, -, h4, -⟩ := hReal_mem_DomPlus hB hA (detLaw_isLimitLaw hB hA)
    (c := 8 * τ₀⁻¹ ^ 2 * (1 + (|x| + 1))) (half_pos hτ)
    (ae_dist_of_infDist (infDist_half h0 hx)) fun η hη hη1 => by
      refine (norm_h_le hB hA (by rw [zpt_im]; exact hη) h00 h01 hnA hnB hy2).trans ?_
      have := norm_zpt_le x η
      rw [abs_of_pos hη] at this
      gcongr; linarith
  have hh : (hReal p A (detLaw B A) x : ℂ) = x - qExt B A x := by
    rw [hReal, qExt, mExt_ofReal, phi_ofReal]; push_cast; rfl
  have h5 := (mem_admD_iff.mp h2.1).1
  rw [hh, show (0 : ℂ) - (x - qExt B A x) = qExt B A x - x by ring] at h5
  refine ⟨by rw [mExt_ofReal]; exact h1, h5, ?_⟩
  rw [MExt, Mof_shift, ← hh, mExt_ofReal, ← h4, ← extMtC_ofReal, extMtC]

/-- If the support is separated from zero by τ, then on `|z| < τ/2` both resolvent matrices
are invertible, `m(z) = n⁻¹ Tr M(z)`, and `‖M(z)‖ + ‖R(z)‖ ≤ Kext τ τ₀ (τ/2)`
under the stated matrix norm and aspect ratio bounds. -/
theorem ext_disk (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h00 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (h0 : τ ≤ Metric.infDist 0 (detLaw B A).support) (hz : ‖z‖ < τ / 2) :
    IsUnit (1 + mExt B A z • cx A) ∧
      IsUnit (cx B + (qExt B A z - z) • (1 : Matrix p p ℂ)) ∧
      mExt B A z = ninv n * Matrix.trace (MExt B A z) ∧
      ‖MExt B A z‖ + ‖Rof A (mExt B A z)‖ ≤ Kext τ τ₀ (τ / 2) := by
  have upper : ∀ w : ℂ, ‖w‖ < τ / 2 → 0 < w.im →
      IsUnit (1 + mExt B A w • cx A) ∧
      IsUnit (cx B + (qExt B A w - w) • (1 : Matrix p p ℂ)) ∧
      mExt B A w = ninv n * Matrix.trace (MExt B A w) ∧
      ‖MExt B A w‖ + ‖Rof A (mExt B A w)‖ ≤ Kext τ τ₀ (τ / 2) := by
    intro w hw hi
    have h1 := mdet_spec hB hA hi
    rw [MExt_eq hB hA hi, qExt, mExt_eq_mdet hB hA hi]
    exact ⟨isUnit_one_add_smul hA h1.1, isUnit_M hB hA hi, h1.2,
      ext_norm_bounds hB hA (detLaw_isLimitLaw hB hA) hτ hτ1 h00 h01 (half_pos hτ) (by linarith)
        hnA hnB hy1 hy2 (disk_mem_ThetaOut hτ hτ1 h0 hw.le hi)⟩
  rcases lt_trichotomy z.im 0 with hi | hi | hi
  · -- the lower half plane, by conjugation
    have hAH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
    have hBH : (cx B)ᴴ = cx B := real_symmetric_matrix_hermitian B hB
    obtain ⟨h1, h2, h3, h4⟩ := upper (conj z) (by rwa [Complex.norm_conj])
      (by rw [Complex.conj_im]; linarith)
    have e1 : (1 + mExt B A (conj z) • cx A)ᴴ = 1 + mExt B A z • cx A := by
      rw [mExt_conj, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, hAH]
      simp
    have e2 : (cx B + (qExt B A (conj z) - conj z) • (1 : Matrix p p ℂ))ᴴ =
        cx B + (qExt B A z - z) • 1 := by
      rw [qExt_conj B hA, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, hBH, ← map_sub]
      simp
    refine ⟨e1 ▸ (Matrix.isUnit_conjTranspose _).mpr h1, e2 ▸ (Matrix.isUnit_conjTranspose _).mpr h2,
      ?_, ?_⟩
    · rw [mExt_conj, MExt_conj hB hA, Matrix.trace_conjTranspose] at h3
      have h5 := congrArg conj h3
      have h2' : conj (ninv n) = ninv n := by simp [ninv]
      rwa [Complex.conj_conj, map_mul, h2', Complex.star_def, Complex.conj_conj] at h5
    · rwa [mExt_conj, MExt_conj hB hA, Rof_conj hA, Matrix.l2_opNorm_conjTranspose,
        Matrix.l2_opNorm_conjTranspose] at h4
  · -- a real point, as a limit from above
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext rfl (by simp [hi])⟩
    have hx : |x| < τ / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs] at hz
    obtain ⟨h1, h2, h3⟩ := ext_real hB hA hτ h00 h01 hnA hnB hy2 h0 hx.le
    refine ⟨h1, h2, h3, ?_⟩
    have hm := mExt_differentiableAt (B := B) (A := A) h0 (z := x) (by linarith)
    have c1 := (MExt_differentiableAt_of hm h1 h2).continuousAt
    have c2 : ContinuousAt (fun w => Rof A (mExt B A w)) x :=
      (matrix_inverse_hasDerivAt ((hm.hasDerivAt.smul_const (cx A)).const_add 1) h1).continuousAt
    have hl : Tendsto (fun η : ℝ => zpt x η) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have h : Continuous fun η : ℝ => zpt x η := by unfold zpt; fun_prop
      have h' := h.tendsto 0
      rw [show zpt x 0 = (x : ℂ) by simp [zpt]] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ((c1.norm.add c2.norm).tendsto.comp hl) ?_
    have hn : ∀ᶠ η : ℝ in 𝓝[>] 0, ‖zpt x η‖ < τ / 2 :=
      hl.norm.eventually_lt_const hz
    filter_upwards [hn, self_mem_nhdsWithin] with η h4 h5
    exact (upper _ h4 (by rw [zpt_im]; exact h5)).2.2.2
  · exact upper z hz hi

/-- MExt is complex differentiable at each point of `|z| < τ/2` under the support gap
and deterministic bounds. -/
theorem MExt_differentiableAt (hB : Bᵀ = B) (hA : Aᵀ = A) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h00 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹) (hnB : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (h0 : τ ≤ Metric.infDist 0 (detLaw B A).support) (hz : ‖z‖ < τ / 2) :
    DifferentiableAt ℂ (MExt B A) z := by
  obtain ⟨h1, h2, -, -⟩ := ext_disk hB hA hτ hτ1 h00 h01 hnA hnB hy1 hy2 h0 hz
  exact MExt_differentiableAt_of (mExt_differentiableAt h0 (by linarith)) h1 h2

/-! ### The values at `0` -/

/-- `m₀ = m_V(0)`. -/
noncomputable def ridgeM0 (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ℝ := mReal p n (detLaw B A) 0

/-- `q₀ = q_V(0)`. -/
noncomputable def ridgeQ0 (B : Matrix p p ℝ) (A : Matrix n n ℝ) : ℝ := phiReal A (ridgeM0 B A)

omit [Nonempty p] [Nonempty n] in
theorem mExt_zero : mExt B A 0 = (ridgeM0 B A : ℂ) := by
  have h := mExt_ofReal (B := B) (A := A) 0
  rwa [Complex.ofReal_zero] at h

omit [Nonempty p] [Nonempty n] in
theorem qExt_zero : qExt B A 0 = (ridgeQ0 B A : ℂ) := by rw [qExt, mExt_zero, phi_ofReal, ridgeQ0]

omit [Nonempty p] [Nonempty n] in
/-- `M(0) = (B + q₀)⁻¹`, a real matrix. -/
theorem MExt_zero : MExt B A 0 = cx (B + ridgeQ0 B A • (1 : Matrix p p ℝ))⁻¹ := by
  rw [MExt, qExt_zero, Mof, sub_zero, ← cx_nonsing_inv]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

omit [Nonempty p] in
/-- `‖Σ^{-1/2}‖² = ‖Σ⁻¹‖`. -/
theorem IsRoot.norm_inv_sq {Sg Sh : Matrix p p ℝ} (h : IsRoot Sg Sh) :
    ‖cx Sh⁻¹‖ ^ 2 = ‖cx Sg⁻¹‖ := by
  have hH : (cx Sh⁻¹)ᴴ = cx Sh⁻¹ := real_symmetric_matrix_hermitian _ h.inv_symm
  have e : cx Sg⁻¹ = cx Sh⁻¹ * cx Sh⁻¹ := by
    rw [← h.inv_sq]; exact Matrix.map_mul (f := Complex.ofRealHom)
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (cx Sh⁻¹)
  rw [hH] at h1
  rw [e, h1, pow_two]

/-- At zero, the two scalar trace equations hold and `I + m₀A` and `V + q₀Σ` are invertible.
The deterministic ridge inverse equals `Σ^{-1/2} M(0) Σ^{-1/2}` and has norm at most
`τ₀⁻¹ Kext τ τ₀ (τ/2)`. -/
theorem ridge_equations {Sg Sh V : Matrix p p ℝ} (h : IsRoot Sg Sh) (hV : Vᵀ = V) (hA : Aᵀ = A)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (h00 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hnA : ‖cx A‖ ≤ τ₀⁻¹)
    (hnB : ‖cx (ridgeB Sh V)‖ ≤ τ₀⁻¹) (hnS : ‖cx Sg⁻¹‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (h0 : τ ≤ Metric.infDist 0 (detLaw (ridgeB Sh V) A).support) :
    IsUnit (1 + ridgeM0 (ridgeB Sh V) A • A) ∧ IsUnit (V + ridgeQ0 (ridgeB Sh V) A • Sg) ∧
      ridgeM0 (ridgeB Sh V) A = (Fintype.card n : ℝ)⁻¹ *
        Matrix.trace (Sg * (V + ridgeQ0 (ridgeB Sh V) A • Sg)⁻¹) ∧
      ridgeQ0 (ridgeB Sh V) A = (Fintype.card n : ℝ)⁻¹ *
        Matrix.trace (A * (1 + ridgeM0 (ridgeB Sh V) A • A)⁻¹) ∧
      cx (ridgeQbar Sg V (ridgeQ0 (ridgeB Sh V) A)) =
        cx Sh⁻¹ * MExt (ridgeB Sh V) A 0 * cx Sh⁻¹ ∧
      ‖cx (ridgeQbar Sg V (ridgeQ0 (ridgeB Sh V) A))‖ ≤ τ₀⁻¹ * Kext τ τ₀ (τ / 2) := by
  have hB := ridgeB_symm h hV
  set B := ridgeB Sh V with hBdef
  obtain ⟨h1, h2, h3, h4⟩ := ext_disk (z := 0) hB hA hτ hτ1 h00 h01 hnA hnB hy1 hy2 h0
    (by rw [norm_zero]; exact half_pos hτ)
  have hQ : ridgeQbar Sg V (ridgeQ0 B A) = Sh⁻¹ * (B + ridgeQ0 B A • 1)⁻¹ * Sh⁻¹ := ridgeQbar_eq h _
  have hQc : cx (ridgeQbar Sg V (ridgeQ0 B A)) = cx Sh⁻¹ * MExt B A 0 * cx Sh⁻¹ := by
    rw [hQ, MExt_zero]
    exact (Matrix.map_mul (f := Complex.ofRealHom)).trans
      (congrArg (· * cx Sh⁻¹) (Matrix.map_mul (f := Complex.ofRealHom)))
  refine ⟨?_, ?_, ?_, rfl, hQc, ?_⟩
  · rw [mExt_zero, ← cx_one_add_real_smul] at h1
    exact (isUnit_cx_iff_real _).mp h1
  · have e : V + ridgeQ0 B A • Sg = Sh * (B + ridgeQ0 B A • 1) * Sh := by
      rw [add_comm B, hBdef, conj_add_ridgeB h, Matrix.mul_smul, Matrix.smul_mul, mul_one, h.sq,
        add_comm]
    have h5 : IsUnit (B + ridgeQ0 B A • (1 : Matrix p p ℝ)) := by
      rw [← isUnit_cx_iff_real]
      rw [qExt_zero, sub_zero] at h2
      convert h2 using 1
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [e]
    exact (h.unit.mul h5).mul h.unit
  · rw [mExt_zero, MExt_zero, trace_cx, ninv_eq_ofReal, ← Complex.ofReal_mul] at h3
    have h6 := Complex.ofReal_injective h3
    have e : Matrix.trace (Sg * (V + ridgeQ0 B A • Sg)⁻¹) =
        Matrix.trace (B + ridgeQ0 B A • (1 : Matrix p p ℝ))⁻¹ := by
      have e1 : (V + ridgeQ0 B A • Sg)⁻¹ = Sh⁻¹ * (B + ridgeQ0 B A • 1)⁻¹ * Sh⁻¹ := hQ
      rw [e1, Matrix.trace_mul_comm, ← h.sq]
      have e2 : Sh⁻¹ * (B + ridgeQ0 B A • 1)⁻¹ * Sh⁻¹ * (Sh * Sh) =
          Sh⁻¹ * ((B + ridgeQ0 B A • 1)⁻¹ * ((Sh⁻¹ * Sh) * Sh)) := by simp only [mul_assoc]
      rw [e2, h.inv_mul, one_mul, Matrix.trace_mul_comm, mul_assoc, h.mul_inv, mul_one]
    rw [e]; exact h6
  · rw [hQc]
    have h5 : ‖MExt B A 0‖ ≤ Kext τ τ₀ (τ / 2) := by linarith [norm_nonneg (Rof A (mExt B A 0))]
    calc _ ≤ ‖cx Sh⁻¹‖ * ‖MExt B A 0‖ * ‖cx Sh⁻¹‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ = ‖cx Sh⁻¹‖ ^ 2 * ‖MExt B A 0‖ := by ring
      _ ≤ _ := by
          rw [h.norm_inv_sq]
          exact mul_le_mul hnS h5 (norm_nonneg _) (by positivity)

end Main
end AnisotropicLocalLaws
