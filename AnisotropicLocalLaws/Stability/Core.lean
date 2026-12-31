import AnisotropicLocalLaws.BoundedSupport.LargeHeight

/-! # Scalar residual factorization and stability estimates

`resid_factor` factors the scalar residual through the difference from a solution.
`D_lower` bounds the stability determinant using imaginary parts.
`large_eta_stab_stieltjes` controls approximate solutions at large height.
`edge_stab` gives a square-root stability estimate from quadratic and grid hypotheses.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Factor
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {w : ℂ}

/-- `S₁(u) = n⁻¹ Tr M_u M(w)`, with `M_u = (B - (w - φ(u)))⁻¹`. -/
noncomputable def Sfac1 (B : Matrix p p ℝ) (A : Matrix n n ℝ) (w u m : ℂ) : ℂ :=
  ninv n * Matrix.trace (Mof B w (phi A u) * Mof B w (phi A m))

/-- `S₂(u) = n⁻¹ Tr A R_u A R(w)`, with `R_u = (I + uA)⁻¹`. -/
noncomputable def Sfac2 (A : Matrix n n ℝ) (u m : ℂ) : ℂ :=
  ninv n * Matrix.trace (cx A * Rof A u * cx A * Rof A m)

/-- The resolvent identity for `R`: `R_u - R_m = (m - u) R_u A R_m`. -/
theorem Rof_sub {u m : ℂ} (hu : IsUnit (1 + u • cx A)) (hm : IsUnit (1 + m • cx A)) :
    Rof A u - Rof A m = (m - u) • (Rof A u * cx A * Rof A m) := by
  have h1 : Rof A u * (1 + u • cx A) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have h2 : (1 + m • cx A) * Rof A m = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hm)
  calc Rof A u - Rof A m
      = Rof A u * (1 + m • cx A) * Rof A m - Rof A u * (1 + u • cx A) * Rof A m := by
        rw [mul_assoc, h2, mul_one, h1, one_mul]
    _ = Rof A u * ((1 + m • cx A) - (1 + u • cx A)) * Rof A m := by rw [mul_sub, sub_mul]
    _ = (m - u) • (Rof A u * cx A * Rof A m) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- If both inverses exist, `φ(u) - φ(m) = (m - u) S₂(u,m)`. -/
theorem phi_sub {u m : ℂ} (hu : IsUnit (1 + u • cx A)) (hm : IsUnit (1 + m • cx A)) :
    phi A u - phi A m = (m - u) * Sfac2 A u m := by
  rw [phi, phi, ← mul_sub, ← Matrix.trace_sub, ← mul_sub, Rof_sub hu hm, Sfac2, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  simp only [mul_assoc]; ring

/-- The resolvent identity for `M`: `M_q - M_{q'} = (q' - q) M_q M_{q'}`. -/
theorem Mof_sub {q q' : ℂ} (hq : IsUnit (cx B + (q - w) • (1 : Matrix p p ℂ)))
    (hq' : IsUnit (cx B + (q' - w) • (1 : Matrix p p ℂ))) :
    Mof B w q - Mof B w q' = (q' - q) • (Mof B w q * Mof B w q') := by
  have h1 : Mof B w q * (cx B + (q - w) • 1) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hq)
  have h2 : (cx B + (q' - w) • 1) * Mof B w q' = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hq')
  calc Mof B w q - Mof B w q'
      = Mof B w q * (cx B + (q' - w) • 1) * Mof B w q' -
          Mof B w q * (cx B + (q - w) • 1) * Mof B w q' := by
        rw [mul_assoc, h2, mul_one, h1, one_mul]
    _ = Mof B w q * ((cx B + (q' - w) • 1) - (cx B + (q - w) • 1)) * Mof B w q' := by
        rw [mul_sub, sub_mul]
    _ = (q' - q) • (Mof B w q * Mof B w q') := by
        rw [add_sub_add_left_eq_sub, ← sub_smul, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul]; congr 1; ring

/-- If m solves the scalar system and the inverses at u and m exist,
`Δ(u,w) = (u - m)(1 - S₁(u,m)S₂(u,m))`. -/
theorem resid_factor {u m : ℂ} (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hu : IsUnit (1 + u • cx A)) (hm : IsUnit (1 + m • cx A))
    (hMu : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ)))
    (hMm : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ))) :
    Resid B A u w = (u - m) * (1 - Sfac1 B A w u m * Sfac2 A u m) := by
  have hM := Mof_sub hMu hMm
  have hφ := phi_sub hu hm
  have e1 : ninv n * Matrix.trace (Mof B w (phi A u)) =
      m + (phi A m - phi A u) * Sfac1 B A w u m := by
    have : Mof B w (phi A u) = Mof B w (phi A m) +
        (phi A m - phi A u) • (Mof B w (phi A u) * Mof B w (phi A m)) := by
      rw [← hM]; abel
    rw [this, Matrix.trace_add, mul_add, ← hsol, Matrix.trace_smul, smul_eq_mul, Sfac1]; ring
  rw [Resid, e1]
  have : phi A m - phi A u = (u - m) * Sfac2 A u m := by
    rw [show phi A m - phi A u = -(phi A u - phi A m) by ring, hφ]; ring
  rw [this]; ring

end Factor


/-! ### Descent with a determinant lower bound -/

/-- If `Δ = ΛS ≤ δ`, `S ≥ cD - K₁Λ`, `0 ≤ Λ ≤ λ₁` and `K₁λ₁ ≤ cD/2`,
with `cD > 0` and `K₁ ≥ 0`, then `Λ ≤ 2δ/cD`. -/
theorem descent_point {Λ δ cD K₁ lam1 Δ S : ℝ} (hcD : 0 < cD) (hK : 0 ≤ K₁) (hΛ0 : 0 ≤ Λ)
    (hlam : K₁ * lam1 ≤ cD / 2) (hΛ : Λ ≤ lam1) (hΔ : Δ = Λ * S) (hS : cD - K₁ * Λ ≤ S)
    (hδ : Δ ≤ δ) : Λ ≤ 2 * δ / cD := by
  rw [le_div_iff₀ hcD]
  have h1 : K₁ * Λ ≤ cD / 2 := (mul_le_mul_of_nonneg_left hΛ hK).trans hlam
  have h2 : Λ * (cD - K₁ * Λ) ≤ Λ * S := mul_le_mul_of_nonneg_left hS hΛ0
  nlinarith

/-- A local error implication propagates down a sequence when the initial error,
successive increments and residual bounds fit within the fixed radius λ₁. -/
theorem descent (Λ δ : ℕ → ℝ) (J : ℕ) {cD lam1 ℓ : ℝ} (h0 : Λ 0 ≤ lam1)
    (hlip : ∀ j < J, Λ (j + 1) ≤ Λ j + ℓ) (hℓ : ℓ ≤ lam1 / 2)
    (hδ : ∀ j ≤ J, 2 * δ j / cD ≤ lam1 / 2)
    (hpt : ∀ j ≤ J, Λ j ≤ lam1 → Λ j ≤ 2 * δ j / cD) :
    ∀ j ≤ J, Λ j ≤ 2 * δ j / cD := by
  intro j
  induction j with
  | zero => intro hj; exact hpt 0 hj h0
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hδ j (by omega)
    exact hpt (j + 1) hj (by linarith [hlip j (by omega)])

/-- For `0 ≤ δ ≤ 1` and `cD > 0`, the bound `Λ ≤ 2δ/cD` implies
`Λ ≤ (4/cD) δ/(1 + √δ)`. -/
theorem stab_one_of_descent {Λ δ cD : ℝ} (hcD : 0 < cD) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : Λ ≤ 2 * δ / cD) : Λ ≤ 4 / cD * δ / (1 + √δ) := by
  have hs : √δ ≤ 1 := Real.sqrt_le_one.mpr hδ1
  have hs0 := Real.sqrt_nonneg δ
  refine h.trans ?_
  rw [div_le_div_iff₀ hcD (by linarith)]
  have e : 4 / cD * δ * cD = 4 * δ := by field_simp
  rw [e]
  nlinarith [mul_nonneg hδ0 hs0]


/-! ### Imaginary parts and the stability determinant -/

section DLower
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `|Tr X²| ≤ Σ |X_{ij}|²` (Cauchy-Schwarz). -/
theorem norm_trace_sq_le {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) :
    ‖Matrix.trace (X * X)‖ ≤ hs2 X := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hs2]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i j, ‖X i j * X j i‖ ≤ (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 := by
    intro i j; rw [norm_mul]; nlinarith [sq_nonneg (‖X i j‖ - ‖X j i‖)]
  calc ∑ i, ‖∑ j, X i j * X j i‖ ≤ ∑ i, ∑ j, (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)
    _ = ∑ a, ∑ b, ‖X a b‖ ^ 2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        rw [Finset.sum_comm (f := fun i j => ‖X j i‖ ^ 2)]; ring

/-- `Im Tr M = Im h · Σ|M_{ij}|²` for `M = (B - h)⁻¹`, `h = w - q`, `B` real symmetric. -/
theorem im_trace_Mof (hB : Bᵀ = B) {w q : ℂ} (hN : IsUnit (cx B + (q - w) • (1 : Matrix p p ℂ))) :
    (Matrix.trace (Mof B w q)).im = (w - q).im * hs2 (Mof B w q) := by
  set N : Matrix p p ℂ := cx B + (q - w) • 1
  set M := Mof B w q
  have hMN : M * N = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hN)
  have hNM : N * M = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hN)
  have hNH : Nᴴ = cx B + (star (q - w)) • 1 := by
    simp only [N, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      real_symmetric_matrix_hermitian B hB]
  have h1 : Nᴴ * Mᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hMN, Matrix.conjTranspose_one]
  have key : M - Mᴴ = (star (q - w) - (q - w)) • (M * Mᴴ) := by
    calc M - Mᴴ = M * Nᴴ * Mᴴ - M * N * Mᴴ := by rw [mul_assoc, h1, mul_one, hMN, one_mul]
      _ = M * (Nᴴ - N) * Mᴴ := by rw [mul_sub, sub_mul]
      _ = (star (q - w) - (q - w)) • (M * Mᴴ) := by
          rw [hNH]; simp only [N, add_sub_add_left_eq_sub, ← sub_smul, Matrix.mul_smul,
            Matrix.mul_one, Matrix.smul_mul]
  have ht := congrArg Matrix.trace key
  rw [Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_smul,
    trace_mul_conjTranspose_eq, smul_eq_mul] at ht
  have hi := congrArg Complex.im ht
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero] at hi
  rw [Complex.sub_im]
  linarith

/-- `Im Tr(AR) = -Im m · Σ|(AR)_{ij}|²` for `R = (I + mA)⁻¹`, `A` real symmetric. -/
theorem im_trace_ARof (hA : Aᵀ = A) {m : ℂ} (hR : IsUnit (1 + m • cx A)) :
    (Matrix.trace (cx A * Rof A m)).im = -m.im * hs2 (cx A * Rof A m) := by
  set R := Rof A m
  set X := cx A * R
  have hAH : (cx A)ᴴ = cx A := real_symmetric_matrix_hermitian A hA
  have h1 : (1 + m • cx A) * R = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR)
  have h2 : Rᴴ * (1 + star m • cx A) = 1 := by
    have := congrArg Matrix.conjTranspose h1
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hAH] at this
  have hXH : Xᴴ = Rᴴ * cx A := by rw [Matrix.conjTranspose_mul, hAH]
  have key : X - Xᴴ = (star m - m) • (Xᴴ * X) := by
    rw [hXH]
    calc cx A * R - Rᴴ * cx A
        = Rᴴ * (1 + star m • cx A) * (cx A * R) - Rᴴ * cx A * ((1 + m • cx A) * R) := by
          rw [h2, h1, one_mul, mul_one]
      _ = Rᴴ * ((1 + star m • cx A) * cx A - cx A * (1 + m • cx A)) * R := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = (star m - m) • (Rᴴ * cx A * (cx A * R)) := by
          simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul]
          rw [add_sub_add_left_eq_sub, ← sub_smul, Matrix.mul_smul, Matrix.smul_mul]
          simp only [mul_assoc]
  have ht := congrArg Matrix.trace key
  rw [Matrix.trace_sub, Matrix.trace_conjTranspose, Matrix.trace_smul, Matrix.trace_mul_comm Xᴴ,
    trace_mul_conjTranspose_eq, smul_eq_mul] at ht
  have hi := congrArg Complex.im ht
  simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, Complex.sub_re,
    Complex.conj_re] at hi
  linarith

theorem ninv_eq_real (ι : Type*) [Fintype ι] : ninv ι = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [ninv]

/-- For a scalar solution with positive imaginary parts and invertible resolvent matrices,
`|1 - S₁(m,m)S₂(m,m)| ≥ Im w / Im(w - φ(m))`. -/
theorem D_lower (hB : Bᵀ = B) (hA : Aᵀ = A) {w m : ℂ} (hw : 0 < w.im) (hm : 0 < m.im)
    (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hR : IsUnit (1 + m • cx A)) (hM : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ))) :
    w.im / (w - phi A m).im ≤ ‖1 - Sfac1 B A w m m * Sfac2 A m m‖ := by
  set M := Mof B w (phi A m)
  set X := cx A * Rof A m
  set c : ℝ := (Fintype.card n : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  set α := c * hs2 M
  set β := c * hs2 X
  have hα : 0 ≤ α := mul_nonneg hc (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)
  have hβ : 0 ≤ β := mul_nonneg hc (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    sq_nonneg _)
  have hn := ninv_eq_real n
  -- `Im m = α Im h`
  have hIm : m.im = (w - phi A m).im * α := by
    have := congrArg Complex.im hsol
    rw [hn, Complex.im_ofReal_mul, im_trace_Mof hB hM] at this
    rw [this]; simp only [α, c]; ring
  -- `Im h = η + β Im m`
  have hIh : (w - phi A m).im = w.im + m.im * β := by
    have hφ : (phi A m).im = c * (-m.im * hs2 X) := by
      rw [phi, hn, Complex.im_ofReal_mul, im_trace_ARof hA hR]
    rw [Complex.sub_im, hφ]; simp only [β]; ring
  have hhpos : 0 < (w - phi A m).im := by rw [hIh]; nlinarith
  -- `|S₁(m)| ≤ α`, `|S₂(m)| ≤ β`
  have hS1 : ‖Sfac1 B A w m m‖ ≤ α := by
    rw [Sfac1, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_trace_sq_le M) hc
  have hS2 : ‖Sfac2 A m m‖ ≤ β := by
    have e : cx A * Rof A m * cx A * Rof A m = X * X := by simp only [X, mul_assoc]
    rw [Sfac2, e, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_trace_sq_le X) hc
  -- `1 - αβ = η/Im h`
  have e1 : w.im / (w - phi A m).im = 1 - α * β := by
    rw [div_eq_iff hhpos.ne']
    have : (w - phi A m).im = w.im + (w - phi A m).im * α * β := by rw [← hIm]; linarith
    linarith
  rw [e1]
  have h3 : ‖Sfac1 B A w m m * Sfac2 A m m‖ ≤ α * β := by
    rw [norm_mul]; exact mul_le_mul hS1 hS2 (norm_nonneg _) hα
  have h4 : 1 - ‖Sfac1 B A w m m * Sfac2 A m m‖ ≤ ‖1 - Sfac1 B A w m m * Sfac2 A m m‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Sfac1 B A w m m * Sfac2 A m m)
    rw [norm_one] at this; exact this
  linarith

omit [DecidableEq n] in
/-- `|n⁻¹ Tr X| ≤ (|p|/n)‖X‖` for a `p × p` matrix. -/
theorem norm_ninv_trace_le' {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) :
    ‖ninv n * Matrix.trace X‖ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * ‖X‖) := by
  rw [norm_mul, ninv, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_trace_le X) (by positivity)

/-- If the relevant resolvent and matrix norms are at most `L ≥ 1` and `p ≤ Ln`,
then `|S₁(u,m)S₂(u,m) - S₁(m,m)S₂(m,m)| ≤ 2L¹² |u - m|`. -/
theorem S_pert {w u m : ℂ} {L : ℝ} (hL : 1 ≤ L)
    (hu : IsUnit (1 + u • cx A)) (hm : IsUnit (1 + m • cx A))
    (hMu : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ)))
    (hMm : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ)))
    (hnMu : ‖Mof B w (phi A u)‖ ≤ L) (hnM : ‖Mof B w (phi A m)‖ ≤ L)
    (hnRu : ‖Rof A u‖ ≤ L) (hnR : ‖Rof A m‖ ≤ L) (hnA : ‖cx A‖ ≤ L)
    (hpn : (Fintype.card p : ℝ) ≤ L * Fintype.card n) :
    ‖Sfac1 B A w u m * Sfac2 A u m - Sfac1 B A w m m * Sfac2 A m m‖ ≤ 2 * L ^ 12 * ‖u - m‖ := by
  have hL0 : 0 ≤ L := by linarith
  set c : ℝ := (Fintype.card n : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hcn : c * (Fintype.card n : ℝ) ≤ 1 := by
    rcases (Nat.cast_nonneg (Fintype.card n) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · rw [inv_mul_cancel₀ h.ne']
    · rw [← h]; simp
  have hcp : c * (Fintype.card p : ℝ) ≤ L := by
    calc c * (Fintype.card p : ℝ) ≤ c * (L * Fintype.card n) := mul_le_mul_of_nonneg_left hpn hc
      _ = L * (c * Fintype.card n) := by ring
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hcn hL0
      _ = L := mul_one L
  -- bounds on the four traces
  have hS2u : ‖Sfac2 A u m‖ ≤ L ^ 4 := by
    refine (norm_ninv_trace_le' _).trans ?_
    have h1 : ‖cx A * Rof A u * cx A * Rof A m‖ ≤ L ^ 4 := by
      calc _ ≤ ‖cx A * Rof A u * cx A‖ * ‖Rof A m‖ := norm_mul_le _ _
        _ ≤ (‖cx A * Rof A u‖ * ‖cx A‖) * ‖Rof A m‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ((‖cx A‖ * ‖Rof A u‖) * ‖cx A‖) * ‖Rof A m‖ := by gcongr; exact norm_mul_le _ _
        _ ≤ ((L * L) * L) * L := by gcongr
        _ = L ^ 4 := by ring
    calc c * ((Fintype.card n : ℝ) * ‖cx A * Rof A u * cx A * Rof A m‖)
        ≤ c * ((Fintype.card n : ℝ) * L ^ 4) := by gcongr
      _ = (c * Fintype.card n) * L ^ 4 := by ring
      _ ≤ 1 * L ^ 4 := mul_le_mul_of_nonneg_right hcn (by positivity)
      _ = L ^ 4 := one_mul _
  have hS1m : ‖Sfac1 B A w m m‖ ≤ L ^ 3 := by
    refine (norm_ninv_trace_le' _).trans ?_
    calc c * ((Fintype.card p : ℝ) * ‖Mof B w (phi A m) * Mof B w (phi A m)‖)
        ≤ c * ((Fintype.card p : ℝ) * (L * L)) := by
          gcongr; exact (norm_mul_le _ _).trans (mul_le_mul hnM hnM (norm_nonneg _) hL0)
      _ = (c * Fintype.card p) * (L * L) := by ring
      _ ≤ L * (L * L) := mul_le_mul_of_nonneg_right hcp (by positivity)
      _ = L ^ 3 := by ring
  -- the differences
  have hφ := phi_sub hu hm
  have hd1 : ‖Sfac1 B A w u m - Sfac1 B A w m m‖ ≤ L ^ 8 * ‖u - m‖ := by
    have e : Sfac1 B A w u m - Sfac1 B A w m m = (phi A m - phi A u) *
        (ninv n * Matrix.trace (Mof B w (phi A u) * Mof B w (phi A m) * Mof B w (phi A m))) := by
      rw [Sfac1, Sfac1, ← mul_sub, ← Matrix.trace_sub, ← sub_mul, Mof_sub hMu hMm,
        Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
    have e2 : phi A m - phi A u = (u - m) * Sfac2 A u m := by
      rw [show phi A m - phi A u = -(phi A u - phi A m) by ring, hφ]; ring
    rw [e, e2, norm_mul, norm_mul]
    have h3 : ‖ninv n * Matrix.trace (Mof B w (phi A u) * Mof B w (phi A m) * Mof B w (phi A m))‖
        ≤ L ^ 4 := by
      refine (norm_ninv_trace_le' _).trans ?_
      have h4 : ‖Mof B w (phi A u) * Mof B w (phi A m) * Mof B w (phi A m)‖ ≤ L ^ 3 := by
        calc _ ≤ ‖Mof B w (phi A u) * Mof B w (phi A m)‖ * ‖Mof B w (phi A m)‖ := norm_mul_le _ _
          _ ≤ (‖Mof B w (phi A u)‖ * ‖Mof B w (phi A m)‖) * ‖Mof B w (phi A m)‖ := by
              gcongr; exact norm_mul_le _ _
          _ ≤ (L * L) * L := by gcongr
          _ = L ^ 3 := by ring
      calc c * ((Fintype.card p : ℝ) * ‖Mof B w (phi A u) * Mof B w (phi A m) * Mof B w (phi A m)‖)
          ≤ c * ((Fintype.card p : ℝ) * L ^ 3) := by gcongr
        _ = (c * Fintype.card p) * L ^ 3 := by ring
        _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right hcp (by positivity)
        _ = L ^ 4 := by ring
    calc ‖u - m‖ * ‖Sfac2 A u m‖ * ‖ninv n * Matrix.trace (Mof B w (phi A u) *
          Mof B w (phi A m) * Mof B w (phi A m))‖ ≤ ‖u - m‖ * L ^ 4 * L ^ 4 := by gcongr
      _ = L ^ 8 * ‖u - m‖ := by ring
  have hd2 : ‖Sfac2 A u m - Sfac2 A m m‖ ≤ L ^ 6 * ‖u - m‖ := by
    have e : Sfac2 A u m - Sfac2 A m m = (m - u) *
        (ninv n * Matrix.trace (cx A * (Rof A u * cx A * Rof A m) * cx A * Rof A m)) := by
      rw [Sfac2, Sfac2, ← mul_sub, ← Matrix.trace_sub]
      have : cx A * Rof A u * cx A * Rof A m - cx A * Rof A m * cx A * Rof A m =
          cx A * (Rof A u - Rof A m) * cx A * Rof A m := by
        simp only [mul_sub, sub_mul]
      rw [this, Rof_sub hu hm, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]; ring
    rw [e, norm_mul, norm_sub_rev m u]
    have h3 : ‖ninv n * Matrix.trace (cx A * (Rof A u * cx A * Rof A m) * cx A * Rof A m)‖
        ≤ L ^ 6 := by
      refine (norm_ninv_trace_le' _).trans ?_
      have h4 : ‖cx A * (Rof A u * cx A * Rof A m) * cx A * Rof A m‖ ≤ L ^ 6 := by
        have hb : ∀ X Y : Matrix n n ℂ, ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := fun X Y => norm_mul_le X Y
        calc _ ≤ ‖cx A * (Rof A u * cx A * Rof A m) * cx A‖ * ‖Rof A m‖ := hb _ _
          _ ≤ (‖cx A * (Rof A u * cx A * Rof A m)‖ * ‖cx A‖) * ‖Rof A m‖ := by gcongr; exact hb _ _
          _ ≤ ((‖cx A‖ * ‖Rof A u * cx A * Rof A m‖) * ‖cx A‖) * ‖Rof A m‖ := by
              gcongr; exact hb _ _
          _ ≤ ((‖cx A‖ * ((‖Rof A u‖ * ‖cx A‖) * ‖Rof A m‖)) * ‖cx A‖) * ‖Rof A m‖ := by
              gcongr; exact (hb _ _).trans (by gcongr; exact hb _ _)
          _ ≤ ((L * ((L * L) * L)) * L) * L := by gcongr
          _ = L ^ 6 := by ring
      calc c * ((Fintype.card n : ℝ) * ‖cx A * (Rof A u * cx A * Rof A m) * cx A * Rof A m‖)
          ≤ c * ((Fintype.card n : ℝ) * L ^ 6) := by gcongr
        _ = (c * Fintype.card n) * L ^ 6 := by ring
        _ ≤ 1 * L ^ 6 := mul_le_mul_of_nonneg_right hcn (by positivity)
        _ = L ^ 6 := one_mul _
    calc ‖u - m‖ * ‖ninv n * Matrix.trace (cx A * (Rof A u * cx A * Rof A m) * cx A * Rof A m)‖
        ≤ ‖u - m‖ * L ^ 6 := by gcongr
      _ = L ^ 6 * ‖u - m‖ := by ring
  -- the product
  have e : Sfac1 B A w u m * Sfac2 A u m - Sfac1 B A w m m * Sfac2 A m m =
      (Sfac1 B A w u m - Sfac1 B A w m m) * Sfac2 A u m +
        Sfac1 B A w m m * (Sfac2 A u m - Sfac2 A m m) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hum := norm_nonneg (u - m)
  have hL9 : L ^ 9 ≤ L ^ 12 := pow_le_pow_right₀ hL (by norm_num)
  calc ‖Sfac1 B A w u m - Sfac1 B A w m m‖ * ‖Sfac2 A u m‖ +
        ‖Sfac1 B A w m m‖ * ‖Sfac2 A u m - Sfac2 A m m‖
      ≤ (L ^ 8 * ‖u - m‖) * L ^ 4 + L ^ 3 * (L ^ 6 * ‖u - m‖) := by gcongr
    _ = (L ^ 12 + L ^ 9) * ‖u - m‖ := by ring
    _ ≤ 2 * L ^ 12 * ‖u - m‖ := by nlinarith

end DLower

/-! ### Stability at large height -/

section Large
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `α_u = n⁻¹ Σ|(M_u)_{ij}|²`. -/
noncomputable def alphaOf (B : Matrix p p ℝ) (A : Matrix n n ℝ) (w u : ℂ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * hs2 (Mof B w (phi A u))

/-- `β_u = n⁻¹ Σ|(A R_u)_{ij}|²`. -/
noncomputable def betaOf (A : Matrix n n ℝ) (u : ℂ) : ℝ :=
  (Fintype.card n : ℝ)⁻¹ * hs2 (cx A * Rof A u)

theorem hs2_nonneg {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) : 0 ≤ hs2 X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem alphaOf_nonneg (B : Matrix p p ℝ) (A : Matrix n n ℝ) (w u : ℂ) : 0 ≤ alphaOf B A w u :=
  mul_nonneg (by positivity) (hs2_nonneg _)

theorem betaOf_nonneg (A : Matrix n n ℝ) (u : ℂ) : 0 ≤ betaOf A u :=
  mul_nonneg (by positivity) (hs2_nonneg _)

/-- **The numerical-range bound for Stieltjes-type `u`:** for real symmetric `A` with
`‖A‖ ≤ a`, if `Im u > 0` and `Im u ≥ κ|u|²` (for `u` the Stieltjes transform of a measure of
mass `y`, `κ = η/y`), then `‖(I + uA)⁻¹‖ ≤ 1/c'` with `c' = min(1/2, κ/(4a))`. -/
theorem norm_Rof_le_of_stieltjes {A : Matrix n n ℝ} (hA : Aᵀ = A) {u : ℂ} {κ a : ℝ}
    (hκ : 0 < κ) (ha : 0 < a) (hnA : ‖cx A‖ ≤ a) (hu0 : 0 < u.im) (hu : κ * ‖u‖ ^ 2 ≤ u.im) :
    ‖Rof A u‖ ≤ (min (1 / 2) (κ / (4 * a)))⁻¹ := by
  set c' := min (1 / 2) (κ / (4 * a))
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  set X : Matrix n n ℂ := 1 + u • cx A
  have hU : IsUnit X := isUnit_one_add_smul hA hu0
  have hXX : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU)
  have hHerm : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have key : ∀ w : n → ℂ, c' ^ 2 * vectorEnergy w ≤ vectorEnergy (X *ᵥ w) := by
    intro w
    set E := vectorEnergy w
    set s := star w ⬝ᵥ (cx A *ᵥ w)
    have hs : s.im = 0 := hHerm.im_star_dotProduct_mulVec_self w
    have hE : star w ⬝ᵥ w = (E : ℂ) := by
      simp only [E, vectorEnergy, dotProduct, Pi.star_apply, Complex.ofReal_sum,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.conj_mul']; rfl
    have hform : star w ⬝ᵥ (X *ᵥ w) = (E : ℂ) + u * s := by
      simp only [X, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul, hE, s]
    have hE0 : 0 ≤ E := vectorEnergy_nonneg w
    -- `|s| ≤ a E`
    have hsb : ‖s‖ ≤ a * E := by
      have hAw : vectorEnergy (cx A *ᵥ w) ≤ a ^ 2 * E := vectorEnergy_mulVec_le _ _ a ha.le hnA
      have hcs := norm_dotProduct_le_energy ((a : ℂ) • star w) (cx A *ᵥ w)
      rw [smul_dotProduct, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le] at hcs
      have hE2 : vectorEnergy ((a : ℂ) • star w) = a ^ 2 * E := by
        rw [vectorEnergy_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, Standing.energy_star]
      rw [hE2] at hcs
      have : a * ‖s‖ ≤ a * (a * E) := by nlinarith
      exact le_of_mul_le_mul_left this ha
    have hsre : |s.re| ≤ a * E := (Complex.abs_re_le_norm s).trans hsb
    have hlow : c' * E ≤ ‖star w ⬝ᵥ (X *ᵥ w)‖ := by
      rw [hform]
      have hsr : s = (s.re : ℂ) := by
        apply Complex.ext <;> simp [hs]
      by_cases hr : ‖u‖ * |s.re| ≤ E / 2
      · have : ‖(E : ℂ) + u * s‖ ≥ E - ‖u‖ * |s.re| := by
          have h1 : ‖(E : ℂ)‖ = E := by rw [Complex.norm_real, Real.norm_of_nonneg hE0]
          have h2 : ‖u * s‖ = ‖u‖ * |s.re| := by
            rw [norm_mul, hsr, Complex.norm_real, Real.norm_eq_abs]; simp
          have := norm_sub_norm_le ((E : ℂ)) (-(u * s))
          rw [sub_neg_eq_add, norm_neg] at this
          linarith
        have : c' ≤ 1 / 2 := min_le_left _ _
        nlinarith
      · rw [not_le] at hr
        have hs0 := abs_nonneg s.re
        have hu0' := norm_nonneg u
        have h5 : (‖u‖ * |s.re|) ^ 2 ≤ (‖u‖ ^ 2 * |s.re|) * (a * E) := by
          calc (‖u‖ * |s.re|) ^ 2 = (‖u‖ ^ 2 * |s.re|) * |s.re| := by ring
            _ ≤ (‖u‖ ^ 2 * |s.re|) * (a * E) := mul_le_mul_of_nonneg_left hsre (by positivity)
        have h6 : (E / 2) ^ 2 < (‖u‖ * |s.re|) ^ 2 := by nlinarith
        have hEpos : 0 < E := by
          rcases hE0.lt_or_eq with h | h
          · exact h
          · exfalso; rw [← h] at hsre hr; nlinarith
        have h7 : E / (4 * a) ≤ ‖u‖ ^ 2 * |s.re| := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have him : |((E : ℂ) + u * s).im| = u.im * |s.re| := by
          rw [hsr]; simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im,
            Complex.ofReal_re, zero_add, mul_zero]
          rw [abs_mul, abs_of_pos hu0]
        have h1 : |((E : ℂ) + u * s).im| ≤ ‖(E : ℂ) + u * s‖ := Complex.abs_im_le_norm _
        have h2 : c' ≤ κ / (4 * a) := min_le_right _ _
        have h3 : c' * E ≤ κ * (E / (4 * a)) := by
          calc c' * E ≤ κ / (4 * a) * E := mul_le_mul_of_nonneg_right h2 hE0
            _ = κ * (E / (4 * a)) := by ring
        have h4 : κ * (E / (4 * a)) ≤ u.im * |s.re| := by
          calc κ * (E / (4 * a)) ≤ κ * (‖u‖ ^ 2 * |s.re|) := mul_le_mul_of_nonneg_left h7 hκ.le
            _ = (κ * ‖u‖ ^ 2) * |s.re| := by ring
            _ ≤ u.im * |s.re| := mul_le_mul_of_nonneg_right hu hs0
        linarith
    have hamgm := norm_dotProduct_le_energy ((c' : ℂ) • star w) (X *ᵥ w)
    rw [smul_dotProduct, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc'.le] at hamgm
    have hE2 : vectorEnergy ((c' : ℂ) • star w) = c' ^ 2 * E := by
      rw [vectorEnergy_smul, Complex.norm_real, Real.norm_of_nonneg hc'.le, Standing.energy_star]
    rw [hE2] at hamgm
    nlinarith
  apply matrix_norm_le_of_energy _ _ (inv_nonneg.mpr hc'.le)
  intro v
  have h := key (X⁻¹ *ᵥ v)
  rw [Matrix.mulVec_mulVec, hXX, Matrix.one_mulVec] at h
  rw [inv_pow]
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  show vectorEnergy (X⁻¹ *ᵥ v) * c' ^ 2 ≤ vectorEnergy v
  linarith

/-- `Σ|M_{ij}|² ≥ p/K²` when `N M = 1` and `‖N‖ ≤ K` (each column of `M` has energy
`≥ 1/‖N‖²`). -/
theorem hs2_ge_of_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (N M : Matrix ι ι ℂ)
    (hNM : N * M = 1) {K : ℝ} (hK : 0 < K) (hN : ‖N‖ ≤ K) :
    (Fintype.card ι : ℝ) / K ^ 2 ≤ hs2 M := by
  have hcol : ∀ j, 1 / K ^ 2 ≤ ∑ i, ‖M i j‖ ^ 2 := by
    intro j
    set c := M *ᵥ Pi.single j 1
    have h1 : N *ᵥ c = Pi.single j 1 := by rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    have h2 := vectorEnergy_mulVec_le N c K hK.le hN
    rw [h1, energy_single_eq] at h2
    have hc : vectorEnergy c = ∑ i, ‖M i j‖ ^ 2 := by
      simp only [c, vectorEnergy, Matrix.mulVec_single_one, Matrix.col_apply]
    rw [div_le_iff₀ (by positivity), ← hc]; linarith
  rw [hs2, Finset.sum_comm]
  calc (Fintype.card ι : ℝ) / K ^ 2 = ∑ _j : ι, 1 / K ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := Finset.sum_le_sum fun j _ => hcol j

/-- **Mixed Cauchy-Schwarz:** `|Tr XY| ≤ (Σ|X_{ij}|²)^{1/2} (Σ|Y_{ij}|²)^{1/2}`. -/
theorem norm_trace_mul_le_hs {ι : Type*} [Fintype ι] (X Y : Matrix ι ι ℂ) :
    ‖Matrix.trace (X * Y)‖ ≤ √(hs2 X * hs2 Y) := by
  have h1 : ‖Matrix.trace (X * Y)‖ ≤ ∑ x : ι × ι, ‖X x.1 x.2‖ * ‖Y x.2 x.1‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => norm_mul _ _)))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun x => ‖X x.1 x.2‖) (fun x => ‖Y x.2 x.1‖)
  have e1 : ∑ x : ι × ι, ‖X x.1 x.2‖ ^ 2 = hs2 X := by rw [hs2, Fintype.sum_prod_type]
  have e2 : ∑ x : ι × ι, ‖Y x.2 x.1‖ ^ 2 = hs2 Y := by
    rw [hs2, Fintype.sum_prod_type, Finset.sum_comm]
  rw [e1, e2] at h2
  exact h1.trans ((le_abs_self _).trans (Real.abs_le_sqrt h2))

/-- Mixed Cauchy-Schwarz gives `|S₁(u,m)S₂(u,m)| ≤ √(α_u β_u α_m β_m)`. -/
theorem norm_S_prod_le (w u m : ℂ) :
    ‖Sfac1 B A w u m * Sfac2 A u m‖ ≤
      √((alphaOf B A w u * betaOf A u) * (alphaOf B A w m * betaOf A m)) := by
  set c : ℝ := (Fintype.card n : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hn := ninv_eq_real n
  have hS1 : ‖Sfac1 B A w u m‖ ^ 2 ≤ alphaOf B A w u * alphaOf B A w m := by
    have h : ‖Sfac1 B A w u m‖ ≤ c * √(hs2 (Mof B w (phi A u)) * hs2 (Mof B w (phi A m))) := by
      rw [Sfac1, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_hs _ _) hc
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hs2_nonneg _) (hs2_nonneg _))] at this
    refine this.trans (le_of_eq ?_)
    simp only [alphaOf, c]; ring
  have hS2 : ‖Sfac2 A u m‖ ^ 2 ≤ betaOf A u * betaOf A m := by
    have e : cx A * Rof A u * cx A * Rof A m = (cx A * Rof A u) * (cx A * Rof A m) := by
      simp only [mul_assoc]
    have h : ‖Sfac2 A u m‖ ≤ c * √(hs2 (cx A * Rof A u) * hs2 (cx A * Rof A m)) := by
      rw [Sfac2, e, norm_mul, hn, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (norm_trace_mul_le_hs _ _) hc
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (hs2_nonneg _) (hs2_nonneg _))] at this
    refine this.trans (le_of_eq ?_)
    simp only [betaOf, c]; ring
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  rw [norm_mul, mul_pow]
  calc ‖Sfac1 B A w u m‖ ^ 2 * ‖Sfac2 A u m‖ ^ 2
      ≤ (alphaOf B A w u * alphaOf B A w m) * (betaOf A u * betaOf A m) :=
        mul_le_mul hS1 hS2 (sq_nonneg _)
          (mul_nonneg (alphaOf_nonneg _ _ _ _) (alphaOf_nonneg _ _ _ _))
    _ = _ := by ring

/-- `√(xy) ≤ (x + y)/2`, i.e. `√((1-s)(1-t)) ≤ 1 - (s+t)/2`. -/
theorem sqrt_mul_le_avg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(x * y) ≤ (x + y) / 2 := by
  have h : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith [sq_nonneg (x - y)]
  calc √(x * y) ≤ √(((x + y) / 2) ^ 2) := Real.sqrt_le_sqrt h
    _ = (x + y) / 2 := Real.sqrt_sq (by linarith)

/-- With both inverses defined, the imaginary-part balance is
`(1 - α_u β_u) Im u = α_u Im w + Im Δ(u,w)`. -/
theorem im_balance (hB : Bᵀ = B) (hA : Aᵀ = A) {w u : ℂ} (hR : IsUnit (1 + u • cx A))
    (hM : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ))) :
    (1 - alphaOf B A w u * betaOf A u) * u.im =
      alphaOf B A w u * w.im + (Resid B A u w).im := by
  have hn := ninv_eq_real n
  have h1 : (Resid B A u w).im = u.im -
      (Fintype.card n : ℝ)⁻¹ * ((w - phi A u).im * hs2 (Mof B w (phi A u))) := by
    rw [Resid, Complex.sub_im, hn, Complex.im_ofReal_mul, im_trace_Mof hB hM]
  have h2 : (w - phi A u).im = w.im + u.im * betaOf A u := by
    rw [Complex.sub_im, phi, hn, Complex.im_ofReal_mul, im_trace_ARof hA hR, betaOf]; ring
  rw [h1, h2, alphaOf]; ring

/-- `α_u ≥ (p/n)/K²` when `‖B‖ + |h_u| ≤ K` (from `hs2_ge_of_inv`). -/
theorem alphaOf_ge [Nonempty p] {w u : ℂ} {K : ℝ} (hK : 0 < K)
    (hM : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ)))
    (hKu : ‖cx B‖ + ‖w - phi A u‖ ≤ K) :
    (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) / K ^ 2) ≤ alphaOf B A w u := by
  set N : Matrix p p ℂ := cx B + (phi A u - w) • 1
  have hNM : N * Mof B w (phi A u) = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM)
  have hN : ‖N‖ ≤ K := by
    refine (norm_add_le _ _).trans ((add_le_add le_rfl ((norm_smul_le _ _).trans ?_)).trans hKu)
    rw [norm_one, mul_one, norm_sub_rev]
  exact mul_le_mul_of_nonneg_left (hs2_ge_of_inv N _ hNM hK hN) (by positivity)

/-- At height at least one, suppose m solves the scalar system, both imaginary parts
are positive and at most Y, and `‖B‖ + |w - φ(u)| ≤ K`, with the same bound at m.
A residual `δ ≤ (p/n)/(2K²)` gives `|u - m| ≤ 2Y K² δ/(p/n)`. -/
theorem large_eta_stab [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {w u m : ℂ}
    {δ K Y : ℝ} (hw : 1 ≤ w.im) (hu : 0 < u.im) (hm : 0 < m.im) (huY : u.im ≤ Y)
    (hmY : m.im ≤ Y) (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hMu : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ)))
    (hMm : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ)))
    (hK : 0 < K) (hKu : ‖cx B‖ + ‖w - phi A u‖ ≤ K) (hKm : ‖cx B‖ + ‖w - phi A m‖ ≤ K)
    (hΔ : ‖Resid B A u w‖ ≤ δ)
    (hδ : δ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) / K ^ 2) / 2) :
    ‖u - m‖ ≤ 2 * Y / ((Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) / K ^ 2)) * δ := by
  set a0 := (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) / K ^ 2)
  have ha0 : 0 < a0 := by
    have : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
    have : (0 : ℝ) < Fintype.card p := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hY : 0 < Y := hu.trans_le huY
  have hRu := isUnit_one_add_smul hA hu
  have hRm := isUnit_one_add_smul hA hm
  have hαu := alphaOf_ge hK hMu hKu
  have hαm := alphaOf_ge hK hMm hKm
  have hβu := betaOf_nonneg A u
  have hβm := betaOf_nonneg A m
  set αu := alphaOf B A w u
  set αm := alphaOf B A w m
  -- `s = 1 - α_u β_u ≥ a₀/(2Y)`
  have hbu := im_balance hB hA hRu hMu
  have hr : |(Resid B A u w).im| ≤ δ := (Complex.abs_im_le_norm _).trans hΔ
  have hs1 : αu / 2 ≤ (1 - αu * betaOf A u) * u.im := by
    rw [hbu]
    have : αu ≤ αu * w.im := by nlinarith
    have := neg_abs_le (Resid B A u w).im
    linarith
  have hs : a0 / (2 * Y) ≤ 1 - αu * betaOf A u := by
    have hs0 : 0 ≤ 1 - αu * betaOf A u := by
      by_contra h; have h' := lt_of_not_ge h; nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- `t = 1 - αβ ≥ a₀/(2Y)`
  have hbm := im_balance hB hA hRm hMm
  have hres0 : Resid B A m w = 0 := by rw [Resid, ← hsol, sub_self]
  rw [hres0, Complex.zero_im, add_zero] at hbm
  have ht : a0 / (2 * Y) ≤ 1 - αm * betaOf A m := by
    have ht1 : αm ≤ (1 - αm * betaOf A m) * m.im := by rw [hbm]; nlinarith
    have ht0 : 0 ≤ 1 - αm * betaOf A m := by
      by_contra h; have h' := lt_of_not_ge h; nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- `|S₁S₂| ≤ 1 - a₀/(2Y)`
  have hP : ‖Sfac1 B A w u m * Sfac2 A u m‖ ≤ 1 - a0 / (2 * Y) := by
    refine (norm_S_prod_le w u m).trans ((sqrt_mul_le_avg (mul_nonneg (alphaOf_nonneg _ _ _ _) hβu)
      (mul_nonneg (alphaOf_nonneg _ _ _ _) hβm)).trans ?_)
    linarith
  -- the factorization
  have hfac := resid_factor hsol hRu hRm hMu hMm
  have h1P : a0 / (2 * Y) ≤ ‖1 - Sfac1 B A w u m * Sfac2 A u m‖ := by
    have := norm_sub_norm_le (1 : ℂ) (Sfac1 B A w u m * Sfac2 A u m)
    rw [norm_one] at this; linarith
  rw [hfac, norm_mul] at hΔ
  have key : ‖u - m‖ * (a0 / (2 * Y)) ≤ δ :=
    (mul_le_mul_of_nonneg_left h1P (norm_nonneg _)).trans hΔ
  have e : 2 * Y / a0 * δ = δ / (a0 / (2 * Y)) := by field_simp
  rw [e, le_div_iff₀ (by positivity)]
  exact key

/-- `Im h_u > 0` makes `B - h_u` invertible (for `Im u > 0`, `Im φ(u) ≤ 0`). -/
theorem isUnit_Mof_of_im [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) {w u : ℂ} (hw : 0 < w.im)
    (hu : 0 < u.im) : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ)) := by
  have hR := isUnit_one_add_smul hA hu
  have hφ : (phi A u).im ≤ 0 := by
    rw [phi, ninv_eq_real, Complex.im_ofReal_mul, im_trace_ARof hA hR]
    have := hs2_nonneg (cx A * Rof A u)
    have : (0 : ℝ) ≤ (Fintype.card n : ℝ)⁻¹ := by positivity
    have : 0 ≤ u.im * hs2 (cx A * Rof A u) := mul_nonneg hu.le (by assumption)
    have e : (Fintype.card n : ℝ)⁻¹ * (-u.im * hs2 (cx A * Rof A u)) =
        -((Fintype.card n : ℝ)⁻¹ * (u.im * hs2 (cx A * Rof A u))) := by ring
    rw [e, neg_nonpos]; positivity
  have hpos : 0 < (w - phi A u).im := by rw [Complex.sub_im]; linarith
  have e : cx B + (phi A u - w) • (1 : Matrix p p ℂ) = cx B - (w - phi A u) • 1 := by
    rw [sub_eq_add_neg (cx B), ← neg_smul, neg_sub]
  rw [e]
  exact hermitian_upper_shift_isUnit _ _ (real_symmetric_matrix_hermitian B hB) hpos

/-- At height at least one, Stieltjes inequalities and a matrix norm bound give
`|u - m| ≤ 2Y K² δ/(p/n)` for a sufficiently small residual, where
`K = ‖B‖ + |w| + a/min(1/2, κ/(4a))`. -/
theorem large_eta_stab_stieltjes [Nonempty p] [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A)
    {w u m : ℂ} {δ κ a Y : ℝ} (hw : 1 ≤ w.im) (hu : 0 < u.im) (hm : 0 < m.im)
    (hκ : 0 < κ) (ha : 0 < a) (hnA : ‖cx A‖ ≤ a)
    (huκ : κ * ‖u‖ ^ 2 ≤ u.im) (hmκ : κ * ‖m‖ ^ 2 ≤ m.im) (huY : ‖u‖ ≤ Y) (hmY : ‖m‖ ≤ Y)
    (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m))) (hΔ : ‖Resid B A u w‖ ≤ δ)
    (hδ : δ ≤ (Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) /
      (‖cx B‖ + ‖w‖ + a * (min (1 / 2) (κ / (4 * a)))⁻¹) ^ 2) / 2) :
    ‖u - m‖ ≤ 2 * Y / ((Fintype.card n : ℝ)⁻¹ * ((Fintype.card p : ℝ) /
      (‖cx B‖ + ‖w‖ + a * (min (1 / 2) (κ / (4 * a)))⁻¹) ^ 2)) * δ := by
  set c' := min (1 / 2) (κ / (4 * a))
  have hc' : 0 < c' := lt_min (by norm_num) (by positivity)
  set K := ‖cx B‖ + ‖w‖ + a * c'⁻¹
  have hK : 0 < K := by positivity
  have hw0 : 0 < w.im := by linarith
  have hKof : ∀ v : ℂ, 0 < v.im → κ * ‖v‖ ^ 2 ≤ v.im → ‖cx B‖ + ‖w - phi A v‖ ≤ K := by
    intro v hv hvκ
    have hR := norm_Rof_le_of_stieltjes hA hκ ha hnA hv hvκ
    have h1 : ‖phi A v‖ ≤ a * c'⁻¹ :=
      (norm_phi_le v).trans (mul_le_mul hnA hR (norm_nonneg _) ha.le)
    have h2 := norm_sub_le w (phi A v)
    simp only [K]; linarith
  exact large_eta_stab hB hA hw hu hm ((Complex.im_le_norm u).trans huY)
    ((Complex.im_le_norm m).trans hmY) hsol (isUnit_Mof_of_im hB hA hw0 hu)
    (isUnit_Mof_of_im hB hA hw0 hm) hK (hKof u hu huκ) (hKof m hm hmκ) hΔ hδ

end Large


/-! ### Stability from local deterministic bounds -/

section PartIII
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- `Im φ(m) ≤ 0` for `Im m > 0`. -/
theorem im_phi_nonpos (hA : Aᵀ = A) {m : ℂ} (hm : 0 < m.im) : (phi A m).im ≤ 0 := by
  have hR := isUnit_one_add_smul hA hm
  rw [phi, ninv_eq_real, Complex.im_ofReal_mul, im_trace_ARof hA hR]
  have : 0 ≤ m.im * hs2 (cx A * Rof A m) := mul_nonneg hm.le (hs2_nonneg _)
  have e : (Fintype.card n : ℝ)⁻¹ * (-m.im * hs2 (cx A * Rof A m)) =
      -((Fintype.card n : ℝ)⁻¹ * (m.im * hs2 (cx A * Rof A m))) := by ring
  rw [e, neg_nonpos]; positivity

/-- `Im h ≤ C Im w` with `Im w, Im m > 0` forces `C > 0`. -/
theorem C_pos_of_imh (hA : Aᵀ = A) {w m : ℂ} {C : ℝ} (hw : 0 < w.im) (hm : 0 < m.im)
    (hC : (w - phi A m).im ≤ C * w.im) : 0 < C := by
  have hφ := im_phi_nonpos hA hm
  rw [Complex.sub_im] at hC
  by_contra hc; push Not at hc; nlinarith

/-- For a scalar solution with positive imaginary parts,
`Im(w - φ(m)) ≤ C Im w` implies `|1 - S₁(m,m)S₂(m,m)| ≥ 1/C`. -/
theorem D_lower_of_imh (hB : Bᵀ = B) (hA : Aᵀ = A) {w m : ℂ} {C : ℝ} (hw : 0 < w.im)
    (hm : 0 < m.im) (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hR : IsUnit (1 + m • cx A)) (hM : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ)))
    (hC : (w - phi A m).im ≤ C * w.im) :
    1 / C ≤ ‖1 - Sfac1 B A w m m * Sfac2 A m m‖ := by
  have hD := D_lower hB hA hw hm hsol hR hM
  have hφ := im_phi_nonpos hA hm
  have hh : 0 < (w - phi A m).im := by rw [Complex.sub_im]; linarith
  have hCpos := C_pos_of_imh hA hw hm hC
  refine le_trans ?_ hD
  rw [div_le_div_iff₀ hCpos hh]
  linarith

/-- A determinant lower bound, resolvent norm bounds and closeness within λ₁ give
`|u - m| ≤ 2δ/cD` when the residual is at most δ and `2L¹²λ₁ ≤ cD/2`. -/
theorem point_fact {w u m : ℂ} {L cD δ lam1 : ℝ} (hL : 1 ≤ L) (hcD : 0 < cD)
    (hsol : m = ninv n * Matrix.trace (Mof B w (phi A m)))
    (hu : IsUnit (1 + u • cx A)) (hm : IsUnit (1 + m • cx A))
    (hMu : IsUnit (cx B + (phi A u - w) • (1 : Matrix p p ℂ)))
    (hMm : IsUnit (cx B + (phi A m - w) • (1 : Matrix p p ℂ)))
    (hnMu : ‖Mof B w (phi A u)‖ ≤ L) (hnM : ‖Mof B w (phi A m)‖ ≤ L)
    (hnRu : ‖Rof A u‖ ≤ L) (hnR : ‖Rof A m‖ ≤ L) (hnA : ‖cx A‖ ≤ L)
    (hpn : (Fintype.card p : ℝ) ≤ L * Fintype.card n)
    (hD : cD ≤ ‖1 - Sfac1 B A w m m * Sfac2 A m m‖) (hΔ : ‖Resid B A u w‖ ≤ δ)
    (hlam : 2 * L ^ 12 * lam1 ≤ cD / 2) (hΛ : ‖u - m‖ ≤ lam1) :
    ‖u - m‖ ≤ 2 * δ / cD := by
  have hfac := resid_factor hsol hu hm hMu hMm
  have hP := S_pert hL hu hm hMu hMm hnMu hnM hnRu hnR hnA hpn
  have hS : cD - 2 * L ^ 12 * ‖u - m‖ ≤ ‖1 - Sfac1 B A w u m * Sfac2 A u m‖ := by
    have e : (1 : ℂ) - Sfac1 B A w m m * Sfac2 A m m = (1 - Sfac1 B A w u m * Sfac2 A u m) +
        (Sfac1 B A w u m * Sfac2 A u m - Sfac1 B A w m m * Sfac2 A m m) := by ring
    have := norm_add_le (1 - Sfac1 B A w u m * Sfac2 A u m)
      (Sfac1 B A w u m * Sfac2 A u m - Sfac1 B A w m m * Sfac2 A m m)
    rw [← e] at this
    linarith
  have hL12 : 0 ≤ 2 * L ^ 12 := by positivity
  exact descent_point hcD hL12 (norm_nonneg _) hlam hΛ (by rw [hfac, norm_mul]) hS hΔ

/-- Along a grid, a determinant lower bound and local resolvent bounds give
`|u_j - m_j| ≤ 2δ_j/cD`, provided the initial error, increments and residuals are small. -/
theorem stab_of_D [Nonempty n] (hB : Bᵀ = B) (hA : Aᵀ = A) (w u m : ℕ → ℂ) (δ : ℕ → ℝ) (J : ℕ)
    {cD L lam1 ℓ : ℝ} (hL : 1 ≤ L) (hcD : 0 < cD)
    (hw : ∀ j ≤ J, 0 < (w j).im) (hu : ∀ j ≤ J, 0 < (u j).im) (hm : ∀ j ≤ J, 0 < (m j).im)
    (hsol : ∀ j ≤ J, m j = ninv n * Matrix.trace (Mof B (w j) (phi A (m j))))
    (hD : ∀ j ≤ J, cD ≤ ‖1 - Sfac1 B A (w j) (m j) (m j) * Sfac2 A (m j) (m j)‖)
    (hΔ : ∀ j ≤ J, ‖Resid B A (u j) (w j)‖ ≤ δ j)
    (hpert : ∀ j ≤ J, ‖u j - m j‖ ≤ lam1 →
      ‖Mof B (w j) (phi A (u j))‖ ≤ L ∧ ‖Mof B (w j) (phi A (m j))‖ ≤ L ∧
      ‖Rof A (u j)‖ ≤ L ∧ ‖Rof A (m j)‖ ≤ L)
    (hnA : ‖cx A‖ ≤ L) (hpn : (Fintype.card p : ℝ) ≤ L * Fintype.card n)
    (h0 : ‖u 0 - m 0‖ ≤ lam1)
    (hlip : ∀ j < J, ‖u (j + 1) - m (j + 1)‖ ≤ ‖u j - m j‖ + ℓ) (hℓ : ℓ ≤ lam1 / 2)
    (hδ : ∀ j ≤ J, 2 * δ j / cD ≤ lam1 / 2) (hlam : 2 * L ^ 12 * lam1 ≤ cD / 2) :
    ∀ j ≤ J, ‖u j - m j‖ ≤ 2 * δ j / cD := by
  refine descent (fun j => ‖u j - m j‖) δ J h0 hlip hℓ hδ ?_
  intro j hj hΛ
  obtain ⟨h1, h2, h3, h4⟩ := hpert j hj hΛ
  exact point_fact hL hcD (hsol j hj) (isUnit_one_add_smul hA (hu j hj))
    (isUnit_one_add_smul hA (hm j hj)) (isUnit_Mof_of_im hB hA (hw j hj) (hu j hj))
    (isUnit_Mof_of_im hB hA (hw j hj) (hm j hj)) h1 h2 h3 h4 hnA hpn (hD j hj) (hΔ j hj) hlam hΛ

end PartIII




/-! ### Quadratic estimates near an edge -/

section PartI

/-- From `|P - Q||P + Q| ≤ X`: `d(2|Q| - d) ≤ X` and `d² ≤ X + 2|Q|d`, with `d = |P - Q|`. -/
theorem edge_quadratic_real {P Q : ℂ} {X : ℝ} (h : ‖P - Q‖ * ‖P + Q‖ ≤ X) :
    ‖P - Q‖ * (2 * ‖Q‖ - ‖P - Q‖) ≤ X ∧ ‖P - Q‖ ^ 2 ≤ X + 2 * ‖Q‖ * ‖P - Q‖ := by
  have hd := norm_nonneg (P - Q)
  have e1 : (2 : ℂ) * Q = (P + Q) - (P - Q) := by ring
  have e2 : P - Q = (P + Q) - 2 * Q := by ring
  have h1 : 2 * ‖Q‖ ≤ ‖P + Q‖ + ‖P - Q‖ := by
    have := norm_sub_le (P + Q) (P - Q)
    rw [← e1, norm_mul] at this; simpa using this
  have h2 : ‖P - Q‖ ≤ ‖P + Q‖ + 2 * ‖Q‖ := by
    have := norm_sub_le (P + Q) (2 * Q)
    rw [← e2, norm_mul] at this; simpa using this
  constructor
  · calc ‖P - Q‖ * (2 * ‖Q‖ - ‖P - Q‖) ≤ ‖P - Q‖ * ‖P + Q‖ :=
          mul_le_mul_of_nonneg_left (by linarith) hd
      _ ≤ X := h
  · calc ‖P - Q‖ ^ 2 = ‖P - Q‖ * ‖P - Q‖ := sq _
      _ ≤ ‖P - Q‖ * (‖P + Q‖ + 2 * ‖Q‖) := mul_le_mul_of_nonneg_left h2 hd
      _ = ‖P - Q‖ * ‖P + Q‖ + 2 * ‖Q‖ * ‖P - Q‖ := by ring
      _ ≤ X + 2 * ‖Q‖ * ‖P - Q‖ := by linarith

/-- For nonnegative d and q, `d² ≤ X + 2qd` and `q² < 4X`
imply `d ≤ (2 + √5)√X`. -/
theorem edge_a {d q X : ℝ} (hd : 0 ≤ d) (hq : 0 ≤ q) (h : d ^ 2 ≤ X + 2 * q * d)
    (hlt : q ^ 2 < 4 * X) : d ≤ (2 + √5) * √X := by
  have hX : 0 ≤ X := by nlinarith [sq_nonneg q]
  set t := √X
  have ht : t ^ 2 = X := Real.sq_sqrt hX
  have ht0 : 0 ≤ t := Real.sqrt_nonneg X
  set r := √5
  have hr : r ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg 5
  have hr2 : 2 < r := by nlinarith
  have hqt : q < 2 * t := by
    by_contra hc; push Not at hc; nlinarith
  have htpos : 0 < t := by nlinarith
  by_contra hc
  push Not at hc
  have h1 : 0 < (d - (2 + r) * t) * (d - (2 - r) * t) :=
    mul_pos (by linarith) (by nlinarith)
  have h2 : 2 * q * d ≤ 4 * t * d := by nlinarith
  nlinarith

/-- For `d ≥ 0` and `q > 0`, the bounds `d(2q - d) ≤ X`, `4X ≤ q²` and `d < 7q/4`
imply `d < q/4` and `d ≤ X/q`. -/
theorem edge_b {d q X : ℝ} (hd : 0 ≤ d) (hq : 0 < q) (h : d * (2 * q - d) ≤ X)
    (h4 : 4 * X ≤ q ^ 2) (h7 : d < 7 * q / 4) : d < q / 4 ∧ d ≤ X / q := by
  have hq4 : d < q / 4 := by
    by_contra hc; push Not at hc
    have : 0 ≤ (d - q / 4) * (7 * q / 4 - d) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨hq4, ?_⟩
  rw [le_div_iff₀ hq]
  nlinarith

/-- `X/q ≤ √X/2` when `4X ≤ q²`, `q > 0`. -/
theorem div_le_half_sqrt {X q : ℝ} (hX : 0 ≤ X) (hq : 0 < q) (h4 : 4 * X ≤ q ^ 2) :
    X / q ≤ √X / 2 := by
  have ht := Real.sq_sqrt hX
  have ht0 := Real.sqrt_nonneg X
  have h2 : 2 * √X ≤ q := by
    by_contra hc; push Not at hc; nlinarith
  rw [div_le_iff₀ hq]
  nlinarith

/-- In the regime `4Γδ ≤ |Q|²`, a quadratic bound and `|P - Q| < 7|Q|/4` give
`|P - Q| < |Q|/4` and linear and square-root bounds for Λ. -/
theorem edge_point_G {P Q : ℂ} {Λ δ Γ c8 : ℝ} (hc8 : 0 ≤ c8) (hX : 0 ≤ Γ * δ) (hq : 0 < ‖Q‖)
    (hquad : ‖P - Q‖ * ‖P + Q‖ ≤ Γ * δ) (hchi : Λ ≤ c8 * ‖P - Q‖ + δ)
    (h4 : 4 * (Γ * δ) ≤ ‖Q‖ ^ 2) (h7 : ‖P - Q‖ < 7 * ‖Q‖ / 4) :
    ‖P - Q‖ < ‖Q‖ / 4 ∧ Λ ≤ c8 * (Γ * δ / ‖Q‖) + δ ∧
      c8 * (Γ * δ / ‖Q‖) + δ ≤ c8 * ((2 + √5) * √(Γ * δ)) + δ := by
  obtain ⟨h1, h2⟩ := edge_b (norm_nonneg _) hq (edge_quadratic_real hquad).1 h4 h7
  refine ⟨h1, hchi.trans (by gcongr), ?_⟩
  have h3 := div_le_half_sqrt hX hq h4
  have h5 : √(Γ * δ) / 2 ≤ (2 + √5) * √(Γ * δ) := by
    have := Real.sqrt_nonneg (Γ * δ); have := Real.sqrt_nonneg 5; nlinarith
  gcongr
  exact h3.trans h5

/-- In the regime `|Q|² < 4Γδ`, the quadratic and comparison bounds give
`Λ ≤ c₈(2 + √5)√(Γδ) + δ`. -/
theorem edge_point_G' {P Q : ℂ} {Λ δ Γ c8 : ℝ} (hc8 : 0 ≤ c8)
    (hquad : ‖P - Q‖ * ‖P + Q‖ ≤ Γ * δ) (hchi : Λ ≤ c8 * ‖P - Q‖ + δ)
    (hlt : ‖Q‖ ^ 2 < 4 * (Γ * δ)) : Λ ≤ c8 * ((2 + √5) * √(Γ * δ)) + δ :=
  hchi.trans (by
    gcongr
    exact edge_a (norm_nonneg _) (norm_nonneg _) (edge_quadratic_real hquad).2 hlt)

/-- Quadratic estimates propagate along a sequence with small increments and residuals.
Before the specified threshold, `|P - Q| < |Q|/4` and Λ has a linear residual bound;
after it, Λ has a square-root residual bound. Throughout, `Λ ≤ λ₂/2`. -/
theorem edge_induction (P Q : ℕ → ℂ) (Λ δ : ℕ → ℝ) (j1 j2 J : ℕ) {Γ c8 lam2 ℓ ε : ℝ}
    (hΓ : 0 ≤ Γ) (hc8 : 0 ≤ c8) (hℓ : ℓ ≤ lam2 / 2) (hδ : ∀ j, 0 ≤ δ j)
    (hpt : ∀ j, j1 ≤ j → j ≤ J → Λ j ≤ lam2 →
      ‖P j - Q j‖ * ‖P j + Q j‖ ≤ Γ * δ j ∧ Λ j ≤ c8 * ‖P j - Q j‖ + δ j)
    (hlip : ∀ j, j1 ≤ j → j < J → Λ (j + 1) ≤ Λ j + ℓ)
    (hmove : ∀ j, j1 ≤ j → j < J → Λ j ≤ lam2 → Λ (j + 1) ≤ lam2 →
      ‖P (j + 1) - Q (j + 1)‖ ≤ ‖P j - Q j‖ + ε ∧ ‖Q j‖ ≤ ‖Q (j + 1)‖ + ε)
    (hthr : ∀ j, j1 ≤ j → j ≤ J → (j ≤ j2 ↔ 4 * (Γ * δ j) ≤ ‖Q j‖ ^ 2))
    (hqpos : ∀ j, j1 ≤ j → j ≤ j2 → 0 < ‖Q j‖ ∧ 2 * ε ≤ ‖Q j‖)
    (hsmall : ∀ j, j1 ≤ j → j ≤ J → c8 * ((2 + √5) * √(Γ * δ j)) + δ j ≤ lam2 / 2)
    (hb1 : Λ j1 ≤ lam2 / 2) (hb2 : ‖P j1 - Q j1‖ < ‖Q j1‖ / 4) :
    ∀ j, j1 ≤ j → j ≤ J → Λ j ≤ lam2 / 2 ∧
      (j ≤ j2 → ‖P j - Q j‖ < ‖Q j‖ / 4 ∧ Λ j ≤ c8 * (Γ * δ j / ‖Q j‖) + δ j) ∧
      (j2 < j → Λ j ≤ c8 * ((2 + √5) * √(Γ * δ j)) + δ j) := by
  have hX : ∀ j, 0 ≤ Γ * δ j := fun j => mul_nonneg hΓ (hδ j)
  have hlam0 : ∀ j, j1 ≤ j → j ≤ J → 0 ≤ lam2 := fun j hj hjJ => by
    have := hsmall j hj hjJ
    have : 0 ≤ c8 * ((2 + √5) * √(Γ * δ j)) := by positivity
    linarith [hδ j]
  -- the core claim: `Λ_j ≤ λ₂/2`, and `d_j < |Q_j|/4` up to `j₂`
  have core : ∀ j, j1 ≤ j → j ≤ J → Λ j ≤ lam2 / 2 ∧ (j ≤ j2 → ‖P j - Q j‖ < ‖Q j‖ / 4) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => intro _; exact ⟨hb1, fun _ => hb2⟩
    | succ j hj ih =>
      intro hjJ
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hl0 := hlam0 j hj (by omega)
      have hΛ1 : Λ (j + 1) ≤ lam2 := by linarith [hlip j hj (by omega)]
      obtain ⟨hquad, hchi⟩ := hpt (j + 1) (by omega) hjJ hΛ1
      by_cases hj2 : j + 1 ≤ j2
      · obtain ⟨hqp, hqε⟩ := hqpos (j + 1) (by omega) hj2
        obtain ⟨hm1, hm2⟩ := hmove j hj (by omega) (by linarith) hΛ1
        have hd0 := ih2 (by omega)
        have h7 : ‖P (j + 1) - Q (j + 1)‖ < 7 * ‖Q (j + 1)‖ / 4 := by linarith
        have h4 := (hthr (j + 1) (by omega) hjJ).mp hj2
        obtain ⟨g1, g2, g3⟩ := edge_point_G hc8 (hX _) hqp hquad hchi h4 h7
        exact ⟨by linarith [hsmall (j + 1) (by omega) hjJ], fun _ => g1⟩
      · have hlt : ‖Q (j + 1)‖ ^ 2 < 4 * (Γ * δ (j + 1)) := by
          by_contra hc; push Not at hc
          exact hj2 ((hthr (j + 1) (by omega) hjJ).mpr hc)
        have := edge_point_G' hc8 hquad hchi hlt
        exact ⟨by linarith [hsmall (j + 1) (by omega) hjJ], fun h => absurd h hj2⟩
  intro j hj hjJ
  obtain ⟨c1, c2⟩ := core j hj hjJ
  have hΛ : Λ j ≤ lam2 := by linarith [hlam0 j hj hjJ]
  obtain ⟨hquad, hchi⟩ := hpt j hj hjJ hΛ
  refine ⟨c1, fun hj2 => ?_, fun hj2 => ?_⟩
  · have hqp := (hqpos j hj hj2).1
    have h4 := (hthr j hj hjJ).mp hj2
    have hd := c2 hj2
    obtain ⟨g1, g2, -⟩ := edge_point_G hc8 (hX _) hqp hquad hchi h4 (by linarith)
    exact ⟨g1, g2⟩
  · have hlt : ‖Q j‖ ^ 2 < 4 * (Γ * δ j) := by
      by_contra hc; push Not at hc
      exact absurd ((hthr j hj hjJ).mpr hc) (by omega)
    exact edge_point_G' hc8 hquad hchi hlt

/-- A linear bound `Λ ≤ c₈Γδ/q + δ`, with `4Γδ ≤ q²`, gives
`Λ ≤ (c₈Γ(cg + 1) + B)δ/(g + √δ)` under the stated positivity and comparison bounds. -/
theorem edge_conclusion_G {Λ δ q g Γ c8 cg B : ℝ} (hδ : 0 < δ) (hg : 0 ≤ g) (hΓ : 1 / 4 ≤ Γ)
    (hc8 : 0 ≤ c8) (hgq : g ≤ cg * q) (hB : g + √δ ≤ B) (hq : 0 < q)
    (h4 : 4 * (Γ * δ) ≤ q ^ 2) (hΛ : Λ ≤ c8 * (Γ * δ / q) + δ) :
    Λ ≤ (c8 * Γ * (cg + 1) + B) * δ / (g + √δ) := by
  have hs0 := Real.sqrt_nonneg δ
  have hS : 0 < g + √δ := by have := Real.sqrt_pos.mpr hδ; linarith
  have hsq : √δ ≤ q := by
    have h1 : δ ≤ q ^ 2 := by nlinarith
    calc √δ ≤ √(q ^ 2) := Real.sqrt_le_sqrt h1
      _ = q := Real.sqrt_sq hq.le
  have hSq : g + √δ ≤ (cg + 1) * q := by linarith
  rw [le_div_iff₀ hS]
  have e : Γ * δ / q * q = Γ * δ := div_mul_cancel₀ _ hq.ne'
  have hΓ0 : 0 ≤ Γ := by linarith
  have h1 : Γ * δ / q * (g + √δ) ≤ Γ * δ * (cg + 1) := by
    calc Γ * δ / q * (g + √δ) ≤ Γ * δ / q * ((cg + 1) * q) :=
          mul_le_mul_of_nonneg_left hSq (by positivity)
      _ = Γ * δ * (cg + 1) := by
        rw [show Γ * δ / q * ((cg + 1) * q) = Γ * δ / q * q * (cg + 1) by ring, e]
  calc Λ * (g + √δ) ≤ (c8 * (Γ * δ / q) + δ) * (g + √δ) := mul_le_mul_of_nonneg_right hΛ hS.le
    _ = c8 * (Γ * δ / q * (g + √δ)) + δ * (g + √δ) := by ring
    _ ≤ c8 * (Γ * δ * (cg + 1)) + δ * B := by gcongr
    _ = (c8 * Γ * (cg + 1) + B) * δ := by ring

/-- A square-root bound `Λ ≤ c₈(2 + √5)√(Γδ) + δ`, with `q² < 4Γδ`, gives a bound
of the form `Cδ/(g + √δ)` under the stated positivity and comparison bounds. -/
theorem edge_conclusion_G' {Λ δ q g Γ c8 cg B : ℝ} (hδ : 0 < δ) (hg : 0 ≤ g) (hΓ : 0 ≤ Γ)
    (hc8 : 0 ≤ c8) (hcg : 0 ≤ cg) (hgq : g ≤ cg * q) (hB : g + √δ ≤ B) (hq : 0 ≤ q)
    (hlt : q ^ 2 < 4 * (Γ * δ)) (hΛ : Λ ≤ c8 * ((2 + √5) * √(Γ * δ)) + δ) :
    Λ ≤ (c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + B) * δ / (g + √δ) := by
  have hs0 := Real.sqrt_nonneg δ
  have hS : 0 < g + √δ := by have := Real.sqrt_pos.mpr hδ; linarith
  have hmul : √(Γ * δ) = √Γ * √δ := Real.sqrt_mul hΓ δ
  have hG0 := Real.sqrt_nonneg Γ
  have hq2 : q ≤ 2 * (√Γ * √δ) := by
    have h1 : √(q ^ 2) ≤ √(4 * (Γ * δ)) := Real.sqrt_le_sqrt hlt.le
    rw [Real.sqrt_sq hq, Real.sqrt_mul (by norm_num), hmul,
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have hSA : g + √δ ≤ (2 * cg * √Γ + 1) * √δ := by
    have : g ≤ cg * (2 * (√Γ * √δ)) := hgq.trans (mul_le_mul_of_nonneg_left hq2 hcg)
    nlinarith
  rw [le_div_iff₀ hS]
  rw [hmul] at hΛ
  calc Λ * (g + √δ) ≤ (c8 * ((2 + √5) * (√Γ * √δ)) + δ) * (g + √δ) :=
        mul_le_mul_of_nonneg_right hΛ hS.le
    _ = c8 * (2 + √5) * √Γ * (√δ * (g + √δ)) + δ * (g + √δ) := by ring
    _ ≤ c8 * (2 + √5) * √Γ * (√δ * ((2 * cg * √Γ + 1) * √δ)) + δ * B := by gcongr
    _ = (c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + B) * δ := by
        have : √δ * √δ = δ := Real.mul_self_sqrt hδ.le
        linear_combination (c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1)) * this

/-- The quadratic sequence hypotheses and comparison of g with the final |Q| give
`Λ_J ≤ Cδ_J/(g + √δ_J)` with the displayed explicit constant. -/
theorem edge_stab (P Q : ℕ → ℂ) (Λ δ : ℕ → ℝ) (j1 j2 J : ℕ) {Γ c8 lam2 ℓ ε g cg B : ℝ}
    (hΓ : 1 / 4 ≤ Γ) (hc8 : 0 ≤ c8) (hℓ : ℓ ≤ lam2 / 2) (hδ : ∀ j, 0 ≤ δ j)
    (hpt : ∀ j, j1 ≤ j → j ≤ J → Λ j ≤ lam2 →
      ‖P j - Q j‖ * ‖P j + Q j‖ ≤ Γ * δ j ∧ Λ j ≤ c8 * ‖P j - Q j‖ + δ j)
    (hlip : ∀ j, j1 ≤ j → j < J → Λ (j + 1) ≤ Λ j + ℓ)
    (hmove : ∀ j, j1 ≤ j → j < J → Λ j ≤ lam2 → Λ (j + 1) ≤ lam2 →
      ‖P (j + 1) - Q (j + 1)‖ ≤ ‖P j - Q j‖ + ε ∧ ‖Q j‖ ≤ ‖Q (j + 1)‖ + ε)
    (hthr : ∀ j, j1 ≤ j → j ≤ J → (j ≤ j2 ↔ 4 * (Γ * δ j) ≤ ‖Q j‖ ^ 2))
    (hqpos : ∀ j, j1 ≤ j → j ≤ j2 → 0 < ‖Q j‖ ∧ 2 * ε ≤ ‖Q j‖)
    (hsmall : ∀ j, j1 ≤ j → j ≤ J → c8 * ((2 + √5) * √(Γ * δ j)) + δ j ≤ lam2 / 2)
    (hb1 : Λ j1 ≤ lam2 / 2) (hb2 : ‖P j1 - Q j1‖ < ‖Q j1‖ / 4)
    (hJ : j1 ≤ J) (hδJ : 0 < δ J) (hg : 0 ≤ g) (hcg : 0 ≤ cg) (hgq : g ≤ cg * ‖Q J‖)
    (hB : g + √(δ J) ≤ B) :
    Λ J ≤ (c8 * Γ * (cg + 1) + c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + 2 * B) * δ J /
      (g + √(δ J)) := by
  have hΓ0 : 0 ≤ Γ := by linarith
  obtain ⟨-, hG, hG'⟩ := edge_induction P Q Λ δ j1 j2 J hΓ0 hc8 hℓ hδ hpt hlip hmove hthr hqpos
    hsmall hb1 hb2 J hJ le_rfl
  have hS : 0 < g + √(δ J) := by have := Real.sqrt_pos.mpr hδJ; linarith
  have hB0 : 0 ≤ B := by have := Real.sqrt_nonneg (δ J); linarith
  have hq : 0 < δ J / (g + √(δ J)) := div_pos hδJ hS
  have hC1 : 0 ≤ c8 * Γ * (cg + 1) + B := by positivity
  have hC2 : 0 ≤ c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) + B := by positivity
  have e : ∀ K : ℝ, K * δ J / (g + √(δ J)) = K * (δ J / (g + √(δ J))) := fun K => by ring
  rw [e]
  by_cases hj : J ≤ j2
  · obtain ⟨-, hΛ⟩ := hG hj
    have h := edge_conclusion_G hδJ hg hΓ hc8 hgq hB (hqpos J hJ hj).1
      ((hthr J hJ le_rfl).mp hj) hΛ
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hq.le)
    have : 0 ≤ c8 * (2 + √5) * √Γ * (2 * cg * √Γ + 1) := by positivity
    linarith
  · have hlt : ‖Q J‖ ^ 2 < 4 * (Γ * δ J) := by
      by_contra hc; push Not at hc; exact hj ((hthr J hJ le_rfl).mpr hc)
    have h := edge_conclusion_G' hδJ hg hΓ0 hc8 hcg hgq hB (norm_nonneg _) hlt
      (hG' (by omega))
    rw [e] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hq.le)
    have : 0 ≤ c8 * Γ * (cg + 1) := by positivity
    linarith

end PartI

end AnisotropicLocalLaws
