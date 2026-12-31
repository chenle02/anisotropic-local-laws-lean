import AnisotropicLocalLaws.LinearAlgebra.HeightFamily
import AnisotropicLocalLaws.Resolvent.Ward

/-! # Comparison of resolvents at different imaginary parts

`monoEta_im_le` compares quadratic imaginary parts along a vertical line.
`monotone_eta_diff` bounds the change of a bilinear resolvent form by diagonal imaginary parts.
`monotone_eta_explicit` gives a real-vector bound for heights η and η/L.
-/


open scoped Matrix Matrix.Norms.L2Operator BigOperators ComplexOrder

namespace AnisotropicLocalLaws

/-! ### Scalar and projected form inequalities -/

/-- A scalar inequality converts two energy identities and a height comparison
into a bound using the geometric mean of the quadratic imaginary parts. -/
theorem monoEta_real {η η' a a' b E1 E2 : ℝ} (hη' : 0 < η') (hle : η' ≤ η) (hE1 : 0 ≤ E1)
    (hE2 : 0 ≤ E2) (h1 : b = η * E1) (h2 : a' = η' * E2) (h3 : a' ≤ η / η' * a) :
    (η - η') * (√E2 * √E1) ≤ (η / η' - 1) * √(a * b) := by
  have h3' : η' * E2 ≤ η / η' * a := by rw [← h2]; exact h3
  have h4 : η' * E2 * η' ≤ η * a := by
    calc η' * E2 * η' ≤ η / η' * a * η' := mul_le_mul_of_nonneg_right h3' hη'.le
      _ = η * a * (η' / η') := by ring
      _ = η * a := by rw [div_self hη'.ne', mul_one]
  have h5 : E2 * E1 * η' ^ 2 ≤ a * b := by
    calc E2 * E1 * η' ^ 2 = η' * E2 * η' * E1 := by ring
      _ ≤ η * a * E1 := mul_le_mul_of_nonneg_right h4 hE1
      _ = a * b := by rw [h1]; ring
  have e : √E2 * √E1 * η' = √(E2 * E1 * η' ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hE2 hE1), Real.sqrt_mul hE2, Real.sqrt_sq hη'.le]
  have key : √E2 * √E1 ≤ √(a * b) / η' := by
    rw [le_div_iff₀ hη', e]
    exact Real.sqrt_le_sqrt h5
  calc (η - η') * (√E2 * √E1) ≤ (η - η') * (√(a * b) / η') :=
        mul_le_mul_of_nonneg_left key (sub_nonneg.mpr hle)
    _ = (η / η' - 1) * √(a * b) := by rw [div_sub_one hη'.ne']; ring

/-- The Cauchy-Schwarz inequality for the form of `P₁`: only the coordinates in `I₁` count. -/
theorem monoEta_P1_le {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] (x y : Idx p n → ℂ) :
    ‖star x ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ y)‖ ≤
      √(vectorEnergy (x ∘ Sum.inl)) * √(vectorEnergy (y ∘ Sum.inl)) := by
  have e : star x ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ y) =
      ∑ i : p, star (x (Sum.inl i)) * y (Sum.inl i) := by
    simp [P1, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
  rw [e]
  calc ‖∑ i : p, star (x (Sum.inl i)) * y (Sum.inl i)‖
      ≤ ∑ i : p, ‖x (Sum.inl i)‖ * ‖y (Sum.inl i)‖ :=
        (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => by
          rw [norm_mul, norm_star]))
    _ ≤ √(∑ i : p, ‖x (Sum.inl i)‖ ^ 2) * √(∑ i : p, ‖y (Sum.inl i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖x (Sum.inl i)‖)
          (fun i => ‖y (Sum.inl i)‖)
    _ = √(vectorEnergy (x ∘ Sum.inl)) * √(vectorEnergy (y ∘ Sum.inl)) := rfl

/-- A resolvent identity `J' - J = c J' P₁ J` in terms of the forms `u* J v`. -/
theorem monoEta_form_sub {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p]
    {J J' : Matrix (Idx p n) (Idx p n) ℂ} {c : ℂ} (h : J' - J = c • (J' * P1 * J))
    (u v : Idx p n → ℂ) :
    star u ⬝ᵥ (J' *ᵥ v) - star u ⬝ᵥ (J *ᵥ v) =
      c * (star (J'ᴴ *ᵥ u) ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ (J *ᵥ v))) := by
  have e1 : star u ⬝ᵥ ((J' * P1 * J) *ᵥ v) =
      star (J'ᴴ *ᵥ u) ⬝ᵥ ((P1 : Matrix (Idx p n) (Idx p n) ℂ) *ᵥ (J *ᵥ v)) := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← e1, ← dotProduct_sub, ← Matrix.sub_mulVec, h, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- The resolvent identity for two invertible matrices: `X'⁻¹ - X⁻¹ = X'⁻¹ (X - X') X⁻¹`. -/
theorem monoEta_inv_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {X X' D : Matrix ι ι ℂ}
    (h1 : X * X⁻¹ = 1) (h2 : X'⁻¹ * X' = 1) (hd : X - X' = D) :
    X'⁻¹ - X⁻¹ = X'⁻¹ * D * X⁻¹ := by
  calc X'⁻¹ - X⁻¹ = X'⁻¹ * X * X⁻¹ - X'⁻¹ * X' * X⁻¹ := by
        rw [mul_assoc, h1, mul_one, h2, one_mul]
    _ = X'⁻¹ * (X - X') * X⁻¹ := by rw [mul_sub, sub_mul]
    _ = X'⁻¹ * D * X⁻¹ := by rw [hd]

/-! ### Resolvent differences and quadratic imaginary parts -/

section Mono
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- The resolvent identity of the linearization: `J(z') - J(z) = (z' - z) J(z') P₁ J(z)`. -/
theorem monoEta_J_sub (hB : Bᵀ = B) (hA : Aᵀ = A) {z z' : ℂ} (hz : 0 < z.im) (hz' : 0 < z'.im)
    (Z : Matrix n p ℝ) :
    Jmat B A z' Z - Jmat B A z Z = (z' - z) • (Jmat B A z' Z * P1 * Jmat B A z Z) := by
  have hU := (real_pencil_inverse_symmetric B A Z z hB hA hz).1
  have hU' := (real_pencil_inverse_symmetric B A Z z' hB hA hz').1
  have hd : originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal)
        (Z.map Complex.ofReal) z -
      originalPencil (B.map Complex.ofReal) (A.map Complex.ofReal) (Z.map Complex.ofReal) z' =
        (z' - z) • (P1 : Matrix (Idx p n) (Idx p n) ℂ) := by
    rw [← originalPencil_eq_sum (B.map Complex.ofReal) (A.map Complex.ofReal)
      (Z.map Complex.ofReal) z, ← originalPencil_eq_sum (B.map Complex.ofReal)
      (A.map Complex.ofReal) (Z.map Complex.ofReal) z']
    exact (sub_sub_sub_cancel_left _ _ _).trans (sub_smul _ _ _).symm
  have h := monoEta_inv_sub (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hU))
    (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hU')) hd
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  exact h

/-- `η ↦ η Im(v* J(E + iη) v)` is nondecreasing: `Im(v* J(z') v) ≤ (η/η') Im(v* J(z) v)` for
`Re z' = Re z` and `0 < η' ≤ η`, for every complex `v`. -/
theorem monoEta_im_le (hB : Bᵀ = B) (hA : Aᵀ = A) {z z' : ℂ} (hz' : 0 < z'.im)
    (hre : z'.re = z.re) (him : z'.im ≤ z.im) (Z : Matrix n p ℝ) (v : Idx p n → ℂ) :
    (star v ⬝ᵥ (Jmat B A z' Z *ᵥ v)).im ≤
      z.im / z'.im * (star v ⬝ᵥ (Jmat B A z Z *ᵥ v)).im := by
  have e : ∀ w : ℂ, resolventAt B A Z w.re w.im = Jmat B A w Z := fun w => by
    unfold resolventAt Jmat
    rw [mul_comm Complex.I, Complex.re_add_im]
  have e1 : resolventAt B A Z z.re z'.im = Jmat B A z' Z := by rw [← hre]; exact e z'
  have h := real_originalPencil_quadratic_difference B A Z hB hA v z.re z'.im z.im hz' him
  rw [e1, e z] at h
  have h' : (star v ⬝ᵥ (Jmat B A z' Z *ᵥ v)).im - (star v ⬝ᵥ (Jmat B A z Z *ᵥ v)).im ≤
      (z.im - z'.im) / z'.im * (star v ⬝ᵥ (Jmat B A z Z *ᵥ v)).im := by
    rw [← Complex.sub_im]
    exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans h
  have e2 : (z.im - z'.im) / z'.im = z.im / z'.im - 1 := by rw [sub_div, div_self hz'.ne']
  rw [e2] at h'
  linarith

/-! ### Bilinear comparison across heights -/

/-- For two points on the same vertical line, lowering the height bounds the change
of every complex sesquilinear resolvent form by the height ratio minus one
times the geometric mean of the original diagonal imaginary parts. -/
theorem monotone_eta_diff (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {z z' : ℂ}
    (hz' : 0 < z'.im) (hre : z'.re = z.re) (him : z'.im ≤ z.im) (u v : Idx p n → ℂ) :
    ‖star u ⬝ᵥ (Jmat B A z' Z *ᵥ v) - star u ⬝ᵥ (Jmat B A z Z *ᵥ v)‖ ≤
      (z.im / z'.im - 1) *
        √((star u ⬝ᵥ (Jmat B A z Z *ᵥ u)).im * (star v ⬝ᵥ (Jmat B A z Z *ᵥ v)).im) := by
  have hz : 0 < z.im := hz'.trans_le him
  have hw := ward_identity hB hA hz Z
  have hw' := ward_identity hB hA hz' Z
  have hE1 := (projected_ward_scalar_energies (Jmat B A z Z) v z.im hw.2 hw.1).1
  have hE2 := (projected_ward_scalar_energies (Jmat B A z' Z) u z'.im hw'.2 hw'.1).2
  have hm := monoEta_im_le hB hA hz' hre him Z u
  have hn : ‖z' - z‖ = z.im - z'.im := by
    have e : z' - z = ((z'.im - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  rw [monoEta_form_sub (monoEta_J_sub hB hA hz hz' Z) u v, norm_mul, hn]
  refine (mul_le_mul_of_nonneg_left (monoEta_P1_le _ _) (sub_nonneg.mpr him)).trans ?_
  exact monoEta_real hz' him (vectorEnergy_nonneg _) (vectorEnergy_nonneg _) hE1 hE2 hm

/-- Lowering the height by a factor `L ≥ 1` changes a complex sesquilinear resolvent
form by at most `L-1` times the geometric mean of its original diagonal imaginary parts. -/
theorem monotone_eta_diff_L (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {z z' : ℂ} {L : ℝ}
    (hz : 0 < z.im) (hL : 1 ≤ L) (hre : z'.re = z.re) (him : z'.im = z.im / L)
    (u v : Idx p n → ℂ) :
    ‖star u ⬝ᵥ (Jmat B A z' Z *ᵥ v) - star u ⬝ᵥ (Jmat B A z Z *ᵥ v)‖ ≤
      (L - 1) *
        √((star u ⬝ᵥ (Jmat B A z Z *ᵥ u)).im * (star v ⬝ᵥ (Jmat B A z Z *ᵥ v)).im) := by
  have hL0 : 0 < L := one_pos.trans_le hL
  have hz' : 0 < z'.im := by rw [him]; exact div_pos hz hL0
  have hle : z'.im ≤ z.im := by rw [him]; exact div_le_self hz.le hL
  have hr : z.im / z'.im = L := by
    rw [him, div_div_eq_mul_div, mul_div_cancel_left₀ _ hz.ne']
  have h := monotone_eta_diff hB hA Z hz' hre hle u v
  rwa [hr] at h

/-- For real vectors, the resolvent form at height divided by `L` is bounded by its
original value, a deterministic auxiliary term, and `L` times the geometric mean
of the original diagonal imaginary parts. -/
theorem monotone_eta (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {z z' : ℂ} {L : ℝ}
    (hz : 0 < z.im) (hL : 1 ≤ L) (hre : z'.re = z.re) (him : z'.im = z.im / L)
    (u v : Idx p n → ℝ) :
    ‖rv u ⬝ᵥ (Jmat B A z' Z *ᵥ rv v)‖ ≤
      2 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ * √(∑ a, u a ^ 2) * √(∑ a, v a ^ 2) +
        ‖rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv v)‖ +
        L * √((rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im * (rv v ⬝ᵥ (Jmat B A z Z *ᵥ rv v)).im) := by
  have h := monotone_eta_diff_L hB hA Z hz hL hre him (rv u) (rv v)
  rw [star_rv, star_rv] at h
  have h0 : 0 ≤ 2 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ * √(∑ a, u a ^ 2) *
      √(∑ a, v a ^ 2) := by positivity
  have hs := Real.sqrt_nonneg
    ((rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv u)).im * (rv v ⬝ᵥ (Jmat B A z Z *ᵥ rv v)).im)
  have ht := norm_sub_norm_le (rv u ⬝ᵥ (Jmat B A z' Z *ᵥ rv v))
    (rv u ⬝ᵥ (Jmat B A z Z *ᵥ rv v))
  linarith

/-- The real-vector height comparison with spectral parameters `E + i*η` and `E + i*η/L`. -/
theorem monotone_eta_explicit (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {E η L : ℝ}
    (hη : 0 < η) (hL : 1 ≤ L) (u v : Idx p n → ℝ) :
    ‖rv u ⬝ᵥ (Jmat B A ((E : ℂ) + ((η / L : ℝ) : ℂ) * Complex.I) Z *ᵥ rv v)‖ ≤
      2 * ‖(D0 A : Matrix (Idx p n) (Idx p n) ℂ)‖ * √(∑ a, u a ^ 2) * √(∑ a, v a ^ 2) +
        ‖rv u ⬝ᵥ (Jmat B A ((E : ℂ) + (η : ℂ) * Complex.I) Z *ᵥ rv v)‖ +
        L * √((rv u ⬝ᵥ (Jmat B A ((E : ℂ) + (η : ℂ) * Complex.I) Z *ᵥ rv u)).im *
          (rv v ⬝ᵥ (Jmat B A ((E : ℂ) + (η : ℂ) * Complex.I) Z *ᵥ rv v)).im) := by
  have hre : ∀ t : ℝ, ((E : ℂ) + (t : ℂ) * Complex.I).re = E := fun t => by simp
  have him : ∀ t : ℝ, ((E : ℂ) + (t : ℂ) * Complex.I).im = t := fun t => by simp
  exact monotone_eta hB hA Z (by rw [him]; exact hη) hL (by rw [hre, hre])
    (by rw [him, him]) u v

end Mono

end AnisotropicLocalLaws
