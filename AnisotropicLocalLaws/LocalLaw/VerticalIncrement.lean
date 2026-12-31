import AnisotropicLocalLaws.Dyson.SupportData
import AnisotropicLocalLaws.Eigenvalues.Exclusion

/-! # Vertical increments of the linearized resolvent

`energy_resolvent` gives the spectral formula for the squared resolvent norm on a vector.
`energy_resolvent_gap` compares this norm at different heights under a spectral gap.
`energy_G_W` expresses it through Im J by the Ward identity.
`J_vert_form_le` bounds vertical increments of J using these quadratic forms.
-/

open Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Hermitian
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `‖U v‖² = ‖v‖²` if `Uᴴ U = 1`. -/
theorem energy_mulVec_of_isometry {U : Matrix ι ι ℂ} (hU : Uᴴ * U = 1) (v : ι → ℂ) :
    vectorEnergy (U *ᵥ v) = vectorEnergy v := by
  have e : ∀ x : ι → ℂ, star x ⬝ᵥ x = (vectorEnergy x : ℂ) := fun x => by
    rw [vectorEnergy, dotProduct]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have h : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
      Matrix.one_mulVec]
  rw [e, e] at h
  exact_mod_cast h

/-- `‖(H - z)⁻¹ v‖² = Σ_j |λ_j - z|⁻² |⟨ξ_j, v⟩|²`. -/
theorem energy_resolvent (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im)
    (v : ι → ℂ) : vectorEnergy ((H - z • 1)⁻¹ *ᵥ v) =
      ∑ i, (Complex.normSq ((hH.eigenvalues i : ℂ) - z))⁻¹ *
        ‖((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i‖ ^ 2 := by
  have hu : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    Unitary.coe_star_mul_self hH.eigenvectorUnitary
  rw [resolvent_spectral_matrix H hH z hz, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, energy_mulVec_of_isometry hu, vectorEnergy]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, norm_mul, mul_pow, norm_inv, inv_pow, Complex.sq_norm]

/-- If `|λ_j - E| ≥ k/2 > 0` for all `j`, then `‖G(E + iη) v‖² ≤ 2 ‖G(E + ik/2) v‖²`. -/
theorem energy_resolvent_gap (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {z w : ℂ} {k : ℝ}
    (hk : 0 < k) (hz : 0 < z.im) (hwr : w.re = z.re) (hwi : w.im = k / 2)
    (hgap : ∀ i, k / 2 ≤ |hH.eigenvalues i - z.re|) (v : ι → ℂ) :
    vectorEnergy ((H - z • 1)⁻¹ *ᵥ v) ≤ 2 * vectorEnergy ((H - w • 1)⁻¹ *ᵥ v) := by
  rw [energy_resolvent H hH hz, energy_resolvent H hH (z := w) (by rw [hwi]; positivity),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [normSq_ofReal_sub, normSq_ofReal_sub, hwr, hwi]
  have h1 : (k / 2) ^ 2 ≤ (hH.eigenvalues i - z.re) ^ 2 := by
    rw [← sq_abs (hH.eigenvalues i - z.re)]
    exact pow_le_pow_left₀ (by positivity) (hgap i) 2
  have h2 : 0 < (k / 2) ^ 2 := by positivity
  set t := (hH.eigenvalues i - z.re) ^ 2
  rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg z.im]

end Hermitian

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {z z₀ w : ℂ}

omit [DecidableEq n] in
theorem Gres_eq_hmat (B : Matrix p p ℝ) (A : Matrix n n ℝ) (z : ℂ) (Z : Matrix n p ℝ) :
    Gres B A z Z = (cx (Zᵀ * A * Z + B) - z • 1)⁻¹ := by
  rw [Gres, physicalShift, cx_hmat]

omit [Fintype p] [DecidableEq p] [DecidableEq n] in
theorem hmat_isHermitian (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) :
    (cx (Zᵀ * A * Z + B)).IsHermitian := by
  refine real_symmetric_matrix_hermitian _ ?_
  rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hA, hB, Matrix.mul_assoc]

omit [DecidableEq n] in
theorem Gres_transpose (hB : Bᵀ = B) (hA : Aᵀ = A) (z : ℂ) (Z : Matrix n p ℝ) :
    (Gres B A z Z)ᵀ = Gres B A z Z := by
  have h : (cx (Zᵀ * A * Z + B))ᵀ = cx (Zᵀ * A * Z + B) := by
    rw [← Matrix.transpose_map, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hA, hB, Matrix.mul_assoc]
  rw [Gres_eq_hmat, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, h, Matrix.transpose_smul,
    Matrix.transpose_one]

/-- The Ward identity gives `‖G(w) Wᵀu‖² = Im J_uu(w) / Im w`. -/
theorem energy_G_W (hB : Bᵀ = B) (hA : Aᵀ = A) (hw : 0 < w.im) (Z : Matrix n p ℝ)
    (u : Idx p n → ℝ) : vectorEnergy (Gres B A w Z *ᵥ ((Wmat A Z)ᵀ *ᵥ rv u)) =
      (rv u ⬝ᵥ (Jmat B A w Z *ᵥ rv u)).im / w.im := by
  rw [← ward_I1 hB hA hw Z u]
  set g := Gres B A w Z *ᵥ ((Wmat A Z)ᵀ *ᵥ rv u) with hg
  have hJ : Jmat B A w Z *ᵥ rv u = D0 A *ᵥ rv u + Wmat A Z *ᵥ g := by
    rw [J_block hB hA hw, Matrix.add_mulVec, hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [hJ]
  ext i
  simp [D0, Wmat, schurFactorCol, colPair, Matrix.mulVec, dotProduct, Matrix.one_apply,
    Fintype.sum_sum_type]

/-- `‖G(z) Wᵀ u‖ ≤ √(4 Im J_uu(w)/k)`, `w = E + ik/2`, if the spectrum of `H` is at distance at
least `k/2` from `E`. -/
theorem en_G_W_le (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {k : ℝ} (hk : 0 < k)
    (hz : 0 < z.im) (hwr : w.re = z.re) (hwi : w.im = k / 2)
    (hgap : ∀ x ∈ spectrum ℝ (Zᵀ * A * Z + B), k / 2 ≤ |x - z.re|) (u : Idx p n → ℝ) :
    en (Gres B A z Z *ᵥ ((Wmat A Z)ᵀ *ᵥ rv u)) ≤
      √(4 / k) * √(rv u ⬝ᵥ (Jmat B A w Z *ᵥ rv u)).im := by
  have hw : 0 < w.im := by rw [hwi]; positivity
  have hH := hmat_isHermitian hB hA Z
  have hg : ∀ i, k / 2 ≤ |hH.eigenvalues i - z.re| := fun i =>
    hgap _ (by rw [spectrum_eq_range_cx hH]; exact ⟨i, rfl⟩)
  have h1 := energy_resolvent_gap _ hH hk hz hwr hwi hg ((Wmat A Z)ᵀ *ᵥ rv u)
  rw [← Gres_eq_hmat, ← Gres_eq_hmat, energy_G_W hB hA hw, hwi, ← en_sq] at h1
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le (h1.trans (le_of_eq ?_))
  field_simp
  ring

/-- If the empirical spectrum stays at least k/2 from E, then for upper half-plane
points z and z₀ with real part E and `w = E + ik/2`, the bilinear increment of J is at most
`|z - z₀| (4/k) √(Im J_uu(w)) √(Im J_vv(w))`. -/
theorem J_vert_form_le (hB : Bᵀ = B) (hA : Aᵀ = A) (Z : Matrix n p ℝ) {k : ℝ} (hk : 0 < k)
    (hz : 0 < z.im) (hz₀ : 0 < z₀.im) (hr : z₀.re = z.re) (hwr : w.re = z.re) (hwi : w.im = k / 2)
    (hgap : ∀ x ∈ spectrum ℝ (Zᵀ * A * Z + B), k / 2 ≤ |x - z.re|) (u v : Idx p n → ℝ) :
    ‖rv u ⬝ᵥ ((Jmat B A z Z - Jmat B A z₀ Z) *ᵥ rv v)‖ ≤ ‖z - z₀‖ * (4 / k) *
      (√(rv u ⬝ᵥ (Jmat B A w Z *ᵥ rv u)).im * √(rv v ⬝ᵥ (Jmat B A w Z *ᵥ rv v)).im) := by
  have e1 : Jmat B A z Z - Jmat B A z₀ Z =
      (z - z₀) • (Wmat A Z * (Gres B A z Z * Gres B A z₀ Z) * (Wmat A Z)ᵀ) := by
    rw [J_block hB hA hz, J_block hB hA hz₀, add_sub_add_left_eq_sub, ← Matrix.sub_mul,
      ← Matrix.mul_sub, Gres_sub hB hA hz hz₀ Z, Matrix.mul_smul, Matrix.smul_mul]
  have e2 : rv u ⬝ᵥ ((Wmat A Z * (Gres B A z Z * Gres B A z₀ Z) * (Wmat A Z)ᵀ) *ᵥ rv v) =
      (Gres B A z Z *ᵥ ((Wmat A Z)ᵀ *ᵥ rv u)) ⬝ᵥ (Gres B A z₀ Z *ᵥ ((Wmat A Z)ᵀ *ᵥ rv v)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.dotProduct_mulVec _ (Gres B A z Z),
      ← Matrix.mulVec_transpose, Gres_transpose hB hA]
  have h1 := en_G_W_le hB hA Z hk hz hwr hwi hgap u
  have h2 := en_G_W_le hB hA Z hk hz₀ (hwr.trans hr.symm) hwi (by rwa [hr]) v
  rw [e1, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul, mul_assoc, e2]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_dotProduct_le_en _ _).trans ((mul_le_mul h1 h2 (en_nonneg _) (by positivity)).trans
    (le_of_eq ?_))
  have h3 : √(4 / k) * √(4 / k) = 4 / k := Real.mul_self_sqrt (by positivity)
  calc _ = √(4 / k) * √(4 / k) * (√(rv u ⬝ᵥ (Jmat B A w Z *ᵥ rv u)).im *
        √(rv v ⬝ᵥ (Jmat B A w Z *ᵥ rv v)).im) := by ring
    _ = _ := by rw [h3]

end Matrix

end AnisotropicLocalLaws
