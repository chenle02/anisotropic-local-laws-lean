import AnisotropicLocalLaws.Dyson.RealBranchEigenvalues
import AnisotropicLocalLaws.LinearStatistics.Atoms

/-! # Atoms of the deterministic law

`dyson_shift_le` bounds the Dyson shift using eigenvalue multiplicity and rank.
`atom_pos_iff` characterizes atoms by multiplicity in B exceeding the rank of A.
`detLaw_atom_mass` gives their masses, and `atom_mem_spectrum` places them in the spectrum of B.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators
open AnisotropicLocalLaws.StieltjesTransform (stieltjes)

namespace AnisotropicLocalLaws

open Denominators (im_cQA im_pC)

variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

theorem card_eig_ne_zero (hA : Aᵀ = A) (hAh : (cx A).IsHermitian) :
    (Finset.univ.filter fun i => hAh.eigenvalues i ≠ 0).card = A.rank := by
  rw [← Fintype.card_subtype, ← hAh.rank_eq_card_non_zero_eigs, rank_cx_of_symm hA]

section Point
variable [Nonempty p] [Nonempty n] {z : ℂ}

/-- With `a = n⁻¹ Σ |b_j - h|⁻²` and `b = n⁻¹ Σ a_i²|1 + a_i m|⁻²`: `Im m = a Im h`,
`Im h = Im z + b Im m`, `k_B(γ)/n ≤ a |h - γ|²`, `|φ(m)|² ≤ (rank A/n) b`, `a b ≤ 1`. -/
theorem dyson_sums (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (γ : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a * b ≤ 1 ∧ (mdet B A z).im = a * (z - phi A (mdet B A z)).im ∧
      (z - phi A (mdet B A z)).im = z.im + b * (mdet B A z).im ∧
      (kerDim B γ : ℝ) / Fintype.card n ≤ a * ‖z - phi A (mdet B A z) - γ‖ ^ 2 ∧
      ‖phi A (mdet B A z)‖ ^ 2 ≤ (A.rank : ℝ) / Fintype.card n * b := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have hAh : (cx A).IsHermitian := real_symmetric_matrix_hermitian A hA
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hs := mdet_spec hB hA hz
  have hw := im_sub_phi_pos hA hz hs.1
  set m := mdet B A z with hm
  set h := z - phi A m with hh
  have hne : ∀ i, 1 + (hAh.eigenvalues i : ℂ) * m ≠ 0 := fun i => one_add_real_mul_ne hs.1 _
  have e1 : m.im = ((Fintype.card n : ℝ)⁻¹ * ∑ j, 1 / ‖(hBh.eigenvalues j : ℂ) - h‖ ^ 2) * h.im := by
    rw [← im_pC, ← trace_Mof_eq_pC (n := n) hBh hw]; exact congrArg _ hs.2
  have e2 := im_cQA (Fintype.card n : ℝ) hAh.eigenvalues hne
  rw [← phi_eq_cQA hAh hs.1] at e2
  set a := (Fintype.card n : ℝ)⁻¹ * ∑ j, 1 / ‖(hBh.eigenvalues j : ℂ) - h‖ ^ 2 with ha
  set b := (Fintype.card n : ℝ)⁻¹ *
    ∑ i, hAh.eigenvalues i ^ 2 / ‖1 + (hAh.eigenvalues i : ℂ) * m‖ ^ 2 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have e3 : h.im = z.im + b * m.im := by rw [hh, Complex.sub_im, e2]; ring
  refine ⟨a, b, ha0, hb0, ?_, e1, e3, ?_, ?_⟩
  · have h1 : a * b * h.im ≤ 1 * h.im := by
      have : h.im = z.im + b * (a * h.im) := by rw [← e1]; exact e3
      linarith
    exact le_of_mul_le_mul_right h1 hw
  · have hu : 0 < ‖h - γ‖ ^ 2 := by
      refine pow_pos (norm_pos_iff.mpr fun h0 => ?_) 2
      have := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.zero_im] at this
      exact hw.ne' this
    have h1 : ∑ j ∈ Finset.univ.filter (fun j => hBh.eigenvalues j = γ), 1 / ‖h - γ‖ ^ 2 ≤
        ∑ j, 1 / ‖(hBh.eigenvalues j : ℂ) - h‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j hj => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun j _ _ => by positivity)
      rw [(Finset.mem_filter.mp hj).2, norm_sub_rev]
    rw [Finset.sum_const, nsmul_eq_mul, lss_card_eig hB hBh] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn.le)
    rw [← ha] at h2
    calc (kerDim B γ : ℝ) / Fintype.card n =
        (Fintype.card n : ℝ)⁻¹ * (kerDim B γ * (1 / ‖h - γ‖ ^ 2)) * ‖h - γ‖ ^ 2 := by
          rw [mul_one_div, mul_assoc, div_mul_cancel₀ _ hu.ne', div_eq_inv_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hu.le
  · set I := Finset.univ.filter fun i => hAh.eigenvalues i ≠ 0 with hI
    set c : n → ℝ := fun i => |hAh.eigenvalues i| / ‖1 + (hAh.eigenvalues i : ℂ) * m‖ with hc
    have h1 : ‖phi A m‖ ≤ (Fintype.card n : ℝ)⁻¹ * ∑ i ∈ I, c i := by
      rw [phi_eq_cQA hAh hs.1, EdgeCoefficients.cQA, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hn.le]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (le_of_eq ?_)) (by positivity)
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h0 : hAh.eigenvalues i = 0
      · simp [h0]
      · rw [ite_eq_left h0, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (∑ i ∈ I, c i) ^ 2 ≤ A.rank * ∑ i, c i ^ 2 := by
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [hI, card_eig_ne_zero hA hAh]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) fun i _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    have h3 : ∑ i, c i ^ 2 =
        ∑ i, hAh.eigenvalues i ^ 2 / ‖1 + (hAh.eigenvalues i : ℂ) * m‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp only [hc]; rw [div_pow, sq_abs]
    calc ‖phi A m‖ ^ 2 ≤ ((Fintype.card n : ℝ)⁻¹ * ∑ i ∈ I, c i) ^ 2 := by gcongr
      _ = ((Fintype.card n : ℝ)⁻¹) ^ 2 * (∑ i ∈ I, c i) ^ 2 := by rw [mul_pow]
      _ ≤ ((Fintype.card n : ℝ)⁻¹) ^ 2 * (A.rank * ∑ i, c i ^ 2) := by gcongr
      _ = _ := by rw [h3, hb]; ring

/-- **The key inequality**: `k_B(γ) |φ(m(z))|² ≤ rank(A) |h(z) - γ|²` for `Im z > 0`. -/
theorem dyson_shift_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) (γ : ℝ) :
    (kerDim B γ : ℝ) * ‖phi A (mdet B A z)‖ ^ 2 ≤
      A.rank * ‖z - phi A (mdet B A z) - γ‖ ^ 2 := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨a, b, ha, hb, hab, -, -, h1, h2⟩ := dyson_sums hB hA hz γ
  set X := ‖phi A (mdet B A z)‖ ^ 2
  set U := ‖z - phi A (mdet B A z) - γ‖ ^ 2 with hU
  have hU0 : 0 ≤ U := by positivity
  rw [div_le_iff₀ hn] at h1
  have h2' : X * Fintype.card n ≤ A.rank * b := by
    calc X * Fintype.card n ≤ (A.rank : ℝ) / Fintype.card n * b * Fintype.card n :=
          mul_le_mul_of_nonneg_right h2 hn.le
      _ = _ := by field_simp
  have hr : (0 : ℝ) ≤ A.rank := Nat.cast_nonneg _
  have h3 : (kerDim B γ : ℝ) * (X * Fintype.card n) ≤ A.rank * U * Fintype.card n := by
    calc (kerDim B γ : ℝ) * (X * Fintype.card n) ≤ (a * U * Fintype.card n) * (A.rank * b) :=
          mul_le_mul h1 h2' (by positivity) (by positivity)
      _ = (a * b) * (A.rank * U * Fintype.card n) := by ring
      _ ≤ 1 * (A.rank * U * Fintype.card n) := mul_le_mul_of_nonneg_right hab (by positivity)
      _ = _ := one_mul _
  rw [← mul_assoc] at h3
  exact le_of_mul_le_mul_right h3 hn

/-- `1 - √(rank A / k_B(γ))`, positive if `k_B(γ) > rank A`. -/
noncomputable def atomRho (B : Matrix p p ℝ) (A : Matrix n n ℝ) (γ : ℝ) : ℝ :=
  1 - √((A.rank : ℝ) / kerDim B γ)

omit [DecidableEq n] [Nonempty p] [Nonempty n] in
theorem atomRho_pos {γ : ℝ} (h : A.rank < kerDim B γ) : 0 < atomRho B A γ := by
  have h1 : (A.rank : ℝ) < kerDim B γ := by exact_mod_cast h
  have h2 : (0 : ℝ) < kerDim B γ := (Nat.cast_nonneg _).trans_lt h1
  have h3 : √((A.rank : ℝ) / kerDim B γ) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, div_lt_one h2]; exact h1
  unfold atomRho; linarith

/-- `(1 - √(r/k)) |h(z) - γ| ≤ |z - γ|` if `k = k_B(γ) > r = rank A`. -/
theorem atomRho_mul_le (hB : Bᵀ = B) (hA : Aᵀ = A) (hz : 0 < z.im) {γ : ℝ}
    (h : A.rank < kerDim B γ) :
    atomRho B A γ * ‖z - phi A (mdet B A z) - γ‖ ≤ ‖z - γ‖ := by
  have h2 : (0 : ℝ) < kerDim B γ := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have h3 := dyson_shift_le hB hA hz γ
  set q := phi A (mdet B A z)
  have h4 : ‖q‖ ≤ √((A.rank : ℝ) / kerDim B γ) * ‖z - q - γ‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ h2]
    linarith
  have h5 : ‖z - q - γ‖ ≤ ‖z - γ‖ + ‖q‖ := by
    rw [show z - q - γ = (z - γ) - q by ring]; exact norm_sub_le _ _
  unfold atomRho; linarith

/-- **`F({γ}) > 0` if `k_B(γ) > rank A`.** -/
theorem atom_pos_of_lt (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ} (h : A.rank < kerDim B γ) :
    0 < (detLaw B A).real {γ} := by
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < kerDim B γ := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hρ := atomRho_pos h
  set ρ := atomRho B A γ
  set y : ℝ := (Fintype.card p : ℝ) / Fintype.card n with hy
  have hy0 : 0 < y := div_pos hp hn
  set c := (kerDim B γ : ℝ) / Fintype.card n * ρ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  have hlow : ∀ η : ℝ, 0 < η → c ≤ η * (mdet B A ⟨γ, η⟩).im := by
    intro η hη
    have hz : 0 < (⟨γ, η⟩ : ℂ).im := hη
    obtain ⟨a, b, ha, hb, -, h1, h2, h3, -⟩ := dyson_sums hB hA hz γ
    have h4 := atomRho_mul_le hB hA hz h
    have hm := (mdet_spec hB hA hz).1
    have e : ‖(⟨γ, η⟩ : ℂ) - γ‖ = η := by
      have : (⟨γ, η⟩ : ℂ) - γ = (η : ℂ) * Complex.I := by apply Complex.ext <;> simp
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hη.le]
    rw [e] at h4
    set U := ‖(⟨γ, η⟩ : ℂ) - phi A (mdet B A ⟨γ, η⟩) - γ‖
    have h5 : ρ ^ 2 * U ^ 2 ≤ η ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h4 2
    have h6 : η ≤ ((⟨γ, η⟩ : ℂ) - phi A (mdet B A ⟨γ, η⟩)).im := by
      rw [h2]
      have : 0 ≤ b * (mdet B A ⟨γ, η⟩).im := mul_nonneg hb hm.le
      linarith
    calc c ≤ a * U ^ 2 * ρ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = a * (ρ ^ 2 * U ^ 2) := by ring
      _ ≤ a * η ^ 2 := mul_le_mul_of_nonneg_left h5 ha
      _ = η * (a * η) := by ring
      _ ≤ η * (mdet B A ⟨γ, η⟩).im := by
          rw [h1]; gcongr
  have hlim := lss_tendsto_mul_stieltjes (detLaw B A) γ
  have h7 := (Complex.continuous_im.tendsto _).comp hlim
  have h8 : c / y ≤ (((detLaw B A).real {γ} : ℂ) * Complex.I).im := by
    refine ge_of_tendsto h7 ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    have h9 := hlow η hη
    have h10 : (mdet B A ⟨γ, η⟩).im = y * (stieltjes (detLaw B A) ⟨γ, η⟩).im := by
      rw [mdet_rep hB hA ⟨γ, η⟩ hη, Complex.im_ofReal_mul]
    simp only [Function.comp, Complex.im_ofReal_mul]
    rw [div_le_iff₀ hy0]
    rw [h10] at h9
    linarith
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h8
  exact (div_pos hc0 hy0).trans_le h8

/-- The atoms of `F` are the `γ` with `k_B(γ) > rank A`. -/
theorem atom_pos_iff (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ} :
    0 < (detLaw B A).real {γ} ↔ A.rank < kerDim B γ := by
  refine ⟨fun h => ?_, atom_pos_of_lt hB hA⟩
  have h1 := lss_atom_mass hB hA h
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  have h2 : (A.rank : ℝ) < kerDim B γ := by linarith [mul_pos hp h]
  exact_mod_cast h2

/-- For real symmetric A and B, the mass at E is
`p⁻¹ max (kerDim B E - rank A) 0`. -/
theorem detLaw_atom_mass (hB : Bᵀ = B) (hA : Aᵀ = A) (E : ℝ) :
    (detLaw B A).real {E} =
      (Fintype.card p : ℝ)⁻¹ * max ((kerDim B E : ℝ) - A.rank) 0 := by
  have hp : (0 : ℝ) < Fintype.card p := by exact_mod_cast Fintype.card_pos
  by_cases h : A.rank < kerDim B E
  · have h1 := lss_atom_mass hB hA (atom_pos_of_lt hB hA h)
    have h2 : (A.rank : ℝ) < kerDim B E := by exact_mod_cast h
    rw [max_eq_left (by linarith), ← h1]
    field_simp
    ring
  · have h1 : ¬ 0 < (detLaw B A).real {E} := fun h0 => h ((atom_pos_iff hB hA).mp h0)
    have h2 : (kerDim B E : ℝ) ≤ A.rank := by exact_mod_cast not_lt.mp h
    rw [max_eq_right (by linarith), mul_zero]
    exact le_antisymm (not_lt.mp h1) measureReal_nonneg

/-- An atom of `F` is an eigenvalue of `B`. -/
theorem atom_mem_spectrum (hB : Bᵀ = B) (hA : Aᵀ = A) {γ : ℝ}
    (h : 0 < (detLaw B A).real {γ}) : γ ∈ spectrum ℝ B := by
  have hBh : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hB
  have h1 := (atom_pos_iff hB hA).mp h
  rw [← lss_card_eig hB hBh] at h1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt h1)
  exact (mem_spectrum_iff_eig hBh γ).mpr ⟨j, (Finset.mem_filter.mp hj).2⟩

end Point

end AnisotropicLocalLaws
