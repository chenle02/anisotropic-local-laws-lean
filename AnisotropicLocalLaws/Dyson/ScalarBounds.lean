import AnisotropicLocalLaws.Dyson.Existence

/-! # Bounds for scalar Dyson solutions near real points

`SolAt` describes a scalar solution with positive imaginary part.
`SolAt.one_le_mul_norm` bounds its self-energy denominators away from zero.
`sol_bounded_near` gives boundedness near real points whose multiplicity is zero
or less than the number of nonzero A eigenvalues.
`sol_gap` separates the transformed parameter from the B eigenvalues when the solution is bounded.
-/

open Set Filter Topology

noncomputable section

namespace AnisotropicLocalLaws

open AnisotropicLocalLaws.EdgeCoefficients (cQA)
open AnisotropicLocalLaws.EdgeBranch (pC)
open AnisotropicLocalLaws.DysonExistence (alphaT betaT)
open AnisotropicLocalLaws.Denominators (im_pC)

variable {κ ι : Type*} {N : ℝ} {v : ι → ℝ} {d : κ → ℝ}

/-! ### Counting and finite sums -/

/-- The multiplicity of the real number `γ` in the family `v`. -/
def eigMult [Fintype ι] (v : ι → ℝ) (γ : ℝ) : ℕ := (Finset.univ.filter fun j => v j = γ).card

/-- The number of nonzero members of the family `d`. -/
def eigNz [Fintype κ] (d : κ → ℝ) : ℕ := (Finset.univ.filter fun i => d i ≠ 0).card

/-- The sum of `1/|d_i|` over the family `d` (a zero `d_i` contributes `0`). -/
def eigInvSum [Fintype κ] (d : κ → ℝ) : ℝ := ∑ i, |d i|⁻¹

/-- A finite sum is at most the number of indices in `p` times a bound `c` valid on `p`,
if the other terms are nonpositive. -/
theorem sum_le_card_mul {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (c : ℝ) (h1 : ∀ a, p a → f a ≤ c) (h0 : ∀ a, ¬p a → f a ≤ 0) :
    ∑ a, f a ≤ ((Finset.univ.filter p).card : ℝ) * c := by
  calc ∑ a, f a ≤ ∑ a, (if p a then c else 0) := Finset.sum_le_sum fun a _ => by
        split_ifs with h
        · exact h1 a h
        · exact h0 a h
    _ = ∑ _a ∈ Finset.univ.filter p, c := (Finset.sum_filter p fun _ => c).symm
    _ = ((Finset.univ.filter p).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A finite sum is at least the number of indices in `p` times a lower bound `c` valid on
`p`, if the other terms are nonnegative. -/
theorem card_mul_le_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (c : ℝ) (h1 : ∀ a, p a → c ≤ f a) (h0 : ∀ a, ¬p a → 0 ≤ f a) :
    ((Finset.univ.filter p).card : ℝ) * c ≤ ∑ a, f a := by
  calc ((Finset.univ.filter p).card : ℝ) * c = ∑ _a ∈ Finset.univ.filter p, c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a, (if p a then c else 0) := Finset.sum_filter p fun _ => c
    _ ≤ ∑ a, f a := Finset.sum_le_sum fun a _ => by
        split_ifs with h
        · exact h1 a h
        · exact h0 a h

/-- A positive function on a finite type has a positive lower bound. -/
theorem exists_pos_le {α : Type*} [Fintype α] (f : α → ℝ) (hf : ∀ a, 0 < f a) :
    ∃ g : ℝ, 0 < g ∧ ∀ a, g ≤ f a := by
  have hS : 0 ≤ ∑ a, (f a)⁻¹ := Finset.sum_nonneg fun a _ => (inv_pos.mpr (hf a)).le
  refine ⟨(1 + ∑ a, (f a)⁻¹)⁻¹, inv_pos.mpr (by linarith), fun a => ?_⟩
  have h1 : (f a)⁻¹ ≤ ∑ a, (f a)⁻¹ :=
    Finset.single_le_sum (f := fun a => (f a)⁻¹) (fun a _ => (inv_pos.mpr (hf a)).le)
      (Finset.mem_univ a)
  have h2 : (1 + ∑ a, (f a)⁻¹)⁻¹ ≤ ((f a)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hf a)) (by linarith)
  rwa [inv_inv] at h2

/-- The members of a finite real family other than `γ` stay at a positive distance from `γ`. -/
theorem exists_gap [Fintype ι] (v : ι → ℝ) (γ : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, v j ≠ γ → δ ≤ |v j - γ| := by
  have hS : 0 ≤ ∑ j, |v j - γ|⁻¹ := Finset.sum_nonneg fun j _ => inv_nonneg.mpr (abs_nonneg _)
  refine ⟨(1 + ∑ j, |v j - γ|⁻¹)⁻¹, inv_pos.mpr (by linarith), fun j hj => ?_⟩
  have hpos : 0 < |v j - γ| := abs_pos.mpr (sub_ne_zero.mpr hj)
  have h1 : |v j - γ|⁻¹ ≤ ∑ j, |v j - γ|⁻¹ :=
    Finset.single_le_sum (f := fun j => |v j - γ|⁻¹) (fun j _ => inv_nonneg.mpr (abs_nonneg _))
      (Finset.mem_univ j)
  have h2 : (1 + ∑ j, |v j - γ|⁻¹)⁻¹ ≤ (|v j - γ|⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr hpos) (by linarith)
  rwa [inv_inv] at h2

/-! ### The pole of `P_B` at a real point -/

/-- Near a real `γ`, `N P_B(h)` is the pole `k/(γ - h)` of the `k` members `v_j = γ` up to
`2p/δ`, where `δ` is a lower bound for the distance of the other `v_j` from `γ`. -/
theorem pole_split [Fintype ι] (hN : N ≠ 0) (v : ι → ℝ) {γ δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, v j ≠ γ → δ ≤ |v j - γ|) {h : ℂ} (hh : ‖h - (γ : ℂ)‖ ≤ δ / 2) :
    ‖(N : ℂ) * pC N v h - (eigMult v γ : ℂ) * ((γ : ℂ) - h)⁻¹‖
      ≤ (Fintype.card ι : ℝ) * (2 / δ) := by
  unfold eigMult
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
  have e1 : (N : ℂ) * pC N v h = ∑ j, ((v j : ℂ) - h)⁻¹ := by
    unfold pC
    rw [← mul_assoc, mul_inv_cancel₀ hNc, one_mul]
  have e2 : ∑ j, ((v j : ℂ) - h)⁻¹
      = ∑ j ∈ Finset.univ.filter (fun j => v j = γ), ((v j : ℂ) - h)⁻¹
        + ∑ j ∈ Finset.univ.filter (fun j => ¬v j = γ), ((v j : ℂ) - h)⁻¹ :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => v j = γ) _).symm
  have e3 : ∑ j ∈ Finset.univ.filter (fun j => v j = γ), ((v j : ℂ) - h)⁻¹
      = ∑ _j ∈ Finset.univ.filter (fun j => v j = γ), ((γ : ℂ) - h)⁻¹ :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [e1, e2, e3, Finset.sum_const, nsmul_eq_mul, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.univ.filter (fun j => ¬v j = γ), ‖((v j : ℂ) - h)⁻¹‖ ≤ 2 / δ := by
    intro j hj
    have hj' : v j ≠ γ := (Finset.mem_filter.mp hj).2
    have h1 : δ ≤ ‖(v j : ℂ) - (γ : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hgap j hj'
    have h2 : ‖(v j : ℂ) - (γ : ℂ)‖ ≤ ‖(v j : ℂ) - h‖ + ‖h - (γ : ℂ)‖ := by
      have h3 := norm_add_le ((v j : ℂ) - h) (h - (γ : ℂ))
      rwa [sub_add_sub_cancel] at h3
    have h4 : δ / 2 ≤ ‖(v j : ℂ) - h‖ := by linarith
    rw [norm_inv]
    calc ‖(v j : ℂ) - h‖⁻¹ ≤ (δ / 2)⁻¹ := inv_anti₀ (by positivity) h4
      _ = 2 / δ := inv_div _ _
  calc ∑ j ∈ Finset.univ.filter (fun j => ¬v j = γ), ‖((v j : ℂ) - h)⁻¹‖
      ≤ ∑ _j ∈ Finset.univ.filter (fun j => ¬v j = γ), (2 / δ) := Finset.sum_le_sum hterm
    _ = ((Finset.univ.filter (fun j => ¬v j = γ)).card : ℝ) * (2 / δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) * (2 / δ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)

/-- `α̃(w)|w - γ|² ≥ k/N`: the `k` members `v_j = γ` alone. -/
theorem card_div_le_alphaT [Fintype ι] (hN : 0 < N) (v : ι → ℝ) (γ : ℝ) {w : ℂ}
    (hw : w ≠ (γ : ℂ)) :
    (eigMult v γ : ℝ) / N ≤ alphaT N v w * ‖w - (γ : ℂ)‖ ^ 2 := by
  have hpos : 0 < ‖w - (γ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  have hsum : (eigMult v γ : ℝ) * (‖w - (γ : ℂ)‖ ^ 2)⁻¹ ≤ ∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2 :=
    card_mul_le_sum (fun j => v j = γ) (fun j => 1 / ‖(v j : ℂ) - w‖ ^ 2) _
      (fun j hj => le_of_eq (by rw [hj, norm_sub_rev, one_div]))
      (fun j _ => by positivity)
  unfold alphaT
  calc (eigMult v γ : ℝ) / N
      = N⁻¹ * ((eigMult v γ : ℝ) * (‖w - (γ : ℂ)‖ ^ 2)⁻¹) * ‖w - (γ : ℂ)‖ ^ 2 := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (pow_pos hpos 2).ne', mul_one, inv_mul_eq_div]
    _ ≤ N⁻¹ * (∑ j, 1 / ‖(v j : ℂ) - w‖ ^ 2) * ‖w - (γ : ℂ)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le))
          (by positivity)

/-! ### The function `q_A` for large and for general argument -/

/-- `|q_A(s)|(|s| - c_A) ≤ r/N` for `|s| > c_A = ∑ 1/|d_i|`, `r` the number of nonzero
`d_i`. -/
theorem norm_cQA_mul_le [Fintype κ] (hN : 0 < N) (d : κ → ℝ) {s : ℂ}
    (hs : eigInvSum d < ‖s‖) :
    ‖cQA N d s‖ * (‖s‖ - eigInvSum d) ≤ (eigNz d : ℝ) / N := by
  have hpos : 0 < ‖s‖ - eigInvSum d := sub_pos.mpr hs
  have hterm : ∀ i, d i ≠ 0 →
      ‖(d i : ℂ) / (1 + (d i : ℂ) * s)‖ ≤ (‖s‖ - eigInvSum d)⁻¹ := by
    intro i hi
    have hdi : 0 < |d i| := abs_pos.mpr hi
    have hle : |d i|⁻¹ ≤ eigInvSum d :=
      Finset.single_le_sum (f := fun i => |d i|⁻¹) (fun i _ => inv_nonneg.mpr (abs_nonneg _))
        (Finset.mem_univ i)
    have h1 : |d i| * ‖s‖ ≤ ‖1 + (d i : ℂ) * s‖ + 1 := by
      have h5 : ‖(d i : ℂ) * s‖ ≤ ‖1 + (d i : ℂ) * s‖ + ‖(1 : ℂ)‖ := by
        calc ‖(d i : ℂ) * s‖ = ‖(1 + (d i : ℂ) * s) - 1‖ := by rw [add_sub_cancel_left]
          _ ≤ _ := norm_sub_le _ _
      rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h5
    have h3 : |d i| * |d i|⁻¹ = 1 := mul_inv_cancel₀ hdi.ne'
    have h4 : |d i| * |d i|⁻¹ ≤ |d i| * eigInvSum d := mul_le_mul_of_nonneg_left hle hdi.le
    have h2 : |d i| * (‖s‖ - eigInvSum d) ≤ ‖1 + (d i : ℂ) * s‖ := by
      have e : |d i| * (‖s‖ - eigInvSum d) = |d i| * ‖s‖ - |d i| * eigInvSum d := by ring
      linarith
    have hden : 0 < ‖1 + (d i : ℂ) * s‖ := lt_of_lt_of_le (mul_pos hdi hpos) h2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hden]
    exact (le_inv_mul_iff₀' hpos).mpr h2
  have hsum : ∑ i, ‖(d i : ℂ) / (1 + (d i : ℂ) * s)‖
      ≤ (eigNz d : ℝ) * (‖s‖ - eigInvSum d)⁻¹ :=
    sum_le_card_mul (fun i => d i ≠ 0) (fun i => ‖(d i : ℂ) / (1 + (d i : ℂ) * s)‖)
      ((‖s‖ - eigInvSum d)⁻¹) hterm (fun i hi => by
        have h0 : d i = 0 := not_not.mp hi
        simp [h0])
  have h7 : ‖∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)‖
      ≤ (eigNz d : ℝ) * (‖s‖ - eigInvSum d)⁻¹ := (norm_sum_le _ _).trans hsum
  unfold cQA
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  calc N⁻¹ * ‖∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)‖ * (‖s‖ - eigInvSum d)
      ≤ N⁻¹ * ((eigNz d : ℝ) * (‖s‖ - eigInvSum d)⁻¹) * (‖s‖ - eigInvSum d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (inv_nonneg.mpr hN.le))
          hpos.le
    _ = (eigNz d : ℝ) / N := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, inv_mul_eq_div]

/-- `|q_A(s)| ≤ δ/4` once `|s| > c_A + 4r/(Nδ) + 1`. -/
theorem norm_cQA_le_of_large [Fintype κ] (hN : 0 < N) (d : κ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {s : ℂ} (hs : eigInvSum d + 4 * (eigNz d : ℝ) / (N * δ) + 1 < ‖s‖) :
    ‖cQA N d s‖ ≤ δ / 4 := by
  have hR : 0 ≤ 4 * (eigNz d : ℝ) / (N * δ) := by positivity
  have hY : 4 * (eigNz d : ℝ) / (N * δ) < ‖s‖ - eigInvSum d := by linarith
  have hY0 : 0 < ‖s‖ - eigInvSum d := by linarith
  have hD1 := norm_cQA_mul_le hN d (sub_pos.mp hY0)
  by_contra hcon
  rw [not_le] at hcon
  have e1 : δ / 4 * (4 * (eigNz d : ℝ) / (N * δ)) = (eigNz d : ℝ) / N := by
    rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have h1 : δ / 4 * (4 * (eigNz d : ℝ) / (N * δ)) ≤ δ / 4 * (‖s‖ - eigInvSum d) :=
    mul_le_mul_of_nonneg_left hY.le (by positivity)
  have h2 : δ / 4 * (‖s‖ - eigInvSum d) < ‖cQA N d s‖ * (‖s‖ - eigInvSum d) :=
    mul_lt_mul_of_pos_right hcon hY0
  linarith

/-- `β̃(s)(c_A + |s|)² ≥ r/N`: the `r` nonzero `d_i` alone. -/
theorem card_div_le_betaT [Fintype κ] (hN : 0 < N) (d : κ → ℝ) {s : ℂ} (hs : s ≠ 0)
    (hp : ∀ i, 1 + (d i : ℂ) * s ≠ 0) :
    (eigNz d : ℝ) / N ≤ betaT N d s * (eigInvSum d + ‖s‖) ^ 2 := by
  have hS : 0 ≤ eigInvSum d := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (abs_nonneg _)
  have hpos : 0 < eigInvSum d + ‖s‖ := add_pos_of_nonneg_of_pos hS (norm_pos_iff.mpr hs)
  have hterm : ∀ i, d i ≠ 0 →
      ((eigInvSum d + ‖s‖) ^ 2)⁻¹ ≤ d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 := by
    intro i hi
    have hdi : 0 < |d i| := abs_pos.mpr hi
    have hle : |d i|⁻¹ ≤ eigInvSum d :=
      Finset.single_le_sum (f := fun i => |d i|⁻¹) (fun i _ => inv_nonneg.mpr (abs_nonneg _))
        (Finset.mem_univ i)
    have hden : 0 < ‖1 + (d i : ℂ) * s‖ := norm_pos_iff.mpr (hp i)
    have h1 : ‖1 + (d i : ℂ) * s‖ ≤ 1 + |d i| * ‖s‖ := by
      have h5 := norm_add_le (1 : ℂ) ((d i : ℂ) * s)
      rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h5
    have h3 : |d i| * |d i|⁻¹ = 1 := mul_inv_cancel₀ hdi.ne'
    have h4 : |d i| * |d i|⁻¹ ≤ |d i| * eigInvSum d := mul_le_mul_of_nonneg_left hle hdi.le
    have h2 : ‖1 + (d i : ℂ) * s‖ ≤ |d i| * (eigInvSum d + ‖s‖) := by
      have e : |d i| * (eigInvSum d + ‖s‖) = |d i| * eigInvSum d + |d i| * ‖s‖ := by ring
      linarith
    have h6 : ‖1 + (d i : ℂ) * s‖ ^ 2 ≤ (eigInvSum d + ‖s‖) ^ 2 * d i ^ 2 := by
      calc ‖1 + (d i : ℂ) * s‖ ^ 2 ≤ (|d i| * (eigInvSum d + ‖s‖)) ^ 2 :=
            pow_le_pow_left₀ hden.le h2 2
        _ = (eigInvSum d + ‖s‖) ^ 2 * d i ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
    rw [le_div_iff₀ (pow_pos hden 2), inv_mul_le_iff₀ (pow_pos hpos 2)]
    exact h6
  have hsum : (eigNz d : ℝ) * ((eigInvSum d + ‖s‖) ^ 2)⁻¹
      ≤ ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 :=
    card_mul_le_sum (fun i => d i ≠ 0) (fun i => d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2) _ hterm
      (fun i _ => by positivity)
  unfold betaT
  calc (eigNz d : ℝ) / N
      = N⁻¹ * ((eigNz d : ℝ) * ((eigInvSum d + ‖s‖) ^ 2)⁻¹) * (eigInvSum d + ‖s‖) ^ 2 := by
        rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (pow_pos hpos 2).ne', mul_one, inv_mul_eq_div]
    _ ≤ N⁻¹ * (∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2) * (eigInvSum d + ‖s‖) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le))
          (by positivity)

/-! ### Real inequalities -/

/-- From one term of `β̃`, the Cauchy-Schwarz bound `S² ≤ (P/N)α̃` and `α̃β̃ ≤ 1`:
`|D| S ≤ √P t`. -/
theorem core_sq_le {N t α β D S P : ℝ} (hN : 0 < N) (ht : 0 < t) (hβ : 0 ≤ β)
    (hP : 0 ≤ P) (h1 : N⁻¹ * (D ^ 2 / t ^ 2) ≤ β) (h2 : S ^ 2 ≤ P / N * α)
    (h3 : α * β ≤ 1) : |D| * S ≤ √P * t := by
  have h1' : D ^ 2 ≤ N * β * t ^ 2 := by
    rw [inv_mul_le_iff₀ hN, div_le_iff₀ (pow_pos ht 2)] at h1
    exact h1
  have h2' : N * S ^ 2 ≤ P * α := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hN] at h2
    linarith
  have h4 : D ^ 2 * (N * S ^ 2) ≤ (N * β * t ^ 2) * (P * α) :=
    mul_le_mul_of_nonneg' h1' h2' (by positivity) (by positivity)
  have h6 : P * t ^ 2 * (α * β) ≤ P * t ^ 2 * 1 :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h8 : N * (D ^ 2 * S ^ 2) ≤ N * (P * t ^ 2) := by
    calc N * (D ^ 2 * S ^ 2) = D ^ 2 * (N * S ^ 2) := by ring
      _ ≤ (N * β * t ^ 2) * (P * α) := h4
      _ = N * (P * t ^ 2 * (α * β)) := by ring
      _ ≤ N * (P * t ^ 2 * 1) := mul_le_mul_of_nonneg_left h6 hN.le
      _ = N * (P * t ^ 2) := by ring
  have h9 : D ^ 2 * S ^ 2 ≤ P * t ^ 2 := le_of_mul_le_mul_left h8 hN
  have h10 : (|D| * S) ^ 2 ≤ (√P * t) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt hP]
    exact h9
  exact le_of_sq_le_sq h10 (by positivity)

/-- The counting argument behind the bound near a point `γ` of multiplicity `1 ≤ k < r`:
`α̃β̃ ≤ 1` with the two lower bounds for `α̃`, `β̃` and the pole of `P_B` keeps
`u = |w - γ|` away from `0`. -/
theorem core_pole_dist {N k r α β u S cA Q : ℝ} (hN : 0 < N) (hu : 0 < u) (hS : 0 ≤ S)
    (hcA : 0 ≤ cA) (hα : 0 ≤ α) (hab : α * β ≤ 1)
    (h1 : k / N ≤ α * u ^ 2) (h2 : r / N ≤ β * (cA + S) ^ 2) (h5 : N * S ≤ k * u⁻¹ + Q)
    (hk1 : 1 ≤ k) (hkr : k + 1 ≤ r) :
    1 ≤ 3 * N * (cA + Q / N + 1) * u := by
  by_contra hlt
  rw [not_le] at hlt
  have hk0 : 0 ≤ k := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h1' : k ≤ α * u ^ 2 * N := (div_le_iff₀ hN).mp h1
  have h2' : r ≤ β * (cA + S) ^ 2 * N := (div_le_iff₀ hN).mp h2
  have h3 : k * r ≤ (α * u ^ 2 * N) * (β * (cA + S) ^ 2 * N) :=
    mul_le_mul_of_nonneg' h1' h2' hr0 (by positivity)
  have h4 : (α * u ^ 2 * N) * (β * (cA + S) ^ 2 * N)
      = (α * β) * (N * u * (cA + S)) ^ 2 := by ring
  have h6 : (α * β) * (N * u * (cA + S)) ^ 2 ≤ 1 * (N * u * (cA + S)) ^ 2 :=
    mul_le_mul_of_nonneg_right hab (sq_nonneg _)
  have hF4 : k * r ≤ (N * u * (cA + S)) ^ 2 := by linarith
  have h7 : N * S * u ≤ k + Q * u := by
    have h8 : N * S * u ≤ (k * u⁻¹ + Q) * u := mul_le_mul_of_nonneg_right h5 hu.le
    have h9 : (k * u⁻¹ + Q) * u = k + Q * u := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
    linarith
  have h10 : N * (Q / N) = Q := by
    rw [div_eq_mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ hN.ne', mul_one]
  have hX0 : 0 ≤ N * u * (cA + S) := by positivity
  have hNu : 0 < N * u := mul_pos hN hu
  have hXlt : N * u * (cA + S) < k + 1 / 3 := by
    have h11 : 3 * N * (cA + Q / N + 1) * u = 3 * (N * u * cA + N * (Q / N) * u + N * u) := by
      ring
    rw [h11, h10] at hlt
    have h12 : N * u * (cA + S) = N * u * cA + N * S * u := by ring
    linarith
  have hX2 : (N * u * (cA + S)) ^ 2 < (k + 1 / 3) ^ 2 :=
    pow_lt_pow_left₀ hXlt hX0 two_ne_zero
  have hkr' : k * (k + 1) ≤ k * r := mul_le_mul_of_nonneg_left hkr hk0
  have e : (k + 1 / 3) ^ 2 = k * (k + 1) - k / 3 + 1 / 9 := by ring
  linarith

/-! ### One solution at one point -/

/-- `s` solves the scalar Dyson equation at `z`, with `Im s > 0`. -/
def SolAt [Fintype κ] [Fintype ι] (N : ℝ) (v : ι → ℝ) (d : κ → ℝ) (z s : ℂ) : Prop :=
  0 < s.im ∧ s = pC N v (z - cQA N d s)

section Sol

variable [Fintype κ] [Fintype ι]

/-- The denominators of the equation do not vanish at a solution. -/
theorem SolAt.den_ne (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s) :
    (∀ i, 1 + (d i : ℂ) * s ≠ 0) ∧ (∀ j, (v j : ℂ) - (z - cQA N d s) ≠ 0) :=
  Denominators.denominators_of_im hN v d hz H.1

/-- The imaginary parts: `Im(z - q_A(s)) = Im z + β̃ Im s` and `Im s = α̃ Im(z - q_A(s))`. -/
theorem SolAt.im_eq (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s) :
    (z - cQA N d s).im = z.im + betaT N d s * s.im ∧
      s.im = alphaT N v (z - cQA N d s) * (z - cQA N d s).im := by
  obtain ⟨hp, -⟩ := H.den_ne hN hz
  refine ⟨DysonExistence.w_im hp, ?_⟩
  have h := im_pC N v (z - cQA N d s)
  rw [← H.2] at h
  exact h

/-- `Im(z - q_A(s)) > 0` at a solution. -/
theorem SolAt.im_pos (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s) :
    0 < (z - cQA N d s).im := by
  rw [(H.im_eq hN hz).1]
  exact add_pos_of_pos_of_nonneg hz
    (mul_nonneg (DysonExistence.betaT_nonneg (d := d) hN s) H.1.le)

/-- `α̃β̃ ≤ 1` at a solution. -/
theorem SolAt.alpha_beta_le (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s) :
    alphaT N v (z - cQA N d s) * betaT N d s ≤ 1 := by
  obtain ⟨h1, h2⟩ := H.im_eq hN hz
  have hα := DysonExistence.alphaT_nonneg (v := v) hN (z - cQA N d s)
  have hs := H.1
  rw [h1] at h2
  by_contra hcon
  rw [not_le] at hcon
  have h3 : 0 ≤ alphaT N v (z - cQA N d s) * z.im := mul_nonneg hα hz.le
  have h4 : 1 * s.im < alphaT N v (z - cQA N d s) * betaT N d s * s.im :=
    mul_lt_mul_of_pos_right hcon hs
  have e : alphaT N v (z - cQA N d s) * (z.im + betaT N d s * s.im)
      = alphaT N v (z - cQA N d s) * z.im
        + alphaT N v (z - cQA N d s) * betaT N d s * s.im := by ring
  linarith

/-- At a solution, `|1 + d_i s| ≥ 1/(1 + √p)` for every `i`, with `p` the number of `v_j`. -/
theorem SolAt.one_le_mul_norm (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s)
    (i : κ) : 1 ≤ (1 + √(Fintype.card ι : ℝ)) * ‖1 + (d i : ℂ) * s‖ := by
  obtain ⟨hp, -⟩ := H.den_ne hN hz
  have hab := H.alpha_beta_le hN hz
  have hβ := DysonExistence.betaT_nonneg (d := d) hN s
  have ht0 : 0 < ‖1 + (d i : ℂ) * s‖ := norm_pos_iff.mpr (hp i)
  have h1 : N⁻¹ * (d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2) ≤ betaT N d s := by
    have hsingle : d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2
        ≤ ∑ i, d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => d i ^ 2 / ‖1 + (d i : ℂ) * s‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_left hsingle (inv_nonneg.mpr hN.le)
  have h2 : ‖s‖ ^ 2 ≤ (Fintype.card ι : ℝ) / N * alphaT N v (z - cQA N d s) := by
    have h := DysonExistence.norm_pC_sq_le (v := v) hN (z - cQA N d s)
    rwa [← H.2] at h
  have h3 := core_sq_le (S := ‖s‖) hN ht0 hβ (Nat.cast_nonneg _) h1 h2 hab
  have h4 : (1 : ℝ) ≤ ‖1 + (d i : ℂ) * s‖ + |d i| * ‖s‖ := by
    have h5 : ‖(1 : ℂ)‖ ≤ ‖1 + (d i : ℂ) * s‖ + ‖(d i : ℂ) * s‖ := by
      calc ‖(1 : ℂ)‖ = ‖(1 + (d i : ℂ) * s) - (d i : ℂ) * s‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    rwa [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h5
  calc (1 : ℝ) ≤ ‖1 + (d i : ℂ) * s‖ + |d i| * ‖s‖ := h4
    _ ≤ ‖1 + (d i : ℂ) * s‖ + √(Fintype.card ι : ℝ) * ‖1 + (d i : ℂ) * s‖ := by linarith
    _ = (1 + √(Fintype.card ι : ℝ)) * ‖1 + (d i : ℂ) * s‖ := by ring

/-- At a solution, `|q_A(s)| ≤ (1 + √p) N⁻¹ ∑ |d_i|`. -/
theorem SolAt.norm_cQA_le (hN : 0 < N) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s) :
    ‖cQA N d s‖ ≤ (1 + √(Fintype.card ι : ℝ)) * (N⁻¹ * ∑ i, |d i|) := by
  obtain ⟨hp, -⟩ := H.den_ne hN hz
  have hsum : ‖∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)‖
      ≤ ∑ i, (1 + √(Fintype.card ι : ℝ)) * |d i| := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have ht : 0 < ‖1 + (d i : ℂ) * s‖ := norm_pos_iff.mpr (hp i)
    have h1 := H.one_le_mul_norm hN hz i
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ ht]
    calc |d i| = |d i| * 1 := (mul_one _).symm
      _ ≤ |d i| * ((1 + √(Fintype.card ι : ℝ)) * ‖1 + (d i : ℂ) * s‖) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = (1 + √(Fintype.card ι : ℝ)) * |d i| * ‖1 + (d i : ℂ) * s‖ := by ring
  unfold cQA
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  calc N⁻¹ * ‖∑ i, (d i : ℂ) / (1 + (d i : ℂ) * s)‖
      ≤ N⁻¹ * ∑ i, (1 + √(Fintype.card ι : ℝ)) * |d i| :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    _ = (1 + √(Fintype.card ι : ℝ)) * (N⁻¹ * ∑ i, |d i|) := by
        rw [← Finset.mul_sum]
        ring

/-- At a solution with `w = z - q_A(s)` within `δ/2` of `γ`: `N|s|` and `k/|w - γ|` differ
by at most `2p/δ`. -/
theorem SolAt.mul_norm_le (hN : 0 < N) {γ δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, v j ≠ γ → δ ≤ |v j - γ|) {z s : ℂ} (H : SolAt N v d z s)
    (hw : ‖z - cQA N d s - (γ : ℂ)‖ ≤ δ / 2) :
    N * ‖s‖ ≤ (eigMult v γ : ℝ) * ‖z - cQA N d s - (γ : ℂ)‖⁻¹
        + (Fintype.card ι : ℝ) * (2 / δ) ∧
      (eigMult v γ : ℝ) * ‖z - cQA N d s - (γ : ℂ)‖⁻¹
        ≤ N * ‖s‖ + (Fintype.card ι : ℝ) * (2 / δ) := by
  have hps := pole_split hN.ne' v hδ hgap hw
  rw [← H.2] at hps
  have h7 : ‖(N : ℂ) * s‖ = N * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have h8 : ‖(eigMult v γ : ℂ) * ((γ : ℂ) - (z - cQA N d s))⁻¹‖
      = (eigMult v γ : ℝ) * ‖z - cQA N d s - (γ : ℂ)‖⁻¹ := by
    rw [norm_mul, Complex.norm_natCast, norm_inv, norm_sub_rev]
  have h9 := norm_sub_norm_le ((N : ℂ) * s)
    ((eigMult v γ : ℂ) * ((γ : ℂ) - (z - cQA N d s))⁻¹)
  have h10 := norm_sub_norm_le ((eigMult v γ : ℂ) * ((γ : ℂ) - (z - cQA N d s))⁻¹)
    ((N : ℂ) * s)
  rw [norm_sub_rev] at h10
  rw [h7, h8] at h9 h10
  constructor <;> linarith

/-- If `1 ≤ k < r`, then `w = z - q_A(s)` cannot come close to `γ`:
`|w - γ| ≤ δ/2` forces `1 ≤ 3N(c_A + 2p/(Nδ) + 1)|w - γ|`. -/
theorem SolAt.pole_dist (hN : 0 < N) {γ δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, v j ≠ γ → δ ≤ |v j - γ|) (hk1 : 1 ≤ eigMult v γ)
    (hkr : eigMult v γ < eigNz d) {z s : ℂ} (hz : 0 < z.im) (H : SolAt N v d z s)
    (hw : ‖z - cQA N d s - (γ : ℂ)‖ ≤ δ / 2) :
    1 ≤ 3 * N * (eigInvSum d + (Fintype.card ι : ℝ) * (2 / δ) / N + 1)
      * ‖z - cQA N d s - (γ : ℂ)‖ := by
  obtain ⟨hp, -⟩ := H.den_ne hN hz
  have hwim := H.im_pos hN hz
  have hs0 : s ≠ 0 := fun h => by
    have h0 := H.1
    rw [h] at h0
    simp at h0
  have hwne : z - cQA N d s ≠ (γ : ℂ) := fun h => by
    rw [h] at hwim
    simp at hwim
  have hu : 0 < ‖z - cQA N d s - (γ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
  have hcA : 0 ≤ eigInvSum d := Finset.sum_nonneg fun i _ => inv_nonneg.mpr (abs_nonneg _)
  have hk1' : (1 : ℝ) ≤ eigMult v γ := by exact_mod_cast hk1
  have hkr' : (eigMult v γ : ℝ) + 1 ≤ eigNz d := by exact_mod_cast Nat.succ_le_of_lt hkr
  exact core_pole_dist hN hu (norm_nonneg s) hcA
    (DysonExistence.alphaT_nonneg (v := v) hN (z - cQA N d s)) (H.alpha_beta_le hN hz)
    (card_div_le_alphaT hN v γ hwne) (card_div_le_betaT hN d hs0 hp)
    (H.mul_norm_le hN hδ hgap hw).1 hk1' hkr'

/-- If `k = 0` or `k < r`, a solution with `w = z - q_A(s)` within `δ/2` of `γ` is bounded
by a constant of the data. -/
theorem SolAt.norm_le_of_near (hN : 0 < N) {γ δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, v j ≠ γ → δ ≤ |v j - γ|)
    (hk : eigMult v γ = 0 ∨ eigMult v γ < eigNz d) {z s : ℂ} (hz : 0 < z.im)
    (H : SolAt N v d z s) (hw : ‖z - cQA N d s - (γ : ℂ)‖ ≤ δ / 2) :
    ‖s‖ ≤ N⁻¹ * ((eigMult v γ : ℝ)
        * (3 * N * (eigInvSum d + (Fintype.card ι : ℝ) * (2 / δ) / N + 1))
      + (Fintype.card ι : ℝ) * (2 / δ)) := by
  have hwim := H.im_pos hN hz
  have hwne : z - cQA N d s ≠ (γ : ℂ) := fun h => by
    rw [h] at hwim
    simp at hwim
  have hu : 0 < ‖z - cQA N d s - (γ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
  have h5 := (H.mul_norm_le hN hδ hgap hw).1
  have h6 : (eigMult v γ : ℝ) * ‖z - cQA N d s - (γ : ℂ)‖⁻¹
      ≤ (eigMult v γ : ℝ)
        * (3 * N * (eigInvSum d + (Fintype.card ι : ℝ) * (2 / δ) / N + 1)) := by
    by_cases hk0 : eigMult v γ = 0
    · rw [hk0]
      simp
    · have hlt : eigMult v γ < eigNz d := hk.resolve_left hk0
      have hd := H.pole_dist hN hδ hgap (Nat.one_le_iff_ne_zero.mpr hk0) hlt hz hw
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc ‖z - cQA N d s - (γ : ℂ)‖⁻¹ = 1 * ‖z - cQA N d s - (γ : ℂ)‖⁻¹ := (one_mul _).symm
        _ ≤ (3 * N * (eigInvSum d + (Fintype.card ι : ℝ) * (2 / δ) / N + 1)
              * ‖z - cQA N d s - (γ : ℂ)‖) * ‖z - cQA N d s - (γ : ℂ)‖⁻¹ :=
            mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hu.le)
        _ = 3 * N * (eigInvSum d + (Fintype.card ι : ℝ) * (2 / δ) / N + 1) :=
            mul_inv_cancel_right₀ hu.ne' _
  exact (le_inv_mul_iff₀ hN).mpr (by linarith)

end Sol

/-! ### The two results for the boundary behaviour -/

/-- If the multiplicity of γ among the B eigenvalues is zero or less than the number
of nonzero A eigenvalues, all upper half-plane solutions near γ have a common norm bound. -/
theorem sol_bounded_near [Fintype κ] [Fintype ι] (hN : 0 < N) (v : ι → ℝ) (d : κ → ℝ)
    (γ : ℝ) (hk : eigMult v γ = 0 ∨ eigMult v γ < eigNz d) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, ∀ z s : ℂ, 0 < z.im → SolAt N v d z s →
      ‖z - (γ : ℂ)‖ < ε → ‖s‖ ≤ M := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap v γ
  refine ⟨δ / 4, by positivity,
    max (eigInvSum d + 4 * (eigNz d : ℝ) / (N * δ) + 1)
      (N⁻¹ * ((eigMult v γ : ℝ)
          * (3 * N * (eigInvSum d + (Fintype.card ι : ℝ) * (2 / δ) / N + 1))
        + (Fintype.card ι : ℝ) * (2 / δ))), fun z s hz H hzγ => ?_⟩
  by_cases hbig : ‖s‖ ≤ eigInvSum d + 4 * (eigNz d : ℝ) / (N * δ) + 1
  · exact hbig.trans (le_max_left _ _)
  · rw [not_le] at hbig
    refine le_trans ?_ (le_max_right _ _)
    have hq := norm_cQA_le_of_large hN d hδ hbig
    have hw : ‖z - cQA N d s - (γ : ℂ)‖ ≤ δ / 2 := by
      calc ‖z - cQA N d s - (γ : ℂ)‖ = ‖(z - (γ : ℂ)) - cQA N d s‖ := by rw [sub_right_comm]
        _ ≤ ‖z - (γ : ℂ)‖ + ‖cQA N d s‖ := norm_sub_le _ _
        _ ≤ δ / 2 := by linarith
    exact H.norm_le_of_near hN hδ hgap hk hz hw

/-- **Distance from the spectrum of `B`.**  Where `|s| ≤ M`, the point `z - q_A(s)` stays at
distance at least `g > 0` from every `v_j`, with `g` depending only on the data and `M`. -/
theorem sol_gap [Fintype κ] [Fintype ι] (hN : 0 < N) (v : ι → ℝ) (d : κ → ℝ) (M : ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∀ z s : ℂ, 0 < z.im → SolAt N v d z s → ‖s‖ ≤ M →
      ∀ j, g ≤ ‖(v j : ℂ) - (z - cQA N d s)‖ := by
  have hj : ∀ j : ι, ∃ g : ℝ, 0 < g ∧ ∀ z s : ℂ, 0 < z.im → SolAt N v d z s → ‖s‖ ≤ M →
      g ≤ ‖(v j : ℂ) - (z - cQA N d s)‖ := by
    intro j
    obtain ⟨δ, hδ, hgap⟩ := exists_gap v (v j)
    have hden : 0 < N * |M| + (Fintype.card ι : ℝ) * (2 / δ) + 1 := by positivity
    refine ⟨min (δ / 2) (N * |M| + (Fintype.card ι : ℝ) * (2 / δ) + 1)⁻¹,
      lt_min (by positivity) (inv_pos.mpr hden), fun z s hz H hs => ?_⟩
    rw [norm_sub_rev]
    by_cases hw : ‖z - cQA N d s - (v j : ℂ)‖ ≤ δ / 2
    · refine (min_le_right _ _).trans ?_
      have hwim := H.im_pos hN hz
      have hwne : z - cQA N d s ≠ (v j : ℂ) := fun h => by
        rw [h] at hwim
        simp at hwim
      have hu : 0 < ‖z - cQA N d s - (v j : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwne)
      have hk1 : (1 : ℝ) ≤ eigMult v (v j) := by
        have hpos : 0 < eigMult v (v j) :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        exact_mod_cast hpos
      have h5 := (H.mul_norm_le hN hδ hgap hw).2
      have h6 : 1 * ‖z - cQA N d s - (v j : ℂ)‖⁻¹
          ≤ (eigMult v (v j) : ℝ) * ‖z - cQA N d s - (v j : ℂ)‖⁻¹ :=
        mul_le_mul_of_nonneg_right hk1 (inv_nonneg.mpr hu.le)
      have h7 : N * ‖s‖ ≤ N * |M| :=
        mul_le_mul_of_nonneg_left (hs.trans (le_abs_self M)) hN.le
      exact (inv_le_comm₀ hden hu).mpr (by linarith)
    · rw [not_le] at hw
      exact (min_le_left _ _).trans hw.le
  choose g hg0 hg using hj
  obtain ⟨g0, hg00, hg0le⟩ := exists_pos_le g hg0
  exact ⟨g0, hg00, fun z s hz H hs j => (hg0le j).trans (hg j z s hz H hs)⟩

end AnisotropicLocalLaws
