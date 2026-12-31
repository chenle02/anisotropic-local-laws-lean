import AnisotropicLocalLaws.Dyson.Existence
import AnisotropicLocalLaws.LinearAlgebra.RealNoiseNorm

/-! # Bounds for scalar trace transforms and the Dyson shift

`norm_avg_card_le` bounds normalized finite sums of complex terms.
`norm_pC_le` and `norm_cQA_le` apply this bound to the two scalar transforms.
`s2_bound` controls the self-energy of the Dyson solution using spectral bounds
and the dimensions relative to the normalization.
-/

open Matrix

noncomputable section

namespace AnisotropicLocalLaws.ProxyNorm

open Set Filter Topology
open AnisotropicLocalLaws.ScalarNet AnisotropicLocalLaws.EdgeCoefficients

open AnisotropicLocalLaws.EdgeBranch (pC)
open AnisotropicLocalLaws.DysonExistence AnisotropicLocalLaws.Denominators
  AnisotropicLocalLaws.EdgeKernel
/-! ### Bounds for normalized sums -/

section BridgeConstants

variable {κ ι : Type*} [Fintype κ] [Fintype ι] {N : ℝ} {d : κ → ℝ} {v : ι → ℝ}

omit [Fintype κ] in
/-- Terms bounded by M have normalized sum norm at most M times their number divided by N. -/
theorem norm_avg_card_le {α : Type*} [Fintype α] (hN : 0 < N) (f : α → ℂ) {M : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ M) :
    ‖(N : ℂ)⁻¹ * ∑ i, f i‖ ≤ (Fintype.card α : ℝ) / N * M := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hsum : ‖∑ i, f i‖ ≤ (Fintype.card α : ℝ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖f i‖ ≤ ∑ _i : α, M := Finset.sum_le_sum fun i _ => hf i
      _ = (Fintype.card α : ℝ) * M := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc N⁻¹ * ‖∑ i, f i‖ ≤ N⁻¹ * ((Fintype.card α : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum (inv_pos.2 hN).le
    _ = (Fintype.card α : ℝ) / N * M := by ring

omit [Fintype κ] in
/-- `|P_B(w)| ≤ (p/N)/g` off a `g`-neighbourhood of the spectrum. -/
theorem norm_pC_le (hN : 0 < N) {w : ℂ} {g : ℝ} (hg : 0 < g)
    (hw : ∀ j, g ≤ ‖(v j : ℂ) - w‖) :
    ‖pC N v w‖ ≤ (Fintype.card ι : ℝ) / N * (1 / g) := by
  unfold pC
  refine norm_avg_card_le hN _ (fun j => ?_)
  rw [norm_inv, one_div]
  exact inv_anti₀ hg (hw j)

omit [Fintype ι] in
/-- `|q_A(s)| ≤ (k/N) D/m` when every `|1 + d_i s| ≥ m`. -/
theorem norm_cQA_le (hN : 0 < N) {s : ℂ} {m Db : ℝ} (hm : 0 < m)
    (hs : ∀ i, m ≤ ‖1 + (d i : ℂ) * s‖) (hDb : ∀ i, |d i| ≤ Db) :
    ‖cQA N d s‖ ≤ (Fintype.card κ : ℝ) / N * (Db / m) := by
  unfold cQA
  refine norm_avg_card_le hN _ (fun i => ?_)
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have hpos : 0 < ‖1 + (d i : ℂ) * s‖ := lt_of_lt_of_le hm (hs i)
  rw [div_le_div_iff₀ hpos hm]
  have h0 : 0 ≤ Db := (abs_nonneg _).trans (hDb i)
  nlinarith [hDb i, hs i, abs_nonneg (d i)]

end BridgeConstants

/-! ### The self-energy bound -/

section BridgeReturn

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] {N : ℝ} {d : κ → ℝ} {v : ι → ℝ}

/-- At the Dyson solution, the self-energy norm is at most
`2(V + |z|) + 4(p/N)D + 2(k/N)D` when `|v_j| ≤ V` and `|d_i| ≤ D`. -/
theorem s2_bound (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) {V D : ℝ} (hV : ∀ j, |v j| ≤ V)
    (hD : ∀ i, |d i| ≤ D) (hV0 : 0 ≤ V) (hD0 : 0 ≤ D) :
    ‖-cQA N d (sDyson N v d z)‖ ≤ 2 * (V + ‖z‖) + 4 * ((Fintype.card ι : ℝ) / N) * D +
      2 * ((Fintype.card κ : ℝ) / N) * D := by
  obtain ⟨-, hsol, -, -⟩ := sDyson_spec (v := v) (d := d) hN hz
  have hsfix : sDyson N v d z = pC N v (z + -cQA N d (sDyson N v d z)) := by
    rw [← sub_eq_add_neg]; exact hsol.2.2
  have hrp : 0 ≤ (Fintype.card ι : ℝ) / N := by positivity
  have hrk : 0 ≤ (Fintype.card κ : ℝ) / N := by positivity
  by_contra hcon
  rw [not_le] at hcon
  set S := ‖-cQA N d (sDyson N v d z)‖ with hS
  have hz0 := norm_nonneg z
  have hSpos : 0 < S := by nlinarith
  have hgap : ∀ j, S / 2 ≤ ‖(v j : ℂ) - (z + -cQA N d (sDyson N v d z))‖ := by
    intro j
    have e : -cQA N d (sDyson N v d z)
        = -((v j : ℂ) - (z + -cQA N d (sDyson N v d z))) + (v j : ℂ) - z := by ring
    have h1 : S ≤ ‖(v j : ℂ) - (z + -cQA N d (sDyson N v d z))‖ + |v j| + ‖z‖ := by
      rw [hS]
      conv_lhs => rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (-((v j : ℂ) - (z + -cQA N d (sDyson N v d z)))) (v j : ℂ)
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at this
      linarith
    have := hV j
    nlinarith
  have hs1 : ‖sDyson N v d z‖ ≤ (Fintype.card ι : ℝ) / N * (1 / (S / 2)) := by
    rw [hsfix]; exact norm_pC_le hN (by positivity) hgap
  have hhalf : ∀ i, 1 / 2 ≤ ‖1 + (d i : ℂ) * sDyson N v d z‖ := by
    intro i
    have hds : ‖(d i : ℂ) * sDyson N v d z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |d i| * ‖sDyson N v d z‖ ≤ D * ((Fintype.card ι : ℝ) / N * (1 / (S / 2))) :=
        mul_le_mul (hD i) hs1 (norm_nonneg _) hD0
      have h2 : D * ((Fintype.card ι : ℝ) / N * (1 / (S / 2))) ≤ 1 / 2 := by
        rw [show D * ((Fintype.card ι : ℝ) / N * (1 / (S / 2)))
            = 4 * ((Fintype.card ι : ℝ) / N) * D / (2 * S) by field_simp; ring]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    have h2 := norm_sub_norm_le (1 : ℂ) (-((d i : ℂ) * sDyson N v d z))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h2
    linarith
  have hq := norm_cQA_le (d := d) hN (by norm_num : (0 : ℝ) < 1 / 2) hhalf hD
  rw [norm_neg] at hS
  have : S ≤ 2 * ((Fintype.card κ : ℝ) / N) * D := by
    rw [hS]; calc _ ≤ _ := hq
      _ = 2 * ((Fintype.card κ : ℝ) / N) * D := by ring
  nlinarith

end BridgeReturn

end AnisotropicLocalLaws.ProxyNorm
