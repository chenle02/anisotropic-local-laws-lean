import AnisotropicLocalLaws.CovarianceEdge.CriticalBounds
import AnisotropicLocalLaws.CovarianceEdge.PoleFreeBounds
import AnisotropicLocalLaws.CovarianceEdge.PopulationBounds
import AnisotropicLocalLaws.CovarianceEdge.ReciprocalCurvature
import AnisotropicLocalLaws.CovarianceEdge.SmallCurvature

/-! # From Knowles–Yin to local edge regularity

`ky_to_regular_uniform` converts Knowles–Yin regularity to local edge regularity
by the reciprocal substitution, for zero deformation and a positive semidefinite population.
The target constant is uniform under the stated norm and aspect bounds.
-/

open Set Metric
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- For zero deformation and a positive semidefinite population, Knowles–Yin
edge regularity implies local edge regularity after reciprocal substitution,
with a constant uniform under the stated norm and aspect bounds. -/
theorem ky_to_regular_uniform {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hτ : 0 < τ) (_hτ1 : τ ≤ 1) :
    ∃ τ₂ > 0, ∀ (p N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A),
      A.PosSemidef → ‖A‖ ≤ τ₀⁻¹ → τ₀ ≤ (p : ℝ) / N → (p : ℝ) / N ≤ τ₀⁻¹ →
      ∀ x a, KYEdge p hA τ x a →
        IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) A τ₂ a (-1 / x) := by
  let T := τ₀⁻¹
  let S := T ^ 2
  let H := 4 * T * S
  let R := H + S + 1
  let b := τ / (1 + T)
  let d := min (b / 2) (τ * b ^ 2 / 2)
  let r := min 1 (min (b / 2) (d / 2))
  let L := 1 + T * S ^ 2 / (d / 2) ^ 2
  let c := 6 * d ^ 2 / R ^ 4
  let κ := min (c * r / 3) (τ * c / (6 * L))
  have hT : 1 ≤ T := (one_le_inv₀ h0).mpr h01
  have hTp : 0 < T := by dsimp [T]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hκ : 0 < κ := by dsimp [κ]; positivity
  refine ⟨min r κ, lt_min hr hκ, ?_⟩
  intro p N A hA hP hnorm hyl hyu x a HK
  have hyl' : τ₀ ≤ (p : ℝ) / Fintype.card (Fin N) := by simpa using hyl
  have hyu' : (p : ℝ) / Fintype.card (Fin N) ≤ τ₀⁻¹ := by simpa using hyu
  obtain ⟨hp, hn⟩ := ky_counts_positive h0 hyl'
  have hpop := ky_population_bounds h0 hA hP hnorm hyu'
  have hN : (Fintype.card (Fin (Fintype.card (Fin N))) : ℝ) / p ≤ T := by
    simpa only [Fintype.card_fin] using ky_reverse_aspect h0 hyl'
  let h := -1 / x
  obtain ⟨hh, hcrit, hcurv⟩ := ky_critical_reciprocal hp hA HK
  have hnonzero : h ≠ 0 := div_ne_zero (by norm_num) HK.nonzero
  have hbound : |h| ≤ H := ky_critical_bound hp hT hS (fun i => (hpop i).2) hN hcrit
  have hvalue : kyX p (kyS p hA) h = a := by
    rw [kyX_eq_kyF hA hnonzero, ky_reciprocal_involution HK.nonzero]
    exact HK.value
  have hlow : b ≤ |h| := by
    have hu := ky_critical_value_upper hp hT hN hcrit
    rw [hvalue] at hu
    dsimp [b]
    rw [div_le_iff₀ (by positivity : 0 < 1 + T)]
    nlinarith only [hu, HK.positive, le_abs_self a]
  have hgap : ∀ i, d ≤ |h - kyS p hA i| := by
    intro i
    have hsi := (hpop i).1
    by_cases hsmall : kyS p hA i < b / 2
    · have he := abs_sub_abs_le_abs_sub h (kyS p hA i)
      rw [abs_of_nonneg hsi] at he
      exact (min_le_left _ _).trans (by linarith only [he, hlow, hsmall])
    · have hsi' : b / 2 ≤ kyS p hA i := le_of_not_gt hsmall
      have hsp : 0 < kyS p hA i := (half_pos hb).trans_le hsi'
      have ht := HK.poles i hsp
      have he : x + (kyS p hA i)⁻¹ =
          (h - kyS p hA i) / (h * kyS p hA i) := by
        have hi : x = -1 / h := (ky_reciprocal_involution HK.nonzero).symm
        rw [hi]
        field_simp
        ring
      rw [he, abs_div, abs_mul, abs_of_pos hsp,
        le_div_iff₀ (mul_pos (abs_pos.mpr hnonzero) hsp)] at ht
      have hm : b * (b / 2) ≤ |h| * kyS p hA i :=
        mul_le_mul hlow hsi' (half_pos hb).le (abs_nonneg h)
      have ht' := mul_le_mul_of_nonneg_left hm hτ.le
      exact (min_le_right _ _).trans (by nlinarith only [ht, ht'])
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrb : r ≤ b / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrd : r ≤ d / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hnear : ∀ k : ℝ, |k - h| ≤ r →
      k ≠ 0 ∧ (∀ i, d / 2 ≤ |k - kyS p hA i|) ∧
        (∀ i, k - kyS p hA i ≠ 0) ∧ (∀ i, |k - kyS p hA i| ≤ R) := by
    intro k hk
    have hkgap := ky_poles_near hd hgap (hk.trans hrd)
    refine ⟨?_, hkgap, fun i => abs_pos.mp ((half_pos hd).trans_le (hkgap i)), ?_⟩
    · intro heq
      rw [heq, zero_sub, abs_neg] at hk
      linarith only [hk, hlow, hrb, hb]
    · intro i
      calc
        |k - kyS p hA i| ≤ |k - h| + |h - kyS p hA i| := abs_sub_le _ _ _
        _ ≤ r + (|h| + |kyS p hA i|) := add_le_add hk (abs_sub _ _)
        _ ≤ 1 + (H + S) := add_le_add hr1 (add_le_add hbound (hpop i).2)
        _ = R := by dsimp [R]; ring
  have hκlower : κ ≤ |kyDD p (kyS p hA) h| := by
    by_contra hfail
    let s := |kyDD p (kyS p hA) h|
    have hs : 0 < s := abs_pos.mpr hcurv
    have hsk : s < κ := lt_of_not_ge hfail
    have hsr : 3 * s / c < r := by
      have ht := hsk.trans_le (min_le_left _ _)
      rw [div_lt_iff₀ hc]
      nlinarith only [ht]
    have hsl : L * (3 * s / c) < τ := by
      have ht := hsk.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity : 0 < 6 * L)] at ht
      rw [← mul_div_assoc, div_lt_iff₀ hc]
      nlinarith only [ht, mul_pos hs hL]
    obtain ⟨dir, hdir, hstart⟩ : ∃ dir : ℝ, (dir = 1 ∨ dir = -1) ∧
        dir * kyDD p (kyS p hA) h = s := by
      rcases le_total 0 (kyDD p (kyS p hA) h) with ht | ht
      · exact ⟨1, Or.inl rfl, by dsimp [s]; rw [one_mul, abs_of_nonneg ht]⟩
      · exact ⟨-1, Or.inr rfl, by dsimp [s]; rw [neg_one_mul, abs_of_nonpos ht]⟩
    have hdirabs : |dir| = 1 := by rcases hdir with rfl | rfl <;> norm_num
    have hdirsq : dir ^ 2 = 1 := by rcases hdir with rfl | rfl <;> norm_num
    have hcoord : ∀ t ∈ Icc 0 r, |(h + dir * t) - h| ≤ r := by
      intro t ht
      rw [add_sub_cancel_left, abs_mul, hdirabs, one_mul, abs_of_nonneg ht.1]
      exact ht.2
    have hD : ∀ t ∈ Icc 0 r,
        HasDerivAt (fun t : ℝ => kyD p (kyS p hA) (h + dir * t))
          (dir * kyDD p (kyS p hA) (h + dir * t)) t := by
      intro t ht
      refine ((kyD_hasDerivAt (hnear _ (hcoord t ht)).2.2.1).comp t
        (((hasDerivAt_id t).const_mul dir).const_add h)).congr_deriv ?_
      ring
    have hDD : ∀ t ∈ Icc 0 r,
        HasDerivAt (fun t : ℝ => dir * kyDD p (kyS p hA) (h + dir * t))
          (kyDDD p (kyS p hA) (h + dir * t)) t := by
      intro t ht
      refine (((kyDD_hasDerivAt (hnear _ (hcoord t ht)).2.2.1).comp t
        (((hasDerivAt_id t).const_mul dir).const_add h)).const_mul dir).congr_deriv ?_
      calc
        dir * (kyDDD p (kyS p hA) (h + dir * t) * (dir * 1)) =
            dir ^ 2 * kyDDD p (kyS p hA) (h + dir * t) := by ring
        _ = _ := by rw [hdirsq, one_mul]
    obtain ⟨t, ht, htc⟩ := ky_second_zero_right hr hc hs hsr.le
      (by simpa using hcrit) (by simpa using hstart) hD hDD
      (fun t ht => kyDDD_negative hp hd hR hgap hcrit
        (hnear _ (hcoord t ht)).2.2.1 (hnear _ (hcoord t ht)).2.2.2)
    let k := h + dir * t
    have hkdist : |k - h| = t := by
      dsimp [k]
      rw [add_sub_cancel_left, abs_mul, hdirabs, one_mul, abs_of_pos ht.1]
    have hknear : |k - h| < r := by rw [hkdist]; exact ht.2.trans_lt hsr
    have hkprops := hnear k hknear.le
    have hkdom := (ky_mem_admD_iff hp hA k).mpr ⟨hkprops.1, hkprops.2.2.1⟩
    have hkcrit : kyD p (kyS p hA) k = 0 := htc
    have hkneq : k ≠ h := by intro he; rw [he, sub_self, abs_zero] at hkdist; linarith [ht.1]
    have hx' : -1 / k ≠ 0 := div_ne_zero (by norm_num) hkprops.1
    have hcrit' : deriv (kyF p hA) (-1 / k) = 0 := by
      rw [ky_chain_first hp hA hkdom, hkcrit, mul_zero]
    have hneq' : -1 / k ≠ x := by
      intro he
      apply hkneq
      have hi := congrArg (fun z : ℝ => -1 / z) he
      simpa only [ky_reciprocal_involution hkprops.1] using hi
    have hsep := HK.separated (-1 / k) hx' (ky_admissible hp hA hkdom).2 hcrit' hneq'
    have hvalk := kyX_eq_kyF (p := p) hA hkprops.1
    have hXbound : |kyX p (kyS p hA) k - kyX p (kyS p hA) h| ≤ L * |k - h| := by
      have hv := (convex_closedBall h r).norm_image_sub_le_of_norm_deriv_le
        (fun u hu => (kyX_hasDerivAt (p := p) (hnear u (by simpa only [mem_closedBall, Real.dist_eq] using hu)).2.2.1).differentiableAt)
        (fun u hu => by
          have hup := hnear u (by simpa only [mem_closedBall, Real.dist_eq] using hu)
          rw [(kyX_hasDerivAt hup.2.2.1).deriv, Real.norm_eq_abs]
          exact kyD_abs_le hp (half_pos hd) hS.le (fun i => (hpop i).2) hup.2.1 hN)
        (mem_closedBall_self hr.le) (by simpa only [mem_closedBall, Real.dist_eq] using hknear.le)
      simpa only [Real.norm_eq_abs] using hv
    rw [← hvalk, ← hvalue] at hsep
    rw [hkdist] at hXbound
    linarith only [hsep, hXbound, hsl, mul_le_mul_of_nonneg_left ht.2 hL.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    have hkdist : |k - h| < min r κ := abs_lt.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩
    have hkprops := hnear k (hkdist.le.trans (min_le_left _ _))
    exact (ky_mem_admD_iff hp hA k).mpr ⟨hkprops.1, hkprops.2.2.1⟩
  · rw [xtilde_eq_kyF hp hA hh, ky_reciprocal_involution HK.nonzero]
    exact HK.value
  · rw [(ky_xtilde_hasDerivAt hp hA hh).deriv, hcrit]
  · rw [ky_xtilde_deriv2 hp hA hh]
    exact (min_le_right _ _).trans hκlower

end AnisotropicLocalLaws
