import AnisotropicLocalLaws.CovarianceEdge.CriticalBounds
import AnisotropicLocalLaws.CovarianceEdge.PopulationBounds
import AnisotropicLocalLaws.CovarianceEdge.ReciprocalCurvature
import AnisotropicLocalLaws.CovarianceEdge.Separation
import AnisotropicLocalLaws.Edge.LowerBoundD

/-! # From local to Knowles–Yin edge regularity

`regular_to_ky_uniform` converts local edge regularity to Knowles–Yin regularity
by the reciprocal substitution, for zero deformation and a positive semidefinite population.
The target constant is uniform under the stated norm and aspect bounds.
-/

open Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

namespace AnisotropicLocalLaws

/-- For zero deformation and a positive semidefinite population, local edge
regularity implies Knowles–Yin regularity after reciprocal substitution,
with a constant uniform under the stated norm and aspect bounds. -/
theorem regular_to_ky_uniform {τ₀ τ : ℝ} (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ∃ τ₂ > 0, ∀ (p N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (hA : Aᵀ = A),
      A.PosSemidef → ‖A‖ ≤ τ₀⁻¹ → τ₀ ≤ (p : ℝ) / N → (p : ℝ) / N ≤ τ₀⁻¹ →
      ∀ e he, IsRegularEdge (0 : Matrix (Fin p) (Fin p) ℝ) A τ e he →
        KYEdge p hA τ₂ (-1 / he) e := by
  let T := τ₀⁻¹
  let S := T ^ 2
  let H := 4 * T * S
  let R := H + S
  let δ := min (edgeRc τ₀ τ) (τ / edgeKc τ₀ τ)
  have hT : 1 ≤ T := (one_le_inv₀ h0).mpr h01
  have hTp : 0 < T := by dsimp [T]; positivity
  have hS : 0 < S := by dsimp [S]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hδ : 0 < δ := lt_min (edgeRc_pos h0 hτ) (div_pos hτ (edgeKc_pos h0 hτ))
  let τ₂ := min (τ ^ 2 / S) (min (τ / (H * S)) (δ ^ 3 / (2 * R ^ 2)))
  have hτ₂ : 0 < τ₂ := by dsimp [τ₂]; positivity
  refine ⟨τ₂, hτ₂, ?_⟩
  intro p N A hA hP hnorm hyl hyu e he Hreg
  have hyl' : τ₀ ≤ (p : ℝ) / Fintype.card (Fin N) := by simpa using hyl
  have hyu' : (p : ℝ) / Fintype.card (Fin N) ≤ τ₀⁻¹ := by simpa using hyu
  obtain ⟨hp, hn⟩ := ky_counts_positive h0 hyl'
  have hpop := ky_population_bounds h0 hA hP hnorm hyu'
  have hN : (Fintype.card (Fin (Fintype.card (Fin N))) : ℝ) / p ≤ T := by
    simpa only [Fintype.card_fin] using ky_reverse_aspect h0 hyl'
  have hh : he ∈ admD (0 : Matrix (Fin p) (Fin p) ℝ) A :=
    Hreg.nhd ⟨by linarith, by linarith⟩
  obtain ⟨hhe0, hpoles⟩ := (ky_mem_admD_iff hp hA he).mp hh
  have hc : kyD p (kyS p hA) he = 0 := by
    rw [← (ky_xtilde_hasDerivAt hp hA hh).deriv]
    exact Hreg.crit
  have hgaps := ky_regular_gaps hp hA Hreg
  have hbound : |he| ≤ H := ky_critical_bound hp hT hS (fun i => (hpop i).2) hN hc
  have Hdata : EdgeData (0 : Matrix (Fin p) (Fin p) ℝ) A τ₀ τ e he :=
    ⟨by simp, hA, h0, h01, hτ, hτ1, hnorm, by simp; positivity,
      by simpa only [Fintype.card_fin] using hyl,
      by simpa only [Fintype.card_fin] using hyu, Hreg⟩
  have hvalue : kyX p (kyS p hA) he = e := by
    rw [← ky_xtilde_eq hp hA hh]
    exact Hreg.value
  refine ⟨div_ne_zero (by norm_num) hhe0, (ky_admissible hp hA hh).2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← xtilde_eq_kyF hp hA hh]
    exact Hreg.value
  · rw [ky_chain_first hp hA hh, hc, mul_zero]
  · rw [ky_chain_second hp hA hh hc]
    apply mul_ne_zero (pow_ne_zero 4 hhe0)
    have hcurv := Hreg.curv
    rw [ky_xtilde_deriv2 hp hA hh] at hcurv
    exact abs_pos.mp (hτ.trans_le hcurv)
  · have hsq : τ ^ 2 ≤ he ^ 2 := by
      have ht := pow_le_pow_left₀ hτ.le hgaps.1 2
      simpa only [sq_abs] using ht
    calc
      τ₂ ≤ τ ^ 2 / S := min_le_left _ _
      _ ≤ he ^ 2 / S := div_le_div_of_nonneg_right hsq hS.le
      _ ≤ kyX p (kyS p hA) he :=
        ky_critical_value_lower hp hS (fun i => (hpop i).1)
          (fun i => (le_abs_self _).trans (hpop i).2) hpoles hc
      _ = e := hvalue
  · intro x hx hd hcrit hxne
    let g := -1 / x
    have hg0 : g ≠ 0 := div_ne_zero (by norm_num) hx
    have hgdom := ky_reciprocal_mem hp hA hx hd
    have hgpol := ((ky_mem_admD_iff hp hA g).mp hgdom).2
    have hcg : kyD p (kyS p hA) g = 0 := by
      have ht := ky_chain_first hp hA hgdom
      rw [ky_reciprocal_involution hx, hcrit] at ht
      exact (mul_eq_zero.mp ht.symm).resolve_left (pow_ne_zero 2 hg0)
    have hgbound : |g| ≤ H :=
      ky_critical_bound hp hT hS (fun i => (hpop i).2) hN hcg
    have hgne : g ≠ he := by
      intro heq
      apply hxne
      have ht := congrArg (fun t : ℝ => -1 / t) heq
      simpa only [g, ky_reciprocal_involution hx] using ht
    have hdist : 0 < |g - he| := abs_pos.mpr (sub_ne_zero.mpr hgne)
    have hδgap : δ ≤ |he - g| := by
      by_contra hfail
      have hlt : |g - he| < δ := by rw [abs_sub_comm]; exact lt_of_not_ge hfail
      have ht := Hdata.xtilde_taylor (hlt.trans_le (min_le_left _ _))
      rw [(ky_xtilde_hasDerivAt hp hA hgdom).deriv, hcg, zero_sub, abs_neg, abs_mul] at ht
      have hlo := mul_le_mul_of_nonneg_right Hreg.curv hdist.le
      have hup : edgeKc τ₀ τ * |g - he| < τ := by
        have ht := (lt_div_iff₀ (edgeKc_pos h0 hτ)).mp (hlt.trans_le (min_le_right _ _))
        nlinarith
      nlinarith [mul_pos hdist (sub_pos.mpr hup)]
    have hsep := ky_critical_separation hp hR hδ hpoles hgpol hc hcg hδgap (fun i => by
      calc
        |g - kyS p hA i| ≤ |g| + |kyS p hA i| := abs_sub _ _
        _ ≤ H + S := add_le_add hgbound (hpop i).2)
    have hgvalue : kyX p (kyS p hA) g = kyF p hA x := by
      rw [kyX_eq_kyF hA hg0]
      dsimp [g]
      rw [ky_reciprocal_involution hx]
    rw [hvalue, hgvalue, abs_sub_comm] at hsep
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans hsep
  · intro i hi
    have hsp : 0 < kyS p hA i := hi
    have hs0 : kyS p hA i ≠ 0 := ne_of_gt hsp
    have hid : -1 / he + (kyS p hA i)⁻¹ =
        (he - kyS p hA i) / (he * kyS p hA i) := by
      field_simp
      ring
    rw [hid, abs_div, abs_mul, abs_of_pos hsp]
    have hden : |he| * kyS p hA i ≤ H * S :=
      mul_le_mul hbound ((le_abs_self _).trans (hpop i).2) hsp.le hH.le
    calc
      τ₂ ≤ τ / (H * S) := (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ τ / (|he| * kyS p hA i) :=
        div_le_div_of_nonneg_left hτ.le (mul_pos (abs_pos.mpr hhe0) hsp) hden
      _ ≤ _ := div_le_div_of_nonneg_right (hgaps.2 i) (by positivity)

end AnisotropicLocalLaws
