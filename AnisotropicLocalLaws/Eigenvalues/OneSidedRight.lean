import AnisotropicLocalLaws.Eigenvalues.OneSidedImaginaryPart

/-! # Exclusion above a regular greatest support point

`oneSided_comparison` gives averaged comparison on an edge domain and the exterior domain.
`oneSided_right_of_comparison` obtains spectral exclusion from this comparison.
`one_sided_right` confines every eigenvalue below the greatest support point plus
n^{-2/3+ε} with high probability under eventual regularity of that edge.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {e : ℕ → ℝ} {N : ℕ} {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct τ τ' ε Cm CZ : ℝ}

/-- The standing assumptions, eventual regularity of one edge and bounded-entry hypotheses
give averaged resolvent comparison on its edge domain and the exterior domain. -/
theorem oneSided_comparison (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (E : SuppEv μ p Zt χt C4t ct)
    (hR : ∀ n, N ≤ n → ∃ he, IsRegularEdge (B n) (A n) τ (e n) he)
    (hε0 : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (h' : 0 < τ') (hτ' : τ' ≤ edgeTau τ₀ τ) :
    ComparisonGeneral μ Zt B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ τ' 1 ε (max 1 (2 * √C4t)) := by
  have hτ := hε0.trans_le hετ
  have Gext := greenExt_of_lemma (τA := 1) (Atoms := fun n => (oneSidedAtoms n : Set ℝ)) comparisonLemma H hε0 (hετ.trans_lt hτ1) h' (by
    exact (hτ'.trans (edgeTau_le H.tau_pos hτ hτ1.le)).trans_lt hτ1)
  have Gedge := greenEdges_of_lemma (τA := 1) (Atoms := fun n => (oneSidedAtoms n : Set ℝ)) comparisonLemma H hε0 hετ hτ1 hτ'
  have h1' : τ' < 1 := (hτ'.trans (edgeTau_le H.tau_pos hτ hτ1.le)).trans_lt hτ1
  have hi : τ⁻¹ ≤ ε⁻¹ := inv_anti₀ hε0 hετ
  intro ε₀ hε₀ D hD
  filter_upwards [comparison_general_ext H E hε0 (hετ.trans_lt hτ1) h' h1' Gext ε₀ hε₀ D hD,
    comparison_general_edges H E hε0 hετ hτ1 hτ' Gedge hε₀ hD, eventually_ge_atTop N] with n h1 h2 hnN w
  obtain ⟨⟨c, z⟩, hw⟩ := w
  have ha := subDom_subset hw
  have hall : z ∈ ThetaAll ε 1 (fun n => (oneSidedAtoms n : Set ℝ)) n :=
    ⟨allEps_im_pos ha, ha.2.1.trans hi, ha.2.2.2.1, ha.2.2.2.2.trans hi,
      fun a h => ha.2.2.1 a (Finset.mem_coe.mp h)⟩
  cases c with
  | none =>
    refine h1 ⟨z, ha.1, hall, fun t ht => ?_⟩
    rw [← Real.dist_eq]
    exact hw.2.trans (Metric.infDist_le_dist_of_mem ht)
  | some tag =>
    have hr : ∃ he, IsRegularEdge (B n) (A n) τ
        (endPt (oneSidedEnds e n) (oneSidedEnds e n) tag) he := by
      simpa [endPt, oneSidedEnds] using hR n hnN
    exact h2 (endPt (oneSidedEnds e n) (oneSidedEnds e n) tag) (fun _ => hr)
      ⟨z, ha.1, hall, ha.2.1, hw.2⟩

/-- Comparison, sample closeness and a norm bound exclude eigenvalues at or above
`e + n^{-2/3+ε}` with high probability for an eventually regular greatest support point. -/
theorem oneSided_right_of_comparison (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hN : 1 ≤ N)
    (hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ τ (e n) he)
    (hmax : ∀ n, N ≤ n → IsGreatest (detLaw (B n) (A n)).support (e n))
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (CZ + 1) ^ 2 ≤ τ⁻¹)
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ComparisonGeneral μ Zt B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e)
      τ (tauP τ₀ τ 1) 1 (ε / 16) Cm) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      x < e n + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)} := by
  obtain ⟨_, H1⟩ := hEdge N le_rfl
  have h' := tauP_pos H1.tau0_pos H1.tau_pos zero_lt_one
  have h1' : tauP τ₀ τ 1 ≤ 1 := tauP_le_one H1.tau0_pos H1.tau_pos H1.tau_le
  have hsmall := oneSided_im_mn_right H hEdge hmax hε hε1 hCm hCZ hclose hnorm hcomp
  have hex := exclusion_of_subset (U := oneSidedRLab B A e τ (tauP τ₀ τ 1) ε N)
    (z := fun n E => rPt B A oneSidedAtoms τ (tauP τ₀ τ 1) 1 ε n E.1) Z H.symm_B H.symm_A
    (S := fun n => {x | |x| ≤ τ⁻¹ ∧ e n + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) ≤ x})
    (c := ε / 16) (L := τ⁻¹) (by positivity) (inv_pos.mpr H1.tau_pos).le
    (by
      filter_upwards [eventually_ge_atTop N,
        eventually_le_rpow (tauP τ₀ τ 1)⁻¹ (by linarith only [hε1] : 0 < 2 / 3 - ε / 2)] with n hn hn2 x hx
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
      have hxE : e n < x := by
        have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn1) (-(2 / 3 : ℝ) + ε)
        linarith only [hp, hx.2]
      have hd := oneSided_infDist_right (hmax n hn) hxE.le
      refine ⟨hx.1, ⟨⟨x, hN.trans hn, hx.1, le_min ?_ ?_, by simp⟩, hn, hxE⟩, rfl⟩
      · rw [hd]
        have hp := Real.rpow_le_rpow_of_exponent_le hn1 (show -(2 / 3 : ℝ) + ε / 2 ≤ -(2 / 3 : ℝ) + ε by linarith only [hε])
        linarith only [hp, hx.2]
      · rw [show -(2 / 3 : ℝ) + ε / 2 = -(2 / 3 - ε / 2) by ring,
          Real.rpow_neg (zero_le_one.trans hn1)]
        exact inv_le_of_inv_le₀ h' hn2)
    (Eventually.of_forall fun n E => by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast E.1.2.1
      have h := (eta_numbers E.1.2.1 hε.le ((min_le_right _ _).trans h1') E.1.2.2.2.1).2.2.2.2.2.2
      refine le_trans ?_ h
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hε])) hsmall
  have hbd := spectrum_bounded_whp Z Zt H1.tau0_pos hτC H.norm_A H.norm_B hclose hnorm
  intro D hD
  filter_upwards [(hex.inter hbd) D hD] with n hn
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨h1, h2⟩ x hx
  exact lt_of_not_ge (fun hc => h1 x hx ⟨h2 x hx, hc⟩)

/-- Under the standing assumptions and eventual regularity of the greatest support point,
every eigenvalue is below `e + n^{-2/3+ε}` with high probability for every positive ε. -/
theorem one_sided_right {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (_hτ1 : τ < 1)
    (hN : 1 ≤ N)
    (hE : ∀ n, N ≤ n → IsGreatest (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω |
      ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
        x < e n + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)} := by
  have hs := smallTau_pos H.tau_pos hτ
  obtain ⟨s1, s2, -⟩ := smallTau_spec H.tau_pos H.tau_lt.le hs (min_le_right _ _)
  set s := smallTau τ₀ τ
  have hs1 : s < 1 := by linarith only [s1]
  have hR : ∀ n, N ≤ n → ∃ he, IsRegularEdge (B n) (A n) s (e n) he := fun n hn => by
    obtain ⟨he, hh⟩ := (hE n hn).2
    exact ⟨he, hh.mono_tau (min_le_left _ _)⟩
  have hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ s (e n) he := fun n hn => by
    obtain ⟨he, hh⟩ := hR n hn
    exact ⟨he, H.oneSided_data hs hs1.le (hN.trans hn) hh⟩
  have hc := H.c4.c_pos
  have h4 : 0 < cχ / 4 := by linarith only [hc]
  have h42 : cχ / 4 < cχ / 2 := by linarith only [hc]
  have hCZ0 : 0 ≤ covCZ τ₀ := by unfold covCZ; positivity
  have hCZnorm : 2 * √(1 + τ₀⁻¹) < covCZ τ₀ := by unfold covCZ; linarith only
  intro ε hε
  have hε' : 0 < min ε s := lt_min hε hs
  have hsmall := oneSided_right_of_comparison (Zt := truncZ μ Z χ (cχ / 4)) H hN hEdge
    (fun n hn => (hE n hn).1) hε' ((min_le_right _ _).trans hs1.le)
    (zero_le_one.trans (le_max_left _ _))
    hCZ0 s2
    (trunc_close H.c1 H.c4 h4 h42 H.aspect)
    (trunc_norm H.c1 H.c4 h4 h42 (inv_pos.mpr H.tau_pos).le hCZnorm H.aspect)
    (oneSided_comparison H (SuppEv.of_trunc H.c1 H.c4 H.C4_pos.le h4 h42) hR
      (by positivity) ((div_le_self hε'.le (by norm_num : (1 : ℝ) ≤ 16)).trans (min_le_right _ _)) hs1
      (tauP_pos H.tau_pos hs zero_lt_one) (min_le_right _ _))
  intro D hD
  filter_upwards [hsmall D hD, eventually_ge_atTop N] with n hn hnN
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  intro ω hω x hx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hnN
  have ht : (n : ℝ) ^ (-(2 / 3 : ℝ) + min ε s) ≤ (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [min_le_left ε s])
  exact (hω x hx).trans_le (add_le_add le_rfl ht)

end AnisotropicLocalLaws
