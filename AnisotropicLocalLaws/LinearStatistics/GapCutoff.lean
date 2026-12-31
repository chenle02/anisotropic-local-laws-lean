import AnisotropicLocalLaws.LinearStatistics.GapIndicator

/-! # Smooth cutoffs for counts across a spectral gap

`gapCount_above_locally_constant` gives local constancy of the upper indicator away from its cut.
`gapCount_exists_cutoff` constructs a compactly supported smooth replacement
that agrees near a separated set and has controlled first and second derivatives.
-/

open MeasureTheory Filter Set Metric Topology

namespace AnisotropicLocalLaws

theorem gapCount_above_locally_constant {E x : ℝ} (hne : x ≠ E) :
    ∃ a : ℝ, gapAbove E =ᶠ[𝓝 x] fun _ => a := by
  rcases lt_or_gt_of_ne hne with hx | hx
  · refine ⟨0, ?_⟩
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy
    exact indicator_of_notMem (not_lt.mpr hy.le) _
  · refine ⟨1, ?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact indicator_of_mem hy _

/-- A cut at distance at least δ from S has a compactly supported C² cutoff agreeing
with its upper indicator on the δ/2-neighborhood of S. Both derivatives vanish there,
and the function and its first two derivatives have the stated common bound. -/
theorem gapCount_exists_cutoff {S : Set ℝ} {δ L E : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hS : thickening δ S ⊆ Icc (-L) L) (hE : δ ≤ infDist E S) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ tsupport g ⊆ Icc (-L) L ∧
      (∀ x ∈ thickening (δ / 2) S, g x = gapAbove E x) ∧
      (∀ x, |g x| ≤ 5 * lssD (δ / 4) ∧
        |deriv g x| ≤ 5 * lssD (δ / 4) ∧
        |deriv (deriv g) x| ≤ 5 * lssD (δ / 4)) ∧
      ∀ x ∈ thickening (δ / 2) S, deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
  obtain ⟨ψ, p1, p2, p3, p4, p5, p6⟩ := exists_lss_cutoff.choose_spec.2
    (thickening (δ / 2) S) (δ / 4) (by linarith) (by linarith)
  have hψs : tsupport ψ ⊆ thickening δ S :=
    p4.trans ((cthickening_thickening_subset (by linarith) _ _).trans
      (cthickening_subset_thickening' hδ (by linarith) _))
  have hD : 1 ≤ lssD (δ / 4) := one_le_lssD (by linarith) (by linarith)
  have hf := above_lssClass hE
  obtain ⟨hg, hb⟩ := lss_mul_cutoff isOpen_thickening
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ lssD (δ / 4))
    hf.smooth p1 hψs hf.bound0 hf.bound1 hf.bound2
    (fun x => by rw [abs_of_nonneg (p2 x).1]; exact (p2 x).2) p5 p6
  let g : ℝ → ℝ := fun x => gapAbove E x * ψ x
  have hgs : tsupport g ⊆ tsupport ψ :=
    closure_minimal (fun x hx => subset_tsupport ψ (right_ne_zero_of_mul hx))
      (isClosed_tsupport ψ)
  refine ⟨g, hg, hgs.trans (hψs.trans hS), ?_, ?_, ?_⟩
  · intro x hx
    simp only [g, p3 x hx, mul_one]
  · intro x
    obtain ⟨b0, b1, b2⟩ := hb x
    exact ⟨b0.trans (by linarith), b1.trans (by linarith), b2.trans (by linarith)⟩
  · intro x hx
    have hxN : x ∈ thickening δ S := thickening_mono (by linarith) S hx
    have hne : x ≠ E := by
      intro heq
      obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hxN
      subst x
      exact (not_lt.mpr (hE.trans (infDist_le_dist_of_mem hy))) hd
    obtain ⟨a, ha⟩ := gapCount_above_locally_constant hne
    have he : g =ᶠ[𝓝 x] fun _ => a := by
      filter_upwards [ha, isOpen_thickening.mem_nhds hx] with y hy hyN
      simp only [g, hy, p3 y hyN, mul_one]
    have he' : deriv g =ᶠ[𝓝 x] fun _ => 0 := by simpa using he.deriv
    exact ⟨by rw [he.deriv_eq, deriv_const], by rw [he'.deriv_eq, deriv_const]⟩

end AnisotropicLocalLaws
