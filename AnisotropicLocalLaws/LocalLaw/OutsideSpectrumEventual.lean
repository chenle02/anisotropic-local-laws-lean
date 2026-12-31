import AnisotropicLocalLaws.Eigenvalues.EventualRigidity

/-! # Local laws outside the support under eventual regularity

`eventual_anisoLaw_off_support` combines exterior and edge laws off the support.
`eventual_outside_of_edges` improves the scale using eigenvalue confinement.
`eventual_edges_of_regular` makes edge-sequence estimates uniform over endpoints.
`eventual_local_law_near_support` gives the support-separated law from eventual
edge regularity and support data.
-/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {atoms : ℕ → Finset ℝ} {ι : ℕ → Type v} {l u : ∀ n, ι n → ℝ} {N : ℕ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τe : ℝ}

/-- Under eventual regularity, exterior and edge estimates give the anisotropic law
on the full domain at points whose real parts lie outside the support. -/
theorem eventual_anisoLaw_off_support (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hτ1 : τ < 1) (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hτA : 0 < τA) (hτe : 0 < τe) (hedge : AnisoLaw μ p B A Z χ (ThetaEdges l u atoms τ τA τe)) :
    AnisoLaw μ p B A Z χ (fun n => {z | z ∈ ThetaAll τ τA (fun n => (atoms n : Set ℝ)) n ∧
      z.re ∉ (detLaw (B n) (A n)).support}) := by
  have hτ := (hM N le_rfl).tau_pos
  have hτ' : 0 < min τe τA := lt_min hτe hτA
  have hτ'' : 0 < min (min τe τA) τ := lt_min hτ' hτ
  have hext := anisoLaw_iff.mp (local_law_exterior (τA := τA)
    (Atoms := fun n => (atoms n : Set ℝ)) H hτ hτ1 hτ'' ((min_le_right _ _).trans_lt hτ1)).2
  rw [anisoLaw_iff] at hedge ⊢
  intro ε hε D hD
  filter_upwards [hext ε hε D hD, hedge ε hε D hD, eventually_ge_atTop N] with n h1 h2 hnN hn z hz x y
  rcases lt_or_ge (Metric.infDist z.re (detLaw (B n) (A n)).support) (min (min τe τA) τ)
    with hd | hd
  · obtain ⟨e, he, -⟩ := (hM n hnN).exists_edge hz.2 hd fun γ hγ =>
      ((min_le_left _ _).trans (min_le_right _ _)).trans (hz.1.2.2.2.2 γ hγ)
    exact h2 hn z ⟨e, hz.1, (he.le.trans hd.le).trans ((min_le_left _ _).trans (min_le_left _ _))⟩
      x y
  · refine h1 hn z ⟨hz.1, fun t ht => hd.trans ?_⟩ x y
    rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ht

/-- Eventual regularity, an edge anisotropic law, and high probability eigenvalue
confinement give scale `χ + √(Im m/(nη))` on the support-separated domain for τ ≤ 4/9. -/
theorem eventual_outside_of_edges
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ1 : τ ≤ 4 / 9)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hτA : 0 < τA) (hτe : 0 < τe) (hedge : AnisoLaw μ p B A Z χ (ThetaEdges l u atoms τ τA τe))
    (hrig : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)}) :
    ODomMat μ (fun n (z : DomLab 1 (ThetaRig p B A atoms τ τA) n) ω =>
        Jmat (B n) (A n) z.1 (Z n ω) - Pimat (B n) (A n) z.1 (mdet (B n) (A n) z.1))
      (fun n z _ => χ n + √((mdet (B n) (A n) z.1).im / (n * z.1.im))) := by
  have H1 := hM N le_rfl
  have hτ := H1.tau_pos
  have h' := tauP_pos H1.tau0_pos hτ hτA
  have hoff := anisoLaw_iff.mp (eventual_anisoLaw_off_support H (by linarith) hM hτA hτe hedge)
  intro ε hε D hD
  filter_upwards [hoff (ε / 2) (half_pos hε) (D + 2) (by linarith), hrig (τ / 2) (half_pos hτ)
    (D + 2) (by linarith), rig_cutoffs hτ hτ1 h', eventually_ge_atTop 2, eventually_ge_atTop N,
    eventually_le_rpow 2 (half_pos hτ),
    eventually_le_rpow (rigS τ₀ τ (tauP τ₀ τ τA)) (half_pos hε),
    eventually_le_rpow (1 + √(2 / olocLo τ₀ τ (tauP τ₀ τ τA))) (half_pos hε)]
    with n hlaw hR hcut hn2 hnN h2 hS1 hS2 v
  obtain ⟨⟨z, hn, hz⟩, x, y⟩ := v
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  obtain ⟨hre, hzi, hzi1, hκ, hat⟩ := hz
  obtain ⟨c1, c2, c3, c4⟩ := hcut _ hκ
  have hMn := hM n hnN
  have hκ0 : 0 < Metric.infDist z.re (detLaw (B n) (A n)).support :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hκ
  have hE : z.re ∉ (detLaw (B n) (A n)).support := fun hc => by
    rw [Metric.infDist_zero_of_mem hc] at hκ0; exact lt_irrefl _ hκ0
  have hτ1' : 1 ≤ τ⁻¹ := (one_le_inv₀ hτ).mpr hMn.tau_le
  have hχ : 0 ≤ χ n := (Real.rpow_nonneg hn0.le _).trans (H.c4.low n)
  have eζ : √((mdet (B n) (A n) z).im / (n * z.im)) = rigErr (B n) (A n) z := by
    rw [rigErr]; congr 1; field_simp
  have hT1 : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow (by linarith) (by positivity)
  have hTT : (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) = (n : ℝ) ^ ε := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have hE0 : 0 ≤ rigErr (B n) (A n) z := Real.sqrt_nonneg _
  have hs0 : 0 ≤ √(∑ a, x a ^ 2) * √(∑ a, y a ^ 2) := by positivity
  set k := kapHat (detLaw (B n) (A n)) (tauP τ₀ τ τA) z.re with hk
  have hk0 : 0 < k := lt_min hκ0 h'
  have hkκ : k ≤ Metric.infDist z.re (detLaw (B n) (A n)).support := min_le_left _ _
  have hk1 : k ≤ 1 := (min_le_right _ _).trans (tauP_le_one hMn.tau0_pos hτ hMn.tau_le)
  have hexp : (n : ℝ) ^ (-(D + 2)) * 4 ≤ (n : ℝ) ^ (-D) := by
    have e : (n : ℝ) ^ (-D) = (n : ℝ) ^ (-(D + 2)) * n ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn0]; congr 1; push_cast; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg hn0.le _)
  have hpos : (0 : ℝ) < (n : ℝ) ^ (-(D + 2)) := Real.rpow_pos_of_pos hn0 _
  change (μ n).real {ω | (n : ℝ) ^ ε * ((χ n + √((mdet (B n) (A n) z).im / (n * z.im))) *
    (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) < ‖rv x ⬝ᵥ (JmPi (B n) (A n) z (Z n ω) *ᵥ rv y)‖} ≤ _
  rw [eζ]
  rcases le_or_gt (√(√k / n)) z.im with hη | hη
  · -- Heights above the transition
    have hz : z ∈ ThetaAll τ τA (fun n => (atoms n : Set ℝ)) n :=
      ⟨hzi, hre, c3.trans hη, hzi1, hat⟩
    refine (measureReal_mono ?_).trans ((hlaw hn z ⟨hz, hE⟩ x y).trans (by linarith))
    intro ω hω
    refine lt_of_le_of_lt ?_ (Set.mem_ofPred_eq ▸ hω)
    have h1 := rig_high hMn hn2 hτA hre hat hzi hzi1 hE hk hk0 c2 hη
    have h3 : χ n + psiPt (B n) (A n) z ≤
        (n : ℝ) ^ (ε / 2) * (χ n + rigErr (B n) (A n) z) := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left hχ hT1)
        (h1.trans (mul_le_mul_of_nonneg_right hS2 hE0))
    calc _ ≤ (n : ℝ) ^ (ε / 2) * ((n : ℝ) ^ (ε / 2) * (χ n + rigErr (B n) (A n) z) *
          (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) := by gcongr
      _ = _ := by rw [← hTT]; ring
  · -- Heights below the transition
    set z₀ : ℂ := ⟨z.re, √(√k / n)⟩ with hz₀
    set w : ℂ := ⟨z.re, k / 2⟩ with hw
    have hr := rigNum_mk hn0 (Real.sqrt_pos.mpr hk0) (Real.sqrt_le_one.mpr hk1) c2
    have hη1 : √(√k / n) ≤ 1 :=
      hr.h_le.trans ((Real.sq_sqrt hk0.le).le.trans hk1)
    have m0 : z₀ ∈ ThetaAll τ τA (fun n => (atoms n : Set ℝ)) n :=
      ⟨hr.h_pos, hre, c3, hη1.trans hτ1', hat⟩
    have mw : w ∈ ThetaAll τ τA (fun n => (atoms n : Set ℝ)) n :=
      ⟨half_pos hk0, hre, c4, by change k / 2 ≤ _; linarith, hat⟩
    have b0 := hlaw hn z₀ ⟨m0, hE⟩ x y
    have bx := hlaw hn w ⟨mw, hE⟩ x x
    have byy := hlaw hn w ⟨mw, hE⟩ y y
    refine (measureReal_mono (s₂ := (badAniso B A Z χ (ε / 2) n z₀ x y ∪
      badAniso B A Z χ (ε / 2) n w x x) ∪ (badAniso B A Z χ (ε / 2) n w y y ∪
        {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
          Metric.infDist x (detLaw (B n) (A n)).support <
            (n : ℝ) ^ (-(2 / 3 : ℝ) + τ / 2)}ᶜ)) ?_).trans ?_
    · intro ω hω
      by_contra hc
      simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not] at hc
      obtain ⟨⟨g0, gx⟩, gy, gr⟩ := hc
      have hgap : ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n), k / 2 ≤ |x - z.re| :=
        fun x hx => (div_le_div_of_nonneg_right hkκ zero_le_two).trans
          (rig_gap hn0 h2 hκ (gr x hx))
      have h1 := rig_low hMn hn2 hτA hre hat hzi hE hk hk0 c2 hη.le hz₀ hw (Z n ω) hgap hT1 hχ
        x y (not_lt.mp g0) (not_lt.mp gx) (not_lt.mp gy)
      refine absurd (h1.trans ?_) (not_le.mpr hω)
      rw [← hTT]
      gcongr
    · refine (measureReal_union_le _ _).trans ((add_le_add (measureReal_union_le _ _)
        (measureReal_union_le _ _)).trans ?_)
      linarith

omit [∀ n, IsProbabilityMeasure (μ n)] in
/-- If the anisotropic law holds near every edge sequence regular on its nonempty
domains at sizes n ≥ N, then it holds uniformly over all interval endpoints. -/
theorem eventual_edges_of_regular (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (h : ∀ e : ℕ → ℝ, (∀ n, N ≤ n →
        (ThetaEdgeN τ τA τe (fun n => (atoms n : Set ℝ)) e n).Nonempty →
        ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) →
      AnisoLaw μ p B A Z χ (ThetaEdgeN τ τA τe (fun n => (atoms n : Set ℝ)) e)) :
    AnisoLaw μ p B A Z χ (ThetaEdges l u atoms τ τA τe) := by
  -- a point `c` that is far from the domain stands for "no edge"
  let c : ℝ := τ⁻¹ + τe + 1
  let l' : ∀ n, Option (ι n) → ℝ := fun n k => k.elim c (l n)
  let u' : ∀ n, Option (ι n) → ℝ := fun n k => k.elim c (u n)
  have h1 : AnisoLaw μ p B A Z χ (ThetaEdges l' u' atoms τ τA τe) := by
    refine edges_of_sequences fun e => h _ fun n hn hz => ?_
    rcases he : e n with ⟨b, _ | k⟩
    · obtain ⟨z, hz⟩ := hz
      have h1 := (abs_le.mp hz.1.2.1).2
      have h2 := (abs_le.mp hz.2).1
      have h3 : endPt (l' n) (u' n) (e n) = c := by rw [he]; cases b <;> rfl
      simp only [h3, c] at h2
      linarith
    · obtain ⟨r, hr⟩ := (hM n hn).regular (b, k)
      exact ⟨r, by cases b <;> exact hr⟩
  refine h1.mono fun n z hz => ?_
  obtain ⟨⟨b, k⟩, hz⟩ := hz
  exact ⟨(b, some k), by cases b <;> exact hz⟩

/-- Eventual support data and regularity of every endpoint give anisotropic scale
`χ + √(Im m/(nη))` on the support-separated domain. -/
theorem eventual_local_law_near_support (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτA : 0 < τA)
    (hN : 1 ≤ N)
    (hS : ∀ n, N ≤ n → SuppInput (H.symm_A n) (B n) (atoms n) (l n) (u n))
    (hR : ∀ n, N ≤ n → ∀ e : Bool × ι n,
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (l n) (u n) e) he) :
    ODomMat μ (fun n (z : DomLab 1 (ThetaRig p B A atoms τ τA) n) ω =>
        Jmat (B n) (A n) z.1 (Z n ω) - Pimat (B n) (A n) z.1 (mdet (B n) (A n) z.1))
      (fun n z _ => χ n + √((mdet (B n) (A n) z.1).im / (n * z.1.im))) := by
  have hs := smallTau_pos H.tau_pos hτ
  have hsτ : smallTau τ₀ τ ≤ τ := min_le_left _ _
  obtain ⟨s1, -, -⟩ := smallTau_spec H.tau_pos H.tau_lt.le hs (min_le_right _ _)
  set s := smallTau τ₀ τ with hsd
  have hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ s (atoms n) (l n) (u n) := fun n hn =>
    H.regularModel hs (by linarith) (hN.trans hn) (hS n hn).supp.supp_eq fun e => by
      obtain ⟨he, h⟩ := hR n hn e
      exact ⟨he, h.mono_tau hsτ⟩
  have key := eventual_outside_of_edges H (by linarith) hM hτA (edgeTau_pos H.tau_pos hs)
    (eventual_edges_of_regular hM fun e he => by
      have h1 : ∀ n, ∃ x, N ≤ n → (edgeStrip s s τA (edgeTau τ₀ s) (fun n => (atoms n : Set ℝ)) e
          n).Nonempty → IsRegularEdge (B n) (A n) s (e n) x := fun n => by
        rw [edgeStrip_self]
        by_cases h : N ≤ n ∧
            (ThetaEdgeN s τA (edgeTau τ₀ s) (fun n => (atoms n : Set ℝ)) e n).Nonempty
        · obtain ⟨x, hx⟩ := he n h.1 h.2
          exact ⟨x, fun _ _ => hx⟩
        · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
      choose x hx using h1
      have h := (main_strip_law H hs le_rfl (by linarith) le_rfl hN hx).2
      rw [edgeStrip_self] at h
      intro ε hε D hD
      filter_upwards [h ε hε D hD, eventually_ge_atTop N] with n h2 hn w
      exact h2 ⟨⟨w.1.1, hn, w.1.2.2⟩, w.2⟩) (eventual_near_support H hτ hN hS hR)
  intro ε hε D hD
  filter_upwards [key ε hε D hD] with n h1 w
  obtain ⟨⟨z, hn, z1, z2, z3, z4, z5⟩, xy⟩ := w
  have hi : τ⁻¹ ≤ s⁻¹ := inv_anti₀ hs hsτ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact h1 ⟨⟨z, hn, z1.trans hi, z2, z3.trans hi,
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans z4, z5⟩, xy⟩

end AnisotropicLocalLaws
