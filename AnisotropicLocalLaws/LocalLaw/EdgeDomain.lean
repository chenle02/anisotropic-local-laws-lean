import AnisotropicLocalLaws.BoundedSupport.EdgeLawEntries
import AnisotropicLocalLaws.LocalLaw.EdgeStrip
import AnisotropicLocalLaws.LocalLaw.Exterior

/-! # Local laws on edge strips with a separate height cutoff

`edgeStrip` separates the lower height cutoff from edge regularity parameters.
`Model.local_law_strip` gives a bounded-entry local law on this strip.
`ModelSeq.strip_modelDet` collects deterministic bounds from regular edge data.
`ModelSeq.bddLaw_strip` gives the local law for every admissible bounded-entry matrix.
-/

open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

/-- The edge domain with lower cutoff n⁻¹⁺ᵋ and top height ε⁻¹. -/
def edgeStrip (ε τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (e : ℕ → ℝ) : ℕ → Set ℂ :=
  ThetaStrip ε τA Atoms fun n => {E | |E| ≤ τ⁻¹ ∧ |E - e n| ≤ τ'}

/-- For `ε = τ` the strip is `Θ^edge_e(τ, τ', n)`. -/
theorem edgeStrip_self (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (e : ℕ → ℝ) :
    edgeStrip τ τ τA τ' Atoms e = ThetaEdgeN τ τA τ' Atoms e := by
  funext n
  ext z
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.1.2.1, h.2⟩⟩

theorem edgeStrip.pt {ε τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e : ℕ → ℝ} {n : ℕ} {w : ℂ}
    (hw : w ∈ edgeStrip ε τ τA τ' Atoms e n) : w ∈ EdgeStripPt ε τ τ' (e n) :=
  ⟨hw.2.1, hw.2.2, hw.1.1, hw.1.2.2.2.1⟩

/-- `η ≥ 1/n` on the strip. -/
theorem edgeStrip.eta_ge {ε τ τA τ' : ℝ} (hε : 0 < ε) {Atoms : ℕ → Set ℝ} {e : ℕ → ℝ} {N : ℕ}
    (hN : 1 ≤ N) (n : ℕ) (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) : (n : ℝ)⁻¹ ≤ u.1.im := by
  refine le_trans ?_ u.2.2.1.2.2.1
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.trans u.2.1) (by linarith)

section Law
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {K : ℝ}

/-- A bounded-entry model has the local laws on an edge strip with lower cutoff
n⁻¹⁺ᵋ when `0 < ε ≤ τ < 1` and every nonempty domain has the stated regular edge data. -/
theorem Model.local_law_strip {χ : ℕ → ℝ} {C4 cχ τ₀ ε τ τA τ' c : ℝ} (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (h0 : 0 < τ₀) (hc : 0 < c) (hτ' : τ' ≤ edgeTau τ₀ τ) (Atoms : ℕ → Set ℝ)
    (e he : ℕ → ℝ) {N : ℕ} {φ : ∀ n, DomLab N (edgeStrip ε τ τA τ' Atoms e) n → ℝ}
    (H : Model μ p B A Z (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) => u.1) φ K)
    (E : Entries μ p Z χ C4 cχ) (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hE : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      EdgeData (B n) (A n) τ₀ τ (e n) (he n)) :
    DomLaw μ p B A Z χ (gEdge e) N (edgeStrip ε τ τA τ' Atoms e) := by
  have hτ0 : 0 < τ := hε0.trans_le hετ
  have hK0 : 0 ≤ K := by linarith [H.one_le]
  have hT := edgeTau_pos h0 hτ0
  have hT1 : edgeTau τ₀ τ ≤ 1 := (edgeTau_le h0 hτ0 hτ1.le).trans hτ1.le
  have hKc := edgeKc_pos h0 hτ0
  have hL := edgeL_pos h0 hτ0
  have hS : 0 < √(1 / (2 * edgeKc τ₀ τ)) := by positivity
  have hsub : ∀ n, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, w ∈ EdgeStripPt ε τ τ' (e n) :=
    fun n w hw => edgeStrip.pt hw
  have hpos : ∀ n, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, 0 < w.im := fun n w hw => hw.1.1
  have hE' : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      EdgeData (B n) (A n) τ₀ τ (e n) (he n) := fun n hn w hw => hE n hn ⟨w, hw⟩
  have hnpos : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, 1 ≤ n := fun n hn w hw => by
    obtain ⟨-, ⟨i⟩⟩ := (hE' n hn w hw).nonempty
    exact i.pos
  have hlow : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, (n : ℝ) ^ (-1 : ℝ) ≤ w.im :=
    fun n hn w hw => (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hnpos n hn w hw)
      (by linarith)).trans hw.1.2.2.1
  have hnear : ∀ n, ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, nearE e (edgeTau τ₀ τ / 32) n w →
      ‖w - e n‖ < edgeTau τ₀ τ / 8 := fun n w hw h => norm_sub_lt_eighth (hpos n w hw) h.1 h.2
  have hψ' : ∀ n, ∃ ψ : ℂ → ℂ, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsEdgeChart (B n) (A n) τ₀ τ (e n) (he n) ψ := by
    intro n
    by_cases hn : N ≤ n ∧ (edgeStrip ε τ τA τ' Atoms e n).Nonempty
    · obtain ⟨ψ, hψ⟩ := (hE n hn.1 hn.2).exists_chart
      exact ⟨ψ, fun _ _ => hψ⟩
    · exact ⟨id, fun h h' => absurd ⟨h, h'⟩ hn⟩
  choose ψ hψ using hψ'
  -- the size of `Q`
  have hQ : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n, nearE e (edgeTau τ₀ τ / 32) n w →
      √(1 / (2 * edgeKc τ₀ τ)) * gEdge e n w ≤
        ‖ψ n (w - phi (A n) (mdet (B n) (A n) w))‖ := fun n hn w hw h =>
    ((hE' n hn w hw).Q_size (hψ n hn ⟨w, hw⟩) (hpos n w hw)
      ((hnear n w hw h).trans (by linarith))).2.2.1
  have hg : ∀ n, ∀ w : ℂ, √w.im ≤ gEdge e n w := fun n w =>
    Real.sqrt_le_sqrt (by linarith [abs_nonneg (w.re - e n)])
  -- the move of `P`
  have hmove : ∀ n, N ≤ n → ∀ w ∈ edgeStrip ε τ τA τ' Atoms e n,
      ∀ w' ∈ edgeStrip ε τ τA τ' Atoms e n, nearE e (edgeTau τ₀ τ / 32) n w →
      nearE e (edgeTau τ₀ τ / 32) n w' → ‖w' - w‖ ≤ mesh n → ∀ v v' : ℂ,
      ‖v - mdet (B n) (A n) w‖ ≤ edgeLam τ₀ τ → ‖v' - mdet (B n) (A n) w'‖ ≤ edgeLam τ₀ τ →
      ‖v' - v‖ ≤ K * (n : ℝ) ^ (-3 : ℝ) →
      ‖ψ n (w' - phi (A n) v') - ψ n (w - phi (A n) v)‖ ≤ edgeLawEps τ₀ τ K n := by
    intro n hn w hw w' hw' h h' hd v v' hv hv' hvv
    refine ((hE' n hn w hw).P_move (hψ n hn ⟨w, hw⟩) (hpos n w hw) (hnear n w hw h) hv (hpos n w' hw')
      (hnear n w' hw' h') hv').trans ?_
    have := mul_le_mul_of_nonneg_left hvv (edgeCphi_pos h0 hτ0).le
    unfold edgeLawEps
    linarith
  refine H.local_law_dom_edge (τ' := τ') hε0 (hετ.trans_lt hτ1) hc (a := edgeTau τ₀ τ / 32) (by positivity)
    (by linarith) (vertDom_strip _ _ _ _) e (fun _ _ hw => hw.2.2)
    E hχ (cm := stripClo ε τ₀ τ) (stripClo_pos hε0 h0 hτ0)
    (fun n hn w hw => (hE' n hn w hw).strip_im_ge hε0 hετ hτ' (hsub n w hw))
    (fun n hn w hw w' hw' hre hle => ?_) (stripCup_pos hτ0).le
    (fun n hn w hw => (hE' n hn w hw).strip_im_le hε0 hετ hτ' (hsub n w hw)) (stripCD_pos hε0 h0 hτ0)
    (fun n hn w hw h => (hE' n hn w hw).strip_D hε0 hετ hτ' (hsub n w hw) h)
    (fun n w v => ψ n (w - phi (A n) v)) (fun n w => ψ n (w - phi (A n) (mdet (B n) (A n) w)))
    (Γ := edgeGam τ₀ τ) (c8 := 8 * τ₀⁻¹ / τ ^ 2) (c3 := 3 / (τ₀ ^ 2 * edgeTh τ₀ τ ^ 2))
    (lam2 := edgeLam τ₀ τ) (δmax := τ₀ / (4 * edgeL τ₀ τ))
    (cQ := √(1 / (2 * edgeKc τ₀ τ)) * √(edgeTau τ₀ τ / 32))
    (cg := (√(1 / (2 * edgeKc τ₀ τ)))⁻¹)
    (εP := edgeLawEps τ₀ τ K) (εQ := edgeLawEps τ₀ τ K) (edgeLam_pos h0 hτ0) (by positivity)
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- Imaginary-part monotonicity
    obtain ⟨_, _⟩ := (hE' n hn w hw).nonempty
    exact im_mdet_div_le (hE' n hn w hw).symm_B (hE' n hn w hw).symm_A hre (hpos n w hw) hle
  · -- The quadratic bound
    intro n hn w hw h v δ' hv _ hδ hvm hR
    exact (hE' n hn w hw).edge_quadratic (hψ n hn ⟨w, hw⟩) (hpos n w hw) (hnear n w hw h) hv hvm hR hδ
  · -- Movement of the perturbed coordinate
    intro n hn w hw w' hw' h h' _ _ hd v v' _ _ hv hv' hvv
    exact hmove n hn w hw w' hw' h h' hd v v' hv hv' hvv
  · -- Movement of the deterministic coordinate
    intro n hn w hw w' hw' h h' hre hle hd
    have hl := (edgeLam_pos h0 hτ0).le
    refine ⟨hmove n hn w hw w' hw' h h' hd _ _ (by simpa using hl) (by simpa using hl) ?_,
      (hE' n hn w hw).Q_mono (hψ n hn ⟨w, hw⟩) (hpos n w hw) ((hnear n w hw h).trans (by linarith))
        (hpos n w' hw') (norm_sub_le_of_below hre (hpos n w' hw') hle)⟩
    refine (H.hmlip_K n ⟨w', hn, hw'⟩ ⟨w, hn, hw⟩).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    exact mesh_heights_le (hnpos n hn w hw) (hlow n hn w' hw') (hlow n hn w hw) hd
  · -- Small coordinate increments
    filter_upwards [edgeLawEps_small h0 hτ0 hK0 one_pos, eventually_ge_atTop 1] with n h hn
    refine h.trans ?_
    rw [one_mul]
    refine Real.sqrt_le_one.mpr ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by norm_num)
  · -- Positive root separation
    filter_upwards [edgeLawEps_small h0 hτ0 hK0 hS, eventually_ge_atTop N] with n h hn w hw hnE
    have h1 := (mul_le_mul_of_nonneg_left (hg n w) hS.le).trans (hQ n hn w hw hnE)
    have h2 : 0 < √w.im := Real.sqrt_pos.mpr (hpos n w hw)
    refine ⟨(mul_pos hS h2).trans_le h1, h.trans (le_trans ?_ h1)⟩
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlow n hn w hw)) hS.le
  · -- Separation away from the edge
    intro n hn w hw hnE ha
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left (hg n w) hS.le).trans (hQ n hn w hw hnE))
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha) hS.le
  · -- Comparison with the separation scale
    intro n hn w hw hnE
    rw [inv_mul_eq_div, le_div_iff₀ hS, mul_comm]
    exact hQ n hn w hw hnE

end Law

section Det
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ ε τ τA τ' : ℝ} {Atoms : ℕ → Set ℝ} {e he : ℕ → ℝ} {N : ℕ}

/-- The standing norm and aspect ratio bounds and a regular edge at positive size
give regular edge data. -/
theorem ModelSeq.edgeData (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) {e he : ℝ} (hR : IsRegularEdge (B n) (A n) τ e he) :
    EdgeData (B n) (A n) τ₀ τ e he := by
  obtain ⟨-, -, y1, y2⟩ := H.at_size hn
  exact ⟨H.symm_B n, H.symm_A n, H.tau_pos, H.tau_lt.le, hτ, hτ1,
    by rw [← norm_cx]; exact H.norm_A n, by rw [← norm_cx]; exact H.norm_B n, y1, y2, hR⟩

/-- The constant `K` of the deterministic bounds on the strip. -/
noncomputable def stripK (ε τ₀ τ : ℝ) : ℝ := stripCM ε τ₀ τ + 2 * ε⁻¹ + τ₀⁻¹

/-- The standing norm and aspect ratio bounds, an upper half-plane domain,
`‖z‖ ≤ K`, and `‖M‖ + ‖R‖ ≤ K` give deterministic model bounds. -/
theorem ModelSeq.modelDet_of (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) {U : ℕ → Type*}
    {z : ∀ n, U n → ℂ} {K : ℝ} (hK : τ₀⁻¹ ≤ K) (hn : ∀ n, U n → 1 ≤ n) (hz : ∀ n u, 0 < (z n u).im)
    (hzK : ∀ n u, ‖z n u‖ ≤ K)
    (hMR : ∀ n u, ‖Mof (B n) (z n u) (phi (A n) (mdet (B n) (A n) (z n u)))‖ +
      ‖Rof (A n) (mdet (B n) (A n) (z n u))‖ ≤ K) : ModelDet p B A z K := by
  have h0 := H.tau_pos
  refine ⟨((one_le_inv₀ h0).mpr H.tau_lt.le).trans hK, hn, H.symm_B, H.symm_A, fun n => ?_,
    fun n => ?_, fun n => (H.norm_A n).trans hK, fun n => (H.norm_B n).trans hK, hz, hzK,
    fun n u => (le_add_of_nonneg_right (norm_nonneg _)).trans (hMR n u),
    fun n u => (le_add_of_nonneg_left (norm_nonneg _)).trans (hMR n u)⟩
  · exact (H.aspect n).trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg n))
  · have h2 : (n : ℝ) ≤ τ₀⁻¹ * p n := by
      rw [← div_eq_inv_mul, le_div_iff₀ h0, mul_comm]; exact H.aspect_low n
    exact h2.trans (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg _))

/-- **The deterministic bounds on the strip near a regular edge**, `K = stripK ε τ₀ τ`. -/
theorem ModelSeq.strip_modelDet (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ ≤ 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) :
    ModelDet p B A (fun n (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) => u.1)
      (stripK ε τ₀ τ) := by
  have hτ := hε0.trans_le hετ
  have h1 : 0 < stripCM ε τ₀ τ := lt_max_of_lt_left (edgeCM_pos H.tau_pos hτ)
  have h2 : 0 < ε⁻¹ := inv_pos.mpr hε0
  have h3 : 0 < τ₀⁻¹ := inv_pos.mpr H.tau_pos
  refine H.modelDet_of (by unfold stripK; linarith) (fun n u => hN.trans u.2.1)
    (fun n u => u.2.2.1.1) (fun n u => ?_) (fun n u => ?_)
  · refine (EdgeStripPt.norm_le hε0 hετ (edgeStrip.pt u.2.2)).trans ?_
    unfold stripK; linarith
  · refine ((H.edgeData hτ hτ1 (hN.trans u.2.1) (hR n u.2.1 ⟨_, u.2.2⟩)).strip_MR hε0 hετ hτ'
      (edgeStrip.pt u.2.2)).trans ?_
    unfold stripK; linarith

/-- Every matrix satisfying the bounded entry assumptions has the local laws on
the regular edge strip, with separation `√(|Re z - e| + Im z)`. -/
theorem ModelSeq.bddLaw_strip (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ < 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) :
    BddLaw.{v} p B A (gEdge e) N (edgeStrip ε τ τA τ' Atoms e) := by
  intro Ω' _ μ' _ Z' χ' C4' c' E hχ'
  exact Model.local_law_strip hε0 hετ hτ1 H.tau_pos E.c_pos hτ' Atoms e he
    ((H.strip_modelDet hε0 hετ hτ1.le hτ' hN hR).model_of_entries E hχ'
      (edgeStrip.eta_ge hε0 hN)) E hχ' fun n hn hne =>
    H.edgeData (hε0.trans_le hετ) hτ1.le (hN.trans hn) (hR n hn hne)

/-- `Im m ≥ c η` on the strip. -/
theorem ModelSeq.strip_im (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hε0 : 0 < ε) (hετ : ε ≤ τ)
    (hτ1 : τ ≤ 1) (hτ' : τ' ≤ edgeTau τ₀ τ) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → (edgeStrip ε τ τA τ' Atoms e n).Nonempty →
      IsRegularEdge (B n) (A n) τ (e n) (he n)) (n : ℕ)
    (u : DomLab N (edgeStrip ε τ τA τ' Atoms e) n) :
    stripClo ε τ₀ τ * u.1.im ≤ (mdet (B n) (A n) u.1).im :=
  (H.edgeData (hε0.trans_le hετ) hτ1 (hN.trans u.2.1) (hR n u.2.1 ⟨_, u.2.2⟩)).strip_im_ge hε0 hετ
    hτ' (edgeStrip.pt u.2.2)

/-- `ε η ≤ √(κ + η)` for `0 < η ≤ ε⁻¹`, `ε ≤ 1`. -/
theorem gEdge_ge (hε0 : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ} {w : ℂ} (h0 : 0 < w.im) (h1 : w.im ≤ ε⁻¹) :
    ε * w.im ≤ gEdge e n w :=
  (tau_eta_le_sqrt (κ := 0) hε0 hε1 h0 h1 (by simp)).trans
    (Real.sqrt_le_sqrt (by linarith [abs_nonneg (w.re - e n)]))

end Det

end AnisotropicLocalLaws
