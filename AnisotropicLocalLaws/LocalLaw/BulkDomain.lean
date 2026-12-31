import AnisotropicLocalLaws.LocalLaw.EdgeDomain
import AnisotropicLocalLaws.Stability.Nets

/-! # Local laws where the transformed parameter has positive imaginary part

`ModelSeq.imh_pt` gives resolvent and stability bounds when Im h is bounded below.
`ModelSeq.imh_modelDet` collects the deterministic model bounds on such a domain.
`ModelSeq.bddLaw_imh` gives its bounded-entry local law.
`ModelSeq.bulk_imh_ge` supplies the required lower bound on regular bulk domains.
-/

open MeasureTheory Filter Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τ' ω : ℝ} {N : ℕ} {S : ℕ → Set ℂ}

/-- `η ≥ 1/n` on a vertical domain. -/
theorem VertDom.eta_ge (V : VertDom τ S) (hτ : 0 < τ) (hN : 1 ≤ N) (n : ℕ) (u : DomLab N S n) :
    (n : ℝ)⁻¹ ≤ u.1.im := by
  refine le_trans ?_ (V.low n _ u.2.2)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.trans u.2.1) (by linarith)

theorem VertDom.norm_le (V : VertDom τ S) {n : ℕ} {w : ℂ} (hw : w ∈ S n) : ‖w‖ ≤ 2 * τ⁻¹ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_pos (V.im_pos n w hw)]
  linarith [V.re_le n w hw, V.high n w hw]

/-- The constant `K` where `Im h ≥ ω`. -/
noncomputable def imhK (ω τ τ₀ : ℝ) : ℝ := |imhUp ω τ τ₀| + 2 * τ⁻¹ + τ₀⁻¹

/-- A lower bound for Im h on a vertical domain gives bounds for the deterministic
resolvents and m, a positive lower bound for Im m, and a scalar stability gap. -/
theorem ModelSeq.imh_pt (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (V : VertDom τ S) (hτ : 0 < τ)
    (hN : 1 ≤ N) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hh : ∀ n, N ≤ n → ∀ w ∈ S n, ω ≤ (w - phi (A n) (mdet (B n) (A n) w)).im) {n : ℕ} (hn : N ≤ n)
    {w : ℂ} (hw : w ∈ S n) :
    ‖Mof (B n) w (phi (A n) (mdet (B n) (A n) w))‖ + ‖Rof (A n) (mdet (B n) (A n) w)‖ ≤
        imhUp ω τ τ₀ ∧
      imhLow ω τ τ₀ ≤ (mdet (B n) (A n) w).im ∧ ‖mdet (B n) (A n) w‖ ≤ 1 / (τ₀ * ω) ∧
      cDbulk ω τ τ₀ ≤ ‖1 - Sfac1 (B n) (A n) w (mdet (B n) (A n) w) (mdet (B n) (A n) w) *
        Sfac2 (A n) (mdet (B n) (A n) w) (mdet (B n) (A n) w)‖ := by
  obtain ⟨_, _, y1, y2⟩ := H.at_size (hN.trans hn)
  exact imh_bounds (H.symm_B n) (H.symm_A n) H.tau_pos H.tau_lt.le (H.norm_A n) (H.norm_B n) y1 y2
    hω0 hω1 hτ (V.im_pos n w hw) (V.norm_le hw) (hh n hn w hw)

/-- **The deterministic bounds where `Im h ≥ ω`**, `K = imhK ω τ τ₀`. -/
theorem ModelSeq.imh_modelDet (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (V : VertDom τ S) (hτ : 0 < τ)
    (hN : 1 ≤ N) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hh : ∀ n, N ≤ n → ∀ w ∈ S n, ω ≤ (w - phi (A n) (mdet (B n) (A n) w)).im) :
    ModelDet p B A (fun n (u : DomLab N S n) => u.1) (imhK ω τ τ₀) := by
  have h1 := abs_nonneg (imhUp ω τ τ₀)
  have h2 : 0 < τ⁻¹ := inv_pos.mpr hτ
  have h3 : 0 < τ₀⁻¹ := inv_pos.mpr H.tau_pos
  refine H.modelDet_of (by unfold imhK; linarith) (fun n u => hN.trans u.2.1)
    (fun n u => V.im_pos n _ u.2.2) (fun n u => ?_) (fun n u => ?_)
  · refine (V.norm_le u.2.2).trans ?_
    unfold imhK; linarith
  · refine (H.imh_pt V hτ hN hω0 hω1 hh u.2.1 u.2.2).1.trans ?_
    unfold imhK; linarith [le_abs_self (imhUp ω τ τ₀)]

/-- `Im m ≥ c η` where `Im h ≥ ω`, `c = imhLow ω τ τ₀ · τ`. -/
theorem ModelSeq.imh_im (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (V : VertDom τ S) (hτ : 0 < τ)
    (hN : 1 ≤ N) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hh : ∀ n, N ≤ n → ∀ w ∈ S n, ω ≤ (w - phi (A n) (mdet (B n) (A n) w)).im) {n : ℕ} (hn : N ≤ n)
    {w : ℂ} (hw : w ∈ S n) : imhLow ω τ τ₀ * τ * w.im ≤ (mdet (B n) (A n) w).im := by
  refine le_trans ?_ (H.imh_pt V hτ hN hω0 hω1 hh hn hw).2.1
  rw [mul_assoc]
  exact mul_le_of_le_one_right (imhLow_pos hω0 hτ H.tau_pos).le
    (tau_eta_le_one hτ (V.high n w hw))

/-- **The law for every matrix of bounded support where `Im h ≥ ω`**, `g ≡ 1`. -/
theorem ModelSeq.bddLaw_imh (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (V : VertDom τ S) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hN : 1 ≤ N) (hω0 : 0 < ω) (hω1 : ω ≤ 1)
    (hh : ∀ n, N ≤ n → ∀ w ∈ S n, ω ≤ (w - phi (A n) (mdet (B n) (A n) w)).im) :
    BddLaw.{v} p B A (fun _ _ => 1) N S := by
  intro Ω' _ μ' _ Z' χ' C4' c' E hχ'
  have h0 := H.tau_pos
  refine ((H.imh_modelDet V hτ hN hω0 hω1 hh).model_of_entries E hχ'
    (V.eta_ge hτ hN)).local_law_dom_D hτ hτ1 E.c_pos V E hχ'
    (mul_pos (imhLow_pos hω0 hτ h0) hτ) (fun n hn w hw => H.imh_im V hτ hN hω0 hω1 hh hn hw)
    (fun n hn w hw w' _ hre him => ?_) (cDbulk_pos hω0 hτ h0)
    (fun n hn w hw => (H.imh_pt V hτ hN hω0 hω1 hh hn hw).2.2.2)
  obtain ⟨_, _, -⟩ := H.at_size (hN.trans hn)
  exact im_mdet_div_le (H.symm_B n) (H.symm_A n) hre (V.im_pos n w hw) him

/-- The value of `ω` on `Θ^bulk`: `½ min{c₀, τ'}`. -/
noncomputable def bulkOm (c₀ τ' : ℝ) : ℝ := 1 / 2 * min c₀ τ'

theorem bulkOm_mem {c₀ τ' : ℝ} (hc : 0 < c₀) (h' : 0 < τ') (h1' : τ' < 1) :
    0 < bulkOm c₀ τ' ∧ bulkOm c₀ τ' ≤ 1 := by
  refine ⟨mul_pos (by norm_num) (lt_min hc h'), ?_⟩
  rw [bulkOm]; linarith [min_le_right c₀ τ']

/-- On a regular bulk domain with interior bound at least c₀, the transformed
parameter satisfies `Im h ≥ ½ min(c₀, τ′)`. -/
theorem ModelSeq.bulk_imh_ge (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (h' : 0 < τ')
    (h1' : τ' < 1) (hN : 1 ≤ N) {c₀ : ℝ} (Atoms : ℕ → Set ℝ) (l r : ℕ → ℝ)
    (hR : ∀ n, N ≤ n → (ThetaBulkN τ τA τ' Atoms l r n).Nonempty →
      ∃ c : ℝ → ℝ, RegBulk (B n) (A n) (l n) (r n) τ c ∧ c₀ ≤ c (τ' / 2)) :
    ∀ n, N ≤ n → ∀ w ∈ ThetaBulkN τ τA τ' Atoms l r n,
      bulkOm c₀ τ' ≤ (w - phi (A n) (mdet (B n) (A n) w)).im := by
  intro n hn w hw
  obtain ⟨c, hc, hc0⟩ := hR n hn ⟨w, hw⟩
  obtain ⟨_, _, y1, y2⟩ := H.at_size (hN.trans hn)
  have h := (bulk_ext_bounds_i (H.symm_B n) (H.symm_A n) hτ h' h1' H.tau_pos H.tau_lt.le (H.norm_A n)
    (H.norm_B n) y1 y2 hc (thetaBulkN_subset _ _ _ _ _ _ n hw)).2.1.1
  refine le_trans ?_ h
  unfold bulkOm omegaB
  gcongr

end AnisotropicLocalLaws
