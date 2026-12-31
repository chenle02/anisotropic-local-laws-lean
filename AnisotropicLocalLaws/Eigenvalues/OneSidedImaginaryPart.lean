import AnisotropicLocalLaws.Eigenvalues.OneSidedLocation

/-! # Small empirical imaginary parts beyond one edge

`oneSidedRLab` indexes energies beyond a greatest support point at sufficiently large sizes.
`oneSided_rPt_spec` bounds the deterministic scalar solution at adaptive heights.
`oneSided_im_mn_right` gives a stochastic imaginary-part estimate from comparison,
sample closeness and a norm bound.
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

abbrev oneSidedAtoms : ℕ → Finset ℝ := fun _ => ∅
abbrev oneSidedEnds (e : ℕ → ℝ) : ∀ _ : ℕ, Unit → ℝ := fun n _ => e n

/-- Positive-size exclusion labels beyond the greatest support point, restricted to `n ≥ N`. -/
abbrev oneSidedRLab (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (e : ℕ → ℝ) (τ τ' ε : ℝ) (N n : ℕ) : Type :=
  {E : rLab B A oneSidedAtoms τ τ' 1 ε n // N ≤ n ∧ e n < E.1}

/-- Beyond a regular greatest support point, the adaptive parameter belongs to an edge
or exterior domain with a lower weight bound, bounded m and an explicit imaginary-part bound. -/
theorem oneSided_rPt_spec {n : ℕ} {he : ℝ}
    (H : EdgeData (B n) (A n) τ₀ τ (e n) he)
    (hm : IsGreatest (detLaw (B n) (A n)).support (e n))
    (hε : 0 ≤ ε) (E : rLab B A oneSidedAtoms τ (tauP τ₀ τ 1) 1 ε n) (hE : e n < E.1) :
    let z := rPt B A oneSidedAtoms τ (tauP τ₀ τ 1) 1 ε n E
    let k := √(kapHat (detLaw (B n) (A n)) (tauP τ₀ τ 1) E.1)
    (∃ c, z ∈ subDom (detLaw (B n) (A n)) (oneSidedAtoms n) (oneSidedEnds e n) (oneSidedEnds e n) τ (tauP τ₀ τ 1) 1 (ε / 16) n c ∧
        k ≤ subG (oneSidedEnds e n) (oneSidedEnds e n) c z) ∧
      0 < z.im ∧ ‖mdet (B n) (A n) z‖ ≤ τ₀⁻¹ * olocCM τ₀ τ (tauP τ₀ τ 1) ∧
      0 ≤ (mdet (B n) (A n) z).im ∧
      (mdet (B n) (A n) z).im ≤
        olocUp τ₀ τ (tauP τ₀ τ 1) * (k * ((n : ℝ) ^ (-(ε / 16))) ^ 11) := by
  intro z k
  obtain ⟨hn, hE1, hE2, hE3⟩ := E.2
  have : Nonempty (Fin (p n)) := H.nonempty.1
  have : Nonempty (Fin n) := H.nonempty.2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' := tauP_pos H.tau0_pos H.tau_pos zero_lt_one
  have h1' : tauP τ₀ τ 1 ≤ 1 := tauP_le_one H.tau0_pos H.tau_pos H.tau_le
  have hκ1 : kapHat (detLaw (B n) (A n)) (tauP τ₀ τ 1) E.1 ≤ 1 := (min_le_right _ _).trans h1'
  have hκ0 : 0 < kapHat (detLaw (B n) (A n)) (tauP τ₀ τ 1) E.1 :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hE2
  obtain ⟨⟨hk0, hk1⟩, ⟨hδ0, hδ1⟩, -, -, h5, -, h7⟩ := eta_numbers hn hε hκ1 hE2
  have hzη : z.im = (n : ℝ) ^ (-1 + ε / 16) * k⁻¹ := rfl
  have hz0 : 0 < z.im := by rw [hzη]; positivity
  have hz1 : z.im ≤ 1 := by
    rw [hzη]
    refine h5.trans ?_
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hk0.le hk1)).trans
      (pow_le_one₀ hδ0.le hδ1)
  have hall : z ∈ allEps (oneSidedAtoms n) τ 1 (ε / 16) n :=
    ⟨hn, hE1, hE3, h7, hz1.trans ((one_le_inv₀ H.tau_pos).mpr H.tau_le)⟩
  obtain ⟨htag, ⟨-, hup⟩, hMR⟩ := oneSided_right_location H hm hall hE
  have hsp := mdet_spec (z := z) H.symm_B H.symm_A hz0
  refine ⟨htag, hz0, ?_, hsp.1.le, hup.trans ?_⟩
  · have hM : ‖Mof (B n) z (phi (A n) (mdet (B n) (A n) z))‖ ≤ olocCM τ₀ τ (tauP τ₀ τ 1) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hMR
    rw [hsp.2]
    refine (norm_ninv_trace_le' _).trans ?_
    rw [Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
    refine mul_le_mul ?_ hM (norm_nonneg _) (inv_pos.mpr H.tau0_pos).le
    rw [inv_mul_eq_div]; simpa using H.aspect_up
  · refine mul_le_mul_of_nonneg_left ?_ (olocUp_pos H.tau0_pos H.tau_pos h').le
    calc _ ≤ z.im / k := div_le_div_of_nonneg_left hz0.le hk0
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right hz0.le))
      _ ≤ k ^ 2 * ((n : ℝ) ^ (-(ε / 16))) ^ 11 / k := div_le_div_of_nonneg_right h5 hk0.le
      _ = _ := by field_simp

/-- Comparison, sample closeness and a norm bound give
`nη Im m_n ≺ n^{-ε/16}` at adaptive exclusion parameters beyond the greatest support point
when that edge is eventually regular. -/
theorem oneSided_im_mn_right (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ τ (e n) he)
    (hmax : ∀ n, N ≤ n → IsGreatest (detLaw (B n) (A n)).support (e n)) (hε : 0 < ε) (hε1 : ε ≤ 1) (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ)
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ComparisonGeneral μ Zt B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ (tauP τ₀ τ 1) 1 (ε / 16) Cm) :
    SDom μ (fun n (E : oneSidedRLab B A e τ (tauP τ₀ τ 1) ε N n) ω =>
        (n : ℝ) * (rPt B A oneSidedAtoms τ (tauP τ₀ τ 1) 1 ε n E.1).im *
          (mn (B n) (A n) (rPt B A oneSidedAtoms τ (tauP τ₀ τ 1) 1 ε n E.1) (Z n ω)).im)
      (fun n _ _ => (n : ℝ) ^ (-(ε / 16))) := by
  have hB := H.symm_B
  have hA := H.symm_A
  have hnA := H.norm_A
  have hp := H.aspect
  obtain ⟨_, H1⟩ := hEdge N le_rfl
  have h0 := H1.tau0_pos
  have h' := tauP_pos h0 H1.tau_pos zero_lt_one
  have h1' : tauP τ₀ τ 1 ≤ 1 := tauP_le_one h0 H1.tau_pos H1.tau_le
  set τ' := tauP τ₀ τ 1
  set z : ∀ n, oneSidedRLab B A e τ τ' ε N n → ℂ := fun n E =>
    rPt B A oneSidedAtoms τ τ' 1 ε n E.1 with hzd
  set k : ∀ n, oneSidedRLab B A e τ τ' ε N n → ℝ := fun n E =>
    √(kapHat (detLaw (B n) (A n)) τ' E.1.1) with hkd
  set δ : ℕ → ℝ := fun n => (n : ℝ) ^ (-(ε / 16)) with hδd
  set C1 : ℝ := max 1 (olocUp τ₀ τ τ')
  have hC1 : 1 ≤ C1 := le_max_left _ _
  have hC0 : 0 < olocUp τ₀ τ τ' := olocUp_pos h0 H1.tau_pos h'
  have hKf : 0 ≤ Kfix C1 Cm := Kfix_nonneg (by linarith) hCm
  have hspec := fun n (E : oneSidedRLab B A e τ τ' ε N n) => oneSided_rPt_spec (Classical.choose_spec (hEdge n E.2.1)) (hmax n E.2.1) hε.le E.1 E.2.2
  have hnum := fun n (E : oneSidedRLab B A e τ τ' ε N n) =>
    eta_numbers E.1.2.1 hε.le ((min_le_right _ _).trans h1') E.1.2.2.2.1
  have hge1 : ∀ (n : ℕ) (_ : oneSidedRLab B A e τ τ' ε N n), (1 : ℝ) ≤ n :=
    fun n E => by exact_mod_cast E.1.2.1
  have hpos : ∀ (n : ℕ) (_ : oneSidedRLab B A e τ τ' ε N n), (0 : ℝ) < n :=
    fun n E => zero_lt_one.trans_le (hge1 n E)
  have hz : ∀ n E, 0 < (z n E).im := fun n E => (hspec n E).2.1
  have ha : ∀ (n : ℕ) E, 0 < (n : ℝ) * (z n E).im := fun n E => mul_pos (hpos n E) (hz n E)
  have hk0 : ∀ n E, 0 < k n E := fun n E => (hnum n E).1.1
  have hk1 : ∀ n E, k n E ≤ 1 := fun n E => (hnum n E).1.2
  have hδ0 : ∀ (n : ℕ) (_ : oneSidedRLab B A e τ τ' ε N n), 0 < δ n := fun n E => (hnum n E).2.1.1
  have hδ1 : ∀ (n : ℕ) (_ : oneSidedRLab B A e τ τ' ε N n), δ n ≤ 1 := fun n E => (hnum n E).2.1.2
  have hs : ∀ (n : ℕ) E, ((n : ℝ) * (z n E).im)⁻¹ = k n E * δ n := fun n E => (hnum n E).2.2.1
  have hs1 : ∀ (n : ℕ) E, ((n : ℝ) * (z n E).im)⁻¹ ≤ 1 := fun n E => by
    rw [hs]; exact (mul_le_of_le_one_left (hδ0 n E).le (hk1 n E)).trans (hδ1 n E)
  have hnη1 : ∀ (n : ℕ) E, 1 ≤ (n : ℝ) * (z n E).im := fun n E =>
    (inv_le_one₀ (ha n E)).mp (hs1 n E)
  set im_m : ∀ n, oneSidedRLab B A e τ τ' ε N n → ℝ := fun n E => (mdet (B n) (A n) (z n E)).im
  have hI : ∀ n E, im_m n E ≤ C1 * (k n E * δ n ^ 11) := fun n E =>
    (hspec n E).2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (hk0 n E).le (pow_nonneg (hδ0 n E).le _)))
  -- the label of the subdomain
  choose c hc hcg using fun n E => (hspec n E).1
  set f : ∀ n, oneSidedRLab B A e τ τ' ε N n → EOLab B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ τ' 1 (ε / 16) n :=
    fun n E => ⟨(c n E, z n E), hc n E⟩
  have hY : SDom μ (fun n (E : oneSidedRLab B A e τ τ' ε N n) ω =>
      ‖mn (B n) (A n) (z n E) (Zt n ω) - mdet (B n) (A n) (z n E)‖)
      (fun n E _ => eoErr B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ τ' 1 (ε / 16) Cm n (f n E)) := SDom.comap hcomp f
  have hR : ∀ (n : ℕ) E, (n : ℝ) * (z n E).im *
      eoErr B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ τ' 1 (ε / 16) Cm n (f n E) ≤ Kfix C1 Cm * δ n := fun n E => by
    have h := compErr_le_g (U := EOLab B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ τ' 1 (ε / 16)) (z := fun _ w => w.1.2)
      (im_m := fun n w => (mdet (B n) (A n) w.1.2).im)
      (g := fun n w => subG (oneSidedEnds e n) (oneSidedEnds e n) w.1.1 w.1.2) (k := k n E) hC1 hCm E.1.2.1 (u := f n E)
      (hz n E) (hs1 n E) ((hnum n E).2.2.2.2.2.1.trans (hs n E).ge)
      ((hnum n E).2.2.2.1.trans (hs n E).ge) (hspec n E).2.2.2.1
      ((hI n E).trans (mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left
        (pow_le_of_le_one (hδ0 n E).le (hδ1 n E) (by norm_num)) (hk0 n E).le)).trans (hs n E).ge)
        (by linarith)))
      (hk0 n E) (hk1 n E) (hcg n E)
    refine h.trans (le_of_eq ?_)
    change Kfix C1 Cm * (((n : ℝ) * (z n E).im)⁻¹ / k n E) = _
    rw [hs, mul_div_cancel_left₀ _ (hk0 n E).ne']
  -- the difference of `m_n` and `m̃_n`
  set M0 : ℝ := max 0 (τ₀⁻¹ * olocCM τ₀ τ τ')
  have hM0 : 0 ≤ M0 := le_max_left _ _
  have hi0 : 0 < τ₀⁻¹ := inv_pos.mpr h0
  set K : ℝ := 1 + τ₀⁻¹ + CZ + M0 + Kfix C1 Cm
  have hmt : SDom μ (fun n (E : oneSidedRLab B A e τ τ' ε N n) ω => ‖mn (B n) (A n) (z n E) (Zt n ω)‖)
      (fun _ _ _ => K) := by
    have h1 : SDom μ (fun n (E : oneSidedRLab B A e τ τ' ε N n) (_ : Ω n) =>
        ‖mdet (B n) (A n) (z n E)‖) (fun _ _ _ => M0) :=
      SDom.of_le (fun _ _ _ => hM0) fun n E _ => (hspec n E).2.2.1.trans (le_max_right _ _)
    have h2 := (h1.add hY).mono_right (ζ' := fun _ _ _ => K) (fun n E ω => by
      have h3 := hR n E
      have h4 : Kfix C1 Cm * δ n ≤ Kfix C1 Cm := mul_le_of_le_one_right hKf (hδ1 n E)
      have h5 : eoErr B A oneSidedAtoms (oneSidedEnds e) (oneSidedEnds e) τ τ' 1 (ε / 16) Cm n (f n E) ≤ Kfix C1 Cm := by
        by_contra hc
        push Not at hc
        nlinarith [hnη1 n E]
      simp only [K]
      linarith)
    refine h2.mono_left fun n E ω => ?_
    have := norm_add_le (mdet (B n) (A n) (z n E))
      (mn (B n) (A n) (z n E) (Zt n ω) - mdet (B n) (A n) (z n E))
    rwa [add_sub_cancel] at this
  have hηn : ∀ (n : ℕ) (E : oneSidedRLab B A e τ τ' ε N n), (n : ℝ)⁻¹ ≤ (z n E).im := fun n E => by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le (hge1 n E) (by linarith)).trans
      (hnum n E).2.2.2.2.2.2
  have hηK : ∀ n E, (z n E).im ≤ K := fun n E => by
    have : (z n E).im ≤ 1 := ((hnum n E).2.2.2.2.2.1.trans (hs n E).ge).trans (hs1 n E)
    simp only [K]; linarith
  have hdiff := untrunc_avg_sdom (U := oneSidedRLab B A e τ τ' ε N) (z := z) Z Zt (K := K)
    (by simp only [K]; linarith) hB hA
    (fun n => (hnA n).trans (by simp only [K]; linarith)) hz hηn hηK
    (fun n => (hp n).trans (mul_le_mul_of_nonneg_right (by simp only [K]; linarith)
      (Nat.cast_nonneg n))) hclose
    (fun D hD => (hnorm D hD).mono fun n hn => (measureReal_mono (Set.compl_subset_compl.mpr
      fun ω (hω : ‖cx (Zt n ω)‖ ≤ CZ) => hω.trans (by simp only [K]; linarith))).trans hn) hmt
  -- assembly
  have h1 : SDom μ (fun n (E : oneSidedRLab B A e τ τ' ε N n) (_ : Ω n) =>
      (n : ℝ) * (z n E).im * im_m n E) (fun n _ _ => C1 * (n : ℝ) ^ (-(ε / 16))) := by
    refine SDom.of_le (fun n _ _ => mul_nonneg (by linarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) fun n E _ => ?_
    have h2 : (n : ℝ) * (z n E).im * (k n E * δ n) = 1 := by
      rw [← hs]; exact mul_inv_cancel₀ (ha n E).ne'
    calc (n : ℝ) * (z n E).im * im_m n E ≤ (n : ℝ) * (z n E).im * (C1 * (k n E * δ n ^ 11)) :=
          mul_le_mul_of_nonneg_left (hI n E) (ha n E).le
      _ = C1 * δ n ^ 10 * ((n : ℝ) * (z n E).im * (k n E * δ n)) := by ring
      _ = C1 * δ n ^ 10 := by rw [h2, mul_one]
      _ ≤ C1 * δ n := mul_le_mul_of_nonneg_left
          (pow_le_of_le_one (hδ0 n E).le (hδ1 n E) (by norm_num)) (by linarith)
  have h2 := (hY.det_mul_left (fun n E => (n : ℝ) * (z n E).im) ha).mono_right
    (ζ' := fun n _ _ => Kfix C1 Cm * (n : ℝ) ^ (-(ε / 16))) (fun n E ω => hR n E)
  have h3 := (hdiff.det_mul_left (fun n E => (n : ℝ) * (z n E).im) ha).mono_right
    (ζ' := fun n _ _ => (n : ℝ) ^ (-(ε / 16))) (fun n E ω => by
      have hn := hpos n E
      have hzu := hz n E
      have e : (n : ℝ) * (z n E).im * ((n : ℝ) ^ 2 * (z n E).im)⁻¹ = (n : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]; field_simp
      show (n : ℝ) * (z n E).im * ((n : ℝ) ^ 2 * (z n E).im)⁻¹ ≤ _
      rw [e]
      exact Real.rpow_le_rpow_of_exponent_le (hge1 n E) (by linarith))
  show SDom μ (fun n (E : oneSidedRLab B A e τ τ' ε N n) ω => (n : ℝ) * (z n E).im *
    (mn (B n) (A n) (z n E) (Z n ω)).im) (fun n _ _ => (n : ℝ) ^ (-(ε / 16)))
  refine SDom.of_const_mul (C1 + Kfix C1 Cm + 1)
    (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) _) ?_
  refine (((h1.add h2).add h3).mono_right (fun n E ω => le_of_eq (by ring))).mono_left
    fun n E ω => ?_
  rw [← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (ha n E).le
  have e : mn (B n) (A n) (z n E) (Z n ω) = mdet (B n) (A n) (z n E) +
      (mn (B n) (A n) (z n E) (Zt n ω) - mdet (B n) (A n) (z n E)) +
      (mn (B n) (A n) (z n E) (Z n ω) - mn (B n) (A n) (z n E) (Zt n ω)) := by ring
  have e2 := congrArg Complex.im e
  rw [Complex.add_im, Complex.add_im] at e2
  refine e2.le.trans ?_
  exact add_le_add (add_le_add le_rfl ((le_abs_self _).trans (Complex.abs_im_le_norm _)))
    ((le_abs_self _).trans (Complex.abs_im_le_norm _))

end AnisotropicLocalLaws
