import AnisotropicLocalLaws.LocalLaw.Conclusions

/-! # Eigenvalue confinement under eventual edge regularity

`eventual_im_mn_outside` bounds empirical imaginary parts using a comparison estimate.
`eventual_rigidity_ii_of_comparison` gives spectral confinement from comparison and atom isolation.
`eventual_atoms` proves atom isolation and multiplicity formulas.
`eventual_near_support` confines every eigenvalue within n^{-2/3+ε} of the support
when support data and edge regularity hold from a fixed size onward.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {atoms : ℕ → Finset ℝ} {ι : ℕ → Type v} {l u : ∀ n, ι n → ℝ} {N : ℕ}
  {χ χt : ℕ → ℝ} {τ₀ C4 cχ C4t ct τ τ' τA cA ε Cm CZ : ℝ}

/-- The part `n ≥ N` of the label set `𝓡_{ε/2}` (`rLab`). -/
abbrev rLabN (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (atoms : ℕ → Finset ℝ) (τ τ' τA ε : ℝ) (N n : ℕ) : Type :=
  {_E : rLab B A atoms τ τ' τA ε n // N ≤ n}

/-- Under eventual regularity, comparison, truncation closeness and a sample norm bound,
`nη Im m_n(E + iη) ≺ n^{-ε/16}` at the adaptive height over all exclusion labels. -/
theorem eventual_im_mn_outside (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hτA : 0 < τA) (hε : 0 < ε) (hε1 : ε ≤ 1) (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ)
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ComparisonGeneral μ Zt B A atoms l u τ (tauP τ₀ τ τA) τA (ε / 16) Cm) :
    SDom μ (fun n (E : rLabN B A atoms τ (tauP τ₀ τ τA) τA ε N n) ω =>
        (n : ℝ) * (rPt B A atoms τ (tauP τ₀ τ τA) τA ε n E.1).im *
          (mn (B n) (A n) (rPt B A atoms τ (tauP τ₀ τ τA) τA ε n E.1) (Z n ω)).im)
      (fun n _ _ => (n : ℝ) ^ (-(ε / 16))) := by
  have hB := H.symm_B
  have hA := H.symm_A
  have hnA := H.norm_A
  have hp := H.aspect
  have H1 := hM N le_rfl
  have h0 := H1.tau0_pos
  have h' := tauP_pos h0 H1.tau_pos hτA
  have h1' : tauP τ₀ τ τA ≤ 1 := tauP_le_one h0 H1.tau_pos H1.tau_le
  set τ' := tauP τ₀ τ τA
  set z : ∀ n, rLabN B A atoms τ τ' τA ε N n → ℂ := fun n E =>
    rPt B A atoms τ τ' τA ε n E.1 with hzd
  set k : ∀ n, rLabN B A atoms τ τ' τA ε N n → ℝ := fun n E =>
    √(kapHat (detLaw (B n) (A n)) τ' E.1.1) with hkd
  set δ : ℕ → ℝ := fun n => (n : ℝ) ^ (-(ε / 16)) with hδd
  set C1 : ℝ := max 1 (olocUp τ₀ τ τ')
  have hC1 : 1 ≤ C1 := le_max_left _ _
  have hC0 : 0 < olocUp τ₀ τ τ' := olocUp_pos h0 H1.tau_pos h'
  have hKf : 0 ≤ Kfix C1 Cm := Kfix_nonneg (by linarith) hCm
  have hspec := fun n (E : rLabN B A atoms τ τ' τA ε N n) => rPt_spec (hM n E.2) hτA hε.le E.1
  have hnum := fun n (E : rLabN B A atoms τ τ' τA ε N n) =>
    eta_numbers E.1.2.1 hε.le ((min_le_right _ _).trans h1') E.1.2.2.2.1
  have hge1 : ∀ (n : ℕ) (_ : rLabN B A atoms τ τ' τA ε N n), (1 : ℝ) ≤ n :=
    fun n E => by exact_mod_cast E.1.2.1
  have hpos : ∀ (n : ℕ) (_ : rLabN B A atoms τ τ' τA ε N n), (0 : ℝ) < n :=
    fun n E => zero_lt_one.trans_le (hge1 n E)
  have hz : ∀ n E, 0 < (z n E).im := fun n E => (hspec n E).2.1
  have ha : ∀ (n : ℕ) E, 0 < (n : ℝ) * (z n E).im := fun n E => mul_pos (hpos n E) (hz n E)
  have hk0 : ∀ n E, 0 < k n E := fun n E => (hnum n E).1.1
  have hk1 : ∀ n E, k n E ≤ 1 := fun n E => (hnum n E).1.2
  have hδ0 : ∀ (n : ℕ) (_ : rLabN B A atoms τ τ' τA ε N n), 0 < δ n := fun n E => (hnum n E).2.1.1
  have hδ1 : ∀ (n : ℕ) (_ : rLabN B A atoms τ τ' τA ε N n), δ n ≤ 1 := fun n E => (hnum n E).2.1.2
  have hs : ∀ (n : ℕ) E, ((n : ℝ) * (z n E).im)⁻¹ = k n E * δ n := fun n E => (hnum n E).2.2.1
  have hs1 : ∀ (n : ℕ) E, ((n : ℝ) * (z n E).im)⁻¹ ≤ 1 := fun n E => by
    rw [hs]; exact (mul_le_of_le_one_left (hδ0 n E).le (hk1 n E)).trans (hδ1 n E)
  have hnη1 : ∀ (n : ℕ) E, 1 ≤ (n : ℝ) * (z n E).im := fun n E =>
    (inv_le_one₀ (ha n E)).mp (hs1 n E)
  set im_m : ∀ n, rLabN B A atoms τ τ' τA ε N n → ℝ := fun n E => (mdet (B n) (A n) (z n E)).im
  have hI : ∀ n E, im_m n E ≤ C1 * (k n E * δ n ^ 11) := fun n E =>
    (hspec n E).2.2.2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (hk0 n E).le (pow_nonneg (hδ0 n E).le _)))
  -- the label of the subdomain
  choose c hc hcg using fun n E => (hspec n E).1
  set f : ∀ n, rLabN B A atoms τ τ' τA ε N n → EOLab B A atoms l u τ τ' τA (ε / 16) n :=
    fun n E => ⟨(c n E, z n E), hc n E⟩
  have hY : SDom μ (fun n (E : rLabN B A atoms τ τ' τA ε N n) ω =>
      ‖mn (B n) (A n) (z n E) (Zt n ω) - mdet (B n) (A n) (z n E)‖)
      (fun n E _ => eoErr B A atoms l u τ τ' τA (ε / 16) Cm n (f n E)) := SDom.comap hcomp f
  have hR : ∀ (n : ℕ) E, (n : ℝ) * (z n E).im *
      eoErr B A atoms l u τ τ' τA (ε / 16) Cm n (f n E) ≤ Kfix C1 Cm * δ n := fun n E => by
    have h := compErr_le_g (U := EOLab B A atoms l u τ τ' τA (ε / 16)) (z := fun _ w => w.1.2)
      (im_m := fun n w => (mdet (B n) (A n) w.1.2).im)
      (g := fun n w => subG (l n) (u n) w.1.1 w.1.2) (k := k n E) hC1 hCm E.1.2.1 (u := f n E)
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
  have hmt : SDom μ (fun n (E : rLabN B A atoms τ τ' τA ε N n) ω => ‖mn (B n) (A n) (z n E) (Zt n ω)‖)
      (fun _ _ _ => K) := by
    have h1 : SDom μ (fun n (E : rLabN B A atoms τ τ' τA ε N n) (_ : Ω n) =>
        ‖mdet (B n) (A n) (z n E)‖) (fun _ _ _ => M0) :=
      SDom.of_le (fun _ _ _ => hM0) fun n E _ => (hspec n E).2.2.1.trans (le_max_right _ _)
    have h2 := (h1.add hY).mono_right (ζ' := fun _ _ _ => K) (fun n E ω => by
      have h3 := hR n E
      have h4 : Kfix C1 Cm * δ n ≤ Kfix C1 Cm := mul_le_of_le_one_right hKf (hδ1 n E)
      have h5 : eoErr B A atoms l u τ τ' τA (ε / 16) Cm n (f n E) ≤ Kfix C1 Cm := by
        by_contra hc
        push Not at hc
        nlinarith [hnη1 n E]
      simp only [K]
      linarith)
    refine h2.mono_left fun n E ω => ?_
    have := norm_add_le (mdet (B n) (A n) (z n E))
      (mn (B n) (A n) (z n E) (Zt n ω) - mdet (B n) (A n) (z n E))
    rwa [add_sub_cancel] at this
  have hηn : ∀ (n : ℕ) (E : rLabN B A atoms τ τ' τA ε N n), (n : ℝ)⁻¹ ≤ (z n E).im := fun n E => by
    rw [← Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le (hge1 n E) (by linarith)).trans
      (hnum n E).2.2.2.2.2.2
  have hηK : ∀ n E, (z n E).im ≤ K := fun n E => by
    have : (z n E).im ≤ 1 := ((hnum n E).2.2.2.2.2.1.trans (hs n E).ge).trans (hs1 n E)
    simp only [K]; linarith
  have hdiff := untrunc_avg_sdom (U := rLabN B A atoms τ τ' τA ε N) (z := z) Z Zt (K := K)
    (by simp only [K]; linarith) hB hA
    (fun n => (hnA n).trans (by simp only [K]; linarith)) hz hηn hηK
    (fun n => (hp n).trans (mul_le_mul_of_nonneg_right (by simp only [K]; linarith)
      (Nat.cast_nonneg n))) hclose
    (fun D hD => (hnorm D hD).mono fun n hn => (measureReal_mono (Set.compl_subset_compl.mpr
      fun ω (hω : ‖cx (Zt n ω)‖ ≤ CZ) => hω.trans (by simp only [K]; linarith))).trans hn) hmt
  -- assembly
  have h1 : SDom μ (fun n (E : rLabN B A atoms τ τ' τA ε N n) (_ : Ω n) =>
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
  show SDom μ (fun n (E : rLabN B A atoms τ τ' τA ε N n) ω => (n : ℝ) * (z n E).im *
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

/-- Under eventual regularity and comparison bounds, every eigenvalue at distance
at least n^{-2/3+ε} from the support is within τA of a specified atom,
with high probability. -/
theorem eventual_no_eigenvalue_excluded (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hτA : 0 < τA) (hε : 0 < ε) (hε1 : ε ≤ 1) (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (CZ + 1) ^ 2 ≤ τ⁻¹)
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ComparisonGeneral μ Zt B A atoms l u τ (tauP τ₀ τ τA) τA (ε / 16) Cm) :
    WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) ≤ Metric.infDist x (detLaw (B n) (A n)).support →
        ∃ γ ∈ atoms n, |x - γ| < τA} := by
  have H1 := hM N le_rfl
  have h' := tauP_pos H1.tau0_pos H1.tau_pos hτA
  have h1' : tauP τ₀ τ τA ≤ 1 := tauP_le_one H1.tau0_pos H1.tau_pos H1.tau_le
  have hsmall := eventual_im_mn_outside H hM hτA hε hε1 hCm hCZ hclose hnorm hcomp
  have hex := exclusion_of_subset (U := rLabN B A atoms τ (tauP τ₀ τ τA) τA ε N)
    (z := fun n E => rPt B A atoms τ (tauP τ₀ τ τA) τA ε n E.1) Z H.symm_B H.symm_A
    (S := fun n => {x | |x| ≤ τ⁻¹ ∧
      (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) ≤ Metric.infDist x (detLaw (B n) (A n)).support ∧
      ∀ γ ∈ atoms n, τA ≤ |x - γ|})
    (c := ε / 16) (L := τ⁻¹) (by positivity) (inv_pos.mpr H1.tau_pos).le
    (by
      filter_upwards [eventually_ge_atTop N,
        eventually_le_rpow (tauP τ₀ τ τA)⁻¹ (by linarith : 0 < 2 / 3 - ε / 2)] with n hn hn2 x hx
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
      refine ⟨hx.1, ⟨⟨x, hN.trans hn, hx.1, le_min (le_trans ?_ hx.2.1) ?_, hx.2.2⟩, hn⟩, rfl⟩
      · exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      · rw [show -(2 / 3 : ℝ) + ε / 2 = -(2 / 3 - ε / 2) by ring,
          Real.rpow_neg (zero_le_one.trans hn1)]
        exact inv_le_of_inv_le₀ h' hn2)
    (Eventually.of_forall fun n E => by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast E.1.2.1
      have h := (eta_numbers E.1.2.1 hε.le ((min_le_right _ _).trans h1') E.1.2.2.2.1).2.2.2.2.2.2
      refine le_trans ?_ h
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
    hsmall
  have hbd := spectrum_bounded_whp Z Zt H1.tau0_pos hτC H.norm_A H.norm_B hclose hnorm
  intro D hD
  filter_upwards [(hex.inter hbd) D hD] with n hn
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨h1, h2⟩ x hx hd
  by_contra hc
  push Not at hc
  exact h1 x hx ⟨h2 x hx, hd, hc⟩

/-- Eventual regularity, resolvent comparison and atom isolation imply that every eigenvalue
is within n^{-2/3+ε} of the deterministic support with high probability for every ε > 0. -/
theorem eventual_rigidity_ii_of_comparison (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hτA : 0 < τA) (hcA : 0 < cA) (hCm : 0 ≤ Cm) (hCZ : 0 ≤ CZ)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (CZ + 1) ^ 2 ≤ τ⁻¹)
    (hclose : WHP μ fun n => {ω | ‖cx (Z n ω - Zt n ω)‖ ≤ (n : ℝ) ^ (-2 : ℝ)})
    (hnorm : WHP μ fun n => {ω | ‖cx (Zt n ω)‖ ≤ CZ})
    (hcomp : ∀ ε : ℝ, 0 < ε → ε ≤ τ → ComparisonGeneral μ Zt B A atoms l u τ
      (tauP τ₀ τ (min τA cA)) (min τA cA) (ε / 16) Cm)
    (hatom : WHP μ fun n => {ω | ∀ γ ∈ atoms n,
      spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n) ∩ Set.Ioo (γ - cA) (γ + cA) = {γ}}) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)} := by
  intro ε hε
  have H1 := hM N le_rfl
  have hε' : 0 < min ε τ := lt_min hε H1.tau_pos
  have h := eventual_no_eigenvalue_excluded H hN hM (lt_min hτA hcA) hε'
    ((min_le_right _ _).trans H1.tau_le) hCm hCZ hτC hclose hnorm
    (hcomp _ hε' (min_le_right _ _))
  intro D hD
  filter_upwards [(h.inter hatom) D hD, eventually_ge_atTop N] with n hn hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hn1
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨h1, h2⟩ x hx
  by_contra hc
  have hc' := not_lt.mp hc
  obtain ⟨γ, hγ, hd⟩ := h1 x hx
    ((Real.rpow_le_rpow_of_exponent_le hn1' (by linarith [min_le_left ε τ])).trans hc')
  have hd' := abs_lt.mp (hd.trans_le (min_le_right _ _))
  have hxγ : x = γ := by
    have hm : x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n) ∩ Set.Ioo (γ - cA) (γ + cA) :=
      ⟨hx, by linarith [hd'.1], by linarith [hd'.2]⟩
    rw [h2 γ hγ] at hm
    exact hm
  have hs : x ∈ (detLaw (B n) (A n)).support := by
    rw [(hM n hn1).supp_eq, hxγ]; exact Or.inl hγ
  rw [Metric.infDist_zero_of_mem hs] at hc'
  exact absurd hc' (not_le.mpr (Real.rpow_pos_of_pos (by linarith) _))

/-- Exterior and edge resolvent comparisons give ComparisonGeneral for a bounded-entry
sequence when the deterministic model is regular from a fixed size onward. -/
theorem eventual_comparisonGeneral_of_green (H : ModelSeq μ p B A Z χ τ₀ C4 cχ)
    (E : SuppEv μ p Zt χt C4t ct)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n))
    (hε0 : 0 < ε) (hετ : ε ≤ τ) (hτ1 : τ < 1) (h' : 0 < τ') (hτ' : τ' ≤ edgeTau τ₀ τ)
    (Gext : GreenExt.{u} p B A (fun n => (atoms n : Set ℝ)) τ' τA ε)
    (Gedge : GreenEdges.{u} p B A (fun n => (atoms n : Set ℝ)) τ τ' τA ε) :
    ComparisonGeneral μ Zt B A atoms l u τ τ' τA ε (max 1 (2 * √C4t)) := by
  have hτ := hε0.trans_le hετ
  have h1' : τ' < 1 := (hτ'.trans (edgeTau_le H.tau_pos hτ hτ1.le)).trans_lt hτ1
  have hi : τ⁻¹ ≤ ε⁻¹ := inv_anti₀ hε0 hετ
  intro ε₀ hε₀ D hD
  filter_upwards [comparison_general_ext H E hε0 (hετ.trans_lt hτ1) h' h1' Gext ε₀ hε₀ D hD,
    comparison_general_edges H E hε0 hετ hτ1 hτ' Gedge hε₀ hD, eventually_ge_atTop N] with n h1 h2 hnN w
  obtain ⟨⟨c, z⟩, hw⟩ := w
  have ha := subDom_subset hw
  have hall : z ∈ ThetaAll ε τA (fun n => (atoms n : Set ℝ)) n :=
    ⟨allEps_im_pos ha, ha.2.1.trans hi, ha.2.2.2.1, ha.2.2.2.2.trans hi,
      fun a h => ha.2.2.1 a (Finset.mem_coe.mp h)⟩
  cases c with
  | none =>
    refine h1 ⟨z, ha.1, hall, fun t ht => ?_⟩
    rw [← Real.dist_eq]
    exact hw.2.trans (Metric.infDist_le_dist_of_mem ht)
  | some e =>
    exact h2 (endPt (l n) (u n) e) (fun _ => (hM n hnN).regular e)
      ⟨z, ha.1, hall, ha.2.1, hw.2⟩

/-- Under the standing assumptions and eventual regularity, exterior and edge comparisons
and atom isolation give high probability confinement within n^{-2/3+ε} of the support. -/
theorem eventual_rigidity_ii_model (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hN : 1 ≤ N)
    (hM : ∀ n, N ≤ n → RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n)) (hτ1 : τ < 1)
    (hτA : 0 < τA) (hcA : 0 < cA) (hCZ : 2 * √(1 + τ₀⁻¹) < CZ)
    (hτC : τ₀⁻¹ + τ₀⁻¹ * (CZ + 1) ^ 2 ≤ τ⁻¹)
    (Gext : ∀ ε : ℝ, 0 < ε → ε ≤ τ → GreenExt.{u} p B A (fun n => (atoms n : Set ℝ))
      (tauP τ₀ τ (min τA cA)) (min τA cA) (ε / 16))
    (Gedge : ∀ ε : ℝ, 0 < ε → ε ≤ τ → GreenEdges.{u} p B A (fun n => (atoms n : Set ℝ)) τ
      (tauP τ₀ τ (min τA cA)) (min τA cA) (ε / 16))
    (hatom : WHP μ fun n => {ω | ∀ γ ∈ atoms n,
      spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n) ∩ Set.Ioo (γ - cA) (γ + cA) = {γ}}) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)} := by
  have hc := H.c4.c_pos
  have hτ := (hM N le_rfl).tau_pos
  have h4 : 0 < cχ / 4 := by linarith
  have h42 : cχ / 4 < cχ / 2 := by linarith
  exact eventual_rigidity_ii_of_comparison (Zt := truncZ μ Z χ (cχ / 4)) H hN hM hτA hcA
    (zero_le_one.trans (le_max_left _ _))
    ((mul_nonneg zero_le_two (Real.sqrt_nonneg _)).trans hCZ.le) hτC
    (trunc_close H.c1 H.c4 h4 h42 H.aspect)
    (trunc_norm H.c1 H.c4 h4 h42 (inv_pos.mpr H.tau_pos).le hCZ H.aspect)
    (fun ε hε hετ => eventual_comparisonGeneral_of_green H
      (SuppEv.of_trunc H.c1 H.c4 H.C4_pos.le h4 h42) hM (by positivity) (by linarith) hτ1
      (tauP_pos H.tau_pos hτ (lt_min hτA hcA)) (min_le_right _ _) (Gext ε hε hετ) (Gedge ε hε hετ))
    hatom

/-- Eventual support data and endpoint regularity give simultaneous isolation of all atoms
and `dim ker(H - γI) = kerDim B γ - rank A = pF({γ})` with high probability. -/
theorem eventual_atoms (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hS : ∀ n, N ≤ n → SuppInput (H.symm_A n) (B n) (atoms n) (l n) (u n))
    (hR : ∀ n, N ≤ n → ∀ e : Bool × ι n,
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (l n) (u n) e) he) :
    WHP μ fun n => {ω | ∀ γ ∈ atoms n,
      spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n) ∩ Ioo (γ - rigCA τ₀ τ) (γ + rigCA τ₀ τ) = {γ} ∧
      (kerDim ((Z n ω)ᵀ * A n * Z n ω + B n) γ : ℝ) = kerDim (B n) γ - (A n).rank ∧
      (kerDim ((Z n ω)ᵀ * A n * Z n ω + B n) γ : ℝ) = p n * (detLaw (B n) (A n)).real {γ}} := by
  obtain ⟨r, hr⟩ := H.exists_modelAt
  intro D hD
  filter_upwards [rigidity_atoms_uniform.{u, v} (r := r) H.tau_pos H.tau_lt.le (le_max_right C4 1)
    H.c4.c_pos H.c4.c_le hτ hτ1 (greenCompressed_of_lemma comparisonLemma H.tau_pos H.tau_lt.le
      (edgeTau_pos H.tau_pos hτ) ((edgeTau_le H.tau_pos hτ hτ1).trans hτ1)) hD,
    eventually_ge_atTop N] with n hn hn1
  exact hn _ (hr n) (atoms n) (ι n) (l n) (u n) (hS n hn1) (hR n hn1)

/-- The standing assumptions, eventual support data and regular endpoints imply that,
for every ε > 0, all eigenvalues lie within n^{-2/3+ε} of the support with high probability. -/
theorem eventual_near_support (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hN : 1 ≤ N)
    (hS : ∀ n, N ≤ n → SuppInput (H.symm_A n) (B n) (atoms n) (l n) (u n))
    (hR : ∀ n, N ≤ n → ∀ e : Bool × ι n,
      ∃ he, IsRegularEdge (B n) (A n) τ (endPt (l n) (u n) e) he) :
    ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      Metric.infDist x (detLaw (B n) (A n)).support < (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)} := by
  have hs := smallTau_pos H.tau_pos hτ
  obtain ⟨s1, s2, -⟩ := smallTau_spec H.tau_pos H.tau_lt.le hs (min_le_right _ _)
  set s := smallTau τ₀ τ with hsd
  have hs1 : s < 1 := by linarith
  have hR' : ∀ n, N ≤ n → ∀ e : Bool × ι n,
      ∃ he, IsRegularEdge (B n) (A n) s (endPt (l n) (u n) e) he := fun n hn e => by
    obtain ⟨he, h⟩ := hR n hn e
    exact ⟨he, h.mono_tau (min_le_left _ _)⟩
  have hc := rigCA_pos H.tau_pos hs
  have hT : tauP τ₀ s (rigCA τ₀ s) ≤ edgeTau τ₀ s := min_le_right _ _
  have hT1 := edgeTau_le H.tau_pos hs hs1.le
  refine eventual_rigidity_ii_model (τA := rigCA τ₀ s) (cA := rigCA τ₀ s) (CZ := covCZ τ₀) H hN
    (fun n hn => H.regularModel hs hs1.le (hN.trans hn) (hS n hn).supp.supp_eq (hR' n hn)) hs1 hc hc
    (by unfold covCZ; linarith) s2 ?_ ?_ fun D hD => ?_
  · rw [min_self]
    exact fun ε h1 h2 => greenExt_of_lemma comparisonLemma H (by linarith) (by linarith)
      (tauP_pos H.tau_pos hs hc) (by linarith)
  · rw [min_self]
    exact fun ε h1 h2 => greenEdges_of_lemma comparisonLemma H (by linarith) (by linarith) hs1 hT
  · filter_upwards [eventual_atoms H hs hs1.le hS hR' D hD] with n hn
    refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
    intro ω hω γ hγ
    exact (hω γ hγ).1

end AnisotropicLocalLaws
