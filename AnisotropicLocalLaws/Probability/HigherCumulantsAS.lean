import AnisotropicLocalLaws.Fluctuation.NullSets
import AnisotropicLocalLaws.Probability.HigherCumulants

/-! # Cumulant and derivative-allocation bounds under almost sure bounds

`SiteDataAS` is `SiteData` with the polynomial bound on the common factor holding almost surely.
`higher_cumulants_i_as`, `higher_cumulants_ii_as` and `higher_cumulants_ii_cases_as` are the
statements of `HigherCumulants` with every polynomial bound assumed almost surely.
The proofs replace the families by zero outside events of probability one.
-/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*}

/-- An eventual almost sure property holds everywhere on measurable events of full measure. -/
theorem exists_good_events {P : ∀ n, U n → Ω n → Prop}
    (h : ∀ᶠ n : ℕ in atTop, ∀ u, ∀ᵐ ω ∂(μ n), P n u ω) :
    ∃ G : ∀ n, U n → Set (Ω n), (∀ n u, MeasurableSet (G n u)) ∧
      (∀ n u, ∀ᵐ ω ∂(μ n), ω ∈ G n u) ∧ ∀ᶠ n : ℕ in atTop, ∀ u, ∀ ω ∈ G n u, P n u ω := by
  classical
  have key : ∀ n u, ∃ s : Set (Ω n), MeasurableSet s ∧ (∀ᵐ ω ∂(μ n), ω ∈ s) ∧
      ((∀ᵐ ω ∂(μ n), P n u ω) → ∀ ω ∈ s, P n u ω) := by
    intro n u
    by_cases hP : ∀ᵐ ω ∂(μ n), P n u ω
    · obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
      refine ⟨tᶜ, htm.compl, ?_, fun _ ω hω => ?_⟩
      · exact compl_mem_ae_iff.mpr ht0
      · by_contra hc
        exact hω (ht hc)
    · exact ⟨Set.univ, MeasurableSet.univ, by simp, fun hP' => absurd hP' hP⟩
  choose G hG using key
  refine ⟨G, fun n u => (hG n u).1, fun n u => (hG n u).2.1, ?_⟩
  filter_upwards [h] with n hn u
  exact (hG n u).2.2 (hn u)

/-- `SiteData` with the polynomial bound on the common undifferentiated factor assumed almost
surely, for each label. -/
structure SiteDataAS {St : ℕ → Type*} [∀ n, Fintype (St n)]
    (μ : ∀ n, Measure (Ω n)) (c : ∀ n, U n → ℝ) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (Yabs : ∀ n, U n → Ω n → ℝ) (C : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  c_nonneg : ∀ n u, 0 ≤ c n u
  c_le : ∀ n u, c n u ≤ 1
  card : ∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C
  dA_nonneg : ∀ n u s r ω, 0 ≤ dA n u s r ω
  dY_nonneg : ∀ n u s l ω, 0 ≤ dY n u s l ω
  dA_meas : ∀ n u s r, AEStronglyMeasurable (dA n u s r) (μ n)
  dY_meas : ∀ n u s l, AEStronglyMeasurable (dY n u s l) (μ n)
  Y_meas : ∀ n u, AEStronglyMeasurable (Yabs n u) (μ n)
  Y_nonneg : ∀ n u ω, 0 ≤ Yabs n u ω
  dY_zero : ∀ n u s ω, dY n u s 0 ω = Yabs n u ω
  Y_le : ∀ᶠ n : ℕ in atTop, ∀ u, ∀ᵐ ω ∂(μ n), Yabs n u ω ≤ (n : ℝ) ^ C

variable {St : ℕ → Type*} [∀ n, Fintype (St n)] {c : ∀ n, U n → ℝ}
  {dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ} {Yabs : ∀ n, U n → Ω n → ℝ} {C : ℝ}

/-- Site data set to zero outside events of full measure on which the bound holds. -/
theorem SiteDataAS.restrict (H : SiteDataAS μ c dA dY Yabs C) {G : ∀ n, U n → Set (Ω n)}
    (hGm : ∀ n u, MeasurableSet (G n u))
    (hG : ∀ᶠ n : ℕ in atTop, ∀ u, ∀ ω ∈ G n u, Yabs n u ω ≤ (n : ℝ) ^ C) :
    SiteData μ c (fun n u s r => (G n u).indicator (dA n u s r))
      (fun n u s l => (G n u).indicator (dY n u s l)) (fun n u => (G n u).indicator (Yabs n u)) C where
  C_nonneg := H.C_nonneg
  c_nonneg := H.c_nonneg
  c_le := H.c_le
  card := H.card
  dA_nonneg n u s r ω := Set.indicator_nonneg (fun ω _ => H.dA_nonneg n u s r ω) ω
  dY_nonneg n u s l ω := Set.indicator_nonneg (fun ω _ => H.dY_nonneg n u s l ω) ω
  dA_meas n u s r := (H.dA_meas n u s r).indicator (hGm n u)
  dY_meas n u s l := (H.dY_meas n u s l).indicator (hGm n u)
  Y_meas n u := (H.Y_meas n u).indicator (hGm n u)
  Y_nonneg n u ω := Set.indicator_nonneg (fun ω _ => H.Y_nonneg n u ω) ω
  dY_zero n u s ω := by
    by_cases hω : ω ∈ G n u
    · simp only [Set.indicator_of_mem hω, H.dY_zero]
    · simp only [Set.indicator_of_notMem hω]
  Y_le := by
    filter_upwards [hG] with n hn u ω
    by_cases hω : ω ∈ G n u
    · rw [Set.indicator_of_mem hω]
      exact hn u ω hω
    · rw [Set.indicator_of_notMem hω]
      exact Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- The weighted site sum of the restricted families agrees almost surely with the original. -/
theorem famW_restrict_ae_eq {G : ∀ n, U n → Set (Ω n)} (hG1 : ∀ n u, ∀ᵐ ω ∂(μ n), ω ∈ G n u)
    {e : ℕ} (he : 1 ≤ e) (κ : Fin (2 * e) → ℕ) (n : ℕ) (u : U n) :
    famW he c dA dY κ n u =ᵐ[μ n] famW he c (fun n u s r => (G n u).indicator (dA n u s r))
      (fun n u s l => (G n u).indicator (dY n u s l)) κ n u := by
  filter_upwards [hG1 n u] with ω hω
  simp only [famW, calW, Set.indicator_of_mem hω]

variable {φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ}

/-- The stochastic bounds pass to the restricted families. -/
theorem SiteBounds.restrict (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {G : ∀ n, U n → Set (Ω n)}
    (hG1 : ∀ n u, ∀ᵐ ω ∂(μ n), ω ∈ G n u) :
    SiteBounds μ (fun n u s r => (G n u).indicator (dA n u s r))
      (fun n u s l => (G n u).indicator (dY n u s l)) φ α β γ₀ γ₁ γ₂ where
  φ_nonneg := B.φ_nonneg
  α_nonneg := B.α_nonneg
  β_nonneg := B.β_nonneg
  sumA r := (B.sumA r).congr_ae_left (.of_forall fun n u => by
    filter_upwards [hG1 n u] with ω hω
    simp only [Set.indicator_of_mem hω])
  supY l hl := (B.supY l hl).congr_ae_left (.of_forall fun n u => by
    filter_upwards [hG1 n u.1] with ω hω
    simp only [Set.indicator_of_mem hω])
  g0 := B.g0.congr_ae_left (.of_forall fun n u => by
    filter_upwards [hG1 n u] with ω hω
    simp only [Set.indicator_of_mem hω])
  g1 := B.g1.congr_ae_left (.of_forall fun n u => by
    filter_upwards [hG1 n u] with ω hω
    simp only [Set.indicator_of_mem hω])
  g2 := B.g2.congr_ae_left (.of_forall fun n u => by
    filter_upwards [hG1 n u] with ω hω
    simp only [Set.indicator_of_mem hω])

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- `higher_cumulants_ii` with the polynomial bound assumed almost surely. -/
theorem higher_cumulants_ii_as (H : SiteDataAS μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) {κ : Fin (2 * e) → ℕ}
    (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k) :
    SDom μ (famW he c dA dY κ) (fun n u _ => c n u *
      ((1 + φ n u) ^ (k - (act κ).card) * β n u ^ (act κ).card * α n u)) := by
  obtain ⟨G, hGm, hG1, hG⟩ := exists_good_events H.Y_le
  exact (higher_cumulants_ii (H.restrict hGm hG) (B.restrict hG1) he hκ).congr_ae_left
    (.of_forall (famW_restrict_ae_eq hG1 he κ))

/-- `higher_cumulants_ii_cases` with the polynomial bound assumed almost surely. -/
theorem higher_cumulants_ii_cases_as (H : SiteDataAS μ c dA dY Yabs C)
    (B : SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂) {e k : ℕ} (he : 1 ≤ e) (hk : 2 ≤ k)
    {κ : Fin (2 * e) → ℕ} (hκ : κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k)
    (hw : k - 1 ≤ (act κ).card) :
    (ordA he κ = 0 ∧ (act κ).card = k ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 1) * γ₀ n u))) ∨
    (ordA he κ = 1 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₁ n u))) ∨
    (ordA he κ = 0 ∧ (act κ).card = k - 1 ∧
      SDom μ (famW he c dA dY κ) (fun n u _ => c n u * (β n u ^ (k - 2) * γ₂ n u))) := by
  obtain ⟨G, hGm, hG1, hG⟩ := exists_good_events H.Y_le
  have e := famW_restrict_ae_eq (c := c) (dA := dA) (dY := dY) hG1 he κ
  exact (higher_cumulants_ii_cases (H.restrict hGm hG) (B.restrict hG1) he hk hκ hw).imp
    (fun h => ⟨h.1, h.2.1, h.2.2.congr_ae_left (.of_forall e)⟩)
    (Or.imp (fun h => ⟨h.1, h.2.1, h.2.2.congr_ae_left (.of_forall e)⟩)
      fun h => ⟨h.1, h.2.1, h.2.2.congr_ae_left (.of_forall e)⟩)

/-- `higher_cumulants_i` with every polynomial bound, on the common factor, the coefficients and
their derivatives, assumed almost surely for each label and site. -/
theorem higher_cumulants_i_as {a Y : ∀ n, U n → St n → Ω n → ℝ → ℂ} {t₀ : ∀ n, St n → Ω n → ℝ}
    {Y₀ : ∀ n, U n → Ω n → ℂ}
    (H : SiteDataAS μ c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
      (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) (fun n u ω => ‖Y₀ n u ω‖) C)
    {e k : ℕ} (he : 1 ≤ e) (hY₀ : ∀ n u s ω, Y n u s ω (t₀ n s ω) = Y₀ n u ω)
    (ha : ∀ n u s ω, ContDiff ℝ k (a n u s ω)) (hY : ∀ n u s ω, ContDiff ℝ k (Y n u s ω))
    (hdA : ∀ᶠ n : ℕ in atTop, ∀ u s, ∀ᵐ ω ∂(μ n), ∀ r ≤ k,
      ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    (hdY : ∀ᶠ n : ℕ in atTop, ∀ u s, ∀ᵐ ω ∂(μ n), ∀ l ≤ k,
      ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C)
    {kap : ∀ n, St n → ℝ} {Ck : ℝ} (hCk : 0 ≤ Ck) (hkap : ∀ n u s, |kap n s| ≤ Ck * c n u)
    {ψ : ∀ n, U n → ℝ} (hψ0 : ∀ n u, 0 ≤ ψ n u)
    (hψ : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-C) ≤ ψ n u)
    (hW : ∀ κ ∈ piAntidiag (univ : Finset (Fin (2 * e))) k,
      SDom μ (famW he c (fun n u s r ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖)
        (fun n u s l ω => ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖) κ)
        (fun n u _ => ψ n u ^ ((act κ).card + 1))) :
    DDom (fun n u => ‖∑ s, ((kap n s / k.factorial : ℝ) : ℂ) * ∫ ω, iteratedDeriv k
        (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) * (starRingEnd ℂ (Y n u s ω t)) ^ e)
        (t₀ n s ω) ∂(μ n)‖)
      (fun n u => ∑ j ∈ Icc 1 (2 * e),
        ψ n u ^ j * momR (μ n) (fun ω => ‖Y₀ n u ω‖) e ^ (2 * e - j)) := by
  classical
  have hall : ∀ᶠ n : ℕ in atTop, ∀ u, ∀ᵐ ω ∂(μ n), ‖Y₀ n u ω‖ ≤ (n : ℝ) ^ C ∧
      (∀ s, ∀ r ≤ k, ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C) ∧
      ∀ s, ∀ l ≤ k, ‖iteratedDeriv l (Y n u s ω) (t₀ n s ω)‖ ≤ (n : ℝ) ^ C := by
    filter_upwards [H.Y_le, hdA, hdY] with n h1 h2 h3 u
    exact (h1 u).and ((ae_all_iff.mpr (h2 u)).and (ae_all_iff.mpr (h3 u)))
  obtain ⟨G, hGm, hG1, hG⟩ := exists_good_events hall
  let a' : ∀ n, U n → St n → Ω n → ℝ → ℂ := fun n u s ω => if ω ∈ G n u then a n u s ω else 0
  let Y' : ∀ n, U n → St n → Ω n → ℝ → ℂ := fun n u s ω => if ω ∈ G n u then Y n u s ω else 0
  let Y₀' : ∀ n, U n → Ω n → ℂ := fun n u ω => if ω ∈ G n u then Y₀ n u ω else 0
  have hz : ∀ (r : ℕ) (x : ℝ), iteratedDeriv r (0 : ℝ → ℂ) x = 0 := fun r x => by
    simp [iteratedDeriv_eq_iteratedFDeriv]
  have ea : (fun n u s r ω => ‖iteratedDeriv r (a' n u s ω) (t₀ n s ω)‖) =
      fun n u s r => (G n u).indicator fun ω => ‖iteratedDeriv r (a n u s ω) (t₀ n s ω)‖ := by
    funext n u s r ω
    by_cases hω : ω ∈ G n u
    · simp only [a', ite_eq_left hω, Set.indicator_of_mem hω]
    · simp only [a', ite_eq_right hω, Set.indicator_of_notMem hω, hz, norm_zero]
  have eY : (fun n u s r ω => ‖iteratedDeriv r (Y' n u s ω) (t₀ n s ω)‖) =
      fun n u s r => (G n u).indicator fun ω => ‖iteratedDeriv r (Y n u s ω) (t₀ n s ω)‖ := by
    funext n u s r ω
    by_cases hω : ω ∈ G n u
    · simp only [Y', ite_eq_left hω, Set.indicator_of_mem hω]
    · simp only [Y', ite_eq_right hω, Set.indicator_of_notMem hω, hz, norm_zero]
  have e0 : (fun n u ω => ‖Y₀' n u ω‖) =
      fun n u => (G n u).indicator fun ω => ‖Y₀ n u ω‖ := by
    funext n u ω
    by_cases hω : ω ∈ G n u
    · simp only [Y₀', ite_eq_left hω, Set.indicator_of_mem hω]
    · simp only [Y₀', ite_eq_right hω, Set.indicator_of_notMem hω, norm_zero]
  have H' : SiteData μ c (fun n u s r ω => ‖iteratedDeriv r (a' n u s ω) (t₀ n s ω)‖)
      (fun n u s l ω => ‖iteratedDeriv l (Y' n u s ω) (t₀ n s ω)‖) (fun n u ω => ‖Y₀' n u ω‖) C := by
    rw [ea, eY, e0]
    exact H.restrict hGm (hG.mono fun n hn u ω hω => (hn u ω hω).1)
  have hb : ∀ (n : ℕ), (0 : ℝ) ≤ (n : ℝ) ^ C := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have key := higher_cumulants_i (k := k) (kap := kap) (ψ := ψ) H' he (t₀ := t₀)
    (fun n u s ω => by
      by_cases hω : ω ∈ G n u
      · simp only [Y', Y₀', ite_eq_left hω, hY₀]
      · simp only [Y', Y₀', ite_eq_right hω, Pi.zero_apply])
    (fun n u s ω => by
      by_cases hω : ω ∈ G n u
      · simpa only [a', ite_eq_left hω] using ha n u s ω
      · rw [show a' n u s ω = fun _ => 0 from ite_eq_right hω]
        exact (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ k fun _ : ℝ => (0 : ℂ)))
    (fun n u s ω => by
      by_cases hω : ω ∈ G n u
      · simpa only [Y', ite_eq_left hω] using hY n u s ω
      · rw [show Y' n u s ω = fun _ => 0 from ite_eq_right hω]
        exact (contDiff_const (c := (0 : ℂ)) : ContDiff ℝ k fun _ : ℝ => (0 : ℂ)))
    (hG.mono fun n hn u s ω r hr => by
      by_cases hω : ω ∈ G n u
      · simpa only [a', ite_eq_left hω] using (hn u ω hω).2.1 s r hr
      · simpa only [a', ite_eq_right hω, hz, norm_zero] using hb n)
    (hG.mono fun n hn u s ω r hr => by
      by_cases hω : ω ∈ G n u
      · simpa only [Y', ite_eq_left hω] using (hn u ω hω).2.2 s r hr
      · simpa only [Y', ite_eq_right hω, hz, norm_zero] using hb n)
    hCk hkap hψ0 hψ (fun κ hκ => by
      rw [ea, eY]
      exact (hW κ hκ).congr_ae_left (.of_forall fun n u => (famW_restrict_ae_eq hG1 he κ n u).symm))
  have eI : ∀ n u s, ∫ ω, iteratedDeriv k (fun t => a' n u s ω t * Y' n u s ω t ^ (e - 1) *
      (starRingEnd ℂ (Y' n u s ω t)) ^ e) (t₀ n s ω) ∂(μ n) =
      ∫ ω, iteratedDeriv k (fun t => a n u s ω t * Y n u s ω t ^ (e - 1) *
        (starRingEnd ℂ (Y n u s ω t)) ^ e) (t₀ n s ω) ∂(μ n) := fun n u s =>
    integral_congr_ae (by filter_upwards [hG1 n u] with ω hω; simp only [a', Y', ite_eq_left hω])
  have eM : ∀ n u, momR (μ n) (fun ω => ‖Y₀' n u ω‖) e = momR (μ n) (fun ω => ‖Y₀ n u ω‖) e :=
    fun n u => by
      rw [momR, momR]
      congr 1
      exact integral_congr_ae (by filter_upwards [hG1 n u] with ω hω; simp only [Y₀', ite_eq_left hω])
  simpa only [eI, eM] using key

end AnisotropicLocalLaws
