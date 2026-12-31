import AnisotropicLocalLaws.Eigenvalues.OneSidedLeft

/-! # Eigenvalue rigidity near one regular extreme edge

`oneSided_rigidity_right_whp` and its left counterpart give simultaneous rigidity
from an averaged law and spectral confinement on the corresponding side.
`rigidity_right` and `rigidity_left` give stochastic rigidity in a positive window
whose width depends only on the deterministic regularity parameters.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Core
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {e he : ℕ → ℝ} {τ₀ τ τ' : ℝ}

/-- An averaged law and upper spectral confinement at a regular greatest support point give
`|λ_j - γ_j| ≤ n^ε j^{-1/3}n^{-2/3}` simultaneously for all indices in the edge window,
with high probability. -/
theorem oneSided_rigidity_right_whp (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n))
    (hmax : ∀ᶠ n : ℕ in atTop, IsGreatest (detLaw (B n) (A n)).support (e n))
    (hτ' : 0 < τ') (hτT : τ' ≤ edgeTau τ₀ τ) (hlaw : EdgeLaw μ Z B A e τ τ')
    (hside : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      x < e n + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)})
    {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | ∀ j : ℕ, 1 ≤ j → j ≤ p n →
      e n - τ' / 2 ≤ classLoc (detLaw (B n) (A n)) (p n) j →
      |ordEig (physH_hermitian (hB n) (hA n) (Z n ω)) j - classLoc (detLaw (B n) (A n)) (p n) j| ≤
        (n : ℝ) ^ ε * ((j : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ))} := by
  obtain ⟨_, H₀⟩ := H.exists
  obtain ⟨ε₁, h1, h2, hev⟩ := rig_params H₀.tau0_pos H₀.tau_pos hτ' hε
  have hsp : WHP μ fun n => {ω | ∀ j, (physH_hermitian (hB n) (hA n) (Z n ω)).eigenvalues j <
      e n + (n : ℝ) ^ (-(2 / 3) + ε₁)} := by
    intro D hD
    filter_upwards [hside ε₁ h1 D hD] with n hn
    exact (measureReal_mono (compl_subset_compl.mpr fun ω (hω : ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
        x < e n + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε₁)) j => hω _ (eig_mem_spectrum (hB n) (hA n) (Z n ω) j))).trans hn
  have hc := counting_whp hB hA H hmax hτ' hτT hlaw h2 hsp (δ := ε₁ / 2) (by positivity)
  intro D hD
  filter_upwards [(hc.inter hsp) D hD, H, hmax, hev] with n hn hE hm hv
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨o1, o2⟩ j hj hjp hγ
  have key := hE.right_rigid hm (physH_hermitian (hB n) (hA n) (Z n ω)) (ε := ε₁)
    (U := (n : ℝ) ^ (ε₁ / 2)) hτT h1.le
    (by rw [Fintype.card_fin]; exact hv.1) (by rw [Fintype.card_fin]; exact hv.2.1) o1
    (by rw [Fintype.card_fin]; exact o2) hj (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, Fintype.card_fin] at key
  exact key.trans (mul_le_mul_of_nonneg_right hv.2.2 (by positivity))

/-- An averaged law and lower spectral confinement at a regular least support point give
`|λ_j - γ_j| ≤ n^ε(p + 1 - j)^{-1/3}n^{-2/3}` simultaneously for all indices
in the edge window, with high probability. -/
theorem oneSided_rigidity_left_whp (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n))
    (hmin : ∀ᶠ n : ℕ in atTop, IsLeast (detLaw (B n) (A n)).support (e n))
    (hτ' : 0 < τ') (hτT : τ' ≤ edgeTau τ₀ τ) (hlaw : EdgeLaw μ Z B A e τ τ')
    (hside : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      e n - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) < x})
    {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | ∀ j : ℕ, 1 ≤ j → j ≤ p n →
      classLoc (detLaw (B n) (A n)) (p n) j ≤ e n + τ' / 2 →
      |ordEig (physH_hermitian (hB n) (hA n) (Z n ω)) j - classLoc (detLaw (B n) (A n)) (p n) j| ≤
        (n : ℝ) ^ ε * (((p n : ℝ) + 1 - j) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ))} := by
  obtain ⟨_, H₀⟩ := H.exists
  obtain ⟨ε₁, h1, h2, hev⟩ := rig_params H₀.tau0_pos H₀.tau_pos hτ' hε
  have hsp : WHP μ fun n => {ω | ∀ j, e n - (n : ℝ) ^ (-(2 / 3) + ε₁) <
      (physH_hermitian (hB n) (hA n) (Z n ω)).eigenvalues j} := by
    intro D hD
    filter_upwards [hside ε₁ h1 D hD] with n hn
    exact (measureReal_mono (compl_subset_compl.mpr fun ω (hω : ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
        e n - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε₁) < x) j => hω _ (eig_mem_spectrum (hB n) (hA n) (Z n ω) j))).trans hn
  have hc := counting_left_whp hB hA H hmin hτ' hτT hlaw h2 hsp (δ := ε₁ / 2) (by positivity)
  intro D hD
  filter_upwards [(hc.inter hsp) D hD, H, hmin, hev] with n hn hE hm hv
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  rintro ω ⟨o1, o2⟩ j hj hjp hγ
  have key := hE.left_rigid hm (physH_hermitian (hB n) (hA n) (Z n ω)) (ε := ε₁)
    (U := (n : ℝ) ^ (ε₁ / 2)) hτT h1.le
    (by rw [Fintype.card_fin]; exact hv.1) (by rw [Fintype.card_fin]; exact hv.2.1) o1
    (by rw [Fintype.card_fin]; exact o2) hj (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin])
  rw [Fintype.card_fin, Fintype.card_fin] at key
  have hjp' : (j : ℝ) ≤ p n := by exact_mod_cast hjp
  have h3 : (0 : ℝ) ≤ (p n : ℝ) + 1 - j := by linarith
  exact key.trans (mul_le_mul_of_nonneg_right hv.2.2 (by positivity))

end Core

/-- Eventual regularity of a specified edge permits a sequence of real parameters
for which EdgeData holds eventually. -/
theorem ModelSeq.oneSided_eventual_data {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hN : 1 ≤ N)
    (hR : ∀ n, N ≤ n → ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    ∃ he : ℕ → ℝ, ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n) := by
  have hc : ∀ n, ∃ he, N ≤ n → EdgeData (B n) (A n) τ₀ τ (e n) he := by
    intro n
    by_cases hn : N ≤ n
    · obtain ⟨he, hr⟩ := hR n hn
      exact ⟨he, fun _ => H.oneSided_data hτ hτ1 (hN.trans hn) hr⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose he hhe using hc
  exact ⟨he, (eventually_ge_atTop N).mono hhe⟩

/-- A positive window width depending only on τ₀ and τ gives stochastic rigidity
at scale `j^{-1/3}n^{-2/3}` near an eventually regular greatest support point. -/
theorem rigidity_right {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
      [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
      {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
      {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
      {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
      {χ : ℕ → ℝ} {C4 cχ : ℝ} {e : ℕ → ℝ} {N : ℕ}
      (H : ModelSeq μ p B A Z χ τ₀ C4 cχ), 1 ≤ N →
      (∀ n, N ≤ n → IsGreatest (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) →
      SDom μ (U := fun n => {j : ℕ // (1 ≤ j ∧ j ≤ p n) ∧
          e n - c ≤ classLoc (detLaw (B n) (A n)) (p n) j ∧
          classLoc (detLaw (B n) (A n)) (p n) j ≤ e n})
        (fun n j ω => |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) j -
          classLoc (detLaw (B n) (A n)) (p n) j|)
        (fun n j _ => ((j : ℕ) : ℝ) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  refine ⟨edgeWid τ₀ τ / 2, half_pos (edgeWid_pos h0 hτ), ?_⟩
  intro Ω _ μ _ p B A Z χ C4 cχ e N H hN hE
  have hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ τ (e n) he := by
    intro n hn
    obtain ⟨he, hr⟩ := (hE n hn).2
    exact ⟨he, H.oneSided_data hτ hτ1.le (hN.trans hn) hr⟩
  obtain ⟨he, hHe⟩ := H.oneSided_eventual_data hτ hτ1.le hN (fun n hn => (hE n hn).2)
  have hm := (eventually_ge_atTop N).mono (fun n hn => (hE n hn).1)
  have hlaw := eventual_edgeLaw_of_regular H hτ hτ1 hN hEdge
  have hs := one_sided_right H hτ hτ1 hN hE
  intro ε hε D hD
  filter_upwards [oneSided_rigidity_right_whp H.symm_B H.symm_A hHe hm
    (edgeWid_pos h0 hτ) (min_le_left _ _) hlaw hs hε D hD] with n hn j
  refine (measureReal_mono ?_).trans hn
  intro ω hω hc
  exact not_le.mpr hω (hc j j.2.1.1 j.2.1.2 j.2.2.1)

/-- A positive window width depending only on τ₀ and τ gives stochastic rigidity
at scale `(p + 1 - j)^{-1/3}n^{-2/3}` near an eventually regular least support point. -/
theorem rigidity_left {τ₀ τ : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (hτ1 : τ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
      [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
      {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
      {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
      {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
      {χ : ℕ → ℝ} {C4 cχ : ℝ} {e : ℕ → ℝ} {N : ℕ}
      (H : ModelSeq μ p B A Z χ τ₀ C4 cχ), 1 ≤ N →
      (∀ n, N ≤ n → IsLeast (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) →
      SDom μ (U := fun n => {j : ℕ // (1 ≤ j ∧ j ≤ p n) ∧
          e n ≤ classLoc (detLaw (B n) (A n)) (p n) j ∧
          classLoc (detLaw (B n) (A n)) (p n) j ≤ e n + c})
        (fun n j ω => |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) j -
          classLoc (detLaw (B n) (A n)) (p n) j|)
        (fun n j _ => ((p n : ℝ) + 1 - ((j : ℕ) : ℝ)) ^ (-(1 / 3) : ℝ) * (n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  refine ⟨edgeWid τ₀ τ / 2, half_pos (edgeWid_pos h0 hτ), ?_⟩
  intro Ω _ μ _ p B A Z χ C4 cχ e N H hN hE
  have hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ τ (e n) he := by
    intro n hn
    obtain ⟨he, hr⟩ := (hE n hn).2
    exact ⟨he, H.oneSided_data hτ hτ1.le (hN.trans hn) hr⟩
  obtain ⟨he, hHe⟩ := H.oneSided_eventual_data hτ hτ1.le hN (fun n hn => (hE n hn).2)
  have hm := (eventually_ge_atTop N).mono (fun n hn => (hE n hn).1)
  have hlaw := eventual_edgeLaw_of_regular H hτ hτ1 hN hEdge
  have hs := one_sided_left H hτ hτ1 hN hE
  intro ε hε D hD
  filter_upwards [oneSided_rigidity_left_whp H.symm_B H.symm_A hHe hm
    (edgeWid_pos h0 hτ) (min_le_left _ _) hlaw hs hε D hD] with n hn j
  refine (measureReal_mono ?_).trans hn
  intro ω hω hc
  exact not_le.mpr hω (hc j j.2.1.1 j.2.1.2 j.2.2.2)

end AnisotropicLocalLaws
