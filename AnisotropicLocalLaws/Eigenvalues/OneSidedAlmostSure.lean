import AnisotropicLocalLaws.Eigenvalues.OneSidedRigidity

/-! # Almost sure limits at one regular extreme edge

`oneSided_edge_right_whp` and `oneSided_edge_left_whp` bound the extreme eigenvalue
at its own regular edge using averaged laws and spectral confinement.
`as_extreme_right` and `as_extreme_left` give almost sure scaled convergence
and transfer deterministic edge limits to the corresponding extreme eigenvalues.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Whp
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ}
  {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {e he : ℕ → ℝ} {τ₀ τ τ' : ℝ}

/-- An averaged law and upper spectral confinement at a regular greatest support point give
`|λ₁ - e| ≤ n^{-2/3+ε}` with high probability for every positive ε. -/
theorem oneSided_edge_right_whp (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n))
    (hmax : ∀ᶠ n : ℕ in atTop, IsGreatest (detLaw (B n) (A n)).support (e n))
    (hτ' : 0 < τ') (hτT : τ' ≤ edgeTau τ₀ τ) (hlaw : EdgeLaw μ Z B A e τ τ')
    (hside : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      x < e n + (n : ℝ) ^ (-(2 / 3 : ℝ) + ε)})
    {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | |ordEig (physH_hermitian (hB n) (hA n) (Z n ω)) 1 - e n| ≤
      (n : ℝ) ^ (-(2 / 3) + ε)} := by
  obtain ⟨_, H₀⟩ := H.exists
  intro D hD
  filter_upwards [oneSided_rigidity_right_whp hB hA H hmax hτ' hτT hlaw hside (half_pos hε) D hD, H, hmax,
    eventually_first H₀.tau0_pos H₀.tau_pos (half_pos hτ'),
    eventually_edge_sum hε ((3 * Real.pi / (4 * cntLo τ₀ τ)) ^ (2 / 3 : ℝ))] with n hn hE hm h1 h2
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  intro ω hω
  obtain ⟨_, _⟩ := hE.nonempty
  have hp : 1 ≤ p n := by
    have : 0 < Fintype.card (Fin (p n)) := Fintype.card_pos
    rwa [Fintype.card_fin] at this
  obtain ⟨⟨a1, a2⟩, -, -, a3⟩ := hE.right_first hm (half_pos hτ') (by linarith)
    (by rw [Fintype.card_fin]; exact h1)
  rw [Fintype.card_fin] at a1 a2 a3
  rw [Fintype.card_fin] at a3
  have a4 := hω 1 le_rfl hp a1
  rw [Nat.cast_one, Real.one_rpow, one_mul] at a4
  have a5 := abs_le.mp a4
  rw [mem_ofPred_eq, abs_le]
  constructor <;> linarith [a5.1, a5.2]

/-- An averaged law and lower spectral confinement at a regular least support point give
`|λ_p - e| ≤ n^{-2/3+ε}` with high probability for every positive ε. -/
theorem oneSided_edge_left_whp (hB : ∀ n, (B n)ᵀ = B n) (hA : ∀ n, (A n)ᵀ = A n)
    (H : ∀ᶠ n : ℕ in atTop, EdgeData (B n) (A n) τ₀ τ (e n) (he n))
    (hmin : ∀ᶠ n : ℕ in atTop, IsLeast (detLaw (B n) (A n)).support (e n))
    (hτ' : 0 < τ') (hτT : τ' ≤ edgeTau τ₀ τ) (hlaw : EdgeLaw μ Z B A e τ τ')
    (hside : ∀ ε : ℝ, 0 < ε → WHP μ fun n => {ω | ∀ x ∈ spectrum ℝ ((Z n ω)ᵀ * A n * Z n ω + B n),
      e n - (n : ℝ) ^ (-(2 / 3 : ℝ) + ε) < x})
    {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | |ordEig (physH_hermitian (hB n) (hA n) (Z n ω)) (p n) - e n| ≤
      (n : ℝ) ^ (-(2 / 3) + ε)} := by
  obtain ⟨_, H₀⟩ := H.exists
  intro D hD
  filter_upwards [oneSided_rigidity_left_whp hB hA H hmin hτ' hτT hlaw hside (half_pos hε) D hD, H, hmin,
    eventually_first H₀.tau0_pos H₀.tau_pos (half_pos hτ'),
    eventually_edge_sum hε ((3 * Real.pi / (4 * cntLo τ₀ τ)) ^ (2 / 3 : ℝ))] with n hn hE hm h1 h2
  refine (measureReal_mono (compl_subset_compl.mpr ?_)).trans hn
  intro ω hω
  obtain ⟨_, _⟩ := hE.nonempty
  have hp : 1 ≤ p n := by
    have : 0 < Fintype.card (Fin (p n)) := Fintype.card_pos
    rwa [Fintype.card_fin] at this
  obtain ⟨⟨a1, a2⟩, -, -, a3⟩ := hE.left_first hm (half_pos hτ') (by linarith)
    (by rw [Fintype.card_fin]; exact h1)
  rw [Fintype.card_fin] at a1 a2 a3
  rw [Fintype.card_fin] at a3
  have a4 := hω (p n) hp le_rfl a2
  rw [add_sub_cancel_left, Real.one_rpow, one_mul] at a4
  have a5 := abs_le.mp a4
  rw [mem_ofPred_eq, abs_le]
  constructor <;> linarith [a5.1, a5.2]

end Whp

/-- On a common probability space, eventual regularity of the greatest support point gives
`n^{2/3-ε}|λ₁ - e| → 0` almost surely for each positive ε. The difference tends to zero,
and λ₁ inherits every limit of e. -/
theorem as_extreme_right {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq (fun _ => P) p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hN : 1 ≤ N)
    (hE : ∀ n, N ≤ n → IsGreatest (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) *
        |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1 - e n|) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1 - e n) atTop (𝓝 0)) ∧
    ∀ a : ℝ, Tendsto e atTop (𝓝 a) → ∀ᵐ ω ∂P,
      Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1) atTop (𝓝 a) := by
  have hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ τ (e n) he := by
    intro n hn
    obtain ⟨he, hr⟩ := (hE n hn).2
    exact ⟨he, H.oneSided_data hτ hτ1.le (hN.trans hn) hr⟩
  obtain ⟨he, hHe⟩ := H.oneSided_eventual_data hτ hτ1.le hN (fun n hn => (hE n hn).2)
  have hm := (eventually_ge_atTop N).mono (fun n hn => (hE n hn).1)
  have hlaw := eventual_edgeLaw_of_regular H hτ hτ1 hN hEdge
  have hs := one_sided_right H hτ hτ1 hN hE
  have hw := fun δ hδ => oneSided_edge_right_whp H.symm_B H.symm_A hHe hm
    (edgeWid_pos H.tau_pos hτ) (min_le_left _ _) hlaw hs (ε := δ) hδ
  have k1 : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) * |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1 - e n|) atTop (𝓝 0) := by
    intro ε hε
    exact ae_tendsto_of_whp (T := fun _ => id) (fun _ => MeasurePreserving.id P) hw hε
  have k2 : ∀ᵐ ω ∂P, Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) 1 - e n) atTop (𝓝 0) := by
    filter_upwards [k1 (1 / 3) (by norm_num)] with ω hω
    exact tendsto_zero_of_scaled hω
  refine ⟨k1, k2, fun a ha => ?_⟩
  filter_upwards [k2] with ω hω
  simpa only [sub_add_cancel, zero_add] using hω.add ha

/-- On a common probability space, eventual regularity of the least support point gives
`n^{2/3-ε}|λ_p - e| → 0` almost surely for each positive ε. The difference tends to zero,
and λ_p inherits every limit of e. -/
theorem as_extreme_left {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ → ℕ}
    {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
    {Z : ∀ n, Ω → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ}
    (H : ModelSeq (fun _ => P) p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ) (hτ1 : τ < 1)
    (hN : 1 ≤ N)
    (hE : ∀ n, N ≤ n → IsLeast (detLaw (B n) (A n)).support (e n) ∧
      ∃ he, IsRegularEdge (B n) (A n) τ (e n) he) :
    (∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) *
        |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n) - e n|) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n) - e n) atTop (𝓝 0)) ∧
    ∀ a : ℝ, Tendsto e atTop (𝓝 a) → ∀ᵐ ω ∂P,
      Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n)) atTop (𝓝 a) := by
  have hEdge : ∀ n, N ≤ n → ∃ he, EdgeData (B n) (A n) τ₀ τ (e n) he := by
    intro n hn
    obtain ⟨he, hr⟩ := (hE n hn).2
    exact ⟨he, H.oneSided_data hτ hτ1.le (hN.trans hn) hr⟩
  obtain ⟨he, hHe⟩ := H.oneSided_eventual_data hτ hτ1.le hN (fun n hn => (hE n hn).2)
  have hm := (eventually_ge_atTop N).mono (fun n hn => (hE n hn).1)
  have hlaw := eventual_edgeLaw_of_regular H hτ hτ1 hN hEdge
  have hs := one_sided_left H hτ hτ1 hN hE
  have hw := fun δ hδ => oneSided_edge_left_whp H.symm_B H.symm_A hHe hm
    (edgeWid_pos H.tau_pos hτ) (min_le_left _ _) hlaw hs (ε := δ) hδ
  have k1 : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 - ε) * |ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n) - e n|) atTop (𝓝 0) := by
    intro ε hε
    exact ae_tendsto_of_whp (T := fun _ => id) (fun _ => MeasurePreserving.id P) hw hε
  have k2 : ∀ᵐ ω ∂P, Tendsto (fun n => ordEig (physH_hermitian (H.symm_B n) (H.symm_A n) (Z n ω)) (p n) - e n) atTop (𝓝 0) := by
    filter_upwards [k1 (1 / 3) (by norm_num)] with ω hω
    exact tendsto_zero_of_scaled hω
  refine ⟨k1, k2, fun a ha => ?_⟩
  filter_upwards [k2] with ω hω
  simpa only [sub_add_cancel, zero_add] using hω.add ha

end AnisotropicLocalLaws
