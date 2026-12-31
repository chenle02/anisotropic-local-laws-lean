import AnisotropicLocalLaws.Eigenvalues.ErrorExponents
import AnisotropicLocalLaws.Eigenvalues.OutsideLocation

/-! # Adaptive spectral parameters outside the support

`EOLab` indexes edge and exterior domain points, and `ComparisonGeneral` specifies
uniform averaged comparison on these domains.
`rLab` describes energies separated from the support and atoms.
`rPt_spec` gives deterministic bounds at the corresponding adaptive spectral parameter.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {atoms : ℕ → Finset ℝ} {ι : ℕ → Type*} {l u : ∀ n, ι n → ℝ} {τ₀ τ τ' τA ε Cm CZ : ℝ}

/-- The labels `(c, z)`: `c` is a tag (`none` for the exterior, `some e` for the edge `e`) and `z`
is a point of the subdomain with tag `c`. -/
abbrev EOLab (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (atoms : ℕ → Finset ℝ) {ι : ℕ → Type*} (l u : ∀ n, ι n → ℝ) (τ τ' τA ε : ℝ) (n : ℕ) : Type _ :=
  {w : Option (Bool × ι n) × ℂ //
    w.2 ∈ subDom (detLaw (B n) (A n)) (atoms n) (l n) (u n) τ τ' τA ε n w.1}

/-- The comparison error at a tagged subdomain point, with stability weight subG. -/
noncomputable def eoErr (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (atoms : ℕ → Finset ℝ) {ι : ℕ → Type*}
    (l u : ∀ n, ι n → ℝ) (τ τ' τA ε Cm : ℝ) (n : ℕ) (w : EOLab B A atoms l u τ τ' τA ε n) : ℝ :=
  compErr (U := EOLab B A atoms l u τ τ' τA ε) (fun _ w => w.1.2)
    (fun n w => (mdet (B n) (A n) w.1.2).im) (fun n w => subG (l n) (u n) w.1.1 w.1.2) Cm n w

/-- The normalized trace error for Zt is stochastically dominated by eoErr,
uniformly over edge and exterior labels with lower height cutoff n^{-1+ε}. -/
def ComparisonGeneral (μ : ∀ n, Measure (Ω n)) (Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (atoms : ℕ → Finset ℝ) {ι : ℕ → Type*} (l u : ∀ n, ι n → ℝ) (τ τ' τA ε Cm : ℝ) : Prop :=
  ODom μ (U := EOLab B A atoms l u τ τ' τA ε)
    (fun n w ω => mn (B n) (A n) w.1.2 (Zt n ω) - mdet (B n) (A n) w.1.2)
    (fun n w _ => eoErr B A atoms l u τ τ' τA ε Cm n w)

/-- At positive sizes, real energies satisfy `|E| ≤ τ⁻¹`, lie outside the support,
have capped support distance at least n^{-2/3+ε/2}, and are separated from each atom by τA. -/
abbrev rLab (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (atoms : ℕ → Finset ℝ) (τ τ' τA ε : ℝ) (n : ℕ) : Type :=
  {E : ℝ // 1 ≤ n ∧ |E| ≤ τ⁻¹ ∧
    (n : ℝ) ^ (-(2 / 3 : ℝ) + ε / 2) ≤ kapHat (detLaw (B n) (A n)) τ' E ∧
    ∀ γ ∈ atoms n, τA ≤ |E - γ|}

/-- The spectral parameter `E + iη` with adaptive height `η = n^{-1+ε/16}/√κ̂`. -/
noncomputable def rPt (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (atoms : ℕ → Finset ℝ) (τ τ' τA ε : ℝ) (n : ℕ)
    (E : rLab B A atoms τ τ' τA ε n) : ℂ :=
  ⟨E.1, (n : ℝ) ^ (-1 + ε / 16) * (√(kapHat (detLaw (B n) (A n)) τ' E.1))⁻¹⟩

/-- At an exclusion label, set `k = √κ̂` and `δ = n^{-ε/16}`. The adaptive point lies
in a subdomain with `g ≥ k`, has positive height and bounded m, and satisfies
`0 ≤ Im m ≤ olocUp * (kδ)¹¹`. -/
theorem rPt_spec {n : ℕ} (H : RegularModel (B n) (A n) τ₀ τ (atoms n) (l n) (u n)) (hτA : 0 < τA)
    (hε : 0 ≤ ε) (E : rLab B A atoms τ (tauP τ₀ τ τA) τA ε n) :
    let z := rPt B A atoms τ (tauP τ₀ τ τA) τA ε n E
    let k := √(kapHat (detLaw (B n) (A n)) (tauP τ₀ τ τA) E.1)
    (∃ c, z ∈ subDom (detLaw (B n) (A n)) (atoms n) (l n) (u n) τ (tauP τ₀ τ τA) τA (ε / 16) n c ∧
        k ≤ subG (l n) (u n) c z) ∧
      0 < z.im ∧ ‖mdet (B n) (A n) z‖ ≤ τ₀⁻¹ * olocCM τ₀ τ (tauP τ₀ τ τA) ∧
      0 ≤ (mdet (B n) (A n) z).im ∧
      (mdet (B n) (A n) z).im ≤
        olocUp τ₀ τ (tauP τ₀ τ τA) * (k * ((n : ℝ) ^ (-(ε / 16))) ^ 11) := by
  intro z k
  obtain ⟨hn, hE1, hE2, hE3⟩ := E.2
  have : Nonempty (Fin (p n)) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h' := tauP_pos H.tau0_pos H.tau_pos hτA
  have h1' : tauP τ₀ τ τA ≤ 1 := tauP_le_one H.tau0_pos H.tau_pos H.tau_le
  have hκ1 : kapHat (detLaw (B n) (A n)) (tauP τ₀ τ τA) E.1 ≤ 1 := (min_le_right _ _).trans h1'
  have hκ0 : 0 < kapHat (detLaw (B n) (A n)) (tauP τ₀ τ τA) E.1 :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hE2
  obtain ⟨⟨hk0, hk1⟩, ⟨hδ0, hδ1⟩, -, -, h5, -, h7⟩ := eta_numbers hn hε hκ1 hE2
  have hzη : z.im = (n : ℝ) ^ (-1 + ε / 16) * k⁻¹ := rfl
  have hz0 : 0 < z.im := by rw [hzη]; positivity
  have hz1 : z.im ≤ 1 := by
    rw [hzη]
    refine h5.trans ?_
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hk0.le hk1)).trans
      (pow_le_one₀ hδ0.le hδ1)
  have hsupp : z.re ∉ (detLaw (B n) (A n)).support := fun hs => by
    have : Metric.infDist E.1 (detLaw (B n) (A n)).support = 0 := Metric.infDist_zero_of_mem hs
    rw [kapHat, this] at hκ0
    exact absurd (min_le_left _ _) (not_le.mpr hκ0)
  have hall : z ∈ allEps (atoms n) τ τA (ε / 16) n :=
    ⟨hn, hE1, hE3, h7, hz1.trans ((one_le_inv₀ H.tau_pos).mpr H.tau_le)⟩
  obtain ⟨-, -, ⟨-, hup⟩, hMR⟩ := outside_location H hτA hall hsupp
  have hsp := mdet_spec (z := z) H.symm_B H.symm_A hz0
  refine ⟨outside_tag H hτA hall hsupp, hz0, ?_, hsp.1.le, hup.trans ?_⟩
  · have hM : ‖Mof (B n) z (phi (A n) (mdet (B n) (A n) z))‖ ≤ olocCM τ₀ τ (tauP τ₀ τ τA) :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hMR
    rw [hsp.2]
    refine (norm_ninv_trace_le' _).trans ?_
    rw [Fintype.card_fin, Fintype.card_fin, ← mul_assoc]
    refine mul_le_mul ?_ hM (norm_nonneg _) (inv_pos.mpr H.tau0_pos).le
    rw [inv_mul_eq_div]; exact H.aspect_up
  · refine mul_le_mul_of_nonneg_left ?_ (olocUp_pos H.tau0_pos H.tau_pos h').le
    calc _ ≤ z.im / k := div_le_div_of_nonneg_left hz0.le hk0
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right hz0.le))
      _ ≤ k ^ 2 * ((n : ℝ) ^ (-(ε / 16))) ^ 11 / k := div_le_div_of_nonneg_right h5 hk0.le
      _ = _ := by field_simp

variable [∀ n, IsProbabilityMeasure (μ n)]

end AnisotropicLocalLaws
