import AnisotropicLocalLaws.Fluctuation.FirstOrderAlgebra

/-! # Stochastic bounds for first-order factors

`foS`, `foW`, and `foB` define comparison scales for block sums.
`QAss.fo_dom` combines stochastic bounds on the individual factors into a bound
at scale `(1 + φ)⁴ nrho` for the full first-order majorant.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Fam
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- The entry comparison scale `(1 + φ)²`. -/
noncomputable def foS (φ : ∀ n, U n → ℝ) (n : ℕ) (v : Ux U p n) : ℝ := (1 + φ n v.1) ^ 2
noncomputable def foW (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (n : ℕ) (v : Ux U p n) : ℝ :=
  (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1
noncomputable def foB (z : ∀ n, U n → ℂ) (im_m φ : ∀ n, U n → ℝ) (K : ℝ) (n : ℕ)
    (v : Ux U p n) : ℝ :=
  √(K + 2) * √(n : ℝ) * nrho z im_m φ n v.1 * √(nrho z im_m φ n v.1)

/-- **The first-order term, by factors.** -/
theorem QAss.fo_dom (H : QAss μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {xF YF k Y' a₁ c₂ a₂ c₁ : ∀ n, Ux U p n → Ω n → Ix p n → ℂ}
    {G₁ G₂ : ∀ n, Ux U p n → Ω n → Matrix (Ix p n) (Ix p n) ℂ}
    {e α₁ α₂ : ∀ n, Ux U p n → Ω n → ℂ}
    (he : ∀ n v ω, ‖e n v ω‖ = (n : ℝ)⁻¹)
    (h1 : SDom μ (fun n v ω => ‖S2 (xF n v ω) (k n v ω)‖) (fun n v _ => foS φ n v))
    (h2 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (Y' n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (h3 : SDom μ (fun n v ω => ‖S2 (xF n v ω) (Y' n v ω)‖) (fun n v _ => foS φ n v))
    (h4 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (k n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (h5 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (Y' n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (h6 : SDom μ (fun n v ω => ‖S1 (xF n v ω) (k n v ω)‖) (fun n v _ => foS φ n v))
    (h7 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (k n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (h8 : SDom μ (fun n v ω => ‖S1 (xF n v ω) (Y' n v ω)‖) (fun n v _ => foS φ n v))
    (hα₁ : SDom μ (fun n v ω => ‖α₁ n v ω‖) (fun n v _ => foS φ n v))
    (hα₂ : SDom μ (fun n v ω => ‖α₂ n v ω‖) (fun n v _ => foS φ n v))
    (g1 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (G₂ n v ω *ᵥ (P2 *ᵥ xF n v ω))‖)
      (fun n v _ => foB z im_m φ K n v))
    (g2 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (G₂ n v ω *ᵥ (P1 *ᵥ xF n v ω))‖)
      (fun n v _ => foB z im_m φ K n v))
    (g3 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (G₁ n v ω *ᵥ (P2 *ᵥ xF n v ω))‖)
      (fun n v _ => foB z im_m φ K n v))
    (g4 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (G₁ n v ω *ᵥ (P1 *ᵥ xF n v ω))‖)
      (fun n v _ => foB z im_m φ K n v))
    (d1 : SDom μ (fun n v ω => ‖S2 (xF n v ω) (a₁ n v ω)‖) (fun n v _ => foS φ n v))
    (d2 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (c₂ n v ω)‖) (fun n v _ => foB z im_m φ K n v))
    (d3 : SDom μ (fun n v ω => ‖S2 (xF n v ω) (c₂ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (d4 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (a₁ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (d5 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (c₂ n v ω)‖) (fun n v _ => foB z im_m φ K n v))
    (d6 : SDom μ (fun n v ω => ‖S1 (xF n v ω) (a₁ n v ω)‖) (fun n v _ => foS φ n v))
    (d7 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (a₁ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (d8 : SDom μ (fun n v ω => ‖S1 (xF n v ω) (c₂ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (f1 : SDom μ (fun n v ω => ‖S2 (xF n v ω) (a₂ n v ω)‖) (fun n v _ => foS φ n v))
    (f2 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (c₁ n v ω)‖) (fun n v _ => foB z im_m φ K n v))
    (f3 : SDom μ (fun n v ω => ‖S2 (xF n v ω) (c₁ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (f4 : SDom μ (fun n v ω => ‖S1 (YF n v ω) (a₂ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (f5 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (c₁ n v ω)‖) (fun n v _ => foB z im_m φ K n v))
    (f6 : SDom μ (fun n v ω => ‖S1 (xF n v ω) (a₂ n v ω)‖) (fun n v _ => foS φ n v))
    (f7 : SDom μ (fun n v ω => ‖S2 (YF n v ω) (a₂ n v ω)‖) (fun n v _ => foW z im_m φ n v))
    (f8 : SDom μ (fun n v ω => ‖S1 (xF n v ω) (c₁ n v ω)‖) (fun n v _ => foW z im_m φ n v)) :
    SDom μ (U := Ux U p) (fun n v ω =>
      (‖S2 (xF n v ω) (k n v ω)‖ * ‖S1 (YF n v ω) (Y' n v ω)‖ +
        ‖S2 (xF n v ω) (Y' n v ω)‖ * ‖S1 (YF n v ω) (k n v ω)‖ +
        ‖S2 (YF n v ω) (Y' n v ω)‖ * ‖S1 (xF n v ω) (k n v ω)‖ +
        ‖S2 (YF n v ω) (k n v ω)‖ * ‖S1 (xF n v ω) (Y' n v ω)‖) +
      ‖e n v ω‖ * (2 * ‖α₁ n v ω‖ * (‖S1 (YF n v ω) (G₂ n v ω *ᵥ (P2 *ᵥ xF n v ω))‖ +
          ‖S2 (YF n v ω) (G₂ n v ω *ᵥ (P1 *ᵥ xF n v ω))‖) +
        2 * ‖α₂ n v ω‖ * (‖S1 (YF n v ω) (G₁ n v ω *ᵥ (P2 *ᵥ xF n v ω))‖ +
          ‖S2 (YF n v ω) (G₁ n v ω *ᵥ (P1 *ᵥ xF n v ω))‖) +
        (‖S2 (xF n v ω) (a₁ n v ω)‖ * ‖S1 (YF n v ω) (c₂ n v ω)‖ +
          ‖S2 (xF n v ω) (c₂ n v ω)‖ * ‖S1 (YF n v ω) (a₁ n v ω)‖ +
          ‖S2 (YF n v ω) (c₂ n v ω)‖ * ‖S1 (xF n v ω) (a₁ n v ω)‖ +
          ‖S2 (YF n v ω) (a₁ n v ω)‖ * ‖S1 (xF n v ω) (c₂ n v ω)‖) +
        (‖S2 (xF n v ω) (a₂ n v ω)‖ * ‖S1 (YF n v ω) (c₁ n v ω)‖ +
          ‖S2 (xF n v ω) (c₁ n v ω)‖ * ‖S1 (YF n v ω) (a₂ n v ω)‖ +
          ‖S2 (YF n v ω) (c₁ n v ω)‖ * ‖S1 (xF n v ω) (a₂ n v ω)‖ +
          ‖S2 (YF n v ω) (a₂ n v ω)‖ * ‖S1 (xF n v ω) (c₁ n v ω)‖)))
      (fun n v _ => (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1) := by
  have S := H.std
  have hK : 0 ≤ K := by linarith [S.one_le]
  have hφ : ∀ n (v : Ux U p n), 0 ≤ 1 + φ n v.1 := fun n v => by linarith [S.phi_nonneg n v.1]
  have hr : ∀ n (v : Ux U p n), 0 ≤ nrho z im_m φ n v.1 := fun n v => (S.nrho_pos n v.1).le
  have sS : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ foS φ n v := fun n v _ => by unfold foS; positivity
  have sW : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ foW z im_m φ n v := fun n v _ => by
    unfold foW; have := hr n v; positivity
  have sB : ∀ n (v : Ux U p n) (ω : Ω n), 0 ≤ foB z im_m φ K n v := fun n v _ => by
    unfold foB; have := hr n v; positivity
  have nn : ∀ n (v : Ux U p n) (ω : Ω n) (c : ℂ), 0 ≤ ‖c‖ := fun _ _ _ c => norm_nonneg c
  -- the products
  have pA := (((SDom.mul (fun _ _ _ => norm_nonneg _) sS h1 h2).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sS h3 h4)).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sW h5 h6)).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sW h7 h8)
  have pG := ((SDom.mul (fun _ _ _ => by positivity) sS hα₁ (g1.add g2)).det_mul
      (fun _ _ => (2 : ℝ)) (fun _ _ => zero_le_two)).add
    ((SDom.mul (fun _ _ _ => by positivity) sS hα₂ (g3.add g4)).det_mul
      (fun _ _ => (2 : ℝ)) (fun _ _ => zero_le_two))
  have pD := (((SDom.mul (fun _ _ _ => norm_nonneg _) sS d1 d2).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sW d3 d4)).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sB d5 d6)).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sW d7 d8)
  have pF := (((SDom.mul (fun _ _ _ => norm_nonneg _) sS f1 f2).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sW f3 f4)).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sB f5 f6)).add
    (SDom.mul (fun _ _ _ => norm_nonneg _) sW f7 f8)
  have total := pA.add (((pG.add pD).add pF).det_mul (fun n _ => (n : ℝ)⁻¹)
    (fun n _ => inv_nonneg.mpr (Nat.cast_nonneg n)))
  refine SDom.of_const_mul (8 + 12 * √(K + 2)) (fun n v _ => mul_nonneg (pow_nonneg (hφ n v) 4)
    (hr n v)) ((total.mono_left fun n v ω => le_of_eq ?_).mono_right_ev ?_)
  · rw [he]; ring
  · filter_upwards [H.rho_le, eventually_natCast_pos] with n hρ hn v ω
    have e1 : nrho z im_m φ n v.1 = n * rr z im_m φ n v.1 ^ 2 := nrho_eq S hn v.1
    have hrr := Real.sqrt_nonneg (rho2 z im_m φ n v.1)
    have hrr1 : rr z im_m φ n v.1 ≤ 1 := Real.sqrt_le_one.mpr (hρ v.1)
    have hsq : √(nrho z im_m φ n v.1) = √(n : ℝ) * rr z im_m φ n v.1 := by
      rw [e1, Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (x := rr z im_m φ n v.1) (Real.sqrt_nonneg _)]
    have hnn : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
    have hφ1 : 1 ≤ 1 + φ n v.1 := by linarith [S.phi_nonneg n v.1]
    have h24 : (1 + φ n v.1) ^ 2 ≤ (1 + φ n v.1) ^ 4 := pow_le_pow_right₀ hφ1 (by norm_num)
    have hK2 : 0 ≤ √(K + 2) := Real.sqrt_nonneg _
    have hrho : rr z im_m φ n v.1 ^ 2 ≤ 1 := by
      calc rr z im_m φ n v.1 ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrr1 2
        _ = 1 := one_pow 2
    -- `n⁻¹ s Bg ≤ √(K+2) (1+φ)⁴ nϱ²` and `n⁻¹ W² ≤ (1+φ)⁴ nϱ²`
    have kB : (n : ℝ)⁻¹ * (foS φ n v * foB z im_m φ K n v) ≤
        √(K + 2) * ((1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1) := by
      unfold foS foB
      rw [hsq]
      have e2 : (n : ℝ)⁻¹ * ((1 + φ n v.1) ^ 2 * (√(K + 2) * √(n : ℝ) * nrho z im_m φ n v.1 *
          (√(n : ℝ) * rr z im_m φ n v.1))) = √(K + 2) * ((1 + φ n v.1) ^ 2 *
            nrho z im_m φ n v.1 * rr z im_m φ n v.1) := by
        calc (n : ℝ)⁻¹ * ((1 + φ n v.1) ^ 2 * (√(K + 2) * √(n : ℝ) * nrho z im_m φ n v.1 *
              (√(n : ℝ) * rr z im_m φ n v.1)))
            = √(K + 2) * ((1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * rr z im_m φ n v.1) *
              ((n : ℝ)⁻¹ * (√(n : ℝ) * √(n : ℝ))) := by ring
          _ = _ := by rw [hnn, inv_mul_cancel₀ hn.ne', mul_one]
      rw [e2]
      refine mul_le_mul_of_nonneg_left ?_ hK2
      calc (1 + φ n v.1) ^ 2 * nrho z im_m φ n v.1 * rr z im_m φ n v.1
          ≤ (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h24 (hr n v)) hrr1 hrr
              (mul_nonneg (pow_nonneg (hφ n v) 4) (hr n v))
        _ = _ := by ring
    have kW : (n : ℝ)⁻¹ * (foW z im_m φ n v * foW z im_m φ n v) ≤
        (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 := by
      unfold foW
      rw [e1]
      have e3 : (n : ℝ)⁻¹ * ((1 + φ n v.1) ^ 2 * (n * rr z im_m φ n v.1 ^ 2) *
          ((1 + φ n v.1) ^ 2 * (n * rr z im_m φ n v.1 ^ 2))) =
          (1 + φ n v.1) ^ 4 * (n * rr z im_m φ n v.1 ^ 2) * rr z im_m φ n v.1 ^ 2 := by
        field_simp
      rw [e3]
      exact mul_le_of_le_one_right (by positivity) hrho
    have kSW : foS φ n v * foW z im_m φ n v = (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 := by
      unfold foS foW; ring
    have kWS : foW z im_m φ n v * foS φ n v = (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 := by
      unfold foS foW; ring
    have kBS : (n : ℝ)⁻¹ * (foB z im_m φ K n v * foS φ n v) ≤
        √(K + 2) * ((1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1) := by
      rw [mul_comm (foB z im_m φ K n v)]; exact kB
    have hT : 0 ≤ (1 + φ n v.1) ^ 4 * nrho z im_m φ n v.1 := by have := hr n v; positivity
    nlinarith [kB, kW, kBS]

end Fam

end AnisotropicLocalLaws
