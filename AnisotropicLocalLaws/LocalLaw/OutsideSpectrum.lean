import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic
import AnisotropicLocalLaws.LocalLaw.OutsideLow

/-! # Spectral domains and uniformity over edge sequences

`ThetaRig` describes points separated from the deterministic support and atoms.
`ThetaEdges` is the union of domains near interval endpoints.
`AnisoLaw` states anisotropic domination with scale χ + Ψ.
`edges_of_sequences` obtains a common bound on the union from bounds for every edge sequence.
-/

open MeasureTheory Filter Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- Spectral parameters with bounded real part and positive height up to τ⁻¹,
separated from the support by `n^(-2/3 + τ)` and from the specified atoms by τA. -/
def ThetaRig (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (atoms : ℕ → Finset ℝ) (τ τA : ℝ) (n : ℕ) : Set ℂ :=
  {z | |z.re| ≤ τ⁻¹ ∧ 0 < z.im ∧ z.im ≤ τ⁻¹ ∧
    (n : ℝ) ^ (-(2 / 3 : ℝ) + τ) ≤ Metric.infDist z.re (detLaw (B n) (A n)).support ∧
    ∀ γ ∈ atoms n, τA ≤ |z.re - γ|}

/-- `⋃_e Θ^edge_e(τ, τ', n)`, over all ends `e` of the components. -/
def ThetaEdges {ι : ℕ → Type v} (l u : ∀ n, ι n → ℝ) (atoms : ℕ → Finset ℝ) (τ τA τ' : ℝ) (n : ℕ) :
    Set ℂ :=
  {z | ∃ e : Bool × ι n, z ∈ ThetaEdgeN τ τA τ' (fun n => (atoms n : Set ℝ))
    (fun _ => endPt (l n) (u n) e) n}

/-- The anisotropic law `J - Π = O_≺(χ + Ψ)` for `Z` on `S`: the second part of `OrigLaw`. -/
def AnisoLaw {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (S : ℕ → Set ℂ) : Prop :=
  ODomMat μ (fun n (u : DomLab 1 S n) ω => Jmat (B n) (A n) u.1 (Z n ω) -
      Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
    (fun n u _ => χ n + PsiT (fun n (u : DomLab 1 S n) => u.1)
      (fun n u => (mdet (B n) (A n) u.1).im) n u)

section Main
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ τA τe : ℝ} {atoms : ℕ → Finset ℝ} {ι : ℕ → Type v}
  {l u : ∀ n, ι n → ℝ}

/-- The failure event of the anisotropic law at `z`, `x`, `y`, with the factor `n^ε`. -/
def badAniso (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (ε : ℝ) (n : ℕ) (z : ℂ)
    (x y : Ix p n → ℝ) : Set (Ω n) :=
  {ω | (n : ℝ) ^ ε * ((χ n + psiPt (B n) (A n) z) * (√(∑ a, x a ^ 2) * √(∑ a, y a ^ 2))) <
    ‖rv x ⬝ᵥ (JmPi (B n) (A n) z (Z n ω) *ᵥ rv y)‖}

/-- `AnisoLaw`, written out. -/
theorem anisoLaw_iff {S : ℕ → Set ℂ} : AnisoLaw μ p B A Z χ S ↔
    ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, 1 ≤ n → ∀ z ∈ S n, ∀ x y : Ix p n → ℝ,
      (μ n).real (badAniso B A Z χ ε n z x y) ≤ (n : ℝ) ^ (-D) :=
  forall₄_congr fun _ _ _ _ => eventually_congr (Eventually.of_forall fun _ =>
    ⟨fun h hn z hz x y => h (⟨z, hn, hz⟩, x, y), fun h v => h v.1.2.1 v.1.1 v.1.2.2 v.2.1 v.2.2⟩)

theorem AnisoLaw.mono {S S' : ℕ → Set ℂ} (h : AnisoLaw μ p B A Z χ S) (hS : ∀ n, S' n ⊆ S n) :
    AnisoLaw μ p B A Z χ S' := by
  rw [anisoLaw_iff] at h ⊢
  intro ε hε D hD
  filter_upwards [h ε hε D hD] with n hn h1 z hz
  exact hn h1 z (hS n hz)

/-- If the anisotropic law holds for every sequence of interval endpoints, then
it holds uniformly over the union of their edge domains. -/
theorem edges_of_sequences [∀ n, Nonempty (ι n)]
    (h : ∀ e : ∀ n, Bool × ι n, AnisoLaw μ p B A Z χ (ThetaEdgeN τ τA τe
      (fun n => (atoms n : Set ℝ)) (fun n => endPt (l n) (u n) (e n)))) :
    AnisoLaw μ p B A Z χ (ThetaEdges l u atoms τ τA τe) := by
  rw [anisoLaw_iff]
  intro ε hε D hD
  -- `Bad n e`: the bound fails somewhere near the edge `e`
  let Bad : ∀ n, Bool × ι n → Prop := fun n e => ∃ z ∈ ThetaEdgeN τ τA τe
    (fun n => (atoms n : Set ℝ)) (fun _ => endPt (l n) (u n) e) n, ∃ x y : Ix p n → ℝ,
      ¬ (μ n).real (badAniso B A Z χ ε n z x y) ≤ (n : ℝ) ^ (-D)
  have hc : ∀ n, ∃ e : Bool × ι n, (∃ e', Bad n e') → Bad n e := fun n => by
    by_cases hb : ∃ e', Bad n e'
    · obtain ⟨e, he⟩ := hb
      exact ⟨e, fun _ => he⟩
    · exact ⟨(true, Classical.arbitrary _), fun h => absurd h hb⟩
  choose e he using hc
  filter_upwards [anisoLaw_iff.mp (h e) ε hε D hD] with n hn h1 z hz x y
  by_contra hbad
  obtain ⟨e', hz'⟩ := hz
  obtain ⟨z₁, hz₁, x₁, y₁, h₁⟩ := he n ⟨e', z, hz', x, y, hbad⟩
  exact h₁ (hn h1 z₁ hz₁ x₁ y₁)

/-- For large n, separation by `n^(-2/3 + τ)` with `0 < τ ≤ 4/9` gives the stated lower
bounds on the clipped distance, transition height, and half-distance. -/
theorem rig_cutoffs {τ τ' : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 4 / 9) (h' : 0 < τ') :
    ∀ᶠ n : ℕ in atTop, ∀ κ : ℝ, (n : ℝ) ^ (-(2 / 3 : ℝ) + τ) ≤ κ →
      (n : ℝ) ^ (-(2 / 3 : ℝ) + τ) ≤ min κ τ' ∧ 1 ≤ n * √(min κ τ') ^ 3 ∧
      (n : ℝ) ^ (-1 + τ) ≤ √(√(min κ τ') / n) ∧ (n : ℝ) ^ (-1 + τ) ≤ min κ τ' / 2 := by
  filter_upwards [eventually_one_le_natCast,
    eventually_le_rpow τ'⁻¹ (by linarith : 0 < 2 / 3 - τ),
    eventually_le_rpow 2 (by norm_num : (0 : ℝ) < 1 / 3)] with n hn h1 h2 κ hκ
  have hn0 : (0 : ℝ) < n := by linarith
  have hk : (n : ℝ) ^ (-(2 / 3 : ℝ) + τ) ≤ min κ τ' := by
    refine le_min hκ ?_
    rw [show -(2 / 3 : ℝ) + τ = -(2 / 3 - τ) by ring, Real.rpow_neg hn0.le]
    exact inv_le_of_inv_le₀ h' h1
  have hr : (n : ℝ) ^ (-(1 / 3 : ℝ) + τ / 2) ≤ √(min κ τ') := by
    refine Real.le_sqrt_of_sq_le (le_trans (le_of_eq ?_) hk)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring
  refine ⟨hk, ?_, ?_, ?_⟩
  · calc (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 * τ) := Real.one_le_rpow hn (by positivity)
      _ = n * ((n : ℝ) ^ (-(1 / 3 : ℝ) + τ / 2)) ^ 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0]
          congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  · refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ hn0]
    refine le_trans ?_ hr
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    nth_rewrite 2 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    push_cast
    linarith
  · rw [le_div_iff₀ two_pos]
    refine le_trans ?_ hk
    calc _ ≤ (n : ℝ) ^ (-1 + τ) * (n : ℝ) ^ (1 / 3 : ℝ) := by gcongr
      _ = _ := by rw [← Real.rpow_add hn0]; congr 1; ring

/-- If x is within `N^(-2/3 + τ/2)` of S and E is at least `N^(-2/3 + τ)` from S, then
`|x - E|` is at least half the distance of E to S under the stated size condition. -/
theorem rig_gap {S : Set ℝ} {N τ E x : ℝ} (hN : 0 < N) (h2 : 2 ≤ N ^ (τ / 2))
    (hE : N ^ (-(2 / 3 : ℝ) + τ) ≤ Metric.infDist E S)
    (hx : Metric.infDist x S < N ^ (-(2 / 3 : ℝ) + τ / 2)) : Metric.infDist E S / 2 ≤ |x - E| := by
  have h1 := Metric.infDist_le_infDist_add_dist (s := S) (x := E) (y := x)
  rw [dist_comm, Real.dist_eq] at h1
  have h3 : 2 * N ^ (-(2 / 3 : ℝ) + τ / 2) ≤ N ^ (-(2 / 3 : ℝ) + τ) := by
    calc _ ≤ N ^ (τ / 2) * N ^ (-(2 / 3 : ℝ) + τ / 2) := by gcongr
      _ = _ := by rw [← Real.rpow_add hN]; congr 1; ring
  linarith

end Main

end AnisotropicLocalLaws
