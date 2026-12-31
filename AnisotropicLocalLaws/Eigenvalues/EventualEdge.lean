import AnisotropicLocalLaws.Eigenvalues.EventualRigidity

/-! # Averaged local law at an eventually regular edge

`eventual_edgeLaw_of_regular` gives an averaged local law near a sequence of edges
that satisfy the deterministic regularity bounds from a fixed size onward.
The model sequence satisfies the standing assumptions at every size.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

/-- The standing assumptions and regular edge data for `n ≥ N` give the averaged local law
`|m_n - m| ≺ (nη)⁻¹` on the edge window of width `edgeWid τ₀ τ`. -/
theorem eventual_edgeLaw_of_regular {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
    {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {e : ℕ → ℝ} {N : ℕ} (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hτ : 0 < τ)
    (hτ1 : τ < 1) (hN : 1 ≤ N) (he : ∀ n, N ≤ n → ∃ h, EdgeData (B n) (A n) τ₀ τ (e n) h) :
    EdgeLaw μ Z B A e τ (edgeWid τ₀ τ) := by
  intro ε hε hετ
  have h0 := H.tau_pos
  set s := edgeSm τ₀ τ with hs
  have s0 : 0 < s := edgeSm_pos h0 hτ
  have s1 : s ≤ τ := min_le_left _ _
  have s2 : edgeAbs τ₀ τ ≤ s⁻¹ := by
    rw [le_inv_comm₀ (edgeAbs_pos h0 hτ) s0]; exact min_le_right _ _
  have hw : edgeWid τ₀ τ ≤ edgeTau τ₀ s := min_le_right _ _
  have hw1 : edgeWid τ₀ τ ≤ 1 :=
    (min_le_left _ _).trans ((edgeTau_le h0 hτ hτ1.le).trans hτ1.le)
  have h1 : ∀ n, ∃ x, N ≤ n → EdgeData (B n) (A n) τ₀ τ (e n) x := fun n => by
    by_cases hn : N ≤ n
    · obtain ⟨x, hx⟩ := he n hn
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hn⟩
  choose x hx using h1
  have hδ : 0 < min ε s := lt_min hε s0
  have L := strip_average (τA := 1) (Atoms := fun _ => ∅) H hδ (min_le_right ε s)
    (s1.trans_lt hτ1) hw hN fun n hn _ => (hx n hn).regular.mono_tau s1
  intro ε' hε' D hD
  filter_upwards [L ε' hε' D hD, eventually_ge_atTop N] with n hL hn z
  obtain ⟨z, z1, z2, z3, z4⟩ := z
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hN.trans hn
  have a1 : |z.re - e n| ≤ edgeWid τ₀ τ := abs_le.mpr ⟨by linarith, by linarith⟩
  have a2 : |z.re| ≤ s⁻¹ := by
    have h2 := (hx n hn).abs_edge_le
    have h3 : |z.re| ≤ |z.re - e n| + |e n| := by
      have := abs_add_le (z.re - e n) (e n); rwa [sub_add_cancel] at this
    unfold edgeAbs at s2
    linarith
  have a3 : (n : ℝ) ^ (-1 + min ε s) ≤ z.im :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [min_le_left ε s])).trans z3
  have a4 : z.im ≤ (min ε s)⁻¹ :=
    z4.trans ((one_le_inv₀ hδ).mpr ((min_le_right _ _).trans (s1.trans hτ1.le)))
  have a0 : 0 < z.im := (Real.rpow_pos_of_pos (by linarith) _).trans_le z3
  have a5 : |z.re| ≤ (min ε s)⁻¹ := a2.trans (inv_anti₀ hδ (min_le_right _ _))
  exact hL ⟨z, hn, ⟨a0, a5, a3, a4, fun a ha => ha.elim⟩, a2, a1⟩

end AnisotropicLocalLaws
