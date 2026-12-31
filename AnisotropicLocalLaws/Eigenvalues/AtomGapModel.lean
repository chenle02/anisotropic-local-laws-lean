import AnisotropicLocalLaws.Dyson.SupportDecomposition
import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic

/-! # Atom gaps for a regular deterministic law

`atom_gap_detLaw` isolates every deterministic atom both in the limiting support
and in the spectrum of B when all component endpoints are regular.
It also bounds nonzero eigenvalues of A away from zero and gives lower bounds
for the excess of the eigenspace dimension of B over the rank of A.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n] [Nonempty p]
  [Nonempty n] {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ γ : ℝ}

/-- For symmetric A and B with the stated norm and aspect ratio bounds and regular endpoints,
an atom γ is isolated in the deterministic support and in the spectrum of B at scale edgeTau.
Nonzero eigenvalues of A are bounded away from zero, and the excess multiplicity
`kerDim B γ - rank A` has the displayed lower bounds. -/
theorem atom_gap_detLaw (hB : Bᵀ = B) (hA : Aᵀ = A) (h0 : 0 < τ₀) (h01 : τ₀ ≤ 1) (hτ : 0 < τ)
    (hτ1 : τ ≤ 1) (hAlow : τ₀ ≤ ‖cx A‖) (hAn : ‖cx A‖ ≤ τ₀⁻¹) (hBn : ‖cx B‖ ≤ τ₀⁻¹)
    (hy1 : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n)
    (hy2 : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹)
    (hR : ∀ e : Bool × Fin (detN B A),
      ∃ he, IsRegularEdge B A τ (endPt (detL B A) (detR B A) e) he)
    (hγ : γ ∈ detAtoms B A) :
    (detLaw B A).support ∩ Ioo (γ - edgeTau τ₀ τ) (γ + edgeTau τ₀ τ) = {γ} ∧
      spectrum ℝ B ∩ Ioo (γ - edgeTau τ₀ τ) (γ + edgeTau τ₀ τ) = {γ} ∧
      (∀ a ∈ spectrum ℝ A, a ≠ 0 →
        edgeTau τ₀ τ / (2 * ((Fintype.card p : ℝ) / Fintype.card n)) ≤ |a|) ∧
      edgeTau τ₀ τ ^ 2 / ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) *
          Fintype.card n ≤ (kerDim B γ : ℝ) - A.rank ∧
      τ₀ ^ 3 * edgeTau τ₀ τ ^ 2 * Fintype.card n ≤
        edgeTau τ₀ τ ^ 2 / ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) *
          Fintype.card n := by
  have H : AtomInput hA B (edgeTau τ₀ τ) (detAtoms B A) (detL B A) (detR B A) :=
    atomInput_detLaw hB hA fun e => by
      obtain ⟨he, h⟩ := hR e
      exact ⟨he, ⟨hB, hA, h0, h01, hτ, hτ1, by rw [← norm_cx]; exact hAn,
        by rw [← norm_cx]; exact hBn, hy1, hy2, h⟩⟩
  have hτs := edgeTau_pos h0 hτ
  have hA0 : 0 < ‖cx A‖ := h0.trans_le hAlow
  obtain ⟨gb, gc, -, hr1⟩ := H.gaps hτs h0 hAn hA0 hy2 hγ
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hy0 : 0 < (Fintype.card p : ℝ) / Fintype.card n := h0.trans_le hy1
  have hAne : ∃ i, eigList hA i ≠ 0 := by
    have h1 := eigList_card hA
    have h2 : 0 < (Finset.univ.filter fun i => eigList hA i ≠ 0).card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp h2
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  have hS := H.supp
  obtain ⟨ga1, ga2⟩ := hS.gap_a hy0 hτs H.sep hAne hγ
  obtain ⟨ν, hν, hνS, hνm, hrep⟩ := H.rep
  have hbv : ∀ x, OffSupp (detAtoms B A) (detL B A) (detR B A) x →
      x - (Fintype.card n : ℝ)⁻¹ * A.trace + stj ν x =
        x - phiA (eigList hA) (Fintype.card n)
          ((Fintype.card p : ℝ) / Fintype.card n * stj (detLaw B A) x) := fun x hx => by
    rw [hrep x hx]; ring
  have gd := (atom_gap_d (eigList hA) (Fintype.card n) (c := (Fintype.card n : ℝ)⁻¹ * A.trace)
    hy0 hτs hS.carried hS.atom_pos hS.comp_atom H.sep hS.gapA hAne hγ ν
    (fun x => x - (Fintype.card n : ℝ)⁻¹ * A.trace + stj ν x) hνS (fun _ _ => rfl) hbv
    (eigList_card hA) hn (H.atom_multiplicity hγ).2 hνm (eigList_abs_le hA) h0 hy2 hAn).1
  refine ⟨?_, ?_, gc, gd, ?_⟩
  · ext t
    constructor
    · rintro ⟨ht, h1, h2⟩
      have habs : |t - γ| < edgeTau τ₀ τ := abs_lt.mpr ⟨by linarith, by linarith⟩
      rw [hS.supp_eq] at ht
      rw [mem_singleton_iff]
      rcases ht with ht | ht
      · by_contra hne
        exact absurd (ga1 t (Finset.mem_coe.mp ht) hne) (not_le.mpr habs)
      · obtain ⟨k, hk⟩ := mem_iUnion.mp ht
        exact absurd (ga2 k t hk) (not_lt.mpr habs.le)
    · intro ht
      rw [mem_singleton_iff] at ht
      rw [ht]
      refine ⟨?_, by linarith, by linarith⟩
      rw [hS.supp_eq]
      exact Or.inl (Finset.mem_coe.mpr hγ)
  · ext b
    constructor
    · rintro ⟨hb, hI⟩
      exact gb b hb hI
    · intro hb
      rw [mem_singleton_iff] at hb
      rw [hb]
      exact ⟨atom_mem_spectrum hB hA ((mem_detAtoms hB hA).mp hγ), by linarith, by linarith⟩
  · have hD : 0 < (Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2 := by positivity
    have hyA : (Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2 ≤ (τ₀ ^ 3)⁻¹ := by
      calc (Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2 ≤ τ₀⁻¹ * τ₀⁻¹ ^ 2 :=
            mul_le_mul hy2 (pow_le_pow_left₀ (norm_nonneg _) hAn 2) (sq_nonneg _)
              (inv_nonneg.mpr h0.le)
        _ = (τ₀ ^ 3)⁻¹ := by rw [← inv_pow]; ring
    have h3 : τ₀ ^ 3 * ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hyA (pow_pos h0 3).le
      rwa [mul_inv_cancel₀ (pow_pos h0 3).ne'] at this
    have h4 : τ₀ ^ 3 * edgeTau τ₀ τ ^ 2 ≤
        edgeTau τ₀ τ ^ 2 / ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) := by
      rw [le_div_iff₀ hD]
      calc τ₀ ^ 3 * edgeTau τ₀ τ ^ 2 * ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2) =
            edgeTau τ₀ τ ^ 2 *
              (τ₀ ^ 3 * ((Fintype.card p : ℝ) / Fintype.card n * ‖cx A‖ ^ 2)) := by ring
        _ ≤ edgeTau τ₀ τ ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
        _ = edgeTau τ₀ τ ^ 2 := mul_one _
    exact mul_le_mul_of_nonneg_right h4 hn.le

end Matrix

end AnisotropicLocalLaws
