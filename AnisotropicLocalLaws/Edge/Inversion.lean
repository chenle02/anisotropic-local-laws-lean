import AnisotropicLocalLaws.Edge.AnalyticCore
import AnisotropicLocalLaws.Edge.Derivatives

/-! # Quadratic inversion near a regular edge

`EdgeData` collects symmetry, norm, aspect ratio, and regular edge assumptions.
`EdgeData.chart` constructs a quadratic coordinate around the critical parameter.
`EdgeData.step3` identifies the deterministic branch through its upper half-plane square root.
-/


open Metric Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology ComplexConjugate

namespace AnisotropicLocalLaws

open EdgeBranch (pC)

/-- The Cauchy derivative constant evaluated at the edge bounds and neighborhood radius. -/
noncomputable def edgeKc (τ₀ τ : ℝ) : ℝ := edgeKgen (edgeK0 τ₀ τ) (edgeR1 τ₀ τ)

/-- `r_* = min(r₁/4, τ/(2K))`. -/
noncomputable def edgeRc (τ₀ τ : ℝ) : ℝ := edgeRs (edgeK0 τ₀ τ) (edgeR1 τ₀ τ) τ

/-- `τ_* = τ r_*²/16`. -/
noncomputable def edgeTau (τ₀ τ : ℝ) : ℝ := τ * edgeRc τ₀ τ ^ 2 / 16

section
variable {τ₀ τ : ℝ}

theorem edgeKc_pos (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeKc τ₀ τ :=
  edgeK_pos (edgeK0_pos h0 h) (edgeR1_pos h0 h)

theorem edgeRc_pos (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeRc τ₀ τ :=
  edgeRs_pos (edgeK0_pos h0 h) (edgeR1_pos h0 h) h

theorem edgeRc_lt (h0 : 0 < τ₀) (h : 0 < τ) : edgeRc τ₀ τ < edgeR1 τ₀ τ := by
  have h1 : edgeRc τ₀ τ ≤ edgeR1 τ₀ τ / 4 := min_le_left _ _
  linarith [edgeR1_pos h0 h]

theorem edgeTau_pos (h0 : 0 < τ₀) (h : 0 < τ) : 0 < edgeTau τ₀ τ := by
  have := edgeRc_pos h0 h
  unfold edgeTau; positivity

/-- `τ_* ≤ τ`, when `τ ≤ 1`. -/
theorem edgeTau_le (h0 : 0 < τ₀) (h : 0 < τ) (h1 : τ ≤ 1) : edgeTau τ₀ τ ≤ τ := by
  have h2 := edgeRc_pos h0 h
  have h3 := edgeRc_lt h0 h
  have h4 : edgeR1 τ₀ τ ≤ τ / 2 := min_le_left _ _
  have h5 : edgeRc τ₀ τ ^ 2 ≤ 1 := pow_le_one₀ h2.le (by linarith)
  unfold edgeTau
  nlinarith

end

/-- Symmetric matrices with bounded norms and aspect ratio, together with a regular edge
and positive regularity parameters at most one. -/
structure EdgeData {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
    (B : Matrix p p ℝ) (A : Matrix n n ℝ) (τ₀ τ e he : ℝ) : Prop where
  symm_B : Bᵀ = B
  symm_A : Aᵀ = A
  tau0_pos : 0 < τ₀
  tau0_le : τ₀ ≤ 1
  tau_pos : 0 < τ
  tau_le : τ ≤ 1
  norm_A : ‖A‖ ≤ τ₀⁻¹
  norm_B : ‖B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ ≤ (Fintype.card p : ℝ) / Fintype.card n
  aspect_up : (Fintype.card p : ℝ) / Fintype.card n ≤ τ₀⁻¹
  regular : IsRegularEdge B A τ e he

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

theorem EdgeData.nonempty (H : EdgeData B A τ₀ τ e he) : Nonempty p ∧ Nonempty n := by
  have h : (0 : ℝ) < (Fintype.card p : ℝ) / Fintype.card n := H.tau0_pos.trans_le H.aspect_low
  constructor
  · by_contra hc
    rw [not_nonempty_iff] at hc
    simp at h
  · by_contra hc
    rw [not_nonempty_iff] at hc
    simp at h

theorem EdgeData.step1 (H : EdgeData B A τ₀ τ e he) :
    |he| ≤ 4 * τ₀⁻¹ ^ 2 ∧ ‖(1 + mtilde n B he • A)⁻¹‖ ≤ edgeL τ₀ τ :=
  haveI := H.nonempty.2
  edge_step1 H.symm_B H.symm_A H.tau0_pos H.tau0_le H.tau_pos H.tau_le H.norm_A H.norm_B
    H.aspect_up H.regular

theorem EdgeData.step2 (H : EdgeData B A τ₀ τ e he) {h : ℂ}
    (hh : h ∈ ball (he : ℂ) (edgeR1 τ₀ τ)) :
    IsUnit (cx B - h • (1 : Matrix p p ℂ)) ∧ ‖Mof B h 0‖ ≤ 2 / τ ∧
      ‖Rof A (mtC n B h)‖ ≤ 2 * edgeL τ₀ τ ∧ DifferentiableAt ℂ (zt B A) h ∧
      ‖zt B A h‖ ≤ edgeK0 τ₀ τ :=
  haveI := H.nonempty.2
  edge_step2 H.symm_B H.symm_A H.tau0_pos H.tau0_le H.tau_pos H.tau_le H.norm_A H.aspect_up
    H.regular H.step1.1 H.step1.2 hh

/-- The absolute curvature at the edge is at most `edgeKc τ₀ τ`. -/
theorem EdgeData.curv_le (H : EdgeData B A τ₀ τ e he) :
    |deriv (deriv (xtilde B A)) he| ≤ edgeKc τ₀ τ := by
  have hr := edgeR1_pos H.tau0_pos H.tau_pos
  have hd : DifferentiableOn ℂ (zt B A) (ball (he : ℂ) (edgeR1 τ₀ τ)) := fun h hh =>
    (H.step2 hh).2.2.2.1.differentiableWithinAt
  have hr1 : edgeR1 τ₀ τ ≤ 1 := (min_le_left _ _).trans (by linarith [H.tau_le])
  exact edge_second_le_K (edgeK0_pos H.tau0_pos H.tau_pos) hr hr1 hd
    (fun h hh => (H.step2 hh).2.2.2.2)
    (edge_derivs H.symm_B H.symm_A H.tau_pos H.regular hr hd).2.2

/-- A conjugation-preserving quadratic coordinate close to translation on the edge ball. -/
theorem EdgeData.chart (H : EdgeData B A τ₀ τ e he) :
    ∃ ψ : ℂ → ℂ, ψ he = 0 ∧
      (∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ),
        zt B A h = e + (deriv (deriv (xtilde B A)) he : ℝ) / 2 * ψ h ^ 2) ∧
      (∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ψ (conj h) = conj (ψ h)) ∧
      ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ∀ h' ∈ ball (he : ℂ) (edgeRc τ₀ τ),
        ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖ := by
  have hr := edgeR1_pos H.tau0_pos H.tau_pos
  have hd : DifferentiableOn ℂ (zt B A) (ball (he : ℂ) (edgeR1 τ₀ τ)) := fun h hh =>
    (H.step2 hh).2.2.2.1.differentiableWithinAt
  obtain ⟨d0, d1, d2⟩ := edge_derivs H.symm_B H.symm_A H.tau_pos H.regular hr hd
  exact edge_psi (edgeK0_pos H.tau0_pos H.tau_pos) hr H.tau_pos hd
    (fun h hh => (H.step2 hh).2.2.2.2) d0 d1 d2 H.regular.curv
    (fun h _ => (zt_conj H.symm_B H.symm_A h).2)

omit [DecidableEq n] in
/-- `Im m̃(h) = α Im h`, `α = n⁻¹ ∑ |b_j - h|⁻²`, for `Im h > 0`. -/
theorem im_mtC (hB : (cx B).IsHermitian) {h : ℂ} (hh : 0 < h.im) :
    (mtC n B h).im = ((Fintype.card n : ℝ)⁻¹ *
      ∑ j, 1 / ‖(hB.eigenvalues j : ℂ) - h‖ ^ 2) * h.im := by
  rw [mtC_eq_pC hB fun j h0 => ?_, Denominators.im_pC]
  have := congrArg Complex.im h0
  rw [Complex.sub_im, Complex.ofReal_im, Complex.zero_im] at this
  linarith

/-- An upper half-plane preimage of the edge map agrees with the deterministic branch. -/
theorem edge_identify [Nonempty p] [Nonempty n] (hBs : Bᵀ = B) (hAs : Aᵀ = A) {h w : ℂ}
    (hh : 0 < h.im) (hw : 0 < w.im) (hz : zt B A h = w) :
    mdet B A w = mtC n B h ∧ w - phi A (mdet B A w) = h := by
  have hB : (cx B).IsHermitian := real_symmetric_matrix_hermitian B hBs
  have hN : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hpos : 0 < (mtC n B h).im := by
    rw [im_mtC hB hh]
    refine mul_pos (mul_pos (inv_pos.mpr hN) (Finset.sum_pos (fun j _ => ?_)
      Finset.univ_nonempty)) hh
    have : 0 < ‖(hB.eigenvalues j : ℂ) - h‖ :=
      hh.trans_le (DysonExistence.im_le_norm_sub (v := hB.eigenvalues) j h)
    positivity
  have e1 : w - phi A (mtC n B h) = h := by rw [← hz, zt]; ring
  have hsol : SolvesDyson B A w (mtC n B h) := by
    refine ⟨hpos, ?_⟩
    rw [Mof_eq_sub, e1]
    rfl
  have e2 := (existsUnique_solvesDyson hBs hAs hw).unique (mdet_spec hBs hAs hw) hsol
  exact ⟨e2, by rw [e2, e1]⟩

/-- Near the edge, the deterministic branch lies in the chart ball and maps to the chosen
upper half-plane square root, with two-sided norm and imaginary-part bounds. -/
theorem EdgeData.step3 (H : EdgeData B A τ₀ τ e he) {ψ : ℂ → ℂ} (h0 : ψ he = 0)
    (hψ : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ),
        zt B A h = e + (deriv (deriv (xtilde B A)) he : ℝ) / 2 * ψ h ^ 2)
    (hψc : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ψ (conj h) = conj (ψ h))
    (hψL : ∀ h ∈ ball (he : ℂ) (edgeRc τ₀ τ), ∀ h' ∈ ball (he : ℂ) (edgeRc τ₀ τ),
        ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖) {w s : ℂ} (hw : 0 < w.im)
    (hwe : ‖w - e‖ < 2 * edgeTau τ₀ τ)
    (hs : s ^ 2 = 2 * (w - e) / (deriv (deriv (xtilde B A)) he : ℝ)) (hsi : 0 < s.im) :
    w - phi A (mdet B A w) ∈ ball (he : ℂ) (edgeRc τ₀ τ) ∧
      mdet B A w = mtC n B (w - phi A (mdet B A w)) ∧
      ψ (w - phi A (mdet B A w)) = s ∧
      2 / 3 * ‖s‖ ≤ ‖w - phi A (mdet B A w) - he‖ ∧ ‖w - phi A (mdet B A w) - he‖ ≤ 2 * ‖s‖ ∧
      2 / 3 * s.im ≤ (w - phi A (mdet B A w)).im ∧
      (w - phi A (mdet B A w)).im ≤ 2 * s.im := by
  obtain ⟨hp, hn⟩ := H.nonempty
  have hτ := H.tau_pos
  have hrp := edgeRc_pos H.tau0_pos hτ
  set a := deriv (deriv (xtilde B A)) he with ha
  have ha1 : τ ≤ |a| := H.regular.curv
  have ha0 : (a : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; rintro h; rw [h, abs_zero] at ha1; linarith
  have hsn : ‖s‖ < edgeRc τ₀ τ / 2 := by
    have h1 := congrArg norm hs
    rw [norm_pow, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs] at h1
    have h2 : ‖s‖ ^ 2 < (edgeRc τ₀ τ / 2) ^ 2 := by
      rw [h1, div_lt_iff₀ (by linarith)]
      unfold edgeTau at hwe
      nlinarith [mul_le_mul_of_nonneg_left ha1 (sq_nonneg (edgeRc τ₀ τ / 2))]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  obtain ⟨h, hh, e1, b1, b2, b3, b4⟩ := edge_psi_inverse h0 hψc hψL hsn hsi.le
  have hz : zt B A h = w := by
    rw [hψ h hh, e1, hs]; field_simp; ring
  obtain ⟨i1, i2⟩ := edge_identify H.symm_B H.symm_A (lt_of_lt_of_le (by linarith) b3) hw hz
  rw [i2]
  exact ⟨hh, i1, e1, b1, b2, b3, b4⟩

end Matrix

/-- Every `ζ` with `Im ζ ≠ 0` has a square root in the upper half plane. -/
theorem exists_sqrt_im_pos {ζ : ℂ} (hζ : ζ.im ≠ 0) : ∃ s : ℂ, s ^ 2 = ζ ∧ 0 < s.im := by
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = ζ := ⟨ζ ^ (2⁻¹ : ℂ), by
    have := Complex.cpow_nat_inv_pow ζ two_ne_zero
    rwa [Nat.cast_ofNat] at this⟩
  have hne : s.im ≠ 0 := fun h => hζ (by rw [← hs, pow_two, Complex.mul_im, h]; ring)
  rcases hne.lt_or_gt with h | h
  · exact ⟨-s, by rw [neg_sq, hs], by rw [Complex.neg_im]; linarith⟩
  · exact ⟨s, hs, h⟩

end AnisotropicLocalLaws
