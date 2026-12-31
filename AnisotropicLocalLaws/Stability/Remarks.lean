import AnisotropicLocalLaws.Eigenvalues.OutsideLocation
import AnisotropicLocalLaws.Stability.Bulk
import AnisotropicLocalLaws.Stability.EdgeCase
import AnisotropicLocalLaws.Stability.Exterior

/-! # Stability weights and iteration

`GStableAt.mono` increases the stability constant, and `GStableAt.im_bound` replaces g by Im m.
`gStableAt_of_step` obtains segment stability by iterating a local implication.
`outside_location_gStable` supplies stable exterior and edge subdomains covering energies
outside the limiting support, with a lower bound for the stability weight.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

section Det
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ}

/-- Stability with a nonnegative weight remains valid with any larger constant. -/
theorem GStableAt.mono {τ : ℝ} {S : ℕ → Set ℂ} {N : ℕ} {g : ℂ → ℝ} {C0 C1 : ℝ}
    (h : GStableAt B A τ S N g C0) (hC : C0 ≤ C1) (hg : ∀ z ∈ S N, 0 ≤ g z) :
    GStableAt B A τ S N g C1 := by
  intro u hu δ hδ z hz hres
  have hδ0 : 0 ≤ δ z := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans (hδ.1 z hz).1
  exact (h u hu δ hδ z hz hres).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC hδ0) (add_nonneg (hg z hz) (Real.sqrt_nonneg _)))

/-- If `Im m ≤ Cg g`, `Cg ≥ 1`, and g and the stability constant are nonnegative,
then stability with weight g and constant C₀ gives weight Im m and constant `C₀Cg`. -/
theorem GStableAt.im_bound [Nonempty p] [Nonempty n] {τ : ℝ} {S : ℕ → Set ℂ} {N : ℕ}
    {g : ℂ → ℝ} {C0 Cg : ℝ} (hB : Bᵀ = B) (hA : Aᵀ = A) (h : GStableAt B A τ S N g C0)
    (hC0 : 0 ≤ C0) (hCg : 1 ≤ Cg) (hN : 1 ≤ N) (hpos : ∀ z ∈ S N, 0 < z.im)
    (hg : ∀ z ∈ S N, 0 ≤ g z) (him : ∀ z ∈ S N, (mdet B A z).im ≤ Cg * g z) :
    GStableAt B A τ S N (fun z => (mdet B A z).im) (C0 * Cg) := by
  intro u hu δ hδ z hz hres
  have h1 := h u hu δ hδ z hz hres
  have hδ0 : 0 < δ z :=
    (Real.rpow_pos_of_pos (by exact_mod_cast hN) _).trans_le (hδ.1 z hz).1
  have hs : 0 < √(δ z) := Real.sqrt_pos.mpr hδ0
  have hm : 0 < (mdet B A z).im := (mdet_spec hB hA (hpos z hz)).1
  have hgz := hg z hz
  have hCg0 : 0 < Cg := lt_of_lt_of_le one_pos hCg
  have hle : (mdet B A z).im + √(δ z) ≤ Cg * (g z + √(δ z)) := by
    linarith [him z hz, mul_le_mul_of_nonneg_right hCg hs.le]
  refine h1.trans ?_
  change C0 * δ z / (g z + √(δ z)) ≤ C0 * Cg * δ z / ((mdet B A z).im + √(δ z))
  have e : C0 * δ z / (g z + √(δ z)) = C0 * Cg * δ z / (Cg * (g z + √(δ z))) := by
    have h2 : g z + √(δ z) ≠ 0 := by positivity
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

/-! ### The one-step form -/

/-- The next point of the grid `N⁻⁵ℕ` strictly above `z`, on the same vertical line. -/
noncomputable def nextPt (N : ℕ) (z : ℂ) : ℂ := ⟨z.re, nextIm (mesh N) z.im⟩

/-- On the grid of heights, the next grid point above the `(j+1)`-th point is the `j`-th. -/
theorem nextIm_gridIm {h T η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hT : 0 ≤ T) {j : ℕ}
    (hj : j < gridJ h T η) : nextIm h (gridIm h T η (j + 1)) = gridIm h T η j := by
  rw [(gridIm_of_lt hh hη hT hj).1]
  by_cases h1 : j + 1 < gridJ h T η
  · rw [(gridIm_of_lt hh hη hT h1).1, nextIm, mul_div_cancel_right₀ _ hh.ne', Nat.floor_natCast]
    unfold gridJ at h1
    congr 2
    omega
  · have e : gridIm h T η (j + 1) = η := by
      unfold gridIm
      exact ite_eq_right h1
    rw [e, nextIm]
    unfold gridJ at hj h1
    congr 2
    omega

theorem nextPt_segPt {τ : ℝ} {N : ℕ} {z : ℂ} (hN : 1 ≤ N) (hτ : 0 ≤ τ) (hz0 : 0 ≤ z.im) {j : ℕ}
    (hj : j < segJ τ N z) : nextPt N (segPt τ N z (j + 1)) = segPt τ N z j :=
  Complex.ext rfl (nextIm_gridIm (mesh_pos hN) hz0 (inv_nonneg.mpr hτ) hj)

/-- The one-step stability property of Knowles-Yin (2017): for every admissible Stieltjes transform
and error, a residual bound at z and, below height one, the stability bound at the next
higher grid point imply the stability bound at z. -/
def GStepAt (B : Matrix p p ℝ) (A : Matrix n n ℝ) (S : ℕ → Set ℂ) (N : ℕ) (g : ℂ → ℝ)
    (C0 : ℝ) : Prop :=
  ∀ u : ℂ → ℂ, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u →
    ∀ δ : ℂ → ℝ, AdmOn (S N) N δ → ∀ z ∈ S N, ResidLe B A (u z) z (δ z) →
      (z.im < 1 → ‖u (nextPt N z) - mdet B A (nextPt N z)‖ ≤
        C0 * δ (nextPt N z) / (g (nextPt N z) + √(δ (nextPt N z)))) →
      ‖u z - mdet B A z‖ ≤ C0 * δ z / (g z + √(δ z))

/-- On a vertical domain with a grid reaching height one, one-step stability implies
segment stability with the same weight and constant. -/
theorem gStableAt_of_step {τ : ℝ} {S : ℕ → Set ℂ} {N : ℕ} {g : ℂ → ℝ} {C0 : ℝ} (hN : 1 ≤ N)
    (hτ : 0 < τ) (hNtop : 1 + mesh N ≤ τ⁻¹) (D : SegDomAt τ S N) (h : GStepAt B A S N g C0) :
    GStableAt B A τ S N g C0 := by
  intro u hu δ hδ z hz hres
  have hzim := D.im_pos hN hz
  have key : ∀ j, j ≤ segJ τ N z → ‖u (segPt τ N z j) - mdet B A (segPt τ N z j)‖ ≤
      C0 * δ (segPt τ N z j) / (g (segPt τ N z j) + √(δ (segPt τ N z j))) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact h u hu δ hδ _ (segPt_mem D hN hz 0) (hres _ (segPt_mem_seg D hN hz 0))
        (fun hlt => absurd (segPt_top hN hNtop hzim.le) (not_le.mpr hlt))
    | succ j ih =>
      intro hj
      refine h u hu δ hδ _ (segPt_mem D hN hz (j + 1)) (hres _ (segPt_mem_seg D hN hz (j + 1)))
        (fun _ => ?_)
      rw [nextPt_segPt hN hτ.le hzim.le (Nat.lt_of_succ_le hj)]
      exact ih (by omega)
  have hfin := key (segJ τ N z) le_rfl
  rwa [segPt_last] at hfin

end Det



/-! ### Covering energies outside the support -/

/-- The exterior and edge subdomains satisfy SegDomAt for every nonnegative cutoff exponent. -/
theorem segDomAt_subDom {F : Measure ℝ} {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}
    {τ τ' τA ε : ℝ} {n : ℕ} (hn : 1 ≤ n) (hε : 0 ≤ ε) (c : Option (Bool × ι)) :
    SegDomAt τ (fun m => subDom F atoms l u τ τ' τA ε m c) n := by
  have hsub : ∀ z, z ∈ subDom F atoms l u τ τ' τA ε n c → z ∈ allEps atoms τ τA ε n :=
    fun z hz => subDom_subset hz
  refine ⟨fun z hz => ?_, fun z hz => (hsub z hz).2.2.2.2, fun z hz => (hsub z hz).2.1,
    fun z hz η' h1 h2 => ?_⟩
  · refine le_trans ?_ (hsub z hz).2.2.2.1
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)
  · have ha := hsub z hz
    have hall : (⟨z.re, η'⟩ : ℂ) ∈ allEps atoms τ τA ε n :=
      ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1.trans h1, h2⟩
    cases c with
    | none => exact ⟨hall, hz.2⟩
    | some e => exact ⟨hall, hz.2⟩

/-- Fixed regularity, aspect ratio and atom separation parameters give common stability
constants on the exterior and edge subdomains. Every spectral point outside the support
belongs to one of them, with weight at least the square root of its capped support distance. -/
theorem outside_location_gStable {τ τ₀ τA : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (h0 : 0 < τ₀)
    (h01 : τ₀ ≤ 1) (hτA : 0 < τA) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n →
      ∀ (p : ℕ) (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
        (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ), RegularModel B A τ₀ τ atoms l u →
        ∀ ε : ℝ, 0 ≤ ε →
          (∀ c : Option (Bool × ι), GStableAt B A τ
            (fun m => subDom (detLaw B A) atoms l u τ (tauP τ₀ τ τA) τA ε m c) n
            (subG l u c) C0) ∧
          ∀ z ∈ allEps atoms τ τA ε n, z.re ∉ (detLaw B A).support →
            ∃ c : Option (Bool × ι),
              z ∈ subDom (detLaw B A) atoms l u τ (tauP τ₀ τ τA) τA ε n c ∧
                √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u c z := by
  obtain ⟨C1, hC1, n1, h1⟩ := stability_edge hτ hτ1 h0 h01
  have hτ' := tauP_pos h0 hτ hτA
  have hτ'1 : tauP τ₀ τ τA < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (edgeTau_le h0 hτ hτ1.le)) hτ1
  obtain ⟨C2, hC2, n2, h2⟩ := stability_out hτ hτ1 h0 h01 hτ' hτ'1
  refine ⟨max C1 C2, hC1.trans (le_max_left _ _), max (max n1 n2) 1, ?_⟩
  intro n hn p B A atoms ι l u H ε hε
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hnn1 : n1 ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnn2 : n2 ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hp1 : τ₀ * n ≤ p := (le_div_iff₀ hnpos).mp H.aspect_low
  refine ⟨fun c => ?_, fun z hz hE => outside_tag H hτA hz hE⟩
  have D := segDomAt_subDom (F := detLaw B A) (atoms := atoms) (l := l) (u := u) (τ := τ)
    (τ' := tauP τ₀ τ τA) (τA := τA) hn1 hε c
  cases c with
  | none =>
    have hd : ∀ w ∈ subDom (detLaw B A) atoms l u τ (tauP τ₀ τ τA) τA ε n none,
        ∀ x ∈ (detLaw B A).support, tauP τ₀ τ τA ≤ |w.re - x| := by
      intro w hw x hx
      have h3 : tauP τ₀ τ τA ≤ Metric.infDist w.re (detLaw B A).support := hw.2
      have h4 := Metric.infDist_le_dist_of_mem (x := w.re) hx
      rw [Real.dist_eq] at h4
      exact h3.trans h4
    exact (h2 n hnn2 p B A H.symm_B H.symm_A H.norm_A H.norm_B hp1 H.p_le _ D hd).mono
      (le_max_right _ _) (fun _ _ => zero_le_one)
  | some e =>
    obtain ⟨he, hR⟩ := H.regular e
    exact (h1 n hnn1 p B A H.symm_B H.symm_A H.norm_A H.norm_B hp1 H.p_le (endPt l u e) he
      (tauP τ₀ τ τA) hR hτ' (min_le_right _ _) _ D (fun w hw => hw.2)).mono
      (le_max_left _ _) (fun _ _ => Real.sqrt_nonneg _)

end AnisotropicLocalLaws
