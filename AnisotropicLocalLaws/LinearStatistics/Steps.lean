import AnisotropicLocalLaws.LinearStatistics.Deterministic
import AnisotropicLocalLaws.LinearStatistics.SupportBounds

/-! # Linear-statistics bounds on a simultaneous resolvent event

`LssGood` records spectral confinement and simultaneous averaged resolvent bounds.
`lssDiff` is the centered eigenvalue statistic.
`lss_step_away` bounds it for functions constant near atoms.
`lss_step_all` extends the bound to the whole smooth test-function class
using domination of deterministic atom masses by empirical masses.
-/

open MeasureTheory Filter Set Topology Metric
open scoped Matrix BigOperators

namespace AnisotropicLocalLaws

/-- The constant of the cutoff functions (absolute). -/
noncomputable def lssCut : ℝ := exists_lss_cutoff.choose

/-- The derivative bound `lssCut / s²` for a smooth cutoff at scale s. -/
noncomputable def lssD (s : ℝ) : ℝ := lssCut / s ^ 2

theorem one_le_lssD {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : 1 ≤ lssD s := by
  rw [lssD, one_le_div (by positivity)]
  exact (pow_le_one₀ h0.le h1).trans exists_lss_cutoff.choose_spec.1

/-- The constant `10 τ⁻¹ D (4 + ε⁻¹ + 2C)` for statistics constant near atoms. -/
noncomputable def lssC1 (τ₀ τ τA : ℝ) (c : ℝ → ℝ) (δ ε : ℝ) : ℝ :=
  10 * τ⁻¹ * lssD (δ / 4) * (4 + ε⁻¹ + 2 * lssCm τ₀ τ τA c)

/-- The atom neighborhood scale `min(δ, edgeTau τ₀ τ) / 3`. -/
noncomputable def lssT (τ₀ τ δ : ℝ) : ℝ := min δ (edgeTau τ₀ τ) / 3

/-- The constant for the full smooth test-function class. -/
noncomputable def lssC2 (τ₀ τ τA : ℝ) (c : ℝ → ℝ) (δ ε : ℝ) : ℝ :=
  5 * lssD (lssT τ₀ τ δ / 2) * lssC1 τ₀ τ τA c δ ε

open Classical in
/-- The eigenvalues `λ_1, …, λ_p` of a real symmetric matrix, with multiplicity (the order plays no
role); `0` if the matrix is not symmetric. -/
noncomputable def lssEig {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ :=
  if h : (cx M).IsHermitian then h.eigenvalues else 0

theorem lssEig_eq {p : ℕ} {M : Matrix (Fin p) (Fin p) ℝ} (h : (cx M).IsHermitian) :
    lssEig M = h.eigenvalues := by rw [lssEig, dite_eq_left h]

section Model
variable {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
  {τ₀ τ τA δ ε K : ℝ} {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ} {c : ℝ → ℝ}

/-- `∑_j f(λ_j) - p ∫ f dF`, the centered linear spectral statistic. -/
noncomputable def lssDiff (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ j, f (lssEig (B + Zᵀ * A * Z) j) - p * ∫ x, f x ∂(detLaw B A)

/-- Spectral confinement and simultaneous averaged error bounds for one matrix. -/
structure LssGood (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (atoms : Finset ℝ) (τ τA δ ε : ℝ) (Z : Matrix (Fin n) (Fin p) ℝ) : Prop where
  spec : ∀ j, lssEig (B + Zᵀ * A * Z) j ∈ thickening (δ / 2) (detLaw B A).support
  law : ∀ z : ℂ, (0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹ ∧
    ∀ a ∈ (atoms : Set ℝ), τA ≤ |z.re - a|) →
      ‖mn B A z Z - mdet B A z‖ ≤ (n : ℝ) ^ ε * ((n : ℝ) * z.im)⁻¹

theorem LssClass.nonneg [Nonempty (Fin p)] [Nonempty (Fin n)] {f : ℝ → ℝ} (hδ : 0 < δ)
    (hf : LssClass (detLaw B A).support δ K f) : 0 ≤ K := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (μ := detLaw B A) (IsProbabilityMeasure.ne_zero _)
  exact (abs_nonneg _).trans (hf.bound0 x (self_subset_thickening hδ _ hx))

/-- On the confinement and averaged error event, a function in the test class
that is constant near atoms has centered statistic at most `lssC1 * K * n^(2ε)`. -/
theorem lss_step_away (H : RegularModel B A τ₀ τ atoms l u)
    (hb : ∀ k, RegBulk B A (l k) (u k) τ c) (hτC : lssC0 τ₀ + 1 ≤ τ⁻¹) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hτA : 0 < τA) (hε : 0 < ε) {Z : Matrix (Fin n) (Fin p) ℝ}
    (hZ : LssGood B A atoms τ τA δ ε Z) {f : ℝ → ℝ} {c₀ : ℝ}
    (hf : LssClass (detLaw B A).support δ K f) (hc : |c₀| ≤ K)
    (hfc : ∀ x ∈ thickening δ (detLaw B A).support, x ∈ thickening τA (atoms : Set ℝ) → f x = c₀) :
    |lssDiff B A Z f| ≤ lssC1 τ₀ τ τA c δ ε * K * (n : ℝ) ^ (2 * ε) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast H.pos.2
  have hn0 : (0 : ℝ) < n := by linarith
  have hK : 0 ≤ K := hf.nonneg hδ
  have hH := physH_hermitian H.symm_B H.symm_A Z
  have hTi : 1 ≤ τ₀⁻¹ := (one_le_inv₀ H.tau0_pos).mpr H.tau0_le
  have hτ11 : 11 ≤ τ⁻¹ := by rw [lssC0] at hτC; nlinarith
  have hτ0 := H.tau_pos
  have hτi : 0 < τ⁻¹ := by linarith
  have hτ2 : τ ≤ 1 / 2 := by
    have := (le_inv_comm₀ (by norm_num) hτ0).mp hτ11
    exact this.trans (by norm_num)
  set N := thickening δ (detLaw B A).support with hN
  have hNI : N ⊆ Icc (-τ⁻¹) τ⁻¹ := fun x hx => by
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp hx
    rw [Real.dist_eq] at hd
    have h1 := abs_le.mp (lss_support_le H hy)
    have h2 := abs_lt.mp hd
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  obtain ⟨ψ, p1, p2, p3, p4, p5, p6⟩ := exists_lss_cutoff.choose_spec.2
    (thickening (δ / 2) (detLaw B A).support) (δ / 4) (by linarith) (by linarith)
  have hψs : tsupport ψ ⊆ N := p4.trans ((cthickening_thickening_subset (by linarith) _ _).trans
    (cthickening_subset_thickening' hδ (by linarith) _))
  have hD : 1 ≤ lssD (δ / 4) := one_le_lssD (by linarith) (by linarith)
  set η₀ : ℝ := (n : ℝ) ^ (-1 + τ) with hη
  have hη0 : 0 < η₀ := Real.rpow_pos_of_pos hn0 _
  have hη1 : η₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hdom : ∀ x ∈ N, x ∉ thickening τA (atoms : Set ℝ) → ∀ η ∈ Icc η₀ 2,
      0 < (⟨x, η⟩ : ℂ).im ∧ |(⟨x, η⟩ : ℂ).re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ (⟨x, η⟩ : ℂ).im ∧
        (⟨x, η⟩ : ℂ).im ≤ τ⁻¹ ∧ ∀ a ∈ (atoms : Set ℝ), τA ≤ |(⟨x, η⟩ : ℂ).re - a| := by
    intro x hx hxa η hη'
    refine ⟨hη0.trans_le hη'.1, abs_le.mpr (hNI hx), hη'.1, hη'.2.trans (by linarith),
      fun a ha => ?_⟩
    by_contra hcon
    exact hxa (mem_thickening_iff.mpr ⟨a, ha, by rw [Real.dist_eq]; exact not_le.mp hcon⟩)
  have hspec := hZ.spec
  rw [lssEig_eq hH] at hspec
  have key := lss_away_det H.symm_B H.symm_A Z hH (L := τ⁻¹) (D := lssD (δ / 4)) (η₀ := η₀)
    (a := (n : ℝ) ^ ε / n) (C := lssCm τ₀ τ τA c) (At := (atoms : Set ℝ)) hτi.le hNI hD p1 p2 p3 hδ
    hψs p5 p6 hspec hf hK hc hfc hη0 hη1 (by positivity) (lssCm_nonneg H)
    (fun x hx hxa η hη' => by
      refine (hZ.law _ (hdom x hx hxa η hη')).trans (le_of_eq ?_)
      change (n : ℝ) ^ ε * ((n : ℝ) * η)⁻¹ = _
      rw [mul_inv, div_div, div_eq_mul_inv, mul_inv])
    (fun x hx hxa => by
      obtain ⟨q1, q2, -, q4, q5⟩ := hdom x hx hxa η₀ ⟨le_rfl, by linarith⟩
      exact lss_im_mdet_le H hb hτA q2 q5 q1 q4)
  rw [Fintype.card_fin, Fintype.card_fin] at key
  set X := (n : ℝ) ^ ε with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hn1 hε.le
  have hX2 : (n : ℝ) ^ (2 * ε) = X * X := by rw [two_mul, Real.rpow_add hn0]
  have hlog : Real.log (1 / η₀) ≤ ε⁻¹ * X := by
    rw [one_div, Real.log_inv, hη, Real.log_rpow hn0]
    have h1 := Real.log_le_rpow_div hn0.le hε
    have h2 := Real.log_nonneg hn1
    have h3 : ε⁻¹ * X = (n : ℝ) ^ ε / ε := by rw [hX, inv_mul_eq_div]
    rw [h3]
    nlinarith
  have hη2 : (n : ℝ) * η₀ ^ 2 ≤ 1 := by
    have e : (n : ℝ) * η₀ ^ 2 = (n : ℝ) ^ (-1 + 2 * τ) := by
      rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      nth_rewrite 1 [← Real.rpow_one (n : ℝ)]
      rw [← Real.rpow_add hn0]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  have hCm := lssCm_nonneg H (τA := τA) (c := c)
  have main : (n : ℝ) * (X / n * (4 + Real.log (1 / η₀)) + 2 * lssCm τ₀ τ τA c * η₀ ^ 2) ≤
      (4 + ε⁻¹ + 2 * lssCm τ₀ τ τA c) * (X * X) := by
    have e : (n : ℝ) * (X / n * (4 + Real.log (1 / η₀)) + 2 * lssCm τ₀ τ τA c * η₀ ^ 2) =
        X * (4 + Real.log (1 / η₀)) + 2 * lssCm τ₀ τ τA c * (n * η₀ ^ 2) := by field_simp
    rw [e]
    have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
    have h1 : X * (4 + Real.log (1 / η₀)) ≤ X * ((4 + ε⁻¹) * X) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    have h2 : 2 * lssCm τ₀ τ τA c * (n * η₀ ^ 2) ≤ 2 * lssCm τ₀ τ τA c * (X * X) :=
      mul_le_mul_of_nonneg_left (hη2.trans (one_le_mul_of_one_le_of_one_le hX1 hX1)) (by linarith)
    linarith
  rw [lssDiff, lssEig_eq hH]
  set Δ := |∑ j, f (hH.eigenvalues j) - p * ∫ x, f x ∂(detLaw B A)| with hΔ
  have hπ : Δ ≤ Real.pi * Δ :=
    le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  refine (hπ.trans key).trans ?_
  rw [hX2, lssC1, mul_assoc _ (n : ℝ)]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans (le_of_eq ?_)
  ring

/-- On the confinement and averaged error event, every function in the test class
has centered statistic at most `lssC2 * K * n^(2ε)` under the stated atom and scale bounds. -/
theorem lss_step_all (H : RegularModel B A τ₀ τ atoms l u)
    (hb : ∀ k, RegBulk B A (l k) (u k) τ c) (hτC : lssC0 τ₀ + 1 ≤ τ⁻¹)
    (hpos : ∀ γ ∈ atoms, detLaw B A {γ} ≠ 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hτA : 0 < τA) (hτAt : τA ≤ lssT τ₀ τ δ) (hε : 0 < ε) {Z : Matrix (Fin n) (Fin p) ℝ}
    (hZ : LssGood B A atoms τ τA δ ε Z) {f : ℝ → ℝ}
    (hf : LssClass (detLaw B A).support δ K f) :
    |lssDiff B A Z f| ≤ lssC2 τ₀ τ τA c δ ε * K * (n : ℝ) ^ (2 * ε) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast H.pos.1
  have hK : 0 ≤ K := hf.nonneg hδ
  have hH := physH_hermitian H.symm_B H.symm_A Z
  set F := detLaw B A with hF
  set N := thickening δ F.support with hN
  have hNo : IsOpen N := isOpen_thickening
  set t := lssT τ₀ τ δ with ht
  have ht0 : 0 < t := hτA.trans_le hτAt
  have ht3 : 3 * t = min δ (edgeTau τ₀ τ) := by rw [ht, lssT]; ring
  have htδ : 3 * t ≤ δ := ht3.le.trans (min_le_left _ _)
  have htE : 3 * t ≤ edgeTau τ₀ τ := ht3.le.trans (min_le_right _ _)
  set U := thickening (2 * t) (atoms : Set ℝ) with hU
  have hAs : (atoms : Set ℝ) ⊆ F.support := by
    rw [H.supp_eq]; exact subset_union_left
  have hUN : U ⊆ N := (thickening_mono (by linarith) _).trans (thickening_subset_of_subset _ hAs)
  obtain ⟨b, p1, p2, p3, p4, p5, p6⟩ := exists_lss_cutoff.choose_spec.2
    (thickening t (atoms : Set ℝ)) (t / 2) (by linarith) (by linarith)
  set D := lssD (t / 2) with hD
  have hD1 : 1 ≤ D := one_le_lssD (by linarith) (by linarith)
  have hbs : tsupport b ⊆ U := p4.trans ((cthickening_thickening_subset (by linarith) _ _).trans
    (cthickening_subset_thickening' (by linarith) (by linarith) _))
  have hbU : ∀ x, x ∉ U → b x = 0 :=
    fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hbs h)
  have hb1 : ∀ x, |b x| ≤ 1 := fun x => by rw [abs_of_nonneg (p2 x).1]; exact (p2 x).2
  have near1 : ∀ x ∈ thickening τA (atoms : Set ℝ), b x = 1 := fun x hx =>
    p3 x (thickening_mono hτAt _ hx)
  -- The cutoff statistic
  have cb : LssClass F.support δ D b :=
    ⟨p1.contDiffOn, fun x _ => (hb1 x).trans hD1, fun x _ => p5 x, fun x _ => p6 x⟩
  have s1 := lss_step_away H hb hτC hδ hδ1 hτA hε hZ (c₀ := 1) cb (by rwa [abs_one])
    fun x _ hx => near1 x hx
  -- The statistic away from atoms
  have dv : deriv (fun y => 1 - b y) = fun x => -deriv b x := by
    funext x; exact deriv_const_sub 1
  have ddv : deriv (deriv fun y => 1 - b y) = fun x => -deriv (deriv b) x := by
    rw [dv]; funext x; exact deriv.fun_neg
  have hv : ContDiff ℝ 2 fun y => 1 - b y := contDiff_const.sub p1
  have pb : ∀ x ∈ N, _ := fun x hx => lss_mul_bounds hNo hf.smooth hv.contDiffOn hf.bound0 hf.bound1
    hf.bound2 (fun y _ => by
      rw [abs_of_nonneg (by linarith [(p2 y).2])]; linarith [(p2 y).1])
    (fun y _ => by rw [dv, abs_neg]; exact p5 y) (fun y _ => by rw [ddv, abs_neg]; exact p6 y) hx
  have hKD : K ≤ K * D := le_mul_of_one_le_right hK hD1
  have cf : LssClass F.support δ (4 * (K * D)) fun y => f y * (1 - b y) :=
    ⟨hf.smooth.mul hv.contDiffOn, fun x hx => (pb x hx).1.trans (by linarith),
      fun x hx => (pb x hx).2.1.trans (by change K + K * D ≤ _; linarith),
      fun x hx => (pb x hx).2.2.trans (by change K + 2 * (K * D) + K * D ≤ _; linarith)⟩
  have s2 := lss_step_away H hb hτC hδ hδ1 hτA hε hZ (c₀ := 0) cf (by rw [abs_zero]; positivity)
    fun x _ hx => by rw [near1 x hx, sub_self, mul_zero]
  -- the nonnegative measure near the atoms
  set M := EmpiricalMeasure.empiricalMeasure hH.eigenvalues with hM
  have : IsProbabilityMeasure M :=
    EmpiricalMeasure.isProbabilityMeasure_empiricalMeasure _
  have hUI : U ⊆ Icc (-τ⁻¹) τ⁻¹ := fun x hx => by
    obtain ⟨y, hy, hd⟩ := mem_thickening_iff.mp (hUN hx)
    rw [Real.dist_eq] at hd
    have h1 := abs_le.mp (lss_support_le H hy)
    have h2 := abs_lt.mp hd
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hbc : HasCompactSupport b :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport b) (hbs.trans hUI)
  have hfb := lss_mul_cutoff hNo hK hK hK (by linarith : (0 : ℝ) ≤ D) hf.smooth p1 (hbs.trans hUN)
    hf.bound0 hf.bound1 hf.bound2 hb1 p5 p6
  have hfbc : HasCompactSupport fun x => f x * b x := hbc.mul_left
  have near := lss_near_det (F := F) (M := M) (U := U) (atoms := atoms) (f := f) (b := b) (K := K)
    (lss_F_near_atoms H hb (by linarith) hpos (by linarith))
    (fun γ _ => lss_atom_le H.symm_B H.symm_A Z hH γ) (fun x => (p2 x).1) hbU
    (fun x hx => hf.bound0 x (hUN hx)) (p1.continuous.integrable_of_hasCompactSupport hbc)
    (p1.continuous.integrable_of_hasCompactSupport hbc)
    (hfb.1.continuous.integrable_of_hasCompactSupport hfbc)
    (hfb.1.continuous.integrable_of_hasCompactSupport hfbc)
  have hsum : ∀ g : ℝ → ℝ, (p : ℝ) * (∫ x, g x ∂M - ∫ x, g x ∂F) = lssDiff B A Z g := fun g => by
    rw [hM, integral_empiricalMeasure_real, Fintype.card_fin, lssDiff,
      lssEig_eq hH, mul_sub, mul_inv_cancel_left₀ hp0.ne']
  have s3 : |lssDiff B A Z fun x => f x * b x| ≤ K * |lssDiff B A Z b| := by
    rw [← hsum, ← hsum, abs_mul, abs_mul, abs_of_pos hp0]
    calc (p : ℝ) * |∫ x, f x * b x ∂M - ∫ x, f x * b x ∂F|
        ≤ p * (K * |∫ x, b x ∂M - ∫ x, b x ∂F|) :=
          mul_le_mul_of_nonneg_left (near.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hK))
            hp0.le
      _ = _ := by ring
  -- the splitting `f = f(1 - b) + fb`
  have i1 : Integrable (fun x => f x * b x) F :=
    hfb.1.continuous.integrable_of_hasCompactSupport hfbc
  have i2 : Integrable (fun x => f x * (1 - b x)) F := by
    have h1 : IntegrableOn (fun x => f x * (1 - b x)) N F := by
      refine IntegrableOn.of_bound (measure_lt_top _ _)
        ((hf.smooth.mul hv.contDiffOn).continuousOn.aestronglyMeasurable hNo.measurableSet)
        (4 * (K * D)) ?_
      filter_upwards [ae_restrict_mem hNo.measurableSet] with x hx
      exact cf.bound0 x hx
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h1
    filter_upwards [Measure.support_mem_ae (μ := F)] with x hx
    exact self_subset_thickening hδ _ hx
  have e : lssDiff B A Z f = (lssDiff B A Z fun x => f x * (1 - b x)) +
      lssDiff B A Z fun x => f x * b x := by
    have e1 : ∫ x, f x ∂F = ∫ x, f x * (1 - b x) ∂F + ∫ x, f x * b x ∂F := by
      rw [← integral_add i2 i1]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have e2 : ∀ y : Fin p → ℝ, ∑ j, f (y j) =
        ∑ j, f (y j) * (1 - b (y j)) + ∑ j, f (y j) * b (y j) :=
      fun y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [lssDiff, lssDiff, lssDiff, ← hF, e1, e2]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add s2 (s3.trans (mul_le_mul_of_nonneg_left s1 hK))).trans
    (le_of_eq ?_))
  rw [lssC2, ← ht, ← hD]
  ring

end Model

end AnisotropicLocalLaws
