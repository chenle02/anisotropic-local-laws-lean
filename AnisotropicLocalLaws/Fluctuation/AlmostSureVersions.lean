import AnisotropicLocalLaws.Fluctuation.AlmostSureEntries
import AnisotropicLocalLaws.Fluctuation.NullSets
import AnisotropicLocalLaws.Fluctuation.AnisotropicTerms
import AnisotropicLocalLaws.Fluctuation.StochasticEstimate

/-! # Fluctuation estimates under almost sure entry bounds

The moment assumptions and fluctuation estimates apply to the original matrix family
when its support bound holds almost surely. Event restrictions retain their original sets.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u v

namespace AnisotropicLocalLaws

section Versions
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z Z' : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ}
  {im_m φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ} {C4 cχ KL : ℝ}

/-- Standing resolvent assumptions pass to an almost surely equal matrix family. -/
private theorem standing_version (H : Standing μ p B A Z z PiD im_m φ K)
    (hZ : ∀ n, Z' n =ᵐ[μ n] Z n) : Standing μ p B A Z' z PiD im_m φ K where
  one_le := H.one_le
  symm_B := H.symm_B
  symm_A := H.symm_A
  im_z := H.im_z
  aspect := H.aspect
  norm_A := H.norm_A
  phi_nonneg := H.phi_nonneg
  im_lower := H.im_lower
  norm_Pi := H.norm_Pi
  im_Pi := H.im_Pi
  norm_Z := by
    refine H.norm_Z.congr_ae (Eventually.of_forall fun n => eventuallyEqSet_iff.mpr ?_)
    filter_upwards [hZ n] with ω e
    simp only [e]
  close := by
    refine H.close.congr_ae_left (Eventually.of_forall fun n u => ?_)
    filter_upwards [hZ n] with ω e
    simp only [e]

/-- Resolvent comparison, almost surely bounded entries, a bound on `L₀`, and
eventual bounds on the energy scale, support scale, and spectral height. -/
structure QAssAS (μ : ∀ n, Measure (Ω n)) (p : ℕ → ℕ)
    (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ)
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (z : ∀ n, U n → ℂ)
    (PiD : ∀ n, U n → Matrix (Ix p n) (Ix p n) ℂ) (im_m φ : ∀ n, U n → ℝ)
    (K : ℝ) (χ : ℕ → ℝ) (C4 cχ KL : ℝ) : Prop where
  std : Standing μ p B A Z z PiD im_m φ K
  ent : EntriesAS μ p Z χ C4 cχ
  one_le_KL : 1 ≤ KL
  norm_L0 : ∀ n u, ‖(L0 (B n) (A n) (z n u) : Matrix (Ix p n) (Ix p n) ℂ)‖ ≤ KL
  rho_le : ∀ᶠ n : ℕ in atTop, ∀ u, rho2 z im_m φ n u ≤ 1
  small : ∀ᶠ n : ℕ in atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ)
  eta : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im

/-- Clipping the entries gives the pointwise bounded moment assumptions. -/
theorem QAssAS.clip (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    QAss μ p B A (clipZ χ Z) z PiD im_m φ K χ C4 cχ KL where
  std := standing_version H.std H.ent.clip_ae_eq
  ent := H.ent.entries_clip
  one_le_KL := H.one_le_KL
  norm_L0 := H.norm_L0
  rho_le := H.rho_le
  small := H.small
  eta := H.eta

/-- Entry cumulants agree for almost surely equal matrix families. -/
private theorem kpZ_version (hZ : ∀ n, Z' n =ᵐ[μ n] Z n) (k n : ℕ) (s : Sx p n) :
    kpZ μ Z' k n s = kpZ μ Z k n s := by
  have he := (hZ n).mono fun ω e => congrArg (fun M => M s.1 s.2) e
  have hc : cgf (fun ω => Z' n ω s.1 s.2) (μ n) =
      cgf (fun ω => Z n ω s.1 s.2) (μ n) := by
    funext t
    rw [cgf, cgf, mgf_congr he]
  unfold kpZ CumulantRecursion.cumulant
  rw [hc]

/-- Normalized even fluctuation moments agree for almost surely equal matrix families. -/
private theorem momNorm_version (hZ : ∀ n, Z' n =ᵐ[μ n] Z n)
    (e n : ℕ) (v : Ux U p n) :
    momNorm (μ n) (Uv B A z Z' n v) e = momNorm (μ n) (Uv B A z Z n v) e := by
  unfold momNorm
  congr 1
  apply integral_congr_ae
  filter_upwards [hZ n] with ω hω
  simp only [Uv, hω]

/-- The initial anisotropic moment term agrees for almost surely equal matrix families. -/
private theorem anFirst_version (hZ : ∀ n, Z' n =ᵐ[μ n] Z n)
    (e n : ℕ) (v : Ux U p n) :
    anFirst μ B A z Z' e n v = anFirst μ B A z Z e n v := by
  apply integral_congr_ae
  filter_upwards [hZ n] with ω hω
  simp only [GU, Uv, hω]

/-- The anisotropic cumulant term agrees for almost surely equal matrix families. -/
private theorem anX_version (hZ : ∀ n, Z' n =ᵐ[μ n] Z n)
    (e k n : ℕ) (v : Ux U p n) :
    anX μ B A z Z' e k n v = anX μ B A z Z e k n v := by
  unfold anX
  apply sum_congr rfl
  intro s hs
  rw [kpZ_version hZ]
  apply congrArg (fun w : ℂ => ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * w)
  apply integral_congr_ae
  filter_upwards [hZ n] with ω hω
  simp only [aU, yU, hω]

/-- The anisotropic remainder agrees for almost surely equal matrix families. -/
private theorem anR_version (hZ : ∀ n, Z' n =ᵐ[μ n] Z n)
    (e l n : ℕ) (v : Ux U p n) (s : Sx p n) :
    anR μ B A z Z' e l n v s = anR μ B A z Z e l n v s := by
  unfold anR
  apply congrArg₂ (fun x y : ℂ => x - y)
  · apply integral_congr_ae
    filter_upwards [hZ n] with ω hω
    simp only [aU, Uv, hω]
  · apply sum_congr rfl
    intro k hk
    rw [kpZ_version hZ]
    apply congrArg (fun w : ℂ => ((kpZ μ Z k n s / k.factorial : ℝ) : ℂ) * w)
    apply integral_congr_ae
    filter_upwards [hZ n] with ω hω
    simp only [aU, yU, hω]

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- For every fixed derivative order, entry derivatives of the bilinear fluctuation of the original
matrix family have stochastic scale `(1 + φ)^(r + 2)` under `QAssAS`. -/
theorem QAssAS.Upsilon_derivative_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL) (r : ℕ) :
    SDom μ (U := Vu U p) (fun n u ω => ‖iteratedDeriv r (yU B A z Z n u.1 u.2 ω)
      (Z n ω u.2.1 u.2.2)‖) (fun n u _ => (1 + φ n u.1.1) ^ (r + 2)) := by
  refine (H.clip.Upsilon_derivative r).congr_ae_left (Eventually.of_forall fun n u => ?_)
  filter_upwards [H.ent.clip_ae_eq n] with ω hω
  have hy : yU B A z (clipZ χ Z) n u.1 u.2 ω = yU B A z Z n u.1 u.2 ω := by
    funext t
    simp only [yU, hω]
  rw [hy, hω]

/-- Under `QAssAS`, the bilinear covariance correction of the original matrix family
is stochastically dominated by `rho2`. -/
theorem QAssAS.Gamo_entry_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL) :
    SDom μ (U := Ux U p) (fun n v ω => ‖v.2.1.1 ⬝ᵥ ((Gamo (Jmat (B n) (A n) (z n v.1) (Z n ω)) *
      Jmat (B n) (A n) (z n v.1) (Z n ω)) *ᵥ v.2.2.1)‖)
      (fun n v _ => rho2 z im_m φ n v.1) := by
  refine H.clip.Gamo_entry.congr_ae_left (Eventually.of_forall fun n v => ?_)
  filter_upwards [H.ent.clip_ae_eq n] with ω hω
  simp only [hω]

/-- Under `QAssAS` and `e ≥ 1`, the initial term plus `X₁` (using `κ₂`)
is deterministically dominated by `PhiT²` times the normalized even moment to power `2e - 2`. -/
theorem QAssAS.aniso_terms_i_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n (v : Ux U p n) => ‖anFirst μ B A z Z e n v + anX μ B A z Z e 1 n v‖)
      (fun n v => PhiT z im_m φ χ n v.1 ^ 2 *
        momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - 2)) := by
  have h := H.clip.aniso_terms_i he
  simpa only [anFirst_version H.ent.clip_ae_eq, anX_version H.ent.clip_ae_eq,
    momNorm_version H.ent.clip_ae_eq] using h

/-- Under `QAssAS`, `e ≥ 1`, and `k ≥ 2`, the higher cumulant term is deterministically
dominated by the displayed sum of powers of `PhiT` and normalized even moments. -/
theorem QAssAS.aniso_terms_ii_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {e : ℕ} (he : 1 ≤ e)
    {k : ℕ} (hk : 2 ≤ k) :
    DDom (fun n (v : Ux U p n) => ‖anX μ B A z Z e k n v‖)
      (fun n v => ∑ j ∈ Icc 1 (2 * e),
        PhiT z im_m φ χ n v.1 ^ j * momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - j)) := by
  have h := H.clip.aniso_terms_ii he hk
  simpa only [anX_version H.ent.clip_ae_eq, momNorm_version H.ent.clip_ae_eq] using h

/-- Under `QAssAS`, for every `D > 0`, `e ≥ 1` and every order `l` at least `cumulantOrder D cχ e`,
the sum of the remainder norms, and each of them, is at most `n^{-D}` for large `n`. -/
theorem QAssAS.aniso_terms_iii_as (H : QAssAS μ p B A Z z PiD im_m φ K χ C4 cχ KL)
    {e : ℕ} (he : 1 ≤ e) {D : ℝ} (hD : 0 < D) {l : ℕ} (hl : cumulantOrder D cχ e ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n,
      (∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D)) ∧
        ∀ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-D) := by
  simpa only [anR_version H.ent.clip_ae_eq] using H.clip.aniso_terms_iii he hD hl

/-- For a model with almost surely bounded entries and the stated eventual scale
bounds, bilinear quadratic fluctuations have scale `(1 + φ)⁴ (χ + √rho2)³`. -/
theorem Model.Q_bounds_ii_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    (hρ : ∀ᶠ n : ℕ in Filter.atTop, ∀ u,
      rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n u ≤ 1)
    (hs : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (1 + φ n u) * χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ᶠ n : ℕ in Filter.atTop, ∀ u, (n : ℝ)⁻¹ ≤ (z n u).im) :
    SDom μ (fun n (v : Vx U p n) ω => ‖Qxy B A Z z n v ω‖)
      (fun n v _ => (1 + φ n v.1) ^ 4 *
        (χ n + √(rho2 z (fun n u => (mdet (B n) (A n) (z n u)).im) φ n v.1)) ^ 3) := by
  have hZ := Eventually.of_forall (f := atTop) E.clip_ae_eq
  refine ((H.congr_version hZ).Q_bounds_ii E.entries_clip hρ hs hη).congr_ae_left ?_
  filter_upwards [hZ] with n hn v
  filter_upwards [hn] with ω hω
  simp only [Qxy, hω]

/-- For a model with almost surely bounded entries, the scalar residuals restricted
to any event family with the stated pointwise auxiliary resolvent bound have scale `PhiT²`. -/
theorem Model.residual_event_as (H : Model μ p B A Z z φ K) (E : EntriesAS μ p Z χ C4 cχ)
    {τ c δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ c / 10)
    (hη : ∀ᶠ n : ℕ in atTop, ∀ u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c))
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (Ξ : ∀ n, U n → Set (Ω n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Z n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Z n ω))‖ ≤ K₁) :
    SDom μ (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Z n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Z n ω)) - qn (B n) (A n) (z n u) (Z n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n u ^ 2) := by
  classical
  let Ξ' : ∀ n, U n → Set (Ω n) := fun n u =>
    Ξ n u ∩ {ω | clipZ χ Z n ω = Z n ω}
  have hZ := Eventually.of_forall (f := atTop) E.clip_ae_eq
  have hΞ' : ∀ n u, ∀ ω ∈ Ξ' n u,
      ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (clipZ χ Z n ω))‖ +
        ‖Rof (A n) (mn (B n) (A n) (z n u) (clipZ χ Z n ω))‖ ≤ K₁ := by
    intro n u ω hω
    rw [hω.2]
    exact hΞ n u ω hω.1
  have h := (H.congr_version hZ).residual_event E.entries_clip hδ₀ hδ hη hχ hφ Ξ' hΞ'
  refine h.congr_ae_left (Eventually.of_forall fun n u => ?_)
  filter_upwards [E.clip_ae_eq n] with ω hω
  have he : ω ∈ Ξ' n u ↔ ω ∈ Ξ n u := by simp [Ξ', hω]
  simp only [Set.indicator_apply, he, hω]

end Versions

section Deterministic
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {z : ∀ n, U n → ℂ} {φ : ∀ n, U n → ℝ} {K : ℝ} {χ : ℕ → ℝ}
  {C4 cχ τ δ₀ : ℝ}

/-- Deterministic model data and almost surely bounded entries, with the stated
height, support decay, and comparison bounds, give `QAssAS` for the original family. -/
theorem ModelDet.qAss_as (D : ModelDet p B A z K) (E : EntriesAS μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hδc : 2 * δ₀ < cχ) (hφ0 : ∀ n u, 0 ≤ φ n u) (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u)) :
    QAssAS μ p B A Z z (fun n u => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u => (mdet (B n) (A n) (z n u)).im) φ (40 * (K + 5) ^ 11) χ C4 (cχ - 2 * δ₀)
      (4 * (K + 5)) := by
  have hZ := Eventually.of_forall (f := atTop) E.clip_ae_eq
  have hJ' : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (clipZ χ Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u) := by
    refine hJ.congr_ae_left (hZ.mono fun n hn u => ?_)
    filter_upwards [hn] with ω hω
    simp only [hω]
  have Q := D.qAss E.entries_clip hχ hη hδ hδτ hδc hφ0 hφ hJ'
  exact
    { std := standing_version Q.std (fun n => (E.clip_ae_eq n).symm)
      ent := { E with c_pos := by linarith }
      one_le_KL := Q.one_le_KL
      norm_L0 := Q.norm_L0
      rho_le := Q.rho_le
      small := Q.small
      eta := Q.eta }

/-- The remainder bound under the hypotheses of `ModelDet.qAss_as` with `4 δ₀ ≤ cχ`: for
`d > 0`, `e ≥ 1` and each fixed order `l` at least `cumulantOrder d (cχ / 2) e`, the sum of the
remainder norms, and each of them, is eventually at most `n^{-d}`, uniformly in the labels. The
order depends only on `d`, `e` and `cχ`, not on `τ`, `δ₀`, the matrices or the entry law. -/
theorem ModelDet.aniso_terms_iii_as (D : ModelDet p B A z K) (E : EntriesAS μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀) (hδτ : δ₀ < τ)
    (hδc : 4 * δ₀ ≤ cχ) (hφ0 : ∀ n u, 0 ≤ φ n u) (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    {e : ℕ} (he : 1 ≤ e) {d : ℝ} (hd : 0 < d) {l : ℕ} (hl : cumulantOrder d (cχ / 2) e ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ v : Ux U p n,
      (∑ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-d)) ∧
        ∀ s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-d) := by
  have hc := E.c_pos
  exact (D.qAss_as E hχ hη hδ hδτ (by linarith) hφ0 hφ hJ).aniso_terms_iii_as he hd
    ((cumulantOrder_anti hd (by linarith) (by linarith) e).trans hl)

/-- The three terms of the moment expansion for almost surely bounded entries, with
`0 < δ₀ < min τ cχ / 10`, `0 ≤ φ ≤ n^δ₀` and `J - Π = O_≺(φ)`, uniformly in the labels:
the initial term plus `X₁` is dominated by `PhiT² M^(2e-2)`; each `X_k` with `k ≥ 2` is
dominated by `∑ PhiT^j M^(2e-j)` over `1 ≤ j ≤ 2e`; and for every `d > 0` and every order `l` at
least `cumulantOrder d (cχ / 2) e`, which depends only on `d`, `cχ` and `e`, each remainder is at
most `n^{-d}` for large `n`. Here `M` is the normalized moment of order `2e`. -/
theorem ModelDet.aniso_terms_as (D : ModelDet p B A z K) (E : EntriesAS μ p Z χ C4 cχ)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-cχ))
    (hη : ∀ (n : ℕ) u, (n : ℝ) ^ (-1 + τ) ≤ (z n u).im) (hδ : 0 < δ₀)
    (hδm : δ₀ < min τ cχ / 10) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ (n : ℕ) u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    {e : ℕ} (he : 1 ≤ e) :
    DDom (fun n (v : Ux U p n) => ‖anFirst μ B A z Z e n v + anX μ B A z Z e 1 n v‖)
        (fun n v => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1 ^ 2 *
          momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - 2)) ∧
      (∀ k : ℕ, 2 ≤ k → DDom (fun n (v : Ux U p n) => ‖anX μ B A z Z e k n v‖)
        (fun n v => ∑ j ∈ Icc 1 (2 * e),
          PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χ n v.1 ^ j *
            momNorm (μ n) (Uv B A z Z n v) e ^ (2 * e - j))) ∧
      ∀ d : ℝ, 0 < d → ∀ l : ℕ, cumulantOrder d (cχ / 2) e ≤ l →
        ∀ᶠ n : ℕ in atTop, ∀ (v : Ux U p n) s, ‖anR μ B A z Z e l n v s‖ ≤ (n : ℝ) ^ (-d) := by
  have hc := E.c_pos
  have h1 : δ₀ < τ := by linarith [min_le_left τ cχ]
  have h2 : 4 * δ₀ ≤ cχ := by linarith [min_le_right τ cχ]
  have Q := D.qAss_as E hχ hη hδ h1 (by linarith) hφ0 hφ hJ
  refine ⟨Q.aniso_terms_i_as he, fun k hk => Q.aniso_terms_ii_as he hk, fun d hd l hl => ?_⟩
  filter_upwards [D.aniso_terms_iii_as E hχ hη hδ h1 h2 hφ0 hφ hJ he hd hl] with n hn v
  exact (hn v).2

end Deterministic

section Domain
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {τ₀ C4 cχ τ : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {g : ℕ → ℂ → ℝ}
  {Ω' : ℕ → Type v} [∀ n, MeasurableSpace (Ω' n)] {μ' : ∀ n, Measure (Ω' n)}
  [∀ n, IsProbabilityMeasure (μ' n)]
  {Zt : ∀ n, Ω' n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χt : ℕ → ℝ} {C4t ct : ℝ} {U : ℕ → Type*}

/-- On a spectral subdomain, almost surely bounded entries and the stated comparison
bounds give residual scale `PhiT²` on any event family with the pointwise resolvent bound. -/
theorem residual_bounds_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : EntriesAS μ' p Zt χt C4t ct) (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct))
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ < min τ ct / 10)
    (z : ∀ n, U n → ℂ) (hz : ∀ n (u : U n), N ≤ n ∧ z n u ∈ S n)
    (φ : ∀ n, U n → ℝ) (hφ0 : ∀ n u, 0 ≤ φ n u)
    (hφ : ∀ᶠ n : ℕ in atTop, ∀ u, φ n u ≤ (n : ℝ) ^ δ₀)
    (hJ : ODomMat μ' (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
      Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun n u _ => φ n u))
    (Ξ : ∀ n, U n → Set (Ω' n)) {K₁ : ℝ}
    (hΞ : ∀ n u, ∀ ω ∈ Ξ n u, ‖Mof (B n) (z n u) (qn (B n) (A n) (z n u) (Zt n ω))‖ +
      ‖Rof (A n) (mn (B n) (A n) (z n u) (Zt n ω))‖ ≤ K₁) :
    SDom μ' (fun n u ω => (Ξ n u).indicator (fun ω =>
        ‖Resid (B n) (A n) (mn (B n) (A n) (z n u) (Zt n ω)) (z n u)‖ +
          ‖phi (A n) (mn (B n) (A n) (z n u) (Zt n ω)) - qn (B n) (A n) (z n u) (Zt n ω)‖) ω)
      (fun n u _ => PhiT z (fun n u => (mdet (B n) (A n) (z n u)).im) φ χt n u ^ 2) := by
  obtain ⟨_, V, K, M0⟩ := hS.model H E.entries_clip hχ
  have M := M0.congr_version (Eventually.of_forall fun n => (E.clip_ae_eq n).symm)
  exact (M.at_points hz hφ0 hJ).residual_event_as E hδ₀ hδ
    (Eventually.of_forall fun n u => V.low n _ (hz n u).2) hχ hφ Ξ hΞ

/-- On a spectral subdomain, almost surely bounded entries and a polynomially small
nonnegative comparison profile, nonincreasing in height, give the improved local-law bounds. -/
theorem self_improving_as (H : ModelSeq μ p B A Z χ τ₀ C4 cχ) (hS : SubDom p B A τ₀ τ N S g)
    (E : EntriesAS μ' p Zt χt C4t ct)
    (hχ : ∀ᶠ n : ℕ in atTop, χt n ≤ (n : ℝ) ^ (-ct)) (φ : ℕ → ℂ → ℝ)
    (hφ0 : ∀ n, N ≤ n → ∀ w ∈ S n, 0 ≤ φ n w) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hφs : ∀ᶠ n : ℕ in atTop, ∀ w ∈ S n, φ n w ≤ (n : ℝ) ^ (-c₁))
    (hφm : ∀ n, N ≤ n → ∀ w ∈ S n, ∀ w' ∈ S n, w.re = w'.re → w.im ≤ w'.im → φ n w' ≤ φ n w)
    (hJ : ODomMat μ' (fun n (u : DomLab N S n) ω =>
      Jmat (B n) (A n) u.1 (Zt n ω) - Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1))
      (fun n u _ => φ n u.1)) :
    SelfImpLaw μ' p B A Zt χt g φ N S := by
  have hZ := Eventually.of_forall (f := atTop) E.clip_ae_eq
  have hJ' : ODomMat μ' (fun n (u : DomLab N S n) ω =>
      Jmat (B n) (A n) u.1 (clipZ χt Zt n ω) -
        Pimat (B n) (A n) u.1 (mdet (B n) (A n) u.1)) (fun n u _ => φ n u.1) := by
    refine hJ.congr_ae_left (hZ.mono fun n hn u => ?_)
    filter_upwards [hn] with ω hω
    simp only [hω]
  obtain ⟨h1, h2, h3⟩ := self_improving H hS E.entries_clip hχ φ hφ0 hc₁ hφs hφm hJ'
  refine ⟨h1.congr_ae_left ?_, h2.congr_ae_left ?_, h3.congr_ae_left ?_⟩
  all_goals
    filter_upwards [hZ] with n hn u
    filter_upwards [hn] with ω hω
    simp only [hω]

end Domain

end AnisotropicLocalLaws
