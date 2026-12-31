import AnisotropicLocalLaws.Component.ExteriorBounds
import AnisotropicLocalLaws.Dyson.SupportData
import AnisotropicLocalLaws.Edge.EdgeBounds
import AnisotropicLocalLaws.Eigenvalues.FixedDistance

/-! # Spectral domains outside the support

`RegularModel` combines matrix bounds, a support decomposition and regular endpoints.
`subDom` and `subG` assign exterior or edge domains and their stability weights.
`outside_location` places each point outside the support in one of these domains
and bounds its deterministic resolvents and scalar imaginary part.
-/

open MeasureTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

/-! ### Domains -/

/-- The ends of the components: `(false, k) ↦ l_k` (left), `(true, k) ↦ u_k` (right). -/
def endPt {ι : Type*} (l u : ι → ℝ) (e : Bool × ι) : ℝ := if e.1 then u e.2 else l e.2

/-- The minimum of the atom separation parameter and the regular edge scale. -/
noncomputable def tauP (τ₀ τ τA : ℝ) : ℝ := min τA (edgeTau τ₀ τ)

/-- `κ̂ = min{κ, τ'}`, `κ = dist(E, supp F)`. -/
noncomputable def kapHat (F : Measure ℝ) (τ' E : ℝ) : ℝ := min (Metric.infDist E F.support) τ'

/-- `Θ^all(τ, n; ε)`: `|E| ≤ τ⁻¹`, `dist(E, 𝒜) ≥ τ_𝒜`, `n^{-1+ε} ≤ η ≤ τ⁻¹`. There is no point at
size `0`. -/
def allEps (atoms : Finset ℝ) (τ τA ε : ℝ) (n : ℕ) : Set ℂ :=
  {z | 1 ≤ n ∧ |z.re| ≤ τ⁻¹ ∧ (∀ γ ∈ atoms, τA ≤ |z.re - γ|) ∧
    (n : ℝ) ^ (-1 + ε) ≤ z.im ∧ z.im ≤ τ⁻¹}

/-- `Θ^edge_e(τ, τ', n; ε)`: the points of `Θ^all` with `|E - e| ≤ τ'`. -/
def edgeEps (atoms : Finset ℝ) (τ τ' τA ε e : ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ allEps atoms τ τA ε n ∧ |z.re - e| ≤ τ'}

/-- `Θ^out(τ, τ', n; ε)`: the points of `Θ^all` with `dist(E, supp F) ≥ τ'`. -/
def outAllEps (F : Measure ℝ) (atoms : Finset ℝ) (τ τ' τA ε : ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ allEps atoms τ τA ε n ∧ τ' ≤ Metric.infDist z.re F.support}

/-- The subdomain with tag `c`: `none` is the exterior, `some e` the edge `endPt l u e`. -/
def subDom (F : Measure ℝ) (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) (τ τ' τA ε : ℝ) (n : ℕ) :
    Option (Bool × ι) → Set ℂ
  | none => outAllEps F atoms τ τ' τA ε n
  | some e => edgeEps atoms τ τ' τA ε (endPt l u e) n

/-- The stability weight is one on the exterior domain and `√(|Re z - e| + Im z)`
on an edge domain. -/
noncomputable def subG {ι : Type*} (l u : ι → ℝ) : Option (Bool × ι) → ℂ → ℝ
  | none, _ => 1
  | some e, z => √(|z.re - endPt l u e| + z.im)

theorem allEps_im_pos {atoms : Finset ℝ} {τ τA ε : ℝ} {n : ℕ} {z : ℂ}
    (h : z ∈ allEps atoms τ τA ε n) : 0 < z.im :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast h.1) _) h.2.2.2.1

theorem subDom_subset {F : Measure ℝ} {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}
    {τ τ' τA ε : ℝ} {n : ℕ} {c : Option (Bool × ι)} {z : ℂ}
    (h : z ∈ subDom F atoms l u τ τ' τA ε n c) : z ∈ allEps atoms τ τA ε n := by
  cases c with
  | none => exact h.1
  | some e => exact h.1

theorem tauP_pos {τ₀ τ τA : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (hA : 0 < τA) : 0 < tauP τ₀ τ τA :=
  lt_min hA (edgeTau_pos h0 hτ)

theorem tauP_le_one {τ₀ τ τA : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    tauP τ₀ τ τA ≤ 1 :=
  ((min_le_right _ _).trans (edgeTau_le h0 hτ hτ1)).trans hτ1

/-! ### The model -/

/-- Symmetric A and B with bounded norms and positive bounded aspect ratio,
a support decomposition into a finite specified set and closed intervals,
and regularity of each interval endpoint. -/
structure RegularModel {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ₀ τ : ℝ) (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) : Prop where
  symm_B : Bᵀ = B
  symm_A : Aᵀ = A
  tau0_pos : 0 < τ₀
  tau0_le : τ₀ ≤ 1
  tau_pos : 0 < τ
  tau_le : τ ≤ 1
  norm_A : ‖cx A‖ ≤ τ₀⁻¹
  norm_B : ‖cx B‖ ≤ τ₀⁻¹
  aspect_low : τ₀ ≤ (p : ℝ) / n
  aspect_up : (p : ℝ) / n ≤ τ₀⁻¹
  supp_eq : (detLaw B A).support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k)
  regular : ∀ e : Bool × ι, ∃ he, IsRegularEdge B A τ (endPt l u e) he

section Model
variable {p n : ℕ} {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {τ₀ τ : ℝ}
  {atoms : Finset ℝ} {ι : Type*} {l u : ι → ℝ}

theorem RegularModel.pos (H : RegularModel B A τ₀ τ atoms l u) : 1 ≤ p ∧ 1 ≤ n := by
  have h := H.tau0_pos.trans_le H.aspect_low
  constructor
  · by_contra hc
    have : p = 0 := by omega
    simp [this] at h
  · by_contra hc
    have : n = 0 := by omega
    simp [this] at h

theorem RegularModel.p_le (H : RegularModel B A τ₀ τ atoms l u) : (p : ℝ) ≤ τ₀⁻¹ * n := by
  have : (0 : ℝ) < n := by exact_mod_cast H.pos.2
  exact (div_le_iff₀ this).mp H.aspect_up

theorem RegularModel.edgeData (H : RegularModel B A τ₀ τ atoms l u) (e : Bool × ι) :
    ∃ he, EdgeData B A τ₀ τ (endPt l u e) he := by
  obtain ⟨he, h⟩ := H.regular e
  exact ⟨he, H.symm_B, H.symm_A, H.tau0_pos, H.tau0_le, H.tau_pos, H.tau_le,
    by rw [← norm_cx]; exact H.norm_A, by rw [← norm_cx]; exact H.norm_B,
    by simpa using H.aspect_low, by simpa using H.aspect_up, h⟩

/-- Outside the support, a point closer than τ' to the support but separated from all
specified atoms by τ' has a nearest interval endpoint on the appropriate exterior side. -/
theorem RegularModel.exists_edge (H : RegularModel B A τ₀ τ atoms l u) {E τ' : ℝ}
    (hE : E ∉ (detLaw B A).support) (hκ : Metric.infDist E (detLaw B A).support < τ')
    (hat : ∀ γ ∈ atoms, τ' ≤ |E - γ|) :
    ∃ e : Bool × ι, |E - endPt l u e| = Metric.infDist E (detLaw B A).support ∧
      (if e.1 then endPt l u e < E else E < endPt l u e) := by
  obtain ⟨x, hx, hd⟩ := Measure.isClosed_support.exists_infDist_eq_dist
    (Measure.nonempty_support (IsProbabilityMeasure.ne_zero (detLaw B A))) E
  rw [Real.dist_eq] at hd
  have hle : ∀ t ∈ (detLaw B A).support, Metric.infDist E (detLaw B A).support ≤ |E - t| :=
    fun t ht => by rw [← Real.dist_eq]; exact Metric.infDist_le_dist_of_mem ht
  have hmem : ∀ k, ∀ t ∈ Icc (l k) (u k), t ∈ (detLaw B A).support := fun k t ht => by
    rw [H.supp_eq]; exact Or.inr (mem_iUnion.mpr ⟨k, ht⟩)
  have hx' := hx
  rw [H.supp_eq] at hx'
  rcases hx' with hx' | hx'
  · have := hat x hx'
    linarith
  · obtain ⟨k, hk⟩ := mem_iUnion.mp hx'
    have hk1 := hk.1
    have hk2 := hk.2
    rcases lt_or_ge E (l k) with h | h
    · refine ⟨(false, k), ?_, by simpa [endPt] using h⟩
      have h1 := hle (l k) (hmem k _ ⟨le_rfl, hk1.trans hk2⟩)
      refine le_antisymm ?_ h1
      rw [hd]
      change |E - l k| ≤ _
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]
      linarith
    · have h2 : u k < E := by
        by_contra hc
        exact hE (hmem k E ⟨h, not_lt.mp hc⟩)
      refine ⟨(true, k), ?_, by simpa [endPt] using h2⟩
      have h1 := hle (u k) (hmem k _ ⟨hk1.trans hk2, le_rfl⟩)
      refine le_antisymm ?_ h1
      rw [hd]
      change |E - u k| ≤ _
      rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
      linarith

/-! ### The bounds -/

/-- The lower comparison constant for Im m outside the support. -/
noncomputable def olocLo (τ₀ τ τ' : ℝ) : ℝ :=
  min (edgeClo τ₀ τ) (τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * √τ')

/-- The upper comparison constant for Im m outside the support. -/
noncomputable def olocUp (τ₀ τ τ' : ℝ) : ℝ :=
  max (edgeCup τ₀ τ) (τ₀⁻¹ / τ' ^ 2 * √(τ' + τ⁻¹))

/-- The bound of `‖M‖ + ‖R‖` off the support. -/
noncomputable def olocCM (τ₀ τ τ' : ℝ) : ℝ := max (edgeCM τ₀ τ) (Kext τ τ₀ τ')

theorem olocLo_pos {τ₀ τ τ' : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (h' : 0 < τ') :
    0 < olocLo τ₀ τ τ' := by
  have := imhH_pos hτ h0
  exact lt_min (edgeClo_pos h0 hτ) (by positivity)

theorem olocUp_pos {τ₀ τ τ' : ℝ} (h0 : 0 < τ₀) (hτ : 0 < τ) (h' : 0 < τ') : 0 < olocUp τ₀ τ τ' :=
  lt_of_lt_of_le (by positivity) (le_max_right _ _)

/-- Near a regular edge but outside the support, bound M and R and compare Im m
with `Im z / √(|Re z - e| + Im z)`. -/
theorem RegularModel.edge_im (H : RegularModel B A τ₀ τ atoms l u) {τ' : ℝ} (h' : 0 < τ')
    (hτ' : τ' ≤ edgeTau τ₀ τ) (e : Bool × ι) {z : ℂ} (hz : z ∈ ThetaEdge τ τ' (endPt l u e))
    (hE : z.re ∉ (detLaw B A).support) :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ edgeCM τ₀ τ ∧
      edgeClo τ₀ τ * (z.im / √(|z.re - endPt l u e| + z.im)) ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ edgeCup τ₀ τ * (z.im / √(|z.re - endPt l u e| + z.im)) := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  obtain ⟨he, hd⟩ := H.edgeData e
  have hF : IsSpecMeasure B A (detLaw B A) := ⟨inferInstance, mdet_rep H.symm_B H.symm_A⟩
  obtain ⟨h1, -, -, h4⟩ := (regular_edge_bounds hd hF).2.1 τ' h' hτ' z hz
  exact ⟨h1, (h4 hE).1⟩

/-- On the exterior domain, bound M and R and compare Im m with Im z. -/
theorem RegularModel.out_im (H : RegularModel B A τ₀ τ atoms l u) {τ' : ℝ} (h' : 0 < τ')
    (h1' : τ' ≤ 1) {z : ℂ} (hz : z ∈ ThetaOut (detLaw B A) τ τ') :
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ Kext τ τ₀ τ' ∧
      τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ τ₀⁻¹ / τ' ^ 2 * z.im := by
  have : Nonempty (Fin p) := ⟨⟨0, H.pos.1⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, H.pos.2⟩⟩
  have hF : IsLimitLaw B A (detLaw B A) :=
    ⟨inferInstance, fun z hz => mdet_eq_detLaw H.symm_B H.symm_A hz⟩
  have h := bulk_ext_bounds_ii H.symm_B H.symm_A hF H.tau_pos H.tau_le H.tau0_pos H.tau0_le h' h1'
    H.norm_A H.norm_B (by simpa using H.aspect_low) (by simpa using H.aspect_up) z hz
  exact ⟨h.1, h.2.2⟩

/-- A spectral point outside the support belongs to a nearby edge domain or the exterior
domain, with weight at least √κ̂. Its scalar imaginary part is comparable to
`Im z / √(κ̂ + Im z)`, and its deterministic resolvent norms are bounded. -/
theorem outside_location (H : RegularModel B A τ₀ τ atoms l u) {τA ε : ℝ} (hτA : 0 < τA) {z : ℂ}
    (hz : z ∈ allEps atoms τ τA ε n) (hE : z.re ∉ (detLaw B A).support) :
    (Metric.infDist z.re (detLaw B A).support < tauP τ₀ τ τA →
      ∃ e : Bool × ι, z ∈ edgeEps atoms τ (tauP τ₀ τ τA) τA ε (endPt l u e) n ∧
        |z.re - endPt l u e| = Metric.infDist z.re (detLaw B A).support ∧
        (if e.1 then endPt l u e < z.re else z.re < endPt l u e) ∧
        √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u (some e) z) ∧
    (tauP τ₀ τ τA ≤ Metric.infDist z.re (detLaw B A).support →
      z ∈ outAllEps (detLaw B A) atoms τ (tauP τ₀ τ τA) τA ε n ∧
        √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u none z) ∧
    (olocLo τ₀ τ (tauP τ₀ τ τA) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re + z.im)) ≤ (mdet B A z).im ∧
      (mdet B A z).im ≤ olocUp τ₀ τ (tauP τ₀ τ τA) *
        (z.im / √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re + z.im))) ∧
    ‖Mof B z (phi A (mdet B A z))‖ + ‖Rof A (mdet B A z)‖ ≤ olocCM τ₀ τ (tauP τ₀ τ τA) := by
  have hη := allEps_im_pos hz
  have h' := tauP_pos H.tau0_pos H.tau_pos hτA
  have h1' : tauP τ₀ τ τA ≤ 1 := tauP_le_one H.tau0_pos H.tau_pos H.tau_le
  set τ' := tauP τ₀ τ τA with hτ'
  set κ := Metric.infDist z.re (detLaw B A).support with hκ
  have hκ0 : 0 ≤ κ := Metric.infDist_nonneg
  have hloc := fun h : κ < τ' =>
    H.exists_edge hE h fun γ hγ => (min_le_left _ _).trans (hz.2.2.1 γ hγ)
  refine ⟨fun h => ?_, fun h => ⟨⟨hz, h⟩, ?_⟩, ?_⟩
  · obtain ⟨e, h1, h2⟩ := hloc h
    refine ⟨e, ⟨hz, h1.le.trans h.le⟩, h1, h2, ?_⟩
    rw [kapHat, min_eq_left h.le]
    exact Real.sqrt_le_sqrt (by rw [h1]; linarith)
  · rw [kapHat, min_eq_right h]
    exact Real.sqrt_le_one.mpr h1'
  · rcases lt_or_ge κ τ' with h | h
    · obtain ⟨e, h1, -⟩ := hloc h
      obtain ⟨b1, b2, b3⟩ := H.edge_im h' (min_le_right _ _) e
        (z := z) ⟨hz.2.1, h1.le.trans h.le, hη, hz.2.2.2.2⟩ hE
      rw [h1] at b2 b3
      rw [kapHat, min_eq_left h.le]
      have hX : 0 ≤ z.im / √(κ + z.im) := div_nonneg hη.le (Real.sqrt_nonneg _)
      exact ⟨⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hX).trans b2,
        b3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX)⟩, b1.trans (le_max_left _ _)⟩
    · obtain ⟨b1, b2, b3⟩ := H.out_im h' h1' (z := z) ⟨hz.2.1, h, hη, hz.2.2.2.2⟩
      rw [kapHat, min_eq_right h]
      set S := √(τ' + z.im) with hS
      have hS0 : 0 < S := Real.sqrt_pos.mpr (by linarith)
      have hS1 : √τ' ≤ S := Real.sqrt_le_sqrt (by linarith)
      have hS2 : S ≤ √(τ' + τ⁻¹) := Real.sqrt_le_sqrt (by linarith [hz.2.2.2.2])
      have hX : 0 ≤ z.im / S := div_nonneg hη.le hS0.le
      have e1 : z.im = S * (z.im / S) := by field_simp
      have h0 := H.tau0_pos
      have hH := imhH_pos H.tau_pos h0
      refine ⟨⟨?_, ?_⟩, b1.trans (le_max_right _ _)⟩
      · calc _ ≤ τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * √τ' * (z.im / S) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hX
          _ ≤ τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * S * (z.im / S) := by gcongr
          _ = τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * z.im := by rw [mul_assoc, ← e1]
          _ ≤ _ := b2
      · calc _ ≤ τ₀⁻¹ / τ' ^ 2 * z.im := b3
          _ = τ₀⁻¹ / τ' ^ 2 * S * (z.im / S) := by rw [mul_assoc, ← e1]
          _ ≤ τ₀⁻¹ / τ' ^ 2 * √(τ' + τ⁻¹) * (z.im / S) := by gcongr
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hX

/-- Every point of `Θ^all` off the support has a tag `c`, with `g ≥ √κ̂` on its subdomain. -/
theorem outside_tag (H : RegularModel B A τ₀ τ atoms l u) {τA ε : ℝ} (hτA : 0 < τA) {z : ℂ}
    (hz : z ∈ allEps atoms τ τA ε n) (hE : z.re ∉ (detLaw B A).support) :
    ∃ c : Option (Bool × ι), z ∈ subDom (detLaw B A) atoms l u τ (tauP τ₀ τ τA) τA ε n c ∧
      √(kapHat (detLaw B A) (tauP τ₀ τ τA) z.re) ≤ subG l u c z := by
  obtain ⟨h1, h2, -⟩ := outside_location H hτA hz hE
  rcases lt_or_ge (Metric.infDist z.re (detLaw B A).support) (tauP τ₀ τ τA) with h | h
  · obtain ⟨e, h3, -, -, h4⟩ := h1 h
    exact ⟨some e, h3, h4⟩
  · exact ⟨none, h2 h⟩

end Model

end AnisotropicLocalLaws
