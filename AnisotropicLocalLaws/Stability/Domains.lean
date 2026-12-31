import AnisotropicLocalLaws.BoundedSupport.Subdomains
import AnisotropicLocalLaws.Stability.GridStability

/-! # Spectral domains and vertical grids

`ThetaAll` defines a bounded spectral domain separated from a specified atom set.
The exterior, edge and bulk domains impose further restrictions on the real part.
`slabGe_eq` describes unions of height slabs, and `segSet` defines a discrete vertical segment.
`gridIm` enumerates its heights in decreasing order.
-/

open Filter Finset

namespace AnisotropicLocalLaws

/-! ### The domains -/

/-- Positive heights between `n^{-1+τ}` and `τ⁻¹`, with `|E| ≤ τ⁻¹`
and distance at least τA from each specified atom. -/
def ThetaAll (τ τA : ℝ) (Atoms : ℕ → Set ℝ) (n : ℕ) : Set ℂ :=
  {z | 0 < z.im ∧ |z.re| ≤ τ⁻¹ ∧ (n : ℝ) ^ (-1 + τ) ≤ z.im ∧ z.im ≤ τ⁻¹ ∧
    ∀ a ∈ Atoms n, τA ≤ |z.re - a|}

/-- The part of the spectral domain with real part in I. -/
def ThetaStrip (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ z.re ∈ I n}

/-- The spectral domain restricted to real parts separated from Supp by at least τ'. -/
def ThetaOutN (τ τA τ' : ℝ) (Atoms Supp : ℕ → Set ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ ∀ x ∈ Supp n, τ' ≤ |z.re - x|}

/-- The spectral domain restricted by `|E - e_n| ≤ τ'`. -/
def ThetaEdgeN (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (e : ℕ → ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ |z.re - e n| ≤ τ'}

/-- The spectral domain restricted by `l_n + τ' ≤ E ≤ r_n - τ'`. -/
def ThetaBulkN (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (l r : ℕ → ℝ) (n : ℕ) : Set ℂ :=
  {z | z ∈ ThetaAll τ τA Atoms n ∧ (l n + τ' ≤ z.re ∧ z.re ≤ r n - τ')}

/-- A domain with bounded real parts and heights, containing every point directly above
one of its points up to height `τ⁻¹`. Heights are positive and at least `n^{-1+τ}`. -/
structure VertDom (τ : ℝ) (S : ℕ → Set ℂ) : Prop where
  im_pos : ∀ n z, z ∈ S n → 0 < z.im
  re_le : ∀ n z, z ∈ S n → |z.re| ≤ τ⁻¹
  low : ∀ n z, z ∈ S n → (n : ℝ) ^ (-1 + τ) ≤ z.im
  high : ∀ n z, z ∈ S n → z.im ≤ τ⁻¹
  vert : ∀ n z w, z ∈ S n → w.re = z.re → z.im ≤ w.im → w.im ≤ τ⁻¹ → w ∈ S n

theorem vertDom_strip (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) :
    VertDom τ (ThetaStrip τ τA Atoms I) where
  im_pos _ _ h := h.1.1
  re_le _ _ h := h.1.2.1
  low _ _ h := h.1.2.2.1
  high _ _ h := h.1.2.2.2.1
  vert n z w h hre h1 h2 := by
    obtain ⟨⟨a, b, c, -, d⟩, e⟩ := h
    refine ⟨⟨a.trans_le h1, hre ▸ b, c.trans h1, h2, ?_⟩, ?_⟩
    · intro x hx; rw [hre]; exact d x hx
    · rw [hre]; exact e

/-- The exterior domain is a spectral strip with real parts separated from Supp. -/
theorem thetaOut_eq_strip (τ τA τ' : ℝ) (Atoms Supp : ℕ → Set ℝ) :
    ThetaOutN τ τA τ' Atoms Supp =
      ThetaStrip τ τA Atoms (fun n => {E | ∀ x ∈ Supp n, τ' ≤ |E - x|}) := rfl

theorem thetaBulk_eq_strip (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (l r : ℕ → ℝ) :
    ThetaBulkN τ τA τ' Atoms l r =
      ThetaStrip τ τA Atoms (fun n => {E | l n + τ' ≤ E ∧ E ≤ r n - τ'}) := rfl

theorem vertDom_out (τ τA τ' : ℝ) (Atoms Supp : ℕ → Set ℝ) :
    VertDom τ (ThetaOutN τ τA τ' Atoms Supp) :=
  thetaOut_eq_strip τ τA τ' Atoms Supp ▸ vertDom_strip _ _ _ _

theorem vertDom_bulk (τ τA τ' : ℝ) (Atoms : ℕ → Set ℝ) (l r : ℕ → ℝ) :
    VertDom τ (ThetaBulkN τ τA τ' Atoms l r) :=
  thetaBulk_eq_strip τ τA τ' Atoms l r ▸ vertDom_strip _ _ _ _

/-! ### The slabs -/

/-- `𝒮_0 = {η ≥ 1}` and `𝒮_k = {n^{-kδ₀} ≤ η ≤ n^{-(k-1)δ₀}}` for `k ≥ 1`. -/
def slab (S : ℕ → Set ℂ) (δ₀ : ℝ) (n : ℕ) : ℕ → Set ℂ
  | 0 => {z | z ∈ S n ∧ 1 ≤ z.im}
  | k + 1 => {z | z ∈ S n ∧ (n : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * δ₀)) ≤ z.im ∧
      z.im ≤ (n : ℝ) ^ (-((k : ℝ) * δ₀))}

/-- `𝒮^{≥k} = ⋃_{j ≤ k} 𝒮_j`. -/
def slabGe (S : ℕ → Set ℂ) (δ₀ : ℝ) (n k : ℕ) : Set ℂ := ⋃ j ≤ k, slab S δ₀ n j

/-- For nonnegative δ₀ and `n ≥ 1`, the height `n^{-kδ₀}` is nonincreasing in k. -/
theorem lev_anti {δ₀ : ℝ} (hδ : 0 ≤ δ₀) {n : ℕ} (hn : 1 ≤ n) {j k : ℕ} (hjk : j ≤ k) :
    (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ (n : ℝ) ^ (-((j : ℝ) * δ₀)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have : (j : ℝ) ≤ k := by exact_mod_cast hjk
  exact Real.rpow_le_rpow_of_exponent_le hn' (by nlinarith)

theorem lev_le_one {δ₀ : ℝ} (hδ : 0 ≤ δ₀) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ 1 := by
  simpa using lev_anti hδ hn (Nat.zero_le k)

/-- **`𝒮^{≥k} = {z ∈ 𝒮 : η ≥ n^{-kδ₀}}`.** -/
theorem slabGe_eq (S : ℕ → Set ℂ) {δ₀ : ℝ} (hδ : 0 ≤ δ₀) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    slabGe S δ₀ n k = {z | z ∈ S n ∧ (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ z.im} := by
  ext z
  simp only [slabGe, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, hj, hz⟩
    refine ⟨?_, (lev_anti hδ hn hj).trans ?_⟩
    · cases j <;> exact hz.1
    · cases j with
      | zero => simpa using hz.2
      | succ j => exact hz.2.1
  · rintro ⟨hz, hk⟩
    induction k with
    | zero => exact ⟨0, le_rfl, hz, by simpa using hk⟩
    | succ k ih =>
      by_cases h : (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ z.im
      · obtain ⟨j, hj, hj'⟩ := ih h
        exact ⟨j, hj.trans (Nat.le_succ k), hj'⟩
      · exact ⟨k + 1, le_rfl, hz, hk, (not_le.mp h).le⟩

/-- For a vertical domain, the union of slabs is the whole domain once `kδ₀ ≥ 1`. -/
theorem slabGe_top {τ : ℝ} (hτ : 0 ≤ τ) {S : ℕ → Set ℂ} (V : VertDom τ S) {δ₀ : ℝ} (hδ : 0 ≤ δ₀)
    {n : ℕ} (hn : 1 ≤ n) {k : ℕ} (hk : 1 ≤ (k : ℝ) * δ₀) : slabGe S δ₀ n k = S n := by
  rw [slabGe_eq S hδ hn]
  ext z
  refine ⟨fun h => h.1, fun h => ⟨h, le_trans ?_ (V.low n z h)⟩⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)

/-! ### The vertical segment -/

/-- The mesh `n^{-5}`. -/
noncomputable def mesh (n : ℕ) : ℝ := (n : ℝ) ^ (-5 : ℝ)

/-- The point z together with points of S on the same vertical line, above z,
whose heights are multiples of `n⁻⁵`. -/
def segSet (τ : ℝ) (S : ℕ → Set ℂ) (n : ℕ) (z : ℂ) : Set ℂ :=
  {z} ∪ {w | w ∈ S n ∧ w.re = z.re ∧ (z.im ≤ w.im ∧ w.im ≤ τ⁻¹) ∧ ∃ m : ℕ, w.im = m * mesh n}

theorem mesh_pos {n : ℕ} (hn : 1 ≤ n) : 0 < mesh n :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem mesh_anti {N n : ℕ} (hN : 1 ≤ N) (hn : N ≤ n) : mesh n ≤ mesh N :=
  Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN) (by exact_mod_cast hn) (by norm_num)

theorem mesh_eq (n : ℕ) : mesh n = ((n : ℝ) ^ 5)⁻¹ := by
  unfold mesh
  rw [Real.rpow_neg (Nat.cast_nonneg n)]
  norm_cast

/-- `n^{-5} → 0`. -/
theorem mesh_tendsto : Tendsto mesh atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 5)).comp tendsto_natCast_atTop_atTop

/-- For every positive ε and integer M, choose `N ≥ max(M, 1)` with `mesh N ≤ ε`. -/
theorem exists_mesh_le (M : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, 1 ≤ N ∧ M ≤ N ∧ mesh N ≤ ε := by
  obtain ⟨N, h1, h2, h3⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop M).and
    (mesh_tendsto.eventually (ge_mem_nhds hε)))).exists
  exact ⟨N, h1, h2, h3⟩

theorem norm_sub_of_re_eq {z w : ℂ} (h : z.re = w.re) : ‖z - w‖ = |z.im - w.im| := by
  have : z - w = ((z.im - w.im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [h]
  rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-! ### Grid heights -/

/-- Number of steps of the grid from the top multiple of `h` below `T` down to `η`. -/
noncomputable def gridJ (h T η : ℝ) : ℕ := ⌊T / h⌋₊ - ⌊η / h⌋₊

/-- The height of the `j`-th point: the multiples of `h` in `(η, T]` in decreasing order, then
`η`. -/
noncomputable def gridIm (h T η : ℝ) (j : ℕ) : ℝ :=
  if j < gridJ h T η then ((⌊T / h⌋₊ - j : ℕ) : ℝ) * h else η

theorem gridIm_last (h T η : ℝ) : gridIm h T η (gridJ h T η) = η := by simp [gridIm]

theorem gridIm_of_lt {h T η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hT : 0 ≤ T) {j : ℕ}
    (hj : j < gridJ h T η) :
    gridIm h T η j = ((⌊T / h⌋₊ - j : ℕ) : ℝ) * h ∧ η < gridIm h T η j ∧ gridIm h T η j ≤ T := by
  have e : gridIm h T η j = ((⌊T / h⌋₊ - j : ℕ) : ℝ) * h := ite_eq_left hj
  refine ⟨e, ?_, ?_⟩
  · rw [e, ← div_lt_iff₀ hh, ← Nat.floor_lt (div_nonneg hη hh.le)]
    unfold gridJ at hj; omega
  · rw [e, ← le_div_iff₀ hh]
    refine le_trans ?_ (Nat.floor_le (div_nonneg hT hh.le))
    exact_mod_cast Nat.sub_le _ _

theorem gridIm_mem {h T η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hηT : η ≤ T) (j : ℕ) :
    η ≤ gridIm h T η j ∧ gridIm h T η j ≤ T := by
  by_cases hj : j < gridJ h T η
  · obtain ⟨-, h1, h2⟩ := gridIm_of_lt hh hη (hη.trans hηT) hj
    exact ⟨h1.le, h2⟩
  · have : gridIm h T η j = η := ite_eq_right hj
    rw [this]; exact ⟨le_rfl, hηT⟩

/-- Every grid height is `η` or a multiple of `h`. -/
theorem gridIm_grid (h T η : ℝ) (j : ℕ) :
    gridIm h T η j = η ∨ ∃ m : ℕ, gridIm h T η j = m * h := by
  by_cases hj : j < gridJ h T η
  · exact Or.inr ⟨_, ite_eq_left hj⟩
  · exact Or.inl (ite_eq_right hj)

/-- **The steps**: strictly down, by at most `h`. -/
theorem gridIm_step {h T η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hT : 0 ≤ T) {j : ℕ}
    (hj : j < gridJ h T η) :
    gridIm h T η (j + 1) < gridIm h T η j ∧ gridIm h T η j - gridIm h T η (j + 1) ≤ h := by
  obtain ⟨e, h1, -⟩ := gridIm_of_lt hh hη hT hj
  by_cases hj' : j + 1 < gridJ h T η
  · obtain ⟨e', -, -⟩ := gridIm_of_lt hh hη hT hj'
    have h2 : ⌊T / h⌋₊ - j = (⌊T / h⌋₊ - (j + 1)) + 1 := by unfold gridJ at hj'; omega
    rw [e, e', h2]; push_cast
    constructor <;> nlinarith
  · have e' : gridIm h T η (j + 1) = η := ite_eq_right hj'
    refine ⟨by rw [e']; exact h1, ?_⟩
    have h2 : ⌊T / h⌋₊ - j = ⌊η / h⌋₊ + 1 := by unfold gridJ at hj hj'; omega
    have h3 : (⌊η / h⌋₊ : ℝ) * h ≤ η := by
      rw [← le_div_iff₀ hh]; exact Nat.floor_le (div_nonneg hη hh.le)
    rw [e, e', h2]; push_cast; linarith

/-- **The top**: `Im w_0 ≥ 1` as soon as `1 + h ≤ T`. -/
theorem gridIm_top {h T η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) (hT : 1 + h ≤ T) :
    1 ≤ gridIm h T η 0 := by
  have hf : T / h < ⌊T / h⌋₊ + 1 := Nat.lt_floor_add_one _
  have h1 : T < (⌊T / h⌋₊ : ℝ) * h + h := by
    rw [div_lt_iff₀ hh] at hf; linarith
  by_cases hj : 0 < gridJ h T η
  · rw [(gridIm_of_lt hh hη (by linarith) hj).1, Nat.sub_zero]; linarith
  · have e : gridIm h T η 0 = η := ite_eq_right hj
    have h2 : (⌊T / h⌋₊ : ℝ) ≤ ⌊η / h⌋₊ := by
      exact_mod_cast (by unfold gridJ at hj; omega : ⌊T / h⌋₊ ≤ ⌊η / h⌋₊)
    have h3 : (⌊η / h⌋₊ : ℝ) * h ≤ η := by
      rw [← le_div_iff₀ hh]; exact Nat.floor_le (div_nonneg hη hh.le)
    rw [e]; nlinarith

/-- The next multiple of `h` strictly above `η`. -/
noncomputable def nextIm (h η : ℝ) : ℝ := ((⌊η / h⌋₊ + 1 : ℕ) : ℝ) * h

theorem nextIm_spec {h η : ℝ} (hh : 0 < h) (hη : 0 ≤ η) :
    η < nextIm h η ∧ nextIm h η ≤ η + h := by
  have h1 := Nat.lt_floor_add_one (η / h)
  have h2 : (⌊η / h⌋₊ : ℝ) * h ≤ η := by
    rw [← le_div_iff₀ hh]; exact Nat.floor_le (div_nonneg hη hh.le)
  rw [div_lt_iff₀ hh] at h1
  unfold nextIm; push_cast
  exact ⟨h1, by linarith⟩

end AnisotropicLocalLaws
