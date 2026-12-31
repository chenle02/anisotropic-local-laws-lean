import AnisotropicLocalLaws.Stability.Domains

/-! # Finite vertical segments in spectral slabs

`DomLab` and `Lev` represent domain points above a size and height threshold.
`levTp` raises a point to the preceding slab, preserving its real part.
`levSeg` represents the discrete vertical segment as a finite set; the remaining declarations
bound its size and describe predecessors and descending grid sequences.
-/

open Filter Finset

namespace AnisotropicLocalLaws

/-- The labels of the domain `S` for `n ≥ N`: its points. -/
abbrev DomLab (N : ℕ) (S : ℕ → Set ℂ) (n : ℕ) : Type := {z : ℂ // N ≤ n ∧ z ∈ S n}

/-- The labels of `𝒮^{≥k}` for `n ≥ N`: the points of `S n` with `η ≥ n^{-kδ₀}`. -/
abbrev Lev (N : ℕ) (S : ℕ → Set ℂ) (δ₀ : ℝ) (k n : ℕ) : Type :=
  {z : ℂ // N ≤ n ∧ z ∈ S n ∧ (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ z.im}

/-- The conditions on the threshold: `N ≥ 1` and `1 + N^{-5} ≤ τ⁻¹`. -/
def GridOK (τ : ℝ) (N : ℕ) : Prop := 1 ≤ N ∧ 1 + mesh N ≤ τ⁻¹

/-- For `τ ∈ (0, 1)`, `ε > 0` and any `M` there is an admissible threshold `N ≥ M` with
`N^{-5} ≤ ε`. -/
theorem exists_gridOK {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, GridOK τ N ∧ M ≤ N ∧ mesh N ≤ ε := by
  have h1 : 1 < τ⁻¹ := (one_lt_inv₀ hτ0).mpr hτ1
  obtain ⟨N, a, b, c⟩ := exists_mesh_le M (lt_min hε (sub_pos.mpr h1))
  refine ⟨N, ⟨a, ?_⟩, b, c.trans (min_le_left _ _)⟩
  linarith [c.trans (min_le_right _ _)]

theorem GridOK.one_le {τ : ℝ} {N n : ℕ} (h : GridOK τ N) (hn : N ≤ n) : 1 ≤ n := h.1.trans hn

theorem GridOK.top {τ : ℝ} {N n : ℕ} (h : GridOK τ N) (hn : N ≤ n) : 1 + mesh n ≤ τ⁻¹ := by
  have := mesh_anti h.1 hn
  linarith [h.2]

section Lev
variable {τ δ₀ : ℝ} {N : ℕ} {S : ℕ → Set ℂ} {k n : ℕ}

/-- Every point of `𝒮^{≥k}` is a label, for `n ≥ N`. -/
theorem exists_lev (hδ : 0 ≤ δ₀) (hN : 1 ≤ N) (hn : N ≤ n) {z : ℂ} (hz : z ∈ slabGe S δ₀ n k) :
    ∃ u : Lev N S δ₀ k n, u.1 = z := by
  rw [slabGe_eq S hδ (hN.trans hn)] at hz
  exact ⟨⟨z, hn, hz⟩, rfl⟩

/-! ### Slab heights and projections -/

theorem lev_low (V : VertDom τ S) (u : Lev N S δ₀ k n) : (n : ℝ) ^ (-1 + τ) ≤ u.1.im :=
  V.low n _ u.2.2.1

/-- `Im z ≥ n⁻¹` on the domain. -/
theorem lab_im_inv (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (hn : N ≤ n) {z : ℂ}
    (hz : z ∈ S n) : (n : ℝ)⁻¹ ≤ z.im := by
  refine le_trans ?_ (V.low n z hz)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.trans hn) (by linarith)

theorem lev_im_inv (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    (n : ℝ)⁻¹ ≤ u.1.im := lab_im_inv hτ hN V u.2.1 u.2.2.1

/-- Points of the initial slab have height at least one. -/
theorem lev_zero_im (u : Lev N S δ₀ 0 n) : 1 ≤ u.1.im := by simpa using u.2.2.2

open Classical in
/-- `top`: the point already lies in `𝒮^{≥k}`. -/
noncomputable def levTop (u : Lev N S δ₀ (k + 1) n) : Bool :=
  decide ((n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ u.1.im)

theorem levTop_true {u : Lev N S δ₀ (k + 1) n} :
    levTop u = true ↔ (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ u.1.im := by simp [levTop]

theorem levTop_false {u : Lev N S δ₀ (k + 1) n} :
    levTop u = false ↔ u.1.im < (n : ℝ) ^ (-((k : ℝ) * δ₀)) := by simp [levTop]

/-- `n^{-kδ₀} ≤ τ⁻¹`. -/
theorem lev_le_top (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (hn : N ≤ n) (k : ℕ) :
    (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ τ⁻¹ := by
  have h1 := lev_le_one hδ (hN.one_le hn) k
  have h2 := hN.top hn
  have h3 := mesh_pos (hN.one_le hn)
  linarith

open Classical in
/-- `tp`: a point of `𝒮^{≥k+1}` goes to itself if it lies in `𝒮^{≥k}`, and else to the top
`E + i n^{-kδ₀}` of its vertical segment in the slab `𝒮_{k+1}`. -/
noncomputable def levTp (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (V : VertDom τ S)
    (u : Lev N S δ₀ (k + 1) n) : Lev N S δ₀ k n :=
  if h : (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ u.1.im then ⟨u.1, u.2.1, u.2.2.1, h⟩
  else ⟨⟨u.1.re, (n : ℝ) ^ (-((k : ℝ) * δ₀))⟩, u.2.1,
    V.vert n u.1 _ u.2.2.1 rfl (not_le.mp h).le (lev_le_top hδ hN u.2.1 k), le_rfl⟩

/-- Projection to the preceding slab preserves the real part. -/
theorem levTp_re (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ (k + 1) n) :
    (levTp hδ hN V u).1.re = u.1.re := by
  unfold levTp; split <;> rfl

/-- Projection to the preceding slab does not lower the height. -/
theorem levTp_im (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ (k + 1) n) :
    u.1.im ≤ (levTp hδ hN V u).1.im := by
  unfold levTp; split
  · exact le_rfl
  · next h => exact (not_le.mp h).le

/-- Projection fixes a point already in the preceding slab. -/
theorem levTp_top (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ (k + 1) n)
    (h : levTop u = true) : (levTp hδ hN V u).1 = u.1 := by
  unfold levTp; rw [dite_eq_left (levTop_true.mp h)]

/-- Projection raises the height by at most a factor of `n^{δ₀}`. -/
theorem levTp_ratio (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ (k + 1) n) :
    (levTp hδ hN V u).1.im ≤ (n : ℝ) ^ δ₀ * u.1.im := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hN.one_le u.2.1
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ δ₀ := Real.one_le_rpow hn hδ
  unfold levTp; split
  · exact le_mul_of_one_le_left (V.im_pos n _ u.2.2.1).le h1
  · have e : (n : ℝ) ^ (-((k : ℝ) * δ₀)) =
        (n : ℝ) ^ δ₀ * (n : ℝ) ^ (-(((k + 1 : ℕ) : ℝ) * δ₀)) := by
      rw [← Real.rpow_add h0]; congr 1; push_cast; ring
    change (n : ℝ) ^ (-((k : ℝ) * δ₀)) ≤ _
    rw [e]
    exact mul_le_mul_of_nonneg_left u.2.2.2 (by linarith)

/-! ### The segment `𝓛(z)` -/

/-- `𝓛(u)` inside the labels of `𝒮^{≥k}`. -/
def levSegSet (u : Lev N S δ₀ k n) : Set (Lev N S δ₀ k n) :=
  {w | w = u ∨ (w.1.re = u.1.re ∧ u.1.im ≤ w.1.im ∧ ∃ m : ℕ, w.1.im = m * mesh n)}

theorem floor_grid {h x : ℝ} (hh : 0 < h) {m : ℕ} (hx : x = m * h) : ⌊x / h⌋₊ = m := by
  rw [hx, mul_div_assoc, div_self hh.ne', mul_one, Nat.floor_natCast]

theorem levSegSet_inj (hN : 1 ≤ N) (u : Lev N S δ₀ k n) :
    Set.InjOn (fun w : Lev N S δ₀ k n => ⌊w.1.im / mesh n⌋₊) (levSegSet u \ {u}) := by
  have hh := mesh_pos (hN.trans u.2.1)
  rintro w ⟨hw, hwu⟩ w' ⟨hw', hwu'⟩ he
  rcases hw with rfl | ⟨r1, -, m, hm⟩
  · exact absurd rfl hwu
  rcases hw' with rfl | ⟨r2, -, m', hm'⟩
  · exact absurd rfl hwu'
  have he' : ⌊w.1.im / mesh n⌋₊ = ⌊w'.1.im / mesh n⌋₊ := he
  rw [floor_grid hh hm, floor_grid hh hm'] at he'
  exact Subtype.ext (Complex.ext (r1.trans r2.symm) (by rw [hm, hm', he']))

theorem levSegSet_maps (hN : 1 ≤ N) (V : VertDom τ S) (u w : Lev N S δ₀ k n) :
    ⌊w.1.im / mesh n⌋₊ ∈ (Finset.range (⌊τ⁻¹ / mesh n⌋₊ + 1) : Finset ℕ) := by
  have hh := mesh_pos (hN.trans u.2.1)
  rw [Finset.mem_range, Nat.lt_succ_iff]
  exact Nat.floor_le_floor (div_le_div_of_nonneg_right (V.high n _ w.2.2.1) hh.le)

theorem levSegSet_finite (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    (levSegSet u).Finite := by
  refine Set.Finite.of_sdiff (Set.Finite.of_injOn (t := ↑(Finset.range (⌊τ⁻¹ / mesh n⌋₊ + 1)))
    (fun w _ => levSegSet_maps hN V u w) (levSegSet_inj hN u) (Finset.finite_toSet _))
    (Set.finite_singleton u)

/-- The segment `𝓛(u)` as a `Finset` of labels of `𝒮^{≥k}`. -/
noncomputable def levSeg (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    Finset (Lev N S δ₀ k n) := (levSegSet_finite hN V u).toFinset

theorem mem_levSeg {hN : 1 ≤ N} {V : VertDom τ S} {u w : Lev N S δ₀ k n} :
    w ∈ levSeg hN V u ↔
      w = u ∨ (w.1.re = u.1.re ∧ u.1.im ≤ w.1.im ∧ ∃ m : ℕ, w.1.im = m * mesh n) := by
  rw [levSeg, Set.Finite.mem_toFinset]; rfl

/-- Every point belongs to its own discrete vertical segment. -/
theorem self_mem_levSeg (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    u ∈ levSeg hN V u := mem_levSeg.mpr (Or.inl rfl)

/-- The segment above a point in a segment is contained in that segment. -/
theorem levSeg_subset (hN : 1 ≤ N) (V : VertDom τ S) (u w : Lev N S δ₀ k n)
    (hw : w ∈ levSeg hN V u) : levSeg hN V w ⊆ levSeg hN V u := by
  intro x hx
  rcases mem_levSeg.mp hw with rfl | ⟨h1, h2, -⟩
  · exact hx
  rcases mem_levSeg.mp hx with rfl | ⟨h1', h2', h3'⟩
  · exact hw
  · exact mem_levSeg.mpr (Or.inr ⟨h1'.trans h1, h2.trans h2', h3'⟩)

/-- Every other point of the segment above w has strictly greater height. -/
theorem levSeg_high (hN : 1 ≤ N) (V : VertDom τ S) (w w' : Lev N S δ₀ k n)
    (h : w' ∈ levSeg hN V w) : w' = w ∨ w.1.im < w'.1.im := by
  rcases mem_levSeg.mp h with h | ⟨h1, h2, -⟩
  · exact Or.inl h
  · rcases h2.lt_or_eq with h3 | h3
    · exact Or.inr h3
    · exact Or.inl (Subtype.ext (Complex.ext h1 h3.symm))

/-- `|𝓛(z)| ≤ τ⁻¹ n⁵ + 2`. -/
theorem levSeg_card (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    ((levSeg hN V u).card : ℝ) ≤ τ⁻¹ * (n : ℝ) ^ 5 + 2 := by
  classical
  have h1 : ((levSeg hN V u).erase u).card ≤ (Finset.range (⌊τ⁻¹ / mesh n⌋₊ + 1)).card := by
    refine Finset.card_le_card_of_injOn _ (fun w _ => levSegSet_maps hN V u w) ?_
    refine (levSegSet_inj hN u).mono fun w hw => ?_
    have hw' := Finset.mem_erase.mp (Finset.mem_coe.mp hw)
    exact ⟨mem_levSeg.mp hw'.2, hw'.1⟩
  have h2 := Finset.card_erase_add_one (self_mem_levSeg hN V u)
  rw [Finset.card_range] at h1
  have h3 : (levSeg hN V u).card ≤ ⌊τ⁻¹ / mesh n⌋₊ + 2 := by omega
  have h4 : ((levSeg hN V u).card : ℝ) ≤ (⌊τ⁻¹ / mesh n⌋₊ : ℝ) + 2 := by exact_mod_cast h3
  have h5 : (⌊τ⁻¹ / mesh n⌋₊ : ℝ) ≤ τ⁻¹ / mesh n :=
    Nat.floor_le (div_nonneg (inv_nonneg.mpr hτ) (mesh_pos (hN.trans u.2.1)).le)
  have e : τ⁻¹ / mesh n = τ⁻¹ * (n : ℝ) ^ 5 := by rw [mesh_eq, div_inv_eq_mul]
  rw [← e]; linarith

/-- For all sufficiently large n, every discrete segment has at most n⁶ points. -/
theorem levSeg_card_le (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Lev N S δ₀ k n,
      ((levSeg hN V u).card : ℝ) ≤ (n : ℝ) ^ (6 : ℝ) := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [h.eventually_ge_atTop (τ⁻¹ + 2), h.eventually_ge_atTop 1] with n h1 h2 u
  refine (levSeg_card hτ hN V u).trans ?_
  have e : (n : ℝ) ^ (6 : ℝ) = (n : ℝ) * (n : ℝ) ^ 5 := by norm_cast; ring
  have h5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ h2
  rw [e]
  nlinarith

/-! ### Predecessors -/

open Classical in
/-- `pred`: the next multiple of `n^{-5}` above, if it is at most `τ⁻¹`. -/
noncomputable def levPred (hN : 1 ≤ N) (V : VertDom τ S) (w : Lev N S δ₀ k n) : Lev N S δ₀ k n :=
  if h : nextIm (mesh n) w.1.im ≤ τ⁻¹ then
    have h1 := (nextIm_spec (mesh_pos (hN.trans w.2.1)) (V.im_pos n _ w.2.2.1).le).1.le
    ⟨⟨w.1.re, nextIm (mesh n) w.1.im⟩, w.2.1, V.vert n w.1 _ w.2.2.1 rfl h1 h, w.2.2.2.trans h1⟩
  else w

/-- A segment point below the preceding slab has a predecessor in the same segment,
strictly higher and at distance at most n⁻⁵. -/
theorem levPred_spec (hδ : 0 ≤ δ₀) (hN : GridOK τ N) (V : VertDom τ S)
    (u w : Lev N S δ₀ (k + 1) n) (hw : w ∈ levSeg hN.1 V u) (ht : levTop w = false) :
    levPred hN.1 V w ∈ levSeg hN.1 V u ∧ w.1.im < (levPred hN.1 V w).1.im ∧
      ‖w.1 - (levPred hN.1 V w).1‖ ≤ (n : ℝ) ^ (-5 : ℝ) := by
  have hh := mesh_pos (hN.one_le w.2.1)
  obtain ⟨h1, h2⟩ := nextIm_spec hh (V.im_pos n _ w.2.2.1).le
  have h3 : nextIm (mesh n) w.1.im ≤ τ⁻¹ := by
    have := (levTop_false.mp ht).le.trans (lev_le_one hδ (hN.one_le w.2.1) k)
    linarith [hN.top w.2.1]
  have hre : w.1.re = u.1.re := by
    rcases mem_levSeg.mp hw with rfl | h
    · rfl
    · exact h.1
  have him : u.1.im ≤ w.1.im := by
    rcases mem_levSeg.mp hw with rfl | h
    · exact le_rfl
    · exact h.2.1
  have e : (levPred hN.1 V w).1 = ⟨w.1.re, nextIm (mesh n) w.1.im⟩ := by
    unfold levPred; rw [dite_eq_left h3]
  refine ⟨mem_levSeg.mpr (Or.inr ⟨?_, ?_, ?_⟩), ?_, ?_⟩
  · rw [e]; exact hre
  · rw [e]; exact him.trans h1.le
  · rw [e]; exact ⟨_, rfl⟩
  · rw [e]; exact h1
  · rw [e, norm_sub_of_re_eq (z := w.1) (w := ⟨w.1.re, nextIm (mesh n) w.1.im⟩) rfl,
      abs_sub_comm, abs_of_pos (sub_pos.mpr h1)]
    change nextIm (mesh n) w.1.im - w.1.im ≤ mesh n
    linarith

/-! ### The grid `w_0, …, w_J` -/

/-- `J`: the number of steps from the top of the grid to `u`. -/
noncomputable def levJ (τ : ℝ) (u : Lev N S δ₀ k n) : ℕ := gridJ (mesh n) τ⁻¹ u.1.im

/-- `w_j`: the multiples of `n^{-5}` in `(η, τ⁻¹]`, downwards, then `u`. -/
noncomputable def levSeq (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) (j : ℕ) :
    Lev N S δ₀ k n :=
  have h := gridIm_mem (mesh_pos (hN.trans u.2.1)) (V.im_pos n _ u.2.2.1).le
    (V.high n _ u.2.2.1) j
  ⟨⟨u.1.re, gridIm (mesh n) τ⁻¹ u.1.im j⟩, u.2.1, V.vert n u.1 _ u.2.2.1 rfl h.1 h.2,
    u.2.2.2.trans h.1⟩

/-- Every point of the descending sequence belongs to the discrete segment. -/
theorem levSeq_mem (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) (j : ℕ) :
    levSeq hN V u j ∈ levSeg hN V u := by
  rcases gridIm_grid (mesh n) τ⁻¹ u.1.im j with h | h
  · exact mem_levSeg.mpr (Or.inl (Subtype.ext (Complex.ext rfl h)))
  · exact mem_levSeg.mpr (Or.inr ⟨rfl, (gridIm_mem (mesh_pos (hN.trans u.2.1))
      (V.im_pos n _ u.2.2.1).le (V.high n _ u.2.2.1) j).1, h⟩)

/-- The last point of the descending sequence is its prescribed endpoint. -/
theorem levSeq_last (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    levSeq hN V u (levJ τ u) = u :=
  Subtype.ext (Complex.ext rfl (gridIm_last _ _ _))

/-- The first point of the descending sequence has height at least one. -/
theorem levSeq_top (hN : GridOK τ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) :
    1 ≤ (levSeq hN.1 V u 0).1.im :=
  gridIm_top (mesh_pos (hN.one_le u.2.1)) (V.im_pos n _ u.2.2.1).le (hN.top u.2.1)

/-- Successive heights strictly decrease by at most n⁻⁵. -/
theorem levSeq_step (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) {j : ℕ}
    (hj : j < levJ τ u) :
    (levSeq hN V u (j + 1)).1.im < (levSeq hN V u j).1.im ∧
      (levSeq hN V u j).1.im - (levSeq hN V u (j + 1)).1.im ≤ mesh n :=
  gridIm_step (mesh_pos (hN.trans u.2.1)) (V.im_pos n _ u.2.2.1).le (inv_nonneg.mpr hτ) hj

theorem levSeq_dist (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) {j : ℕ}
    (hj : j < levJ τ u) : ‖(levSeq hN V u (j + 1)).1 - (levSeq hN V u j).1‖ ≤ mesh n := by
  obtain ⟨h1, h2⟩ := levSeq_step hτ hN V u hj
  rw [norm_sub_of_re_eq (z := (levSeq hN V u (j + 1)).1) (w := (levSeq hN V u j).1) rfl,
    abs_sub_comm, abs_of_pos (sub_pos.mpr h1)]
  exact h2

/-- The distance between successive points, divided by the product of their heights,
is at most n⁻³. -/
theorem levSeq_gap (hτ : 0 ≤ τ) (hN : 1 ≤ N) (V : VertDom τ S) (u : Lev N S δ₀ k n) {j : ℕ}
    (hj : j < levJ τ u) :
    ‖(levSeq hN V u (j + 1)).1 - (levSeq hN V u j).1‖ *
      ((levSeq hN V u (j + 1)).1.im⁻¹ * (levSeq hN V u j).1.im⁻¹) ≤ (n : ℝ) ^ (-3 : ℝ) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hN.trans u.2.1
  have hi : ∀ i, (levSeq hN V u i).1.im⁻¹ ≤ (n : ℝ) := fun i =>
    inv_le_of_inv_le₀ h0 (lev_im_inv hτ hN V _)
  have hp : ∀ i, 0 ≤ (levSeq hN V u i).1.im⁻¹ := fun i =>
    inv_nonneg.mpr (V.im_pos n _ (levSeq hN V u i).2.2.1).le
  calc _ ≤ mesh n * ((n : ℝ) * n) := by
        refine mul_le_mul (levSeq_dist hτ hN V u hj)
          (mul_le_mul (hi _) (hi _) (hp _) h0.le) (mul_nonneg (hp _) (hp _)) ?_
        exact (mesh_pos (hN.trans u.2.1)).le
    _ = (n : ℝ) ^ (-3 : ℝ) := by
        have e : (n : ℝ) * n = (n : ℝ) ^ (2 : ℝ) := by norm_cast; ring
        rw [e, mesh, ← Real.rpow_add h0]; norm_num

/-- For every positive ε and fixed C, `C n⁻³ ≤ ε` for all sufficiently large n. -/
theorem gap_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-3 : ℝ) ≤ ε := by
  have h : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-3 : ℝ)) atTop (nhds (C * 0)) :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
      tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hε)

end Lev

end AnisotropicLocalLaws
