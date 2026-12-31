import AnisotropicLocalLaws.Eigenvalues.OrderedEigenvalues

/-! # From counting errors to eigenvalue rigidity

`rigid_core` converts distance and index bounds into an edge rigidity estimate.
`EdgeData.right_rigid` applies a counting error and upper spectral confinement
near a regular greatest support point.
`EdgeData.left_rigid` gives the corresponding estimate at a regular least support point.
-/

open MeasureTheory Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace AnisotropicLocalLaws

/-- The rigidity constant `2 + 2(4 cntUp τ₀ τ/(3π))^{2/3}`. -/
noncomputable def rigC (τ₀ τ : ℝ) : ℝ :=
  2 + 2 * (((3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (1 / 3 : ℝ)) ^ 2)⁻¹

/-- If `w ≥ 1`, `w ≤ (4C/(3π))Nκ^{3/2}` and `κ ≤ 2N^ε w^{-1/3}N^{-2/3}`,
then `1 ≤ 2((3π/(4C))^{2/3})⁻¹ N^ε w^{-1/3}` for positive C and `N ≥ 1`. -/
theorem small_index {N C κ w ε : ℝ} (hN : 1 ≤ N) (hC : 0 < C) (hκ : 0 ≤ κ) (hw : 1 ≤ w)
    (h : w ≤ 4 * C / (3 * Real.pi) * (N * κ ^ (3 / 2 : ℝ)))
    (hD : κ ≤ 2 * (N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ))) :
    1 ≤ 2 * (((3 * Real.pi / (4 * C)) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ * (N ^ ε * w ^ (-(1 / 3) : ℝ)) := by
  have hpi := Real.pi_pos
  have h0 : 0 < N := by linarith
  have g := gap_scale (ε := 0) h0 hC hκ (by linarith : 0 < w) h
  rw [Real.rpow_zero, mul_one, one_mul] at g
  have hq : 0 < (3 * Real.pi / (4 * C)) ^ (1 / 3 : ℝ) := by positivity
  have hs0 : 0 < w ^ (-(1 / 3) : ℝ) := by positivity
  have hs1 : w ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
  have ha : 0 < N ^ ε := by positivity
  have hr : 0 < N ^ (-(2 / 3) : ℝ) := by positivity
  have e1 : N ^ 2 * (N ^ (-(2 / 3) : ℝ)) ^ 3 = 1 := by
    rw [← Real.rpow_natCast (N ^ (-(2 / 3) : ℝ)) 3, ← Real.rpow_mul h0.le,
      ← Real.rpow_natCast N 2, ← Real.rpow_add h0]
    norm_num
  generalize (3 * Real.pi / (4 * C)) ^ (1 / 3 : ℝ) = q at *
  generalize w ^ (-(1 / 3) : ℝ) = s at *
  generalize N ^ ε = a at *
  generalize N ^ (-(2 / 3) : ℝ) = r at *
  have h1 : q ^ 2 ≤ N ^ 2 * s ^ 2 * r ^ 2 * κ := by
    calc q ^ 2 ≤ (N * (s * r) * √κ) ^ 2 := pow_le_pow_left₀ hq.le g 2
      _ = N ^ 2 * s ^ 2 * r ^ 2 * √κ ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hκ]
  have h2 : q ^ 2 ≤ 2 * (a * s) := by
    calc q ^ 2 ≤ N ^ 2 * s ^ 2 * r ^ 2 * κ := h1
      _ ≤ N ^ 2 * s ^ 2 * r ^ 2 * (2 * (a * s * r)) := mul_le_mul_of_nonneg_left hD (by positivity)
      _ = 2 * (a * s) * s ^ 2 * (N ^ 2 * r ^ 3) := by ring
      _ = 2 * (a * s) * s ^ 2 := by rw [e1, mul_one]
      _ ≤ 2 * (a * s) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hs0.le hs1) (by positivity)
      _ = _ := mul_one _
  calc (1 : ℝ) = (q ^ 2)⁻¹ * q ^ 2 := (inv_mul_cancel₀ (by positivity)).symm
    _ ≤ (q ^ 2)⁻¹ * (2 * (a * s)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- Index and one-sided distance bounds give
`|x - κ| ≤ rigC τ₀ τ * N^{2ε} w^{-1/3}N^{-2/3}` under the stated positivity assumptions. -/
theorem rigid_core {N κ x w ε τ₀ τ : ℝ} (h0 : 0 < τ₀) (h1 : 0 < τ) (hN : 1 ≤ N) (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) (hw : 1 ≤ w)
    (h : w ≤ 4 * cntUp τ₀ τ / (3 * Real.pi) * (N * κ ^ (3 / 2 : ℝ)))
    (hin : x ≤ κ + N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ))
    (hout : N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ κ / 2 →
      κ - N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ x)
    (hbd : -N ^ (-(2 / 3) + ε) ≤ x) :
    |x - κ| ≤ rigC τ₀ τ * N ^ (2 * ε) * (w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ)) := by
  have hN0 : 0 < N := by linarith
  have hC := cntUp_pos h0 h1
  have hsi := small_index (ε := ε) hN hC hκ hw h
  have e1 : N ^ (2 * ε) = N ^ ε * N ^ ε := by rw [← Real.rpow_add hN0]; ring_nf
  have e2 : N ^ (-(2 / 3) + ε) = N ^ (-(2 / 3) : ℝ) * N ^ ε := Real.rpow_add hN0 _ _
  have hb : 0 < 2 * (((3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ := by
    have := Real.pi_pos
    positivity
  have ha1 : 1 ≤ N ^ ε := Real.one_le_rpow hN hε
  have hs : 0 < w ^ (-(1 / 3) : ℝ) := by positivity
  have hr : 0 < N ^ (-(2 / 3) : ℝ) := by positivity
  rw [e2] at hbd
  rw [rigC, e1]
  generalize 2 * (((3 * Real.pi / (4 * cntUp τ₀ τ)) ^ (1 / 3 : ℝ)) ^ 2)⁻¹ = b at *
  generalize w ^ (-(1 / 3) : ℝ) = s at *
  generalize N ^ ε = a at *
  generalize N ^ (-(2 / 3) : ℝ) = r at *
  have hsr : 0 < s * r := by positivity
  have ha : 0 < a := by linarith
  have k1 : a * s * r ≤ a * a * (s * r) := by
    calc a * s * r = 1 * (a * (s * r)) := by ring
      _ ≤ a * (a * (s * r)) := mul_le_mul_of_nonneg_right ha1 (by positivity)
      _ = _ := by ring
  have k2 : 0 ≤ b * (a * a) * (s * r) := by positivity
  have k3 : (2 + b) * (a * a) * (s * r) = 2 * (a * a * (s * r)) + b * (a * a) * (s * r) := by ring
  have k4 : 0 < a * a * (s * r) := by positivity
  rw [k3, abs_le]
  constructor
  · rcases le_or_gt (a * s * r) (κ / 2) with hc | hc
    · linarith [hout hc]
    · have k5 := hsi (by linarith)
      have k6 : r * a ≤ b * (a * a) * (s * r) := by
        calc r * a = 1 * (r * a) := (one_mul _).symm
          _ ≤ b * (a * s) * (r * a) := mul_le_mul_of_nonneg_right k5 (by positivity)
          _ = _ := by ring
      linarith
  · linarith

section Matrix
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  {B : Matrix p p ℝ} {A : Matrix n n ℝ} {τ₀ τ e he : ℝ}

/-- `D = N^ε w^{-1/3} N^{-2/3} ≤ N^{-2/3+ε}` for `w ≥ 1`. -/
theorem gap_le {N w ε : ℝ} (hN : 0 < N) (hw : 1 ≤ w) :
    0 ≤ N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ∧
      N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ N ^ (-(2 / 3) + ε) := by
  have h1 : w ^ (-(1 / 3) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
  refine ⟨by positivity, ?_⟩
  calc N ^ ε * w ^ (-(1 / 3) : ℝ) * N ^ (-(2 / 3) : ℝ) ≤ N ^ ε * 1 * N ^ (-(2 / 3) : ℝ) := by
        gcongr
    _ = _ := by rw [mul_one, mul_comm, ← Real.rpow_add hN]

/-- Near a regular greatest support point, a counting error bounded by `cntRate * n^ε`
and upper spectral confinement imply
`|λ_j - γ_j| ≤ rigC * n^{2ε} j^{-1/3}n^{-2/3}` for classical locations in the edge window. -/
theorem EdgeData.right_rigid (H : EdgeData B A τ₀ τ e he)
    (hmax : IsGreatest (detLaw B A).support e) {M : Matrix p p ℂ} (hM : M.IsHermitian)
    {τ' ε U : ℝ} (hτT : τ' ≤ edgeTau τ₀ τ) (hε : 0 ≤ ε)
    (hU : U ≤ cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε)
    (hD : (Fintype.card n : ℝ) ^ (-(2 / 3) + ε) ≤ τ' / 2)
    (hcount : ∀ E : ℝ, e - τ' ≤ E → |(eigCount hM E : ℝ) - detCount B A E| ≤ U)
    (hsp : ∀ j, hM.eigenvalues j < e + (Fintype.card n : ℝ) ^ (-(2 / 3) + ε))
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card p)
    (hγ : e - τ' / 2 ≤ classLoc (detLaw B A) (Fintype.card p) j) :
    |ordEig hM j - classLoc (detLaw B A) (Fintype.card p) j| ≤
      rigC τ₀ τ * (Fintype.card n : ℝ) ^ (2 * ε) *
        ((j : ℝ) ^ (-(1 / 3) : ℝ) * (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨_, _⟩ := H.nonempty
  have hn0 := H.card_pos.2
  have hn1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card n)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hpow : 0 < (Fintype.card n : ℝ) ^ (-(2 / 3) + ε) := by positivity
  have hγT : e - edgeTau τ₀ τ ≤ classLoc (detLaw B A) (Fintype.card p) j := by linarith
  obtain ⟨hle, -, -, hup⟩ := H.right_index hmax hj hjp hγT
  obtain ⟨m1, m2⟩ := H.right_mass_lower hmax hj hjp hγT (ε := ε) rfl
  obtain ⟨d0, d1⟩ := gap_le (ε := ε) hn0 hj1
  have core := rigid_core (x := e - ordEig hM j) H.tau0_pos H.tau_pos hn1 hε (sub_nonneg.mpr hle)
    hj1 hup
  set g := classLoc (detLaw B A) (Fintype.card p) j with hg
  set D := (Fintype.card n : ℝ) ^ ε * (j : ℝ) ^ (-(1 / 3) : ℝ) *
    (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) with hDdef
  have e1 : |ordEig hM j - g| = |e - ordEig hM j - (e - g)| := by
    rw [← abs_neg]; congr 1; ring
  rw [e1]
  refine core ?_ ?_ ?_
  · -- lower bound of `λ_j`
    by_contra hc
    have h1 : ¬g - D ≤ ordEig hM j := fun h => hc (by linarith)
    rw [← le_eigCount_iff hM hj hjp, not_le] at h1
    have h2 := (m1 (by linarith)).2
    have h3 := (abs_le.mp (hcount (g - D) (by linarith))).1
    have h4 : (eigCount hM (g - D) : ℝ) + 1 ≤ j := by exact_mod_cast h1
    rw [detCount] at h3
    linarith
  · -- upper bound of `λ_j` when `D ≤ κ_j/2`
    intro hs
    by_contra hc
    have h1 : g + D ≤ ordEig hM j := by linarith
    rw [← le_eigCount_iff hM hj hjp] at h1
    have h2 := (m2 hs).2
    have h3 := (abs_le.mp (hcount (g + D) (by linarith))).2
    have h4 : (j : ℝ) ≤ eigCount hM (g + D) := by exact_mod_cast h1
    rw [detCount] at h3
    linarith
  · obtain ⟨i, hi⟩ := exists_ordEig hM hj hjp
    rw [hi]
    linarith [hsp i]

/-- Near a regular least support point, a lower counting error and spectral confinement
imply `|λ_j - γ_j| ≤ rigC * n^{2ε}(p + 1 - j)^{-1/3}n^{-2/3}`
for classical locations in the edge window. -/
theorem EdgeData.left_rigid (H : EdgeData B A τ₀ τ e he)
    (hmin : IsLeast (detLaw B A).support e) {M : Matrix p p ℂ} (hM : M.IsHermitian)
    {τ' ε U : ℝ} (hτT : τ' ≤ edgeTau τ₀ τ) (hε : 0 ≤ ε)
    (hU : U ≤ cntRate τ₀ τ * (Fintype.card n : ℝ) ^ ε)
    (hD : (Fintype.card n : ℝ) ^ (-(2 / 3) + ε) ≤ τ' / 2)
    (hcount : ∀ E : ℝ, E ≤ e + τ' → |(lowCount hM E : ℝ) - lowDet B A E| ≤ U)
    (hsp : ∀ j, e - (Fintype.card n : ℝ) ^ (-(2 / 3) + ε) < hM.eigenvalues j)
    {j : ℕ} (hj : 1 ≤ j) (hjp : j ≤ Fintype.card p)
    (hγ : classLoc (detLaw B A) (Fintype.card p) j ≤ e + τ' / 2) :
    |ordEig hM j - classLoc (detLaw B A) (Fintype.card p) j| ≤
      rigC τ₀ τ * (Fintype.card n : ℝ) ^ (2 * ε) *
        (((Fintype.card p : ℝ) + 1 - j) ^ (-(1 / 3) : ℝ) *
          (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ)) := by
  obtain ⟨_, _⟩ := H.nonempty
  have hn0 := H.card_pos.2
  have hn1 : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card n)
  have hjp' : (j : ℝ) ≤ Fintype.card p := by exact_mod_cast hjp
  have hw1 : (1 : ℝ) ≤ (Fintype.card p : ℝ) + 1 - j := by linarith
  have hpow : 0 < (Fintype.card n : ℝ) ^ (-(2 / 3) + ε) := by positivity
  have hγT : classLoc (detLaw B A) (Fintype.card p) j ≤ e + edgeTau τ₀ τ := by linarith
  obtain ⟨hle, -, -, hup⟩ := H.left_index hmin hj hjp hγT
  obtain ⟨m1, m2⟩ := H.left_mass_lower hmin hj hjp hγT (ε := ε) rfl
  obtain ⟨d0, d1⟩ := gap_le (ε := ε) hn0 hw1
  have core := rigid_core (x := ordEig hM j - e) H.tau0_pos H.tau_pos hn1 hε (sub_nonneg.mpr hle)
    hw1 hup
  have hidx : ((Fintype.card p + 1 - j : ℕ) : ℝ) = (Fintype.card p : ℝ) + 1 - j := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  set g := classLoc (detLaw B A) (Fintype.card p) j with hg
  set D := (Fintype.card n : ℝ) ^ ε * ((Fintype.card p : ℝ) + 1 - j) ^ (-(1 / 3) : ℝ) *
    (Fintype.card n : ℝ) ^ (-(2 / 3) : ℝ) with hDdef
  have e1 : |ordEig hM j - g| = |ordEig hM j - e - (g - e)| := by congr 1; ring
  rw [e1]
  refine core ?_ ?_ ?_
  · by_contra hc
    have h1 : ¬ordEig hM j ≤ g + D := fun h => hc (by linarith)
    rw [← le_lowCount_iff hM hj hjp, not_le] at h1
    have h2 := (m1 (by linarith)).2
    have h3 := (abs_le.mp (hcount (g + D) (by linarith))).1
    have h4 : (lowCount hM (g + D) : ℝ) + 1 ≤ ((Fintype.card p + 1 - j : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [hidx] at h4
    rw [lowDet] at h3
    linarith
  · intro hs
    by_contra hc
    have h1 : ordEig hM j ≤ g - D := by linarith
    rw [← le_lowCount_iff hM hj hjp] at h1
    have h2 := (m2 hs).2
    have h3 := (abs_le.mp (hcount (g - D) (by linarith))).2
    have h4 : ((Fintype.card p + 1 - j : ℕ) : ℝ) ≤ lowCount hM (g - D) := by exact_mod_cast h1
    rw [hidx] at h4
    rw [lowDet] at h3
    linarith
  · obtain ⟨i, hi⟩ := exists_ordEig hM hj hjp
    rw [hi]
    linarith [hsp i]

end Matrix

end AnisotropicLocalLaws
