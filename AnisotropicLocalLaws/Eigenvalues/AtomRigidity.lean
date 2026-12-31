import AnisotropicLocalLaws.LinearAlgebra.RankFactor

/-! # Deterministic rigidity at an atom

`AtomEvent` requires a compressed covariance lower bound and a sample norm bound.
`atom_ker_eq` identifies the eigenspace of H at γ, and `atom_finrank_ker` computes its dimension.
`atom_rigidity` combines the dimension formula with exclusion of other eigenvalues
in a fixed interval around γ.
-/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {p n ι : Type*} [Fintype p] [Fintype n] [Fintype ι] [DecidableEq p] [DecidableEq n]
  [DecidableEq ι]

/-- Every eigenvalue of `UᵀZPZᵀU` is at least λ₀, and `‖Z‖ ≤ C₁`. -/
structure AtomEvent (Z : Matrix n p ℝ) (U : Matrix n ι ℝ) (P : Matrix p p ℝ) (lam₀ C₁ : ℝ) :
    Prop where
  lamMin : ∀ μ ∈ spectrum ℝ (Uᵀ * Z * P * Zᵀ * U), lam₀ ≤ μ
  norm_Z : ‖cx Z‖ ≤ C₁

/-- The atom isolation radius `min{τs/2, τ₀τsλ₀/(2(1 + C₁²))}`. -/
noncomputable def atomGapConst (τ₀ τs lam₀ C₁ : ℝ) : ℝ :=
  min (τs / 2) (τ₀ * τs * lam₀ / (2 * (1 + C₁ ^ 2)))

theorem atomGapConst_pos {τ₀ τs lam₀ : ℝ} (C₁ : ℝ) (h0 : 0 < τ₀) (hs : 0 < τs) (hl : 0 < lam₀) :
    0 < atomGapConst τ₀ τs lam₀ C₁ :=
  lt_min (by positivity) (by positivity)

/-- A lower bound for nonzero eigenvalues of the complexified matrix gives the same bound
on the real spectrum. -/
theorem spec_lower_of_cx_eigenvalues {A : Matrix n n ℝ} (hA : (cx A).IsHermitian) {c : ℝ}
    (h : ∀ i, hA.eigenvalues i ≠ 0 → c ≤ |hA.eigenvalues i|) :
    ∀ a ∈ spectrum ℝ A, a ≠ 0 → c ≤ |a| := by
  intro a ha h0
  have h1 : a ∈ spectrum ℝ (cx A) := by
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at ha ⊢
    have e : algebraMap ℝ (Matrix n n ℂ) a - cx A =
        Complex.ofRealHom.mapMatrix (algebraMap ℝ (Matrix n n ℝ) a - A) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij]
    rw [e, ← RingHom.map_det, ha, map_zero]
  rw [hA.spectrum_real_eq_range_eigenvalues] at h1
  obtain ⟨i, rfl⟩ := h1
  exact h i h0

section Core
variable {B P : Matrix p p ℝ} {A : Matrix n n ℝ} {Z : Matrix n p ℝ} {U : Matrix n ι ℝ}
  {Ar : Matrix ι ι ℝ} {γ lam₀ C₁ : ℝ}

theorem mem_ker_sub {M : Matrix p p ℝ} {γ : ℝ} {v : p → ℝ} :
    v ∈ LinearMap.ker (Matrix.toLin' (M - γ • 1)) ↔ M *ᵥ v = γ • v := by
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_eq_zero]

omit [DecidableEq n] in
/-- On AtomEvent, an eigenspace projection P gives `λ₀|w|² ≤ |PZᵀUw|²`. -/
theorem AtomEvent.le_sq (h : AtomEvent Z U P lam₀ C₁) (hP : KerProj B γ P) (w : ι → ℝ) :
    lam₀ * (w ⬝ᵥ w) ≤ (P *ᵥ (Zᵀ *ᵥ (U *ᵥ w))) ⬝ᵥ (P *ᵥ (Zᵀ *ᵥ (U *ᵥ w))) := by
  have hs : (Uᵀ * Z * P * Zᵀ * U)ᵀ = Uᵀ * Z * P * Zᵀ * U := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP.symm, Matrix.mul_assoc]
  refine ((lamMin_iff hs lam₀).mp h.lamMin w).trans (le_of_eq ?_)
  rw [← hP.dot, dotProduct_comm (P *ᵥ _), mulVec_dot, mulVec_dot, Matrix.transpose_transpose]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

omit [DecidableEq p] [DecidableEq n] in
theorem H_mulVec (hf : RankFactor A U Ar) (v : p → ℝ) :
    (Zᵀ * A * Z + B) *ᵥ v = Zᵀ *ᵥ (U *ᵥ (Ar *ᵥ (Uᵀ *ᵥ (Z *ᵥ v)))) + B *ᵥ v := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf.mulVec_eq]

omit [DecidableEq n] in
/-- On AtomEvent with positive λ₀, the kernel of `H - γI` is the intersection of
the kernels of `B - γI` and `UᵀZP`. -/
theorem atom_ker_eq (hB : Bᵀ = B) (hP : KerProj B γ P) (hf : RankFactor A U Ar)
    (hl : 0 < lam₀) (hev : AtomEvent Z U P lam₀ C₁) :
    LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1)) =
      LinearMap.ker (Matrix.toLin' (B - γ • 1)) ⊓
        LinearMap.ker (Matrix.toLin' (Uᵀ * Z * P)) := by
  ext v
  rw [Submodule.mem_inf, mem_ker_sub, mem_ker_sub, LinearMap.mem_ker, Matrix.toLin'_apply,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, H_mulVec hf]
  constructor
  · intro h
    set w := Ar *ᵥ (Uᵀ *ᵥ (Z *ᵥ v)) with hw
    have h1 := congrArg (fun x => P *ᵥ x) h
    simp only [Matrix.mulVec_add, hP.apply_B hB, Matrix.mulVec_smul, add_eq_right] at h1
    have h2 := hev.le_sq hP w
    rw [h1, dotProduct_zero] at h2
    have h3 : w = 0 := eq_zero_of_dot_self_le (nonpos_of_mul_nonpos_right h2 hl)
    have h4 : Uᵀ *ᵥ (Z *ᵥ v) = 0 := by
      refine Matrix.mulVec_injective_of_isUnit hf.unit ?_
      rw [← hw, h3, Matrix.mulVec_zero]
    have h5 : B *ᵥ v = γ • v := by
      rwa [h3, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add] at h
    exact ⟨h5, by rw [(hP.fix_iff v).mpr h5, h4]⟩
  · rintro ⟨h5, h4⟩
    rw [(hP.fix_iff v).mpr h5] at h4
    rw [h4, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, h5]

omit [DecidableEq n] in
/-- On AtomEvent with positive λ₀, `dim ker(H - γI) + rank A = dim ker(B - γI)`. -/
theorem atom_finrank_ker (hB : Bᵀ = B) (hP : KerProj B γ P) (hf : RankFactor A U Ar)
    (hl : 0 < lam₀) (hev : AtomEvent Z U P lam₀ C₁) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1))) + A.rank =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (B - γ • 1))) := by
  rw [atom_ker_eq hB hP hf hl hev, hf.rank_eq]
  set K := LinearMap.ker (Matrix.toLin' (B - γ • 1)) with hK
  set T := Matrix.toLin' (Uᵀ * Z * P) with hT
  -- `Uᵀ Z P Zᵀ U` is injective, hence surjective
  have hinj : Function.Injective (Matrix.toLin' (Uᵀ * Z * P * Zᵀ * U)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hs : (Uᵀ * Z * P * Zᵀ * U)ᵀ = Uᵀ * Z * P * Zᵀ * U := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hP.symm, Matrix.mul_assoc]
    have h := (lamMin_iff hs lam₀).mp hev.lamMin w
    rw [← Matrix.toLin'_apply, hw, dotProduct_zero] at h
    exact eq_zero_of_dot_self_le (nonpos_of_mul_nonpos_right h hl)
  have hsurj : Function.Surjective (T.domRestrict K) := by
    intro x
    obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hinj x
    refine ⟨⟨P *ᵥ (Zᵀ *ᵥ (U *ᵥ w)), mem_ker_sub.mpr (hP.apply_mem _)⟩, ?_⟩
    rw [LinearMap.domRestrict_apply, hT, Matrix.toLin'_apply, ← hw, Matrix.toLin'_apply]
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (Uᵀ * Z) P P, hP.idem]
  have h1 := LinearMap.finrank_range_add_finrank_ker (T.domRestrict K)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  have h2 : Module.finrank ℝ (LinearMap.ker (T.domRestrict K)) =
      Module.finrank ℝ (K ⊓ LinearMap.ker T : Submodule ℝ (p → ℝ)) := by
    rw [LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
      Submodule.map_comap_subtype]
  rw [← h2, add_comm]
  exact h1

/-- Under the spectral separation assumptions and AtomEvent, every eigenvalue of H
different from γ is at distance at least `atomGapConst τ₀ τs λ₀ C₁` from γ. -/
theorem atom_no_other_eigenvalue (hB : Bᵀ = B) (hA : Aᵀ = A) (hP : KerProj B γ P)
    (hf : RankFactor A U Ar) {τ₀ τs y : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ ≤ 1) (hτs : 0 < τs)
    (hy : 0 < y) (hyτ : y ≤ τ₀⁻¹)
    (hspB : ∀ b ∈ spectrum ℝ B, b ∈ Set.Ioo (γ - τs) (γ + τs) → b = γ)
    (hspA : ∀ a ∈ spectrum ℝ A, a ≠ 0 → τs / (2 * y) ≤ |a|)
    (hev : AtomEvent Z U P lam₀ C₁) :
    ∀ E ∈ spectrum ℝ (Zᵀ * A * Z + B), E ≠ γ → atomGapConst τ₀ τs lam₀ C₁ ≤ |E - γ| := by
  intro E hE hEγ
  by_contra hlt
  rw [not_le, atomGapConst, lt_min_iff] at hlt
  obtain ⟨hlt1, hlt2⟩ := hlt
  obtain ⟨v, hv, hHv⟩ := (mem_spectrum_iff_mulVec _ E).mp hE
  rw [H_mulVec hf] at hHv
  set w := Ar *ᵥ (Uᵀ *ᵥ (Z *ᵥ v)) with hw
  have hu : A *ᵥ (Z *ᵥ v) = U *ᵥ w := hf.mulVec_eq _
  set g := Zᵀ *ᵥ (U *ᵥ w) with hg
  -- `w ≠ 0`, since `E` is not an eigenvalue of `B`
  have hw0 : 0 < w ⬝ᵥ w := by
    refine lt_of_not_ge fun h0 => hEγ ?_
    have h1 : w = 0 := eq_zero_of_dot_self_le h0
    rw [hg, h1, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add] at hHv
    refine hspB E ((mem_spectrum_iff_mulVec B E).mpr ⟨v, hv, hHv⟩) ?_
    have := abs_lt.mp hlt1
    exact ⟨by linarith, by linarith⟩
  -- the component in `ker(B - γ)`
  have ha : P *ᵥ g = (E - γ) • (P *ᵥ v) := by
    have h1 := congrArg (fun x => P *ᵥ x) hHv
    simp only [Matrix.mulVec_add, hP.apply_B hB, Matrix.mulVec_smul] at h1
    rw [sub_smul, ← h1, add_sub_cancel_right]
  -- the other component
  set b := v - P *ᵥ v with hb
  have hPb : P *ᵥ b = 0 := by
    rw [hb, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.idem, sub_self]
  have hBb : B *ᵥ b - E • b = -(g - P *ᵥ g) := by
    rw [hb, Matrix.mulVec_sub, hP.apply_mem, ha, eq_sub_of_add_eq' hHv]
    module
  have hgap : (τs / 2) ^ 2 * (b ⬝ᵥ b) ≤ g ⬝ᵥ g := by
    refine (hP.sq_gap_le hB (E := E) (by positivity) (fun β hβ hne => ?_) hPb).trans ?_
    · have h1 : τs ≤ |β - γ| := by
        by_contra hc
        have := abs_lt.mp (not_le.mp hc)
        exact hne (hspB β hβ ⟨by linarith, by linarith⟩)
      have h2 : |β - γ| ≤ |β - E| + |E - γ| := abs_sub_le _ _ _
      linarith
    · rw [hBb, neg_dotProduct_neg]
      have h1 : (g - P *ᵥ g) ⬝ᵥ (g - P *ᵥ g) = g ⬝ᵥ g - (P *ᵥ g) ⬝ᵥ (P *ᵥ g) := by
        rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm g (P *ᵥ g),
          hP.dot g g]
        ring
      rw [h1]
      linarith [dot_self_nonneg (P *ᵥ g)]
  -- pair the eigenvector equation with `w`
  have hpair : (A *ᵥ (Z *ᵥ v)) ⬝ᵥ (Z *ᵥ v) = g ⬝ᵥ (P *ᵥ v) + g ⬝ᵥ b := by
    rw [← dotProduct_add, hb, add_sub_cancel, hu, hg, mulVec_dot Zᵀ, Matrix.transpose_transpose]
  have h1 : |(A *ᵥ (Z *ᵥ v)) ⬝ᵥ (Z *ᵥ v)| ≤ 2 * y / τs * (w ⬝ᵥ w) := by
    have := abs_dot_le_of_spec hA (by positivity) hspA (Z *ᵥ v)
    rwa [hu, isom_dot hf.isom, inv_div, ← hu] at this
  have h2 : g ⬝ᵥ g ≤ C₁ ^ 2 * (w ⬝ᵥ w) := by
    have := mulVec_transpose_sq_le hev.norm_Z (U *ᵥ w)
    rwa [isom_dot hf.isom] at this
  have h3 : |g ⬝ᵥ b| ≤ 2 / τs * (g ⬝ᵥ g) := by
    have h4 := two_abs_dot_le g b (t := 2 / τs) (by positivity)
    have h5 : (2 / τs)⁻¹ * (b ⬝ᵥ b) ≤ 2 / τs * (g ⬝ᵥ g) := by
      have h6 := mul_le_mul_of_nonneg_left hgap (show 0 ≤ 2 / τs by positivity)
      refine le_trans (le_of_eq ?_) h6
      field_simp
    linarith
  have h4 : (P *ᵥ g) ⬝ᵥ (P *ᵥ g) = (E - γ) * (g ⬝ᵥ (P *ᵥ v)) := by
    rw [dotProduct_comm g, hP.dot v g, dotProduct_comm (P *ᵥ v)]
    conv_lhs => rw [ha, dotProduct_smul, smul_eq_mul, ← ha]
  have h5 : |g ⬝ᵥ (P *ᵥ v)| ≤ 2 * (y + C₁ ^ 2) / τs * (w ⬝ᵥ w) := by
    have e : g ⬝ᵥ (P *ᵥ v) = (A *ᵥ (Z *ᵥ v)) ⬝ᵥ (Z *ᵥ v) - g ⬝ᵥ b := by rw [hpair]; ring
    have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / τs by positivity)
    rw [e]
    calc _ ≤ _ := abs_sub _ _
      _ ≤ 2 * y / τs * (w ⬝ᵥ w) + 2 / τs * (C₁ ^ 2 * (w ⬝ᵥ w)) := by linarith
      _ = _ := by ring
  -- `λ₀ ≤ |E - γ| C₂`, against `|E - γ| < c_𝒜 ≤ λ₀/C₂`
  have h6 : lam₀ * (w ⬝ᵥ w) ≤ |E - γ| * (2 * (y + C₁ ^ 2) / τs) * (w ⬝ᵥ w) := by
    calc _ ≤ (P *ᵥ g) ⬝ᵥ (P *ᵥ g) := hev.le_sq hP w
      _ ≤ |(E - γ) * (g ⬝ᵥ (P *ᵥ v))| := by rw [h4]; exact le_abs_self _
      _ = |E - γ| * |g ⬝ᵥ (P *ᵥ v)| := abs_mul _ _
      _ ≤ |E - γ| * (2 * (y + C₁ ^ 2) / τs * (w ⬝ᵥ w)) :=
          mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
      _ = _ := by ring
  have h7 := le_of_mul_le_mul_right h6 hw0
  have h8 : τ₀ * (y + C₁ ^ 2) ≤ 1 + C₁ ^ 2 := by
    have : τ₀ * y ≤ 1 := by
      calc τ₀ * y ≤ τ₀ * τ₀⁻¹ := mul_le_mul_of_nonneg_left hyτ hτ₀.le
        _ = 1 := mul_inv_cancel₀ hτ₀.ne'
    nlinarith [sq_nonneg C₁]
  rw [lt_div_iff₀ (by positivity)] at hlt2
  have h9 : lam₀ * τs ≤ |E - γ| * (2 * (y + C₁ ^ 2)) := by
    have := mul_le_mul_of_nonneg_right h7 hτs.le
    refine this.trans (le_of_eq ?_)
    field_simp
  have h10 := mul_le_mul_of_nonneg_left h9 hτ₀.le
  have h11 := mul_le_mul_of_nonneg_left h8 (abs_nonneg (E - γ))
  linarith

/-- AtomEvent, spectral separation and a positive atom weight w satisfying the mass formula
give isolation of γ in the spectrum of H and
`dim ker(H - γI) = dim ker(B - γI) - rank A = p w`. -/
theorem atom_rigidity (hB : Bᵀ = B) (hA : Aᵀ = A) (hP : KerProj B γ P)
    (hf : RankFactor A U Ar) {τ₀ τs y w : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : τ₀ ≤ 1) (hτs : 0 < τs)
    (hn : 0 < Fintype.card n) (hp : 0 < Fintype.card p)
    (hy : y = (Fintype.card p : ℝ) / Fintype.card n) (hyτ : y ≤ τ₀⁻¹)
    (hspB : ∀ b ∈ spectrum ℝ B, b ∈ Set.Ioo (γ - τs) (γ + τs) → b = γ)
    (hspA : ∀ a ∈ spectrum ℝ A, a ≠ 0 → τs / (2 * y) ≤ |a|)
    (hw : 0 < w)
    (hR1 : y * w = ((Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (B - γ • 1))) : ℝ) -
      A.rank) / Fintype.card n)
    (hl : 0 < lam₀) (hev : AtomEvent Z U P lam₀ C₁) :
    spectrum ℝ (Zᵀ * A * Z + B) ∩
        Set.Ioo (γ - atomGapConst τ₀ τs lam₀ C₁) (γ + atomGapConst τ₀ τs lam₀ C₁) = {γ} ∧
      (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1))) : ℝ) =
        Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (B - γ • 1))) - A.rank ∧
      (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1))) : ℝ) =
        Fintype.card p * w := by
  have hn' : (0 : ℝ) < Fintype.card n := by exact_mod_cast hn
  have hp' : (0 : ℝ) < Fintype.card p := by exact_mod_cast hp
  have hy0 : 0 < y := by rw [hy]; positivity
  have hd : (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1))) : ℝ) =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (B - γ • 1))) - A.rank := by
    rw [← atom_finrank_ker hB hP hf hl hev]; push_cast; ring
  have hd' : (Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1))) : ℝ) =
      Fintype.card p * w := by
    rw [hd, ← div_left_inj' hn'.ne', ← hR1, hy]; ring
  have hc := atomGapConst_pos C₁ hτ₀ hτs hl
  refine ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨⟨?_, by linarith, by linarith⟩, ?_⟩, hd, hd'⟩
  · have h1 : LinearMap.ker (Matrix.toLin' (Zᵀ * A * Z + B - γ • 1)) ≠ ⊥ := by
      intro h0
      rw [h0, finrank_bot, Nat.cast_zero] at hd'
      have : 0 < (Fintype.card p : ℝ) * w := by positivity
      linarith
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp h1
    exact (mem_spectrum_iff_mulVec _ γ).mpr ⟨v, hv0, mem_ker_sub.mp hv⟩
  · rintro E ⟨hE, hE1, hE2⟩
    by_contra hne
    have h1 := atom_no_other_eigenvalue hB hA hP hf hτ₀ hτ₁ hτs hy0 hyτ hspB hspA hev E hE hne
    have h2 : |E - γ| < atomGapConst τ₀ τs lam₀ C₁ := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

end Core

end AnisotropicLocalLaws
