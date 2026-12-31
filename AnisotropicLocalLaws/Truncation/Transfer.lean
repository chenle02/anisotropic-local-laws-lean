import AnisotropicLocalLaws.SampleNorm.OperatorNorm
import AnisotropicLocalLaws.Truncation.AveragedLaw

/-! # Removing truncation from local-law estimates

`ModelDet` records deterministic matrix, domain, and resolvent bounds.
`trunc_close` gives a high probability norm bound for the truncation difference.
`ModelDet.trunc_model` constructs a model from a local law for the truncated matrix.
`edge_of_trunc` transfers averaged and anisotropic estimates to the original matrix
under the stated edge-scale bounds.
-/

open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

variable {U : ℕ → Type*} {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {z : ∀ n, U n → ℂ} {K : ℝ}

/-- Symmetry, bounded matrix norms and aspect ratio, an upper half-plane domain,
and bounds for the deterministic resolvents. -/
structure ModelDet (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (z : ∀ n, U n → ℂ) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  pos : ∀ n, U n → 1 ≤ n
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  aspect : ∀ n, (p n : ℝ) ≤ K * n
  aspect_low : ∀ n : ℕ, (n : ℝ) ≤ K * (p n : ℝ)
  norm_A : ∀ n, ‖cx (A n)‖ ≤ K
  norm_B : ∀ n, ‖cx (B n)‖ ≤ K
  im_z : ∀ n u, 0 < (z n u).im
  norm_z : ∀ n u, ‖z n u‖ ≤ K
  norm_M : ∀ n u, ‖Mof (B n) (z n u) (phi (A n) (mdet (B n) (A n) (z n u)))‖ ≤ K
  norm_R : ∀ n u, ‖Rof (A n) (mdet (B n) (A n) (z n u))‖ ≤ K

theorem ModelDet.mono (H : ModelDet p B A z K) {K' : ℝ} (h : K ≤ K') : ModelDet p B A z K' :=
  ⟨H.one_le.trans h, H.pos, H.symm_B, H.symm_A,
    fun n => (H.aspect n).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)),
    fun n => (H.aspect_low n).trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),
    fun n => (H.norm_A n).trans h, fun n => (H.norm_B n).trans h, H.im_z,
    fun n u => (H.norm_z n u).trans h, fun n u => (H.norm_M n u).trans h,
    fun n u => (H.norm_R n u).trans h⟩

theorem ModelDet.nonempty (H : ModelDet p B A z K) {n : ℕ} (u : U n) :
    Nonempty (Fin n) ∧ Nonempty (Fin (p n)) := by
  have h1 := H.pos n u
  have h2 := H.aspect_low n
  have h3 : p n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, mul_zero] at h2
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast h1
    linarith
  exact ⟨⟨⟨0, h1⟩⟩, ⟨⟨0, Nat.pos_of_ne_zero h3⟩⟩⟩

/-- The deterministic model bounds give `DetBounds` for `m(z)` at each size and spectral parameter. -/
theorem ModelDet.detBounds (H : ModelDet p B A z K) (n : ℕ) (u : U n) :
    DetBounds (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)) K := by
  obtain ⟨h1, h2⟩ := H.nonempty u
  refine ⟨H.one_le, H.symm_B n, H.symm_A n, H.im_z n u,
    mdet_spec (H.symm_B n) (H.symm_A n) (H.im_z n u), ?_, ?_, H.norm_A n, H.norm_B n,
    H.norm_z n u, H.norm_M n u, H.norm_R n u⟩
  · simpa using H.aspect n
  · simpa using H.aspect_low n

theorem ModelDet.norm_m (H : ModelDet p B A z K) (n : ℕ) (u : U n) :
    ‖mdet (B n) (A n) (z n u)‖ ≤ K ^ 2 := by
  have := (H.nonempty u).1
  exact (H.detBounds n u).norm_m

/-- `Ψ ≤ K + 1` on the domain `η ≥ n⁻¹`. -/
theorem ModelDet.PsiT_le (H : ModelDet p B A z K) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (n : ℕ) (u : U n) : PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u ≤ K + 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast H.pos n u
  have hz := H.im_z n u
  have h1 : ((n : ℝ) * (z n u).im)⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    have := mul_le_mul_of_nonneg_left (hη n u) hn.le
    rwa [mul_inv_cancel₀ hn.ne'] at this
  have hK := H.one_le
  have h2 : (n : ℝ)⁻¹ * ((mdet (B n) (A n) (z n u)).im / (z n u).im) ≤ K ^ 2 := by
    have h3 : (mdet (B n) (A n) (z n u)).im ≤ K ^ 2 :=
      (Complex.im_le_norm _).trans (H.norm_m n u)
    calc (n : ℝ)⁻¹ * ((mdet (B n) (A n) (z n u)).im / (z n u).im)
        = (mdet (B n) (A n) (z n u)).im * ((n : ℝ) * (z n u).im)⁻¹ := by
          rw [mul_inv, div_eq_mul_inv]; ring
      _ ≤ K ^ 2 * 1 := mul_le_mul h3 h1 (by positivity) (by positivity)
      _ = _ := mul_one _
  unfold PsiT
  have h4 : √((n : ℝ)⁻¹ * ((mdet (B n) (A n) (z n u)).im / (z n u).im)) ≤ K :=
    Real.sqrt_le_iff.mpr ⟨by linarith, h2⟩
  linarith

/-- `a²/(s + a)` is nondecreasing in `a ≥ 0`. -/
theorem sq_div_add_mono {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ 2 / (s + a) ≤ b ^ 2 / (s + b) := by
  rcases ha.eq_or_lt with h | h
  · subst h
    have : 0 ≤ b ^ 2 / (s + b) := by positivity
    simpa using this
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h1 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
    nlinarith [mul_nonneg (mul_nonneg ha (ha.trans hab)) (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right h1 hs]

/-- `a²/(s + a) ≤ a`. -/
theorem sq_div_le_self {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) : a ^ 2 / (s + a) ≤ a := by
  rcases ha.eq_or_lt with h | h
  · subst h; simp
  · rw [div_le_iff₀ (by linarith)]; nlinarith

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
  {χ : ℕ → ℝ} {C4 cχ ε : ℝ}

/-- Entry moments and tails and an upper aspect ratio bound give
`‖Z - Z̃‖ ≤ n⁻²` with high probability. -/
theorem trunc_close (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) (hp : ∀ n : ℕ, (p n : ℝ) ≤ K * n) :
    WHP μ fun n =>
      {ω | ‖(Z n ω - truncZ μ Z χ ε n ω).map Complex.ofReal‖ ≤ (n : ℝ) ^ (-2 : ℝ)} := by
  intro D hD
  filter_upwards [as_support_ii H S hε hε2 hp two_pos hD] with n hn
  refine le_trans (le_of_eq ?_) hn
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]

/-- `2√(1 + K) < K + 5`. -/
theorem two_sqrt_lt (hK : 1 ≤ K) : 2 * √(1 + K) < K + 5 := by
  have h : √(1 + K) ≤ (K + 2) / 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg K]⟩
  linarith

/-- From a local law `J̃ - Π = O_≺(3n^ε χ + Ψ)`: `J̃ - Π = O_≺(1)`. -/
theorem aniso_one (D : ModelDet p B A z K) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    {T : ∀ n, U n → Ω n → Matrix (Ix p n) (Ix p n) ℂ}
    (hJ : ODomMat μ T (fun n u _ => 3 * (n : ℝ) ^ ε * χ n +
      PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u)) :
    ODomMat μ T (fun _ _ _ => 1) := by
  unfold ODomMat at *
  refine SDom.of_const_mul (K + 2) (fun n v ω => by positivity) (hJ.mono_right_ev ?_)
  filter_upwards [S.level_bounds hε hε2, eventually_one_le_natCast] with n h1 hn v ω
  have h2 := D.PsiT_le hη n v.1
  have h3 : 3 * ((n : ℝ) ^ ε * χ n) ≤ 1 :=
    h1.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [S.c_pos]))
  have hxy := mul_nonneg (Real.sqrt_nonneg (∑ a, v.2.1 a ^ 2)) (Real.sqrt_nonneg (∑ a, v.2.2 a ^ 2))
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hxy

/-- The truncated matrix satisfies the model assumptions with constant K + 5 and
a priori error one when it has the stated anisotropic local law. -/
theorem ModelDet.trunc_model (D : ModelDet p B A z K) (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4)
    (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε) (hε2 : ε < cχ / 2)
    (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (truncZ μ Z χ ε n ω) -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun n u _ => 3 * (n : ℝ) ^ ε * χ n +
        PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u)) :
    Model μ p B A (truncZ μ Z χ ε) z (fun _ _ => 1) (K + 5) := by
  have hK := D.one_le
  have D' := D.mono (K' := K + 5) (by linarith)
  exact ⟨D'.one_le, D'.pos, D'.symm_B, D'.symm_A, D'.aspect, D'.aspect_low, D'.norm_A, D'.norm_B,
    D'.im_z, D'.norm_z, fun _ _ => zero_le_one, D'.norm_M, D'.norm_R,
    trunc_norm H S hε hε2 (by linarith) (two_sqrt_lt hK) D.aspect, aniso_one D S hε hε2 hη hJ⟩

/-- `|⟨x, J̃ y⟩| ≺ K'|x||y|` from `J̃ - Π = O_≺(1)` and `‖Π‖ ≤ 2K³`. -/
theorem ModelDet.J_bdd (D : ModelDet p B A z K) {K' : ℝ} (hK' : 1 ≤ K')
    {Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    (hJ : ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω) -
        Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u))) (fun _ _ _ => 1)) :
    ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Zt n ω)) (fun _ _ _ => K') := by
  have hK := D.one_le
  have hP : ODomMat μ (fun n u (_ : Ω n) => Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
      (fun _ _ _ => 2 * K ^ 3) := by
    refine SDom.of_le (fun n v ω => by positivity) fun n v ω => ?_
    have := (D.nonempty v.1).1
    have h1 := (D.detBounds n v.1).norm_Pi
    have hen : ∀ x : Ix p n → ℝ, en (rv x) = √(∑ a, x a ^ 2) := fun x => by
      rw [← vectorEnergy_rv, ← en_sq, Real.sqrt_sq (en_nonneg _)]
    have h2 := norm_dotProduct_le_en (rv v.2.1)
      (Pimat (B n) (A n) (z n v.1) (mdet (B n) (A n) (z n v.1)) *ᵥ rv v.2.2)
    have h3 := en_mulVec_le (Pimat (B n) (A n) (z n v.1) (mdet (B n) (A n) (z n v.1))) (rv v.2.2)
    have h4 := h2.trans (mul_le_mul_of_nonneg_left (h3.trans
      (mul_le_mul_of_nonneg_right h1 (en_nonneg _))) (en_nonneg _))
    rw [hen, hen] at h4
    exact h4.trans (le_of_eq (by ring))
  have h := hJ.add hP
  simp only [sub_add_cancel] at h
  unfold ODomMat at *
  refine SDom.of_const_mul (1 + 2 * K ^ 3) (fun n v ω => by positivity)
    (h.mono_right fun n v ω => ?_)
  have hxy := mul_nonneg (Real.sqrt_nonneg (∑ a, v.2.1 a ^ 2)) (Real.sqrt_nonneg (∑ a, v.2.2 a ^ 2))
  have hc : 0 ≤ (1 + 2 * K ^ 3) * (√(∑ a, v.2.1 a ^ 2) * √(∑ a, v.2.2 a ^ 2)) := by positivity
  nlinarith

/-- `|m̃_n| ≺ K'` from an averaged law with any `g ≥ 0`, and `|m| ≤ K²`. -/
theorem ModelDet.m_bdd (D : ModelDet p B A z K) (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε)
    (hε2 : ε < cχ / 2) (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im) {K' : ℝ} (hK' : 1 ≤ K')
    {g : ∀ n, U n → ℝ} (hg : ∀ n u, 0 ≤ g n u) {Zt : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ}
    (hΛ : SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt n ω) - mdet (B n) (A n) (z n u)‖)
      (fun n u _ => (3 * (n : ℝ) ^ ε * χ n) ^ 2 / (g n u + 3 * (n : ℝ) ^ ε * χ n) +
        ((n : ℝ) * (z n u).im)⁻¹)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Zt n ω)‖) (fun _ _ _ => K') := by
  have hK := D.one_le
  have hm : SDom μ (fun n u (_ : Ω n) => ‖mdet (B n) (A n) (z n u)‖) (fun _ _ _ => K ^ 2) :=
    SDom.of_le (fun _ _ _ => by positivity) fun n u _ => D.norm_m n u
  refine SDom.of_const_mul (2 + K ^ 2) (fun _ _ _ => by linarith)
    (((hΛ.add hm).mono_left fun n u ω => ?_).mono_right_ev ?_)
  · have := norm_add_le (mn (B n) (A n) (z n u) (Zt n ω) - mdet (B n) (A n) (z n u))
      (mdet (B n) (A n) (z n u))
    rwa [sub_add_cancel] at this
  · filter_upwards [S.level_bounds hε hε2, eventually_one_le_natCast] with n h1 hn u ω
    have hn0 : (0 : ℝ) < n := by linarith
    have h3 : 3 * (n : ℝ) ^ ε * χ n ≤ 1 := by
      rw [mul_assoc]
      exact h1.2.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by linarith [S.c_pos]))
    have h0 : 0 ≤ 3 * (n : ℝ) ^ ε * χ n := by
      rw [mul_assoc]; exact mul_nonneg (by norm_num) (S.level_nonneg ε n)
    have h4 := sq_div_le_self (hg n u) h0
    have h5 : ((n : ℝ) * (z n u).im)⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ ?_
      have := mul_le_mul_of_nonneg_left (hη n u) hn0.le
      rwa [mul_inv_cancel₀ hn0.ne'] at this
    have h6 : 2 + K ^ 2 ≤ (2 + K ^ 2) * K' := le_mul_of_one_le_right (by positivity) hK'
    linarith

/-! ### The level `min(ε, c_χ/4)` -/

/-- The truncation used for `ε`: at the level `n^{min(ε, c_χ/4)} χ`. -/
noncomputable def truncL (μ : ∀ n, Measure (Ω n))
    (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) (χ : ℕ → ℝ) (cχ ε : ℝ) :
    ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ := truncZ μ Z χ (min ε (cχ / 4))

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem EntryTailControl.level_mem (S : EntryTailControl μ p Z χ cχ) (hε : 0 < ε) :
    0 < min ε (cχ / 4) ∧ min ε (cχ / 4) < cχ / 2 :=
  ⟨lt_min hε (by linarith [S.c_pos]), (min_le_right _ _).trans_lt (by linarith [S.c_pos])⟩

omit [∀ n, IsProbabilityMeasure (μ n)] in
theorem EntryTailControl.level_le (S : EntryTailControl μ p Z χ cχ) {n : ℕ} (hn : (1 : ℝ) ≤ n) :
    0 ≤ 3 * (n : ℝ) ^ (min ε (cχ / 4)) * χ n ∧
      3 * (n : ℝ) ^ (min ε (cχ / 4)) * χ n ≤ 3 * (n : ℝ) ^ ε * χ n := by
  have hχ := S.χ_nonneg n
  have h1 := Real.rpow_le_rpow_of_exponent_le hn (min_le_left ε (cχ / 4))
  have h2 := Real.rpow_nonneg (Nat.cast_nonneg n) (min ε (cχ / 4))
  exact ⟨by positivity, by gcongr⟩

/-- The averaged law at the level `min(ε, c_χ/4)` gives the one at the level `ε`. -/
theorem av_level (S : EntryTailControl μ p Z χ cχ) {ξ : ∀ n, U n → Ω n → ℝ} {g r : ∀ n, U n → ℝ}
    (hg : ∀ n u, 0 ≤ g n u)
    (h : SDom μ ξ (fun n u _ => (3 * (n : ℝ) ^ (min ε (cχ / 4)) * χ n) ^ 2 /
      (g n u + 3 * (n : ℝ) ^ (min ε (cχ / 4)) * χ n) + r n u)) :
    SDom μ ξ (fun n u _ => (3 * (n : ℝ) ^ ε * χ n) ^ 2 / (g n u + 3 * (n : ℝ) ^ ε * χ n) +
      r n u) := by
  refine h.mono_right_ev ?_
  filter_upwards [eventually_one_le_natCast] with n hn u ω
  obtain ⟨h0, h1⟩ := S.level_le (ε := ε) hn
  linarith [sq_div_add_mono (hg n u) h0 h1]

/-- The anisotropic law at the level `min(ε, c_χ/4)` gives the one at the level `ε`. -/
theorem an_level (S : EntryTailControl μ p Z χ cχ) {T : ∀ n, U n → Ω n → Matrix (Ix p n) (Ix p n) ℂ}
    {r : ∀ n, U n → ℝ}
    (h : ODomMat μ T (fun n u _ => 3 * (n : ℝ) ^ (min ε (cχ / 4)) * χ n + r n u)) :
    ODomMat μ T (fun n u _ => 3 * (n : ℝ) ^ ε * χ n + r n u) := by
  unfold ODomMat at *
  refine h.mono_right_ev ?_
  filter_upwards [eventually_one_le_natCast] with n hn v ω
  exact mul_le_mul_of_nonneg_right (by linarith [(S.level_le (ε := ε) hn).2])
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### Transfer at the edge scale -/

/-- If all admissible truncation levels have the stated local laws, then under
entry moments and tails, deterministic model bounds, and `Im m ≤ C X`, the original
matrix has averaged scale `PsiAv` and the displayed anisotropic scale in terms of X. -/
theorem edge_of_trunc (D : ModelDet p B A z K) (H : ∀ n, IidEntries (μ n) n (p n) (Z n) C4)
    (S : EntryTailControl μ p Z χ cχ) (κ κE X : ∀ n, U n → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hκE : ∀ n u, κE n u ≤ κ n u) (hmX : ∀ n u, (mdet (B n) (A n) (z n u)).im ≤ C * X n u)
    (hη : ∀ (n : ℕ) u, (n : ℝ)⁻¹ ≤ (z n u).im)
    (hΛt : ∀ ε : ℝ, 0 < ε → ε < cχ / 2 →
      SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (truncZ μ Z χ ε n ω) -
          mdet (B n) (A n) (z n u)‖)
        (fun n u _ => (3 * (n : ℝ) ^ ε * χ n) ^ 2 / (√(κ n u + (z n u).im) +
          3 * (n : ℝ) ^ ε * χ n) + ((n : ℝ) * (z n u).im)⁻¹))
    (hJt : ∀ ε : ℝ, 0 < ε → ε < cχ / 2 →
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (truncZ μ Z χ ε n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => 3 * (n : ℝ) ^ ε * χ n +
          PsiT z (fun n u => (mdet (B n) (A n) (z n u)).im) n u)) :
    SDom μ (fun n u ω => ‖mn (B n) (A n) (z n u) (Z n ω) - mdet (B n) (A n) (z n u)‖)
        (fun n u _ => PsiAv z κE χ n u) ∧
      ODomMat μ (fun n u ω => Jmat (B n) (A n) (z n u) (Z n ω) -
          Pimat (B n) (A n) (z n u) (mdet (B n) (A n) (z n u)))
        (fun n u _ => χ n + (√C * √(X n u / ((n : ℝ) * (z n u).im)) +
          ((n : ℝ) * (z n u).im)⁻¹)) := by
  have hK := D.one_le
  have m := fun ε (hε : 0 < ε) => S.level_mem hε
  have M := fun ε (hε : 0 < ε) =>
    D.trunc_model H S (m ε hε).1 (m ε hε).2 hη (hJt _ (m ε hε).1 (m ε hε).2)
  exact Model.untrunc_edge Z (truncL μ Z χ cχ) M S.χ_nonneg κ κE X hC hκE hmX
    (fun ε hε => av_level S (fun _ _ => Real.sqrt_nonneg _) (hΛt _ (m ε hε).1 (m ε hε).2))
    (fun ε hε => an_level S (hJt _ (m ε hε).1 (m ε hε).2)) hη
    (fun n u => ((Complex.im_le_norm _).trans (D.norm_z n u)).trans (by linarith))
    (M 1 one_pos).aspect
    (fun ε hε => trunc_close H S (m ε hε).1 (m ε hε).2 D.aspect)
    (fun ε hε => (M ε hε).norm_Z)
    (fun ε hε => D.m_bdd S (m ε hε).1 (m ε hε).2 hη (by linarith)
      (fun _ _ => Real.sqrt_nonneg _) (hΛt _ (m ε hε).1 (m ε hε).2))
    (fun ε hε => D.J_bdd (by linarith) (M ε hε).close)

end AnisotropicLocalLaws
