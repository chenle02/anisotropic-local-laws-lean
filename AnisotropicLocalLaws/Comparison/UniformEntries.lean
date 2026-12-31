import AnisotropicLocalLaws.Comparison.MatchedLaw
import AnisotropicLocalLaws.Probability.UniformSelection
import AnisotropicLocalLaws.Truncation.TransferLaw

/-! # Uniform bounds on resolvent entries over matrix families

`SDom.of_selection` converts estimates for every selection into uniform stochastic domination.
`measurable_Jmat_entry` proves entry measurability.
`unif_entries` bounds the probability of any large resolvent entry uniformly over a matrix family.
-/


open MeasureTheory Filter Finset ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator BigOperators

universe u

namespace AnisotropicLocalLaws

/-! ### Uniformity over indices -/

section Sel
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)} {U : ℕ → Type*}

/-- **From selections to uniformity.** If `ξ ≺ ζ` for every choice of one label `w = s n` at each
size, then `ξ ≺ ζ` uniformly in the labels: one threshold serves all `w`. -/
theorem SDom.of_selection {W : ℕ → Type*} [∀ n, Nonempty (W n)]
    {ξ ζ : ∀ n, U n → W n → Ω n → ℝ}
    (h : ∀ s : ∀ n, W n, SDom μ (fun n u => ξ n u (s n)) (fun n u => ζ n u (s n))) :
    SDom μ (U := fun n => U n × W n) (fun n v => ξ n v.1 v.2) (fun n v => ζ n v.1 v.2) := by
  intro ε hε D hD
  have h1 := eventually_forall_of_selection (C := W) (Adm := fun _ _ => True)
    (P := fun n w => ∀ u : U n,
      (μ n).real {ω | (n : ℝ) ^ ε * ζ n u w ω < ξ n u w ω} ≤ (n : ℝ) ^ (-D))
    (fun n => ⟨Classical.arbitrary _, trivial⟩) (fun s _ => h s ε hε D hD)
  filter_upwards [h1] with n hn v
  exact hn v.2 trivial v.1

/-- `≺` uniformly over at most `n^C` labels bounds the probability that some label is bad. -/
theorem SDom.exists_label [∀ n, IsProbabilityMeasure (μ n)] {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {ξ : ∀ n, U n → V n → Ω n → ℝ} {ψ : ∀ n, U n → Ω n → ℝ} (C : ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, (Fintype.card (V n) : ℝ) ≤ (n : ℝ) ^ C)
    (h : SDom μ (U := fun n => U n × V n) (fun n v => ξ n v.1 v.2) (fun n v => ψ n v.1))
    {ε D : ℝ} (hε : 0 < ε) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, ∀ u : U n,
      (μ n).real {ω | ∃ v, (n : ℝ) ^ ε * ψ n u ω < ξ n u v ω} ≤ (n : ℝ) ^ (-D) := by
  filter_upwards [h ε hε (D + |C|) (by positivity), hV, eventually_one_le_natCast]
    with n h1 hc hn u
  calc (μ n).real {ω | ∃ v, (n : ℝ) ^ ε * ψ n u ω < ξ n u v ω}
      ≤ (μ n).real (⋃ v ∈ (univ : Finset (V n)), {ω | (n : ℝ) ^ ε * ψ n u ω < ξ n u v ω}) := by
        refine measureReal_mono (fun ω hω => ?_) (measure_ne_top _ _)
        obtain ⟨v, hv⟩ := hω
        exact Set.mem_iUnion₂.mpr ⟨v, mem_univ v, hv⟩
    _ ≤ ∑ v, (μ n).real {ω | (n : ℝ) ^ ε * ψ n u ω < ξ n u v ω} := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v : V n, (n : ℝ) ^ (-(D + |C|)) := sum_le_sum fun v _ => h1 (u, v)
    _ = (Fintype.card (V n) : ℝ) * (n : ℝ) ^ (-(D + |C|)) := by simp
    _ ≤ (n : ℝ) ^ (-D) := card_mul_rpow_le hn hc

end Sel

/-! ### Measurability -/

/-- An entry of `J` is a measurable function of the entries of the matrix. -/
theorem measurable_Jmat_entry {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {w : ℂ} (hB : Bᵀ = B)
    (hA : Aᵀ = A) (hw : 0 < w.im) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) (a c : Idx (Fin p) (Fin n)) :
    Measurable fun ω => Jmat B A w (Z ω) a c := by
  have hc : Continuous fun M : Fin n → Fin p → ℝ => Jmat B A w (Matrix.of M) a c := by
    have hJ : Continuous fun M : Matrix (Fin n) (Fin p) ℝ => Jmat B A w M :=
      (J_contDiff_matrix hB hA hw).continuous
    exact (Continuous.matrix_elem hJ a c)
  exact hc.measurable.comp (measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => hZ a b)

/-- The event "some entry of `J` exceeds `t`" is measurable. -/
theorem measurableSet_exists_Jmat_gt {Ω : Type*} [MeasurableSpace Ω] {n p : ℕ}
    {B : Matrix (Fin p) (Fin p) ℝ} {A : Matrix (Fin n) (Fin n) ℝ} {w : ℂ} (hB : Bᵀ = B)
    (hA : Aᵀ = A) (hw : 0 < w.im) {Z : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hZ : ∀ a b, Measurable fun ω => Z ω a b) (t : ℝ) :
    MeasurableSet {ω | ∃ a c, t < ‖Jmat B A w (Z ω) a c‖} := by
  have e : {ω | ∃ a c, t < ‖Jmat B A w (Z ω) a c‖} =
      ⋃ a, ⋃ c, {ω | t < ‖Jmat B A w (Z ω) a c‖} := by
    ext ω; simp
  rw [e]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun c =>
    measurableSet_lt measurable_const (measurable_Jmat_entry hB hA hw hZ a c).norm

/-! ### Uniform bounds over matrix families -/

section Family
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)]
  {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ} {A : ∀ n, Matrix (Fin n) (Fin n) ℝ}
  {g : ℕ → ℂ → ℝ} {N : ℕ} {S : ℕ → Set ℂ} {χ : ℕ → ℝ} {C4 c K : ℝ}
  {W : ℕ → Type*} [∀ n, Nonempty (W n)] {Zw : ∀ n, W n → Ω n → Matrix (Fin n) (Fin (p n)) ℝ}

/-- `|⟨x, J y⟩| ≺ |x||y|`, with one threshold for all members `w`. -/
theorem unif_J_one (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (E : ∀ s : ∀ n, W n, Entries μ p (fun n => Zw n (s n)) χ C4 c)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) (L : BddLaw.{u} p B A g N S) :
    ODomMat μ (U := fun n => DomLab N S n × W n)
      (fun n v ω => Jmat (B n) (A n) v.1.1 (Zw n v.2 ω)) (fun _ _ _ => 1) := by
  have hK := D.one_le
  have h1 : ∀ s : ∀ n, W n, ODomMat μ (fun n (u : DomLab N S n) ω =>
      Jmat (B n) (A n) u.1 (Zw n (s n) ω)) (fun _ _ _ => 1) := fun s => by
    refine D.J_bdd (K' := 1) le_rfl (Zt := fun n => Zw n (s n)) ?_
    refine SDom.of_const_mul (K + 2) (fun n v ω => by positivity)
      ((L Ω μ (fun n => Zw n (s n)) χ C4 c (E s) hχ).2.2.mono_right fun n v ω => ?_)
    have h2 := D.PsiT_le hη n v.1
    have h3 := (E s).le_one n
    have hxy := mul_nonneg (Real.sqrt_nonneg (∑ a, v.2.1 a ^ 2))
      (Real.sqrt_nonneg (∑ a, v.2.2 a ^ 2))
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hxy
  have h := SDom.of_selection (μ := μ) (W := W)
    (U := fun n => DomLab N S n × (Ix p n → ℝ) × (Ix p n → ℝ))
    (ξ := fun n u w ω => ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ
      (Jmat (B n) (A n) u.1.1 (Zw n w ω)).mulVec (fun a => (u.2.2 a : ℂ))‖)
    (ζ := fun n u _ _ => 1 * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2))) h1
  exact h.comap (V := fun n => (DomLab N S n × W n) × (Ix p n → ℝ) × (Ix p n → ℝ))
    fun n v => ((v.1.1, v.2), v.1.2)

omit [∀ n, MeasurableSpace (Ω n)] in
/-- There are at most `n²` labels, and `n⁴` pairs of labels, for large `n`. -/
theorem ModelDet.card_labels {U : ℕ → Type*} {z : ∀ n, U n → ℂ} (D : ModelDet p B A z K) :
    ∀ᶠ n : ℕ in atTop, (Fintype.card (Ix p n) : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) ∧
      (Fintype.card (Ix p n × Ix p n) : ℝ) ≤ (n : ℝ) ^ (4 : ℝ) := by
  filter_upwards [eventually_ge_atTop (Nat.ceil (K + 2))] with n hn
  have h2 : K + 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
  have h3 := D.aspect n
  have h4 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h5 : (Fintype.card (Ix p n) : ℝ) = (p n : ℝ) + 2 * n := by
    simp [Fintype.card_sum]; ring
  have h6 : (Fintype.card (Ix p n) : ℝ) ≤ (n : ℝ) ^ 2 := by rw [h5]; nlinarith
  refine ⟨by rwa [Real.rpow_two], ?_⟩
  rw [Fintype.card_prod, Nat.cast_mul, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := mul_le_mul h6 h6 (Nat.cast_nonneg _) (by positivity)
    _ = _ := by ring

/-- **The entries of `J` for a family of matrices, uniformly**: for `ε, D > 0`, eventually, for all
points `u` of the domain and all members `w`, `P(∃ a c, |J_ac| > n^ε) ≤ n^{-D}`. -/
theorem unif_entries (D : ModelDet p B A (fun n (u : DomLab N S n) => u.1) K)
    (hη : ∀ (n : ℕ) (u : DomLab N S n), (n : ℝ)⁻¹ ≤ u.1.im)
    (E : ∀ s : ∀ n, W n, Entries μ p (fun n => Zw n (s n)) χ C4 c)
    (hχ : ∀ᶠ n : ℕ in atTop, χ n ≤ (n : ℝ) ^ (-c)) (L : BddLaw.{u} p B A g N S)
    {ε D' : ℝ} (hε : 0 < ε) (hD' : 0 < D') :
    ∀ᶠ n : ℕ in atTop, ∀ (u : DomLab N S n) (w : W n),
      (μ n).real {ω | ∃ a b, (n : ℝ) ^ ε < ‖Jmat (B n) (A n) u.1 (Zw n w ω) a b‖} ≤
        (n : ℝ) ^ (-D') := by
  have h := (unif_J_one D hη E hχ L).entry
  have h1 := SDom.exists_label (μ := μ) (U := fun n => DomLab N S n × W n)
    (V := fun n => Ix p n × Ix p n)
    (ξ := fun n v q ω => ‖Jmat (B n) (A n) v.1.1 (Zw n v.2 ω) q.1 q.2‖) (ψ := fun _ _ _ => 1) 4
    (D.card_labels.mono fun _ h => h.2) h hε hD'
  filter_upwards [h1] with n hn u w
  simpa only [mul_one, Prod.exists] using hn (u, w)

end Family


end AnisotropicLocalLaws
