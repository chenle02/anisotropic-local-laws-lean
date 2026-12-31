import AnisotropicLocalLaws.Comparison.MomentMatching
import AnisotropicLocalLaws.Fluctuation.AlmostSureEntries
import AnisotropicLocalLaws.LocalLaw.ExteriorAnisotropic

/-! # Deterministic model sequences and zero-size extensions

`DeterministicSeq` and `DetSeq` collect symmetric matrix norm and aspect ratio bounds.
`DetSeq.modelSeq` adds independent signs to obtain a random matrix model.
`DeterministicSeq.void` extends positive-size assumptions by making the zero-size matrices empty.
-/


open MeasureTheory ProbabilityTheory Filter Set
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u

namespace AnisotropicLocalLaws

/-! ### Deterministic sequence assumptions -/

/-- Symmetry, bounded aspect ratio and matrix norms, and a positive lower norm bound
for `A` at every positive size, with a fixed parameter in `(0, 1)`. -/
structure DeterministicSeq (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  tau_lt : τ₀ < 1
  symm_B : ∀ n, 1 ≤ n → (B n)ᵀ = B n
  symm_A : ∀ n, 1 ≤ n → (A n)ᵀ = A n
  norm_A_low : ∀ n, 1 ≤ n → τ₀ ≤ ‖cx (A n)‖
  norm_A : ∀ n, 1 ≤ n → ‖cx (A n)‖ ≤ τ₀⁻¹
  norm_B : ∀ n, 1 ≤ n → ‖cx (B n)‖ ≤ τ₀⁻¹
  aspect_low : ∀ n : ℕ, 1 ≤ n → τ₀ * n ≤ p n
  aspect : ∀ n : ℕ, 1 ≤ n → (p n : ℝ) ≤ τ₀⁻¹ * n

/-- Deterministic symmetry, aspect ratio and upper norm bounds at every size, with the
positive lower norm bound for `A` required at positive sizes. -/
structure DetSeq (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ₀ : ℝ) : Prop where
  tau_pos : 0 < τ₀
  tau_lt : τ₀ < 1
  symm_B : ∀ n, (B n)ᵀ = B n
  symm_A : ∀ n, (A n)ᵀ = A n
  norm_A_low : ∀ n, 1 ≤ n → τ₀ ≤ ‖cx (A n)‖
  norm_A : ∀ n, ‖cx (A n)‖ ≤ τ₀⁻¹
  norm_B : ∀ n, ‖cx (B n)‖ ≤ τ₀⁻¹
  aspect_low : ∀ n : ℕ, τ₀ * n ≤ p n
  aspect : ∀ n : ℕ, (p n : ℝ) ≤ τ₀⁻¹ * n

section Det
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {τ₀ : ℝ}

/-- Independent signs scaled by `n^(-1/2)` extend a deterministic sequence to a random
model sequence with entry moment constant one. -/
theorem DetSeq.modelSeq (H : DetSeq p B A τ₀) :
    ModelSeq (fun n => Measure.pi fun _ : Sx p n => WalkShapeCount.coin) p B A (signsZ p)
      (fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))) τ₀ 1 (1 / 2) := by
  obtain ⟨h1, h4⟩ := sign_example p
  exact ⟨H.tau_pos, H.tau_lt, one_pos, H.symm_B, H.symm_A, h1, H.norm_A_low, H.norm_A, H.norm_B,
    H.aspect_low, H.aspect, h4⟩

/-- A deterministic sequence gives the norm and aspect ratio assumptions at positive sizes. -/
theorem DetSeq.c23Seq (H : DetSeq p B A τ₀) : DeterministicSeq p B A τ₀ :=
  ⟨H.tau_pos, H.tau_lt, fun n _ => H.symm_B n, fun n _ => H.symm_A n, H.norm_A_low,
    fun n _ => H.norm_A n, fun n _ => H.norm_B n, fun n _ => H.aspect_low n,
    fun n _ => H.aspect n⟩

/-- Positive-size deterministic assumptions extend to all sizes when the zero-size
physical dimension is zero. -/
theorem DeterministicSeq.detSeq (H : DeterministicSeq p B A τ₀) (hp0 : p 0 = 0) : DetSeq p B A τ₀ := by
  have hempty : IsEmpty (Fin (p 0)) := by rw [hp0]; infer_instance
  have i0 := (inv_pos.mpr H.tau_pos).le
  refine ⟨H.tau_pos, H.tau_lt, fun n => ?_, fun n => ?_, H.norm_A_low, fun n => ?_, fun n => ?_,
    fun n => ?_, fun n => ?_⟩
  · rcases n with _ | n
    · exact Matrix.ext fun i => hempty.elim i
    · exact H.symm_B (n + 1) (by omega)
  · rcases n with _ | n
    · exact Matrix.ext fun i => i.elim0
    · exact H.symm_A (n + 1) (by omega)
  · rcases n with _ | n
    · have h : cx (A 0) = 0 := Matrix.ext fun i => i.elim0
      rw [h, norm_zero]
      exact i0
    · exact H.norm_A (n + 1) (by omega)
  · rcases n with _ | n
    · have h : cx (B 0) = 0 := Matrix.ext fun i => hempty.elim i
      rw [h, norm_zero]
      exact i0
    · exact H.norm_B (n + 1) (by omega)
  · rcases n with _ | n
    · simp
    · exact H.aspect_low (n + 1) (by omega)
  · rcases n with _ | n
    · simp [hp0]
    · exact H.aspect (n + 1) (by omega)

end Det

/-! ### Empty zero-size matrices -/

/-- The sizes `p`, with `p 0` replaced by `0`. -/
def voidP (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => p (n + 1)

/-- The matrices `B`, with `B 0` replaced by the empty matrix. -/
def voidB {p : ℕ → ℕ} (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ) :
    ∀ n, Matrix (Fin (voidP p n)) (Fin (voidP p n)) ℝ
  | 0 => 0
  | n + 1 => B (n + 1)

/-- The random matrices `Z`, with `Z 0` replaced by the empty matrix. -/
def voidZ {Ω : ℕ → Type*} {p : ℕ → ℕ} (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ) :
    ∀ n, Ω n → Matrix (Fin n) (Fin (voidP p n)) ℝ
  | 0 => fun _ => 0
  | n + 1 => Z (n + 1)

section Void
variable {p : ℕ → ℕ} {B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ}
  {A : ∀ n, Matrix (Fin n) (Fin n) ℝ} {τ₀ : ℝ}

/-- Replacing the zero-size physical dimension and matrix by empty ones extends
the positive-size deterministic assumptions to all sizes. -/
theorem DeterministicSeq.void (H : DeterministicSeq p B A τ₀) : DetSeq (voidP p) (voidB B) A τ₀ := by
  refine DeterministicSeq.detSeq ⟨H.tau_pos, H.tau_lt, ?_, H.symm_A, H.norm_A_low, H.norm_A, ?_, ?_, ?_⟩ rfl
  · rintro (_ | n) hn
    · omega
    · exact H.symm_B (n + 1) hn
  · rintro (_ | n) hn
    · omega
    · exact H.norm_B (n + 1) hn
  · rintro (_ | n) hn
    · omega
    · exact H.aspect_low (n + 1) hn
  · rintro (_ | n) hn
    · omega
    · exact H.aspect (n + 1) hn

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (μ n)] {Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ} {χ : ℕ → ℝ}
  {C4 cχ : ℝ}

/-- Almost sure bounded entry assumptions pass to the sequence with empty zero-size matrices. -/
theorem EntriesAS.void (E : EntriesAS μ p Z χ C4 cχ) :
    EntriesAS μ (voidP p) (voidZ Z) χ C4 cχ := by
  refine ⟨E.C4_nonneg, ?_, ?_, ?_, ?_, ?_, ?_, E.low, E.le_one, E.c_pos⟩
  · rintro (_ | n)
    · exact fun a => a.elim0
    · exact E.meas (n + 1)
  · rintro (_ | n)
    · have : Subsingleton (Sx (voidP p) 0) := ⟨fun q => q.1.elim0⟩
      exact iIndepFun.of_subsingleton
    · exact E.indep (n + 1)
  · rintro (_ | n)
    · exact fun a => a.elim0
    · exact E.mean (n + 1)
  · rintro (_ | n)
    · exact fun a => a.elim0
    · exact E.var (n + 1)
  · rintro (_ | n)
    · exact fun a => a.elim0
    · exact E.fourth (n + 1)
  · rintro (_ | n)
    · exact Eventually.of_forall fun _ a => a.elim0
    · exact E.bdd (n + 1)

end Void

/-! ### Domination at positive sizes -/

/-- Stochastic domination transfers through almost sure equality and a matching
comparison scale at each positive size. -/
theorem SDom.of_succ_ae {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {U V : ℕ → Type*} {ξ ζ : ∀ n, U n → Ω n → ℝ} {ξ' ζ' : ∀ n, V n → Ω n → ℝ}
    (h : SDom μ ξ' ζ')
    (hU : ∀ (m : ℕ) (u : U (m + 1)), ∃ v : V (m + 1),
      ξ (m + 1) u =ᵐ[μ (m + 1)] ξ' (m + 1) v ∧ ζ (m + 1) u = ζ' (m + 1) v) :
    SDom μ ξ ζ := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD, eventually_ge_atTop 1] with n hn h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro u
  obtain ⟨v, e1, e2⟩ := hU m u
  refine le_trans (le_of_eq (measureReal_congr (eventuallyEqSet_iff.mpr ?_))) (hn v)
  filter_upwards [e1] with ω a1
  simp only [a1, e2]

end AnisotropicLocalLaws
