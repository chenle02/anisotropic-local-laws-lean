import AnisotropicLocalLaws.BoundedSupport.UniformCore
import AnisotropicLocalLaws.Component.RegularBulk
import AnisotropicLocalLaws.Dyson.EquivalentDerivative
import AnisotropicLocalLaws.Edge.RegularEdge
import AnisotropicLocalLaws.Eigenvalues.OutsideLocation
import AnisotropicLocalLaws.Examples.HeavyMatrix
import AnisotropicLocalLaws.Fluctuation.AnisotropicTerms
import AnisotropicLocalLaws.Probability.HigherCumulantsAS
import AnisotropicLocalLaws.Stability.Definition

/-! # The definitions of the paper, written out as statements

Each theorem `x_def` unfolds the Lean definition `x`, or states the property that specifies it, as
for `mdet`, which selects a solution when one exists and is zero otherwise. They let a reader, and
the statement comparison, see the content of each definition that the paper numbers.
-/

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Matrix Matrix.Norms.L2Operator BigOperators Topology

universe u

namespace AnisotropicLocalLaws

/-! ### Stochastic domination and high probability

These definitions make sense for any measures and any functions. The paper uses them for probability
measures, random variables and nonnegative bounds. -/

section Domination
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) {U : ℕ → Type*}

/-- `ξ ≺ ζ`: for all `ε, D > 0`, for large `n` and every label,
`P(ξ > n^ε ζ) ≤ n^(-D)`. -/
theorem SDom_def (ξ ζ : ∀ n, U n → Ω n → ℝ) :
    SDom μ ξ ζ ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ u : U n,
      (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ξ n u ω} ≤ (n : ℝ) ^ (-D) :=
  Iff.rfl

/-- `ξ = O_≺(ζ)` for complex `ξ` means `|ξ| ≺ ζ`. -/
theorem ODom_def (ξ : ∀ n, U n → Ω n → ℂ) (ζ : ∀ n, U n → Ω n → ℝ) :
    ODom μ ξ ζ ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ u : U n,
      (μ n).real {ω | (n : ℝ) ^ ε * ζ n u ω < ‖ξ n u ω‖} ≤ (n : ℝ) ^ (-D) :=
  Iff.rfl

/-- `K = O_≺(ζ)` for matrices: `|xᵀ K y| ≺ ζ ‖x‖ ‖y‖` uniformly over deterministic real `x, y`. -/
theorem ODomMat_def {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (K : ∀ n, U n → Ω n → Matrix (I n) (I n) ℂ) (ζ : ∀ n, U n → Ω n → ℝ) :
    ODomMat μ K ζ ↔ ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop,
      ∀ u : U n × (I n → ℝ) × (I n → ℝ),
        (μ n).real {ω | (n : ℝ) ^ ε * (ζ n u.1 ω * (√(∑ a, u.2.1 a ^ 2) * √(∑ a, u.2.2 a ^ 2))) <
          ‖(fun a => (u.2.1 a : ℂ)) ⬝ᵥ (K n u.1 ω).mulVec (fun a => (u.2.2 a : ℂ))‖} ≤
            (n : ℝ) ^ (-D) :=
  Iff.rfl

/-- Domination between deterministic families: for every `ε > 0`, `a ≤ n^ε b` for all large `n`,
uniformly over the labels. -/
theorem DDom_def (a b : ∀ n, U n → ℝ) :
    DDom a b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u : U n, a n u ≤ (n : ℝ) ^ ε * b n u :=
  Iff.rfl

/-- `Ξ` holds with high probability: for every `D > 0`, `P(Ξᶜ) ≤ n^(-D)` for large `n`. -/
theorem WHP_def (Ξ : ∀ n, Set (Ω n)) :
    WHP μ Ξ ↔ ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, (μ n).real (Ξ n)ᶜ ≤ (n : ℝ) ^ (-D) :=
  Iff.rfl

/-- Tail control of the entries: `0 < cχ`, `n^(-1/2) ≤ χ ≤ n^(-cχ)` and `max |Z_ab| ≺ χ`. -/
theorem EntryTailControl_def (p : ℕ → ℕ) (Z : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (χ : ℕ → ℝ) (cχ : ℝ) :
    EntryTailControl μ p Z χ cχ ↔ 0 < cχ ∧ (∀ n : ℕ, (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ χ n) ∧
      (∀ n : ℕ, χ n ≤ (n : ℝ) ^ (-cχ)) ∧
      SDom μ (U := fun _ => Unit) (fun n _ ω => ⨆ q : Fin n × Fin (p n), |Z n ω q.1 q.2|)
        (fun n _ _ => χ n) :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

end Domination

/-! ### The heavy-tailed example -/

section Example
variable {Ω : ℕ → Type*} {p : ℕ → ℕ}

/-- A symmetric law of variance one whose tail lies between `c s^(-ν)` and `C s^(-ν)` for every `s
≥ 1`, with `c > 0` and `ν > 4`. -/
theorem HeavyLaw_def (ρ : Measure ℝ) (ν c C : ℝ) :
    HeavyLaw ρ ν c C ↔ IsProbabilityMeasure ρ ∧ ρ.map (fun x => -x) = ρ ∧ ∫ x, x ^ 2 ∂ρ = 1 ∧
      4 < ν ∧ 0 < c ∧ (∀ s : ℝ, 1 ≤ s → c * s ^ (-ν) ≤ ρ.real {x | s < |x|}) ∧
      ∀ s : ℝ, 1 ≤ s → ρ.real {x | s < |x|} ≤ C * s ^ (-ν) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- The truncation level `n^(2/ν + δ)`. -/
theorem exK_def (ν δ : ℝ) (n : ℕ) : exK ν δ n = (n : ℝ) ^ (2 / ν + δ) := rfl

/-- The truncated second moment at `K`. -/
theorem exS2_def (ρ : Measure ℝ) (K : ℝ) :
    exS2 ρ K = ∫ x, (if |x| ≤ K then x else 0) ^ 2 ∂ρ := rfl

/-- The truncated entry, multiplied by the reciprocals of `√n` and of the square root of its
truncated second moment. -/
theorem exG_def (ρ : Measure ℝ) (ν δ : ℝ) (n : ℕ) (x : ℝ) :
    exG ρ ν δ n x = (√(n : ℝ))⁻¹ *
      ((√(exS2 ρ (exK ν δ n)))⁻¹ * if |x| ≤ exK ν δ n then x else 0) := rfl

/-- The example matrix: `exG` applied to every entry of `Y`. -/
theorem exZ_def (ρ : Measure ℝ) (ν δ : ℝ) (Y : ∀ n, Ω n → Matrix (Fin n) (Fin (p n)) ℝ)
    (n : ℕ) (ω : Ω n) (a : Fin n) (b : Fin (p n)) :
    exZ ρ ν δ Y n ω a b = exG ρ ν δ n (Y n ω a b) := rfl

end Example

/-! ### The linearized matrix, regular edges and bulk intervals, and the deterministic equivalent -/

section Deterministic
variable {p n : Type*} [Fintype p] [Fintype n] [DecidableEq p] [DecidableEq n]
  (B : Matrix p p ℝ) (A : Matrix n n ℝ)

omit [Fintype p] in
/-- The linearized matrix, with blocks `B - z`, `(Xᵀ, 0)`, `(X; 0)` and `[0, 1; 1, A]`. For real
symmetric `A` and `B`, real `X` and `Im z > 0`, the theorems `pencil_isUnit`, `J_block` and
`blk11_J` give its invertibility and the formulas for its inverse. -/
theorem originalPencil_def (B : Matrix p p ℂ) (A : Matrix n n ℂ) (X : Matrix n p ℂ) (z : ℂ) :
    originalPencil B A X z = Matrix.fromBlocks (B - z • 1)
      (Matrix.of fun i => Sum.elim (Xᵀ i) (0 : n → ℂ))
      (Matrix.of (Sum.elim X (0 : n → p → ℂ)))
      (Matrix.fromBlocks 0 1 1 A) := by
  ext (i | i | i) (j | j | j) <;> rfl

/-- The four regularity tests for given `e` and `he`: the interval of radius `τ` around `he` is
admissible, `x̃(he) = e`, `x̃'(he) = 0` and `|x̃''(he)| ≥ τ`. The paper fixes `τ > 0` and takes
for `he` the parameter of the edge `e`. -/
theorem IsRegularEdge_def (τ e he : ℝ) :
    IsRegularEdge B A τ e he ↔ Set.Ioo (he - τ) (he + τ) ⊆ admD B A ∧ xtilde B A he = e ∧
      deriv (xtilde B A) he = 0 ∧ τ ≤ |deriv (deriv (xtilde B A)) he| :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- The regularity test for a bulk component `(l, u)` at one size, with lower bound `c`: the
length is at least `τ`, and for every `τ' > 0` the boundary value of `z - φ(m(z))` exists at every
point of `[l + τ', u - τ']` and has imaginary part at least `c(τ') > 0`. Uniformity in `n` means
using one `c` for all sizes. -/
theorem RegBulk_def (l u τ : ℝ) (c : ℝ → ℝ) :
    RegBulk B A l u τ c ↔ τ ≤ u - l ∧ (∀ τ', 0 < τ' → 0 < c τ') ∧
      ∀ τ', 0 < τ' → ∀ E ∈ Icc (l + τ') (u - τ'), ∃ h₀ : ℂ,
        Tendsto (fun η : ℝ => (⟨E, η⟩ : ℂ) - phi A (mdet B A ⟨E, η⟩)) (𝓝[>] 0) (𝓝 h₀) ∧
          c τ' ≤ h₀.im :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- The interval `[l, u]` shortened by `τ'` at both ends. -/
theorem Ibulk_def (l u τ' : ℝ) : Ibulk l u τ' = Icc (l + τ') (u - τ') := rfl

/-- The deterministic block matrix with parameters `m` and `q`. -/
theorem PiOf_def (z m q : ℂ) :
    PiOf B A z m q = Matrix.fromBlocks ((cx B + (q - z) • 1)⁻¹) 0 0
      (Matrix.fromBlocks (-(cx A * (1 + m • cx A)⁻¹)) ((1 + m • cx A)⁻¹)
        ((1 + m • cx A)⁻¹) (m • (1 + m • cx A)⁻¹)) := rfl

/-- The matrix `Π(z)` evaluated at a given scalar `m`, with `q = n⁻¹ Tr(A (1 + m A)⁻¹)`. The
paper's deterministic equivalent is the case `m = mdet B A z`. -/
theorem Pimat_def (z m : ℂ) :
    Pimat B A z m = PiOf B A z m (ninv n * Matrix.trace (cx A * (1 + m • cx A)⁻¹)) := rfl

/-- `m(z)` is a solution of the scalar equation with positive imaginary part, if there is one, and
zero otherwise. -/
theorem mdet_def (z : ℂ) :
    ((∃ m, SolvesDyson B A z m) → SolvesDyson B A z (mdet B A z)) ∧
      ((¬∃ m, SolvesDyson B A z m) → mdet B A z = 0) := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [mdet, dite_eq_left h]
    exact h.choose_spec
  · rw [mdet, dite_eq_right h]

/-! ### Stability of the scalar equation -/

/-- The two matrices to invert at `u` are invertible, and `u` solves the scalar equation up to an
error of size `δ`. -/
theorem ResidLe_def (u z : ℂ) (δ : ℝ) :
    ResidLe B A u z δ ↔ IsUnit (1 + u • cx A) ∧
      IsUnit (cx B + (phi A u - z) • (1 : Matrix p p ℂ)) ∧
      ‖u - ninv n * Matrix.trace ((cx B + (phi A u - z) • 1)⁻¹)‖ ≤ δ :=
  Iff.rfl

/-- On the upper half-plane, `u` is `y` times the Stieltjes transform of a probability measure. -/
theorem IsStieltjesOf_def (y : ℝ) (u : ℂ → ℂ) :
    IsStieltjesOf y u ↔ ∃ F : Measure ℝ, IsProbabilityMeasure F ∧
      ∀ w : ℂ, 0 < w.im → u w = (y : ℂ) * StieltjesTransform.stieltjes F w :=
  Iff.rfl

/-- The segment above `z`: `z` itself and the points of `S N` on the vertical line through `z`, at
height between `Im z` and `τ⁻¹`, whose height is a multiple of `N^(-5)`. -/
theorem segSet_def (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) (z : ℂ) :
    segSet τ S N z = {z} ∪ {w | w ∈ S N ∧ w.re = z.re ∧ (z.im ≤ w.im ∧ w.im ≤ τ⁻¹) ∧
      ∃ m : ℕ, w.im = m * (N : ℝ) ^ (-5 : ℝ)} := rfl

/-- Stability at one size: for every Stieltjes transform `u` of mass `p/n` and every admissible
`δ` (between `N^(-2)` and `1/log N`, and not increasing in the height), if `u` solves the scalar
equation up to `δ` along the segment above `z`, then `|u(z) - m(z)| ≤ C₀ δ/(g + √δ)`. -/
theorem GStableAt_def (τ : ℝ) (S : ℕ → Set ℂ) (N : ℕ) (g : ℂ → ℝ) (C0 : ℝ) :
    GStableAt B A τ S N g C0 ↔
      ∀ u : ℂ → ℂ, IsStieltjesOf ((Fintype.card p : ℝ) / Fintype.card n) u →
        ∀ δ : ℂ → ℝ, ((∀ z ∈ S N, (N : ℝ) ^ (-2 : ℝ) ≤ δ z ∧ δ z ≤ (Real.log N)⁻¹) ∧
            ∀ z ∈ S N, ∀ w ∈ S N, z.re = w.re → z.im ≤ w.im → δ w ≤ δ z) →
          ∀ z ∈ S N, (∀ w ∈ segSet τ S N z, ResidLe B A (u w) w (δ w)) →
            ‖u z - mdet B A z‖ ≤ C0 * δ z / (g z + √(δ z)) :=
  Iff.rfl

end Deterministic

/-- Stability on a strip: `g > 0`, and `GStableAt` holds with one constant at all large sizes. -/
theorem GStable_def (p : ℕ → ℕ) (B : ∀ n, Matrix (Fin (p n)) (Fin (p n)) ℝ)
    (A : ∀ n, Matrix (Fin n) (Fin n) ℝ) (τ τA : ℝ) (Atoms I : ℕ → Set ℝ) (g : ℕ → ℂ → ℝ) :
    GStable p B A τ τA Atoms I g ↔ (∀ n, ∀ z ∈ ThetaStrip τ τA Atoms I n, 0 < g n z) ∧
      ∃ C0 : ℝ, 1 ≤ C0 ∧ ∃ n0 : ℕ, ∀ n, n0 ≤ n →
        GStableAt (B n) (A n) τ (ThetaStrip τ τA Atoms I) n (g n) C0 :=
  Iff.rfl

/-! ### Entries with bounded support -/

section Entries
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Independent, identically distributed entries: measurable, centred, with variance `1/n` and
fourth moment at most `C₄/n²`. -/
theorem IidEntries_def (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (C4 : ℝ) :
    IidEntries P n p Z C4 ↔ (∀ a b, Measurable (fun ω => Z ω a b) ∧
        Integrable (fun ω => Z ω a b ^ 4) P ∧ ∫ ω, Z ω a b ∂P = 0 ∧
        ∫ ω, Z ω a b ^ 2 ∂P = (n : ℝ)⁻¹ ∧ ∫ ω, Z ω a b ^ 4 ∂P ≤ C4 / (n : ℝ) ^ 2) ∧
      iIndepFun (fun (q : Fin n × Fin p) ω => Z ω q.1 q.2) P ∧
      ∀ q q' : Fin n × Fin p, IdentDistrib (fun ω => Z ω q.1 q.2) (fun ω => Z ω q'.1 q'.2) P P :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨fun a b => ⟨(h1 a b).meas, (h1 a b).int4, (h1 a b).mean, (h1 a b).var,
      (h1 a b).fourth⟩, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨fun a b => ⟨(h1 a b).1, (h1 a b).2.1, (h1 a b).2.2.1, (h1 a b).2.2.2.1,
      (h1 a b).2.2.2.2⟩, h2, h3⟩⟩

/-- Such entries, bounded by `χ` almost surely. The bounds on `χ` itself are stated where this is
used. -/
theorem IidAS_def (P : Measure Ω) (n p : ℕ) (Z : Ω → Matrix (Fin n) (Fin p) ℝ) (χ C4 : ℝ) :
    IidAS P n p Z χ C4 ↔ IidEntries P n p Z C4 ∧ ∀ᵐ ω ∂P, ∀ a b, |Z ω a b| ≤ χ :=
  ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end Entries

/-- The matrix that takes the entries of `Z₁` before position `(i₀, j₀)` and those of `Z₂` from it
on, in lexicographic order. -/
theorem interpM_def {n p : ℕ} (Z₁ Z₂ : Matrix (Fin n) (Fin p) ℝ) (i₀ : Fin n) (j₀ : Fin p)
    (a : Fin n) (b : Fin p) :
    interpM Z₁ Z₂ i₀ j₀ a b = if a < i₀ ∨ (a = i₀ ∧ b < j₀) then Z₁ a b else Z₂ a b := rfl

/-- The bounded-support model used in the proofs, at one size: the entries are independent and
bounded by `χ` almost surely, and either identically distributed or taken from two such matrices.
This permits more entry laws than the truncation assumption of the paper. It also contains the
conditions on `A`, `B` and `p/n`; that `cχ` is positive is assumed separately. -/
theorem TruncAt_def {n : ℕ} (M : RowModel.{u} n) (τ₀ C4 cχ : ℝ) :
    TruncAt M τ₀ C4 cχ ↔ (M.Bᵀ = M.B ∧ M.Aᵀ = M.A) ∧
      ((1 ≤ n → τ₀ ≤ ‖cx M.A‖) ∧ ‖cx M.A‖ ≤ τ₀⁻¹ ∧ ‖cx M.B‖ ≤ τ₀⁻¹) ∧
      (τ₀ * n ≤ M.p ∧ (M.p : ℝ) ≤ τ₀⁻¹ * n) ∧ 0 ≤ C4 ∧
      (∀ a b, NormalizedEntry M.μ (fun ω => M.Z ω a b) n C4) ∧
      iIndepFun (fun (q : Fin n × Fin M.p) ω => M.Z ω q.1 q.2) M.μ ∧
      (∀ᵐ ω ∂M.μ, ∀ a b, |M.Z ω a b| ≤ M.χ) ∧
      ((n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ M.χ ∧ M.χ ≤ (n : ℝ) ^ (-cχ)) ∧
      ((∀ q q' : Fin n × Fin M.p,
          IdentDistrib (fun ω => M.Z ω q.1 q.2) (fun ω => M.Z ω q'.1 q'.2) M.μ M.μ) ∨
        ∃ (Z₁ Z₂ : M.Ω → Matrix (Fin n) (Fin M.p) ℝ) (i₀ : Fin n) (j₀ : Fin M.p),
          IidAS M.μ n M.p Z₁ M.χ C4 ∧ IidAS M.μ n M.p Z₂ M.χ C4 ∧
            ∀ ω, M.Z ω = interpM (Z₁ ω) (Z₂ ω) i₀ j₀) :=
  ⟨fun h => ⟨⟨h.symm_B, h.symm_A⟩, ⟨h.norm_A_low, h.norm_A, h.norm_B⟩,
      ⟨h.aspect_low, h.aspect⟩, h.C4_nonneg, h.entry, h.indep, h.bdd, ⟨h.low, h.up⟩, h.shape⟩,
    fun ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, ⟨h6, h7⟩, h8, h9, h10, h11, ⟨h12, h13⟩, h14⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩⟩

/-! ### Data of the cumulant lemma -/

section Cumulants
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {U St : ℕ → Type*} [∀ n, Fintype (St n)]
  (μ : ∀ n, Measure (Ω n))

/-- The stochastic bounds of part (ii) of the cumulant lemma, with `φ, α, β ≥ 0`. The paper also
assumes `γ₀, γ₁, γ₂ ≥ 0`; Lean imposes no sign conditions on them. -/
theorem SiteBounds_def (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (φ α β γ₀ γ₁ γ₂ : ∀ n, U n → ℝ) :
    SiteBounds μ dA dY φ α β γ₀ γ₁ γ₂ ↔
      ((∀ n u, 0 ≤ φ n u) ∧ (∀ n u, 0 ≤ α n u) ∧ ∀ n u, 0 ≤ β n u) ∧
      (∀ r, SDom μ (fun n u ω => ∑ s, dA n u s r ω) (fun n u _ => (1 + φ n u) ^ r * α n u)) ∧
      (∀ l, 1 ≤ l → SDom μ (U := fun n => U n × St n) (fun n u ω => dY n u.1 u.2 l ω)
        (fun n u _ => (1 + φ n u.1) ^ (l - 1) * β n u.1)) ∧
      SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 1 ω) (fun n u _ => γ₀ n u) ∧
      SDom μ (fun n u ω => ∑ s, dA n u s 1 ω * dY n u s 1 ω) (fun n u _ => γ₁ n u) ∧
      SDom μ (fun n u ω => ∑ s, dA n u s 0 ω * dY n u s 2 ω) (fun n u _ => γ₂ n u) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩,
    fun ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- The data of the cumulant lemma: a weight in `[0, 1]`, eventually at most `n^C` sites,
nonnegative almost everywhere strongly measurable families, and a common factor `Yabs` that is
eventually at most `n^C` almost surely for each label. -/
theorem SiteDataAS_def (c : ∀ n, U n → ℝ) (dA dY : ∀ n, U n → St n → ℕ → Ω n → ℝ)
    (Yabs : ∀ n, U n → Ω n → ℝ) (C : ℝ) :
    SiteDataAS μ c dA dY Yabs C ↔ 0 ≤ C ∧ (∀ n u, 0 ≤ c n u ∧ c n u ≤ 1) ∧
      (∀ᶠ n : ℕ in atTop, (Fintype.card (St n) : ℝ) ≤ (n : ℝ) ^ C) ∧
      (∀ n u s r, (∀ ω, 0 ≤ dA n u s r ω) ∧ AEStronglyMeasurable (dA n u s r) (μ n)) ∧
      (∀ n u s l, (∀ ω, 0 ≤ dY n u s l ω) ∧ AEStronglyMeasurable (dY n u s l) (μ n)) ∧
      (∀ n u, (∀ ω, 0 ≤ Yabs n u ω) ∧ AEStronglyMeasurable (Yabs n u) (μ n)) ∧
      (∀ n u s ω, dY n u s 0 ω = Yabs n u ω) ∧
      ∀ᶠ n : ℕ in atTop, ∀ u, ∀ᵐ ω ∂(μ n), Yabs n u ω ≤ (n : ℝ) ^ C :=
  ⟨fun h => ⟨h.C_nonneg, fun n u => ⟨h.c_nonneg n u, h.c_le n u⟩, h.card,
      fun n u s r => ⟨h.dA_nonneg n u s r, h.dA_meas n u s r⟩,
      fun n u s l => ⟨h.dY_nonneg n u s l, h.dY_meas n u s l⟩,
      fun n u => ⟨h.Y_nonneg n u, h.Y_meas n u⟩, h.dY_zero, h.Y_le⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, fun n u => (h2 n u).1, fun n u => (h2 n u).2, h3,
      fun n u s r => (h4 n u s r).1, fun n u s l => (h5 n u s l).1,
      fun n u s r => (h4 n u s r).2, fun n u s l => (h5 n u s l).2,
      fun n u => (h6 n u).2, fun n u => (h6 n u).1, h7, h8⟩⟩

end Cumulants

/-- A sufficient lower threshold for the order at which the cumulant expansion is truncated. -/
theorem cumulantOrder_def (D c : ℝ) (e : ℕ) :
    cumulantOrder D c e = ⌊4 * (((12 + 26 * (2 * e - 1) : ℕ) : ℝ) + D + 4) / c + 1⌋₊ + 1 := rfl

/-! ### Regular models and the derivative constant -/

/-- A deterministic model whose support is the union of a given finite set and closed intervals
`[l k, u k]`, with all interval ends `τ`-regular edges. -/
theorem RegularModel_def {p n : ℕ} (B : Matrix (Fin p) (Fin p) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (τ₀ τ : ℝ) (atoms : Finset ℝ) {ι : Type*} (l u : ι → ℝ) :
    RegularModel B A τ₀ τ atoms l u ↔ (Bᵀ = B ∧ Aᵀ = A) ∧ ((0 < τ₀ ∧ τ₀ ≤ 1) ∧ 0 < τ ∧ τ ≤ 1) ∧
      (‖cx A‖ ≤ τ₀⁻¹ ∧ ‖cx B‖ ≤ τ₀⁻¹) ∧ (τ₀ ≤ (p : ℝ) / n ∧ (p : ℝ) / n ≤ τ₀⁻¹) ∧
      (detLaw B A).support = (atoms : Set ℝ) ∪ ⋃ k, Icc (l k) (u k) ∧
      ∀ e : Bool × ι, ∃ he, IsRegularEdge B A τ (if e.1 then u e.2 else l e.2) he :=
  ⟨fun h => ⟨⟨h.symm_B, h.symm_A⟩, ⟨⟨h.tau0_pos, h.tau0_le⟩, h.tau_pos, h.tau_le⟩,
      ⟨h.norm_A, h.norm_B⟩, ⟨h.aspect_low, h.aspect_up⟩, h.supp_eq, h.regular⟩,
    fun ⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5, h6⟩, ⟨h7, h8⟩, ⟨h9, h10⟩, h11, h12⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩⟩

/-- The constant in the bound for the derivative of `Π`. -/
theorem piDerC_def (τ₀ b : ℝ) :
    piDerC τ₀ b = (b + τ₀⁻¹ * b + τ₀⁻¹ * b ^ 2) ^ 2 * (1 + τ₀⁻¹ ^ 2 * b ^ 2) := rfl

end AnisotropicLocalLaws
