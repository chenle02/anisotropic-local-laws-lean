import Mathlib
import ChallengeDefs.Component.ExteriorBounds
import ChallengeDefs.Dyson.SupportData
import ChallengeDefs.Edge.EdgeBounds
import ChallengeDefs.Eigenvalues.FixedDistance

/-! Definitions copied from `AnisotropicLocalLaws.Eigenvalues.OutsideLocation` by `scripts/comparator/generate.py`. -/

open MeasureTheory Filter Set

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace AnisotropicLocalLaws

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

/-- The lower comparison constant for Im m outside the support. -/
noncomputable def olocLo (τ₀ τ τ' : ℝ) : ℝ :=
  min (edgeClo τ₀ τ) (τ₀ / (τ₀⁻¹ + imhH τ τ₀) ^ 2 * √τ')

/-- The upper comparison constant for Im m outside the support. -/
noncomputable def olocUp (τ₀ τ τ' : ℝ) : ℝ :=
  max (edgeCup τ₀ τ) (τ₀⁻¹ / τ' ^ 2 * √(τ' + τ⁻¹))

/-- The bound of `‖M‖ + ‖R‖` off the support. -/
noncomputable def olocCM (τ₀ τ τ' : ℝ) : ℝ := max (edgeCM τ₀ τ) (Kext τ τ₀ τ')

end Model

end AnisotropicLocalLaws
