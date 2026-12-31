import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnisotropicLocalLaws.LinearAlgebra.BilinearNorm

/-! # Leibniz expansions for finite products

`iteratedDeriv_finset_prod` expands the derivative of a finite product with multinomial weights.
`iteratedDeriv_prod_fin` gives the version indexed by `Fin M`.
`cubicFactor` lists the factors of `G d^(m - 1) dbar^m`, and
`iteratedDeriv_cubicProduct` expands the derivatives of that product.

The proof of `iteratedDeriv_finset_prod` follows the shape of Mathlib's proof of the multinomial
theorem `Finset.sum_pow_eq_sum_piAntidiag_of_commute`.
-/

namespace AnisotropicLocalLaws.LeibnizCount

open Finset

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- **The analytic Leibniz rule for a finite product.**  The `n`-th derivative
of `∏_{i ∈ s} f i` is the sum over the allocations `κ ∈ s.piAntidiag n` of `n`
derivatives among the factors, with multiplicity `Nat.multinomial s κ`. -/
theorem iteratedDeriv_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → 𝕜 → 𝔸) (x : 𝕜) :
    ∀ n : ℕ, (∀ i ∈ s, ContDiff 𝕜 n (f i)) →
      iteratedDeriv n (fun t => ∏ i ∈ s, f i t) x =
        ∑ κ ∈ s.piAntidiag n,
          (Nat.multinomial s κ : 𝔸) * ∏ i ∈ s, iteratedDeriv (κ i) (f i) x := by
  induction s using Finset.cons_induction with
  | empty =>
    intro n _
    cases n with
    | zero => simp
    | succ n => simp [iteratedDeriv_const]
  | cons a s has ih =>
    intro n hf
    have hfa : ContDiff 𝕜 n (f a) := hf a (mem_cons_self a s)
    have hfs : ∀ i ∈ s, ContDiff 𝕜 n (f i) := fun i hi => hf i (mem_cons_of_mem hi)
    have hprod : (fun t => ∏ i ∈ cons a s has, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      funext t; rw [prod_cons]
    rw [hprod, iteratedDeriv_fun_mul hfa.contDiffAt (contDiff_prod hfs).contDiffAt]
    rw [piAntidiag_cons, sum_disjiUnion, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [ih (n - j) (fun i hi => (hfs i hi).of_le (by exact_mod_cast Nat.sub_le n j)),
      mul_sum, sum_map]
    refine sum_congr rfl fun g hg => ?_
    rw [mem_piAntidiag] at hg
    have hga : g a = 0 := not_imp_comm.1 (hg.2 a) has
    have hoff : ∀ i ∈ s, (g i + if i = a then j else 0) = g i := fun i hi => by
      simp [ne_of_mem_of_not_mem hi has]
    have hmult : Nat.multinomial s (g + fun t => if t = a then j else 0)
        = Nat.multinomial s g := Nat.multinomial_congr hoff
    have hsum : ∑ i ∈ s, (g i + if i = a then j else 0) = n - j := by
      rw [sum_congr rfl hoff]; exact hg.1
    have hprods : ∏ i ∈ s, iteratedDeriv (g i + if i = a then j else 0) (f i) x
        = ∏ i ∈ s, iteratedDeriv (g i) (f i) x :=
      prod_congr rfl fun i hi => by rw [hoff i hi]
    simp only [addRightEmbedding_apply, Pi.add_apply, Nat.multinomial_cons, prod_cons,
      hga, zero_add, if_true]
    rw [hsum, Nat.add_sub_cancel' hjn, hmult, hprods]
    push_cast
    ring

/-- The Leibniz rule for `M` factors indexed by `Fin M`. -/
theorem iteratedDeriv_prod_fin {M : ℕ} (f : Fin M → 𝕜 → 𝔸) (x : 𝕜) {k : ℕ}
    (hf : ∀ i, ContDiff 𝕜 k (f i)) :
    iteratedDeriv k (fun t => ∏ i, f i t) x =
      ∑ κ ∈ piAntidiag (univ : Finset (Fin M)) k,
        (Nat.multinomial univ κ : 𝔸) * ∏ i, iteratedDeriv (κ i) (f i) x :=
  iteratedDeriv_finset_prod univ f x k fun i _ => hf i

end General

section Cubic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- The `2m` factors of `G d^(m - 1) dbar^m`: the first is `G`,
the next `m - 1` are `d`, and the last `m` are `dbar`. -/
def cubicFactor (m : ℕ) (G d dbar : 𝕜 → 𝔸) (i : Fin (2 * m)) : 𝕜 → 𝔸 :=
  if (i : ℕ) = 0 then G else if (i : ℕ) < m then d else dbar

omit [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 𝔸] in
theorem prod_cubicFactor {m : ℕ} (hm : 1 ≤ m) (G d dbar : 𝕜 → 𝔸) (t : 𝕜) :
    ∏ i, cubicFactor m G d dbar i t = G t * d t ^ (m - 1) * dbar t ^ m := by
  set g : ℕ → 𝔸 := fun i => if i = 0 then G t else if i < m then d t else dbar t with hg
  have hpt : ∀ i : Fin (2 * m), cubicFactor m G d dbar i t = g i := fun i => by
    simp only [cubicFactor, hg]; split_ifs <;> rfl
  rw [Fintype.prod_congr _ _ hpt, Fin.prod_univ_eq_prod_range g (2 * m),
    ← prod_range_mul_prod_Ico g (by omega : m ≤ 2 * m)]
  have hIco : ∏ i ∈ Ico m (2 * m), g i = dbar t ^ m := by
    rw [prod_congr rfl (g := fun _ => dbar t), prod_const, Nat.card_Ico]
    · congr 1; omega
    · intro i hi
      rw [mem_Ico] at hi
      simp only [hg]
      rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hrange : ∏ i ∈ range (m' + 1), g i = d t ^ m' * G t := by
    rw [prod_range_succ', prod_congr rfl (g := fun _ => d t), prod_const, card_range]
    · simp [hg]
    · intro i hi
      rw [mem_range] at hi
      simp only [hg]
      rw [if_neg (by omega), if_pos (by omega)]
  rw [hIco, hrange, Nat.add_sub_cancel]
  ring

theorem contDiff_cubicFactor {m : ℕ} {G d dbar : 𝕜 → 𝔸} {k : ℕ}
    (hG : ContDiff 𝕜 k G) (hd : ContDiff 𝕜 k d) (hdbar : ContDiff 𝕜 k dbar)
    (i : Fin (2 * m)) : ContDiff 𝕜 k (cubicFactor m G d dbar i) := by
  unfold cubicFactor; split_ifs <;> assumption

/-- **The analytic Leibniz expansion of `∂^k (𝒢 d^{m-1} d̄^m)`** over the
allocations of `k` derivatives among the `2m` factors. -/
theorem iteratedDeriv_cubicProduct {m : ℕ} (hm : 1 ≤ m) {G d dbar : 𝕜 → 𝔸} {k : ℕ}
    (hG : ContDiff 𝕜 k G) (hd : ContDiff 𝕜 k d) (hdbar : ContDiff 𝕜 k dbar) (x : 𝕜) :
    iteratedDeriv k (fun t => G t * d t ^ (m - 1) * dbar t ^ m) x =
      ∑ κ ∈ piAntidiag (univ : Finset (Fin (2 * m))) k,
        (Nat.multinomial univ κ : 𝔸) *
          ∏ i, iteratedDeriv (κ i) (cubicFactor m G d dbar i) x := by
  have h : (fun t => G t * d t ^ (m - 1) * dbar t ^ m)
      = fun t => ∏ i, cubicFactor m G d dbar i t := by
    funext t; rw [prod_cubicFactor hm]
  rw [h]
  exact iteratedDeriv_prod_fin _ x (contDiff_cubicFactor hG hd hdbar)

end Cubic

end AnisotropicLocalLaws.LeibnizCount
