import Mathlib.Analysis.Complex.Norm
import AnisotropicLocalLaws.Probability.StochasticDomination

/-! # Uniform stochastic bounds from finite nets

`SDomAll` expresses simultaneous domination over a domain on one event.
`PolyNet` requires polynomially sized nets at every polynomial mesh.
`SDom.all_of_net` transfers pointwise bounds through such nets.
`polyNet_of_bounded` supplies nets for polynomially bounded subsets of the complex plane.
-/

open MeasureTheory Filter Finset

namespace AnisotropicLocalLaws

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
  {V : ℕ → Type*} {P : Type*}

/-- The labels of a pointwise statement: an outer label `v` and a point `w ∈ S n v`. -/
abbrev SLab (S : ∀ n, V n → Set P) (n : ℕ) : Type _ := {q : V n × P // q.2 ∈ S n q.1}

/-- `ξ ≺ ζ` on `S`, for all points of `S n v` on one event, uniformly in the outer label `v`. -/
def SDomAll (μ : ∀ n, Measure (Ω n)) (S : ∀ n, V n → Set P) (ξ ζ : ∀ n, V n → P → Ω n → ℝ) :
    Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∀ᶠ n : ℕ in atTop, ∀ v : V n,
    (μ n).real {ω | ∃ w ∈ S n v, (n : ℝ) ^ ε * ζ n v w ω < ξ n v w ω} ≤ (n : ℝ) ^ (-D)

/-- `S` has nets of polynomial size at every polynomial mesh, made of points of `S`. -/
def PolyNet [PseudoMetricSpace P] (S : ∀ n, V n → Set P) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∃ N : Finset P,
    (N : Set P) ⊆ S n v ∧ (N.card : ℝ) ≤ (n : ℝ) ^ C ∧
      ∀ w ∈ S n v, ∃ w' ∈ N, dist w w' ≤ (n : ℝ) ^ (-a)

section Use
variable {S S' : ∀ n, V n → Set P} {ξ ζ : ∀ n, V n → P → Ω n → ℝ}

/-- **One event for all points**, for any choice `v n` of the outer label. -/
theorem SDomAll.whp (h : SDomAll μ S ξ ζ) (v : ∀ n, V n) {ε : ℝ} (hε : 0 < ε) :
    WHP μ fun n => {ω | ∀ w ∈ S n (v n), ξ n (v n) w ω ≤ (n : ℝ) ^ ε * ζ n (v n) w ω} := by
  intro D hD
  filter_upwards [h ε hε D hD] with n hn
  have e : {ω | ∀ w ∈ S n (v n), ξ n (v n) w ω ≤ (n : ℝ) ^ ε * ζ n (v n) w ω}ᶜ =
      {ω | ∃ w ∈ S n (v n), (n : ℝ) ^ ε * ζ n (v n) w ω < ξ n (v n) w ω} := by
    ext ω; simp
  rw [e]
  exact hn (v n)

variable [∀ n, IsProbabilityMeasure (μ n)]

/-- Comparison of the two sides on the domain, for large `n`. -/
theorem SDomAll.mono_on {ξ' ζ' : ∀ n, V n → P → Ω n → ℝ} (h : SDomAll μ S ξ ζ)
    (hle : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ w ∈ S n v, ∀ ω,
      ξ' n v w ω ≤ ξ n v w ω ∧ ζ n v w ω ≤ ζ' n v w ω) : SDomAll μ S ξ' ζ' := by
  intro ε hε D hD
  filter_upwards [h ε hε D hD, hle] with n hn hl v
  refine (measureReal_mono ?_).trans (hn v)
  rintro ω ⟨w, hw, hlt⟩
  obtain ⟨h1, h2⟩ := hl v w hw ω
  exact ⟨w, hw, lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by positivity))
    (lt_of_lt_of_le hlt h1)⟩

/-- **The union bound over a net, abstract form.** Suppose `ξ ≺ ζ` at each point of `S`,
uniformly. Suppose that for large `n` each `S n v` has a finite subset `N` with at most `n^C`
points such that every `w ∈ S n v` has a `w' ∈ N` with `ξ(w) ≤ ξ(w') + K ζ(w)` and
`ζ(w') ≤ K ζ(w)` on an event `Ξ` of high probability. Then `ξ ≤ n^ε ζ` at all points of `S n v`
on one event of high probability. -/
theorem SDom.all_of_net {Ξ : ∀ n, Set (Ω n)} (hΞ : WHP μ Ξ) {C K : ℝ} (hK : 0 ≤ K)
    (hζ : ∀ n v, ∀ w ∈ S n v, ∀ ω, 0 ≤ ζ n v w ω)
    (h : SDom μ (U := SLab S) (fun n q ω => ξ n q.1.1 q.1.2 ω) (fun n q ω => ζ n q.1.1 q.1.2 ω))
    (hnet : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∃ N : Finset P, (N : Set P) ⊆ S n v ∧
      (N.card : ℝ) ≤ (n : ℝ) ^ C ∧ ∀ w ∈ S n v, ∃ w' ∈ N, ∀ ω ∈ Ξ n,
        ξ n v w ω ≤ ξ n v w' ω + K * ζ n v w ω ∧ ζ n v w' ω ≤ K * ζ n v w ω) :
    SDomAll μ S ξ ζ := by
  intro ε hε D hD
  filter_upwards [h (ε / 2) (half_pos hε) (D + 1 + |C|) (by positivity), hΞ (D + 1) (by linarith),
    hnet, two_mul_rpow_le (D := D), eventually_one_le_natCast,
    eventually_le_rpow (2 * K) (half_pos hε)] with n h1 h2 h3 h4 hn hx v
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  obtain ⟨N, hNS, hNc, hN⟩ := h3 v
  have e : (n : ℝ) ^ ε = (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have hx1 : 1 ≤ (n : ℝ) ^ (ε / 2) := Real.one_le_rpow hn (half_pos hε).le
  set x := (n : ℝ) ^ (ε / 2)
  set bad : P → Set (Ω n) := fun w' => {ω | x * ζ n v w' ω < ξ n v w' ω}
  have hsub : {ω | ∃ w ∈ S n v, (n : ℝ) ^ ε * ζ n v w ω < ξ n v w ω} ⊆
      (⋃ w' ∈ N, bad w') ∪ (Ξ n)ᶜ := by
    rintro ω ⟨w, hw, hlt⟩
    by_contra hc
    simp only [Set.mem_union, not_or, Set.mem_compl_iff, not_not, Set.mem_iUnion, not_exists] at hc
    obtain ⟨w', hw', hcl⟩ := hN w hw
    obtain ⟨c1, c2⟩ := hcl ω hc.2
    have c3 : ξ n v w' ω ≤ x * ζ n v w' ω := not_lt.mp (hc.1 w' hw')
    have hz := hζ n v w hw ω
    have c4 : x * ζ n v w' ω ≤ x * (K * ζ n v w ω) :=
      mul_le_mul_of_nonneg_left c2 (by linarith)
    have c5 : 0 ≤ (x - 1) * (K * ζ n v w ω) :=
      mul_nonneg (by linarith) (mul_nonneg hK hz)
    have c6 : 0 ≤ (x - 2 * K) * (x * ζ n v w ω) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hz)
    rw [e] at hlt
    nlinarith
  calc (μ n).real {ω | ∃ w ∈ S n v, (n : ℝ) ^ ε * ζ n v w ω < ξ n v w ω}
      ≤ (μ n).real ((⋃ w' ∈ N, bad w') ∪ (Ξ n)ᶜ) := measureReal_mono hsub
    _ ≤ (μ n).real (⋃ w' ∈ N, bad w') + (μ n).real (Ξ n)ᶜ := measureReal_union_le _ _
    _ ≤ (n : ℝ) ^ (-(D + 1)) + (n : ℝ) ^ (-(D + 1)) := by
        refine add_le_add ?_ h2
        calc (μ n).real (⋃ w' ∈ N, bad w') ≤ ∑ w' ∈ N, (μ n).real (bad w') :=
              measureReal_biUnion_finset_le _ _
          _ ≤ ∑ _w' ∈ N, (n : ℝ) ^ (-(D + 1 + |C|)) :=
              Finset.sum_le_sum fun w' hw' => h1 ⟨(v, w'), hNS hw'⟩
          _ = (N.card : ℝ) * (n : ℝ) ^ (-(D + 1 + |C|)) := by simp
          _ ≤ (n : ℝ) ^ (-(D + 1)) := card_mul_rpow_le hn hNc
    _ ≤ (n : ℝ) ^ (-D) := h4

variable [PseudoMetricSpace P]

/-- **Pointwise domination and a relative Lipschitz bound give one event.** The set `S` has nets of
polynomial size; on an event `Ξ` of high probability, for `w, w' ∈ S n v` at distance at most
`n^{-a₀}`, `ξ(w) ≤ ξ(w') + n^C |w - w'| ζ(w)` and `ζ(w') ≤ K ζ(w)`. -/
theorem SDom.all_of_rel_lipschitz (hS : PolyNet S) {Ξ : ∀ n, Set (Ω n)} (hΞ : WHP μ Ξ)
    {C K a₀ : ℝ} (hK : 1 ≤ K)
    (hζ : ∀ n v, ∀ w ∈ S n v, ∀ ω, 0 ≤ ζ n v w ω)
    (h : SDom μ (U := SLab S) (fun n q ω => ξ n q.1.1 q.1.2 ω) (fun n q ω => ζ n q.1.1 q.1.2 ω))
    (hlip : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ w ∈ S n v, ∀ w' ∈ S n v,
      dist w w' ≤ (n : ℝ) ^ (-a₀) → ∀ ω ∈ Ξ n,
        ξ n v w ω ≤ ξ n v w' ω + (n : ℝ) ^ C * dist w w' * ζ n v w ω)
    (hcmp : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ w ∈ S n v, ∀ w' ∈ S n v,
      dist w w' ≤ (n : ℝ) ^ (-a₀) → ∀ ω ∈ Ξ n, ζ n v w' ω ≤ K * ζ n v w ω) :
    SDomAll μ S ξ ζ := by
  obtain ⟨Cn, hCn⟩ := hS (max 1 (max a₀ C)) (lt_of_lt_of_le one_pos (le_max_left _ _))
  refine h.all_of_net hΞ (C := Cn) (by linarith : 0 ≤ K) hζ ?_
  filter_upwards [hCn, hlip, hcmp, eventually_one_le_natCast] with n h1 h2 h3 hn v
  have h0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn
  obtain ⟨N, hNS, hNc, hN⟩ := h1 v
  refine ⟨N, hNS, hNc, fun w hw => ?_⟩
  obtain ⟨w', hw', hd⟩ := hN w hw
  have ha : a₀ ≤ max 1 (max a₀ C) := (le_max_left _ _).trans (le_max_right _ _)
  have hc : C ≤ max 1 (max a₀ C) := (le_max_right _ _).trans (le_max_right _ _)
  have hd0 : dist w w' ≤ (n : ℝ) ^ (-a₀) :=
    hd.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
  have hd1 : (n : ℝ) ^ C * dist w w' ≤ 1 := by
    calc (n : ℝ) ^ C * dist w w' ≤ (n : ℝ) ^ C * (n : ℝ) ^ (-C) :=
          mul_le_mul_of_nonneg_left
            (hd.trans (Real.rpow_le_rpow_of_exponent_le hn (by linarith))) (by positivity)
      _ = 1 := by rw [← Real.rpow_add h0, add_neg_cancel, Real.rpow_zero]
  refine ⟨w', hw', fun ω hω => ⟨?_, h3 v w hw w' (hNS hw') hd0 ω hω⟩⟩
  refine (h2 v w hw w' (hNS hw') hd0 ω hω).trans ?_
  have := mul_le_mul_of_nonneg_right (hd1.trans hK) (hζ n v w hw ω)
  linarith

end Use

/-! ### Nets in the complex plane -/

/-- A set in the disc `|z| ≤ R` has a subset of at most `(2MR + 5)²` points that is `2/M`-dense
in it: one point of the set in each cell of the grid of side `1/M` that the set meets. -/
theorem exists_net_of_bounded (S : Set ℂ) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 < M)
    (hS : ∀ z ∈ S, ‖z‖ ≤ R) :
    ∃ N : Finset ℂ, (N : Set ℂ) ⊆ S ∧ (N.card : ℝ) ≤ (2 * (M * R) + 5) ^ 2 ∧
      ∀ z ∈ S, ∃ w ∈ N, dist z w ≤ 2 / M := by
  classical
  set c : ℂ → ℤ × ℤ := fun z => (⌊z.re * M⌋, ⌊z.im * M⌋) with hc
  set L : ℕ := ⌈M * R⌉₊ + 1 with hL
  have hLge : M * R + 1 ≤ L := by
    have := Nat.le_ceil (M * R)
    rw [hL]; push_cast; linarith
  have hLle : (L : ℝ) ≤ M * R + 2 := by
    have := Nat.ceil_lt_add_one (mul_nonneg hM.le hR)
    rw [hL]; push_cast; linarith
  have hfl : ∀ x : ℝ, |x| ≤ R → ⌊x * M⌋ ∈ Finset.Icc (-(L : ℤ)) L := by
    intro x hx
    obtain ⟨h1, h2⟩ := abs_le.mp hx
    rw [Finset.mem_Icc]
    constructor
    · rw [Int.le_floor]; push_cast; nlinarith
    · have : (⌊x * M⌋ : ℝ) ≤ L := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast this
  set Q := (Finset.Icc (-(L : ℤ)) L) ×ˢ (Finset.Icc (-(L : ℤ)) L) with hQ
  have hcQ : ∀ z ∈ S, c z ∈ Q := fun z hz => Finset.mem_product.mpr
    ⟨hfl _ ((Complex.abs_re_le_norm z).trans (hS z hz)),
      hfl _ ((Complex.abs_im_le_norm z).trans (hS z hz))⟩
  have hg : ∀ q : ℤ × ℤ, ∃ w : ℂ, (∃ z ∈ S, c z = q) → w ∈ S ∧ c w = q := by
    intro q
    by_cases h : ∃ z ∈ S, c z = q
    · obtain ⟨z, hz⟩ := h; exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hg
  refine ⟨(Q.filter fun q => ∃ z ∈ S, c z = q).image g, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    exact (hg q (Finset.mem_filter.mp hq).2).1
  · have h1 : ((Q.filter fun q => ∃ z ∈ S, c z = q).image g).card ≤ (2 * L + 1) ^ 2 := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (le_of_eq ?_))
      rw [hQ, Finset.card_product, Int.card_Icc,
        show ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 by omega, sq]
    have h2 : (((Q.filter fun q => ∃ z ∈ S, c z = q).image g).card : ℝ) ≤ (2 * L + 1) ^ 2 := by
      exact_mod_cast h1
    refine h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  · intro z hz
    obtain ⟨hw, he⟩ := hg (c z) ⟨z, hz, rfl⟩
    refine ⟨g (c z), Finset.mem_image.mpr
      ⟨c z, Finset.mem_filter.mpr ⟨hcQ z hz, z, hz, rfl⟩, rfl⟩, ?_⟩
    set w := g (c z)
    simp only [hc, Prod.mk.injEq] at he
    have hcell : ∀ x y : ℝ, ⌊y * M⌋ = ⌊x * M⌋ → |x - y| ≤ 1 / M := by
      intro x y hxy
      have := (Int.abs_sub_lt_one_of_floor_eq_floor hxy.symm).le
      rw [← sub_mul, abs_mul, abs_of_pos hM] at this
      rwa [le_div_iff₀ hM]
    rw [Complex.dist_eq]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    have e : 2 / M = 1 / M + 1 / M := by ring
    rw [e]
    exact add_le_add (hcell _ _ he.1) (hcell _ _ he.2)

/-- A family of complex sets eventually contained in disks of radius `n^b`
has polynomially sized nets at every polynomial mesh. -/
theorem polyNet_of_bounded {S : ∀ n, V n → Set ℂ} {b : ℝ}
    (hS : ∀ᶠ n : ℕ in atTop, ∀ v : V n, ∀ z ∈ S n v, ‖z‖ ≤ (n : ℝ) ^ b) : PolyNet S := by
  intro a ha
  refine ⟨2 * (a + |b|) + 1, ?_⟩
  filter_upwards [hS, eventually_ge_atTop 81] with n h1 hn v
  have hn' : (81 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0 : ℝ) < n := by linarith
  have hb : (n : ℝ) ^ b ≤ (n : ℝ) ^ |b| :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self b)
  obtain ⟨N, hNS, hNc, hN⟩ := exists_net_of_bounded (S n v) (R := (n : ℝ) ^ |b|)
    (M := 2 * (n : ℝ) ^ a) (by positivity) (by positivity) fun z hz => (h1 v z hz).trans hb
  refine ⟨N, hNS, hNc.trans ?_, fun z hz => ?_⟩
  · have e1 : 2 * (n : ℝ) ^ a * (n : ℝ) ^ |b| = 2 * (n : ℝ) ^ (a + |b|) := by
      rw [Real.rpow_add h0]; ring
    have e2 : (n : ℝ) ^ (2 * (a + |b|) + 1) = ((n : ℝ) ^ (a + |b|)) ^ 2 * n := by
      rw [Real.rpow_add_one h0.ne', mul_comm 2 (a + |b|), Real.rpow_mul h0.le, Real.rpow_two]
    have h2 : 1 ≤ (n : ℝ) ^ (a + |b|) := Real.one_le_rpow (by linarith) (by positivity)
    rw [e1, e2]
    set y := (n : ℝ) ^ (a + |b|)
    calc (2 * (2 * y) + 5) ^ 2 ≤ (9 * y) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = y ^ 2 * 81 := by ring
      _ ≤ y ^ 2 * n := mul_le_mul_of_nonneg_left hn' (by positivity)
  · obtain ⟨w, hw, hd⟩ := hN z hz
    refine ⟨w, hw, hd.trans (le_of_eq ?_)⟩
    rw [Real.rpow_neg h0.le]
    field_simp

end AnisotropicLocalLaws
