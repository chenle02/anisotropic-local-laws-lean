import Mathlib

/-! # Quadratic coordinates near an analytic critical point

`edge_taylor` factors a holomorphic function around a nondegenerate critical point.
`edge_psi` constructs a quadratic coordinate respecting complex conjugation.
`edge_psi_inverse` gives an inverse with bounds on its norm and imaginary part.
-/


open Metric Set
open scoped ComplexConjugate Topology

namespace AnisotropicLocalLaws

/-- A constant for Cauchy estimates through the third derivative. -/
noncomputable def edgeKgen (K0 r1 : ℝ) : ℝ := 6 * K0 * (2 / r1) ^ 3

/-- `r_* = min(r₁/4, τ/(2K))`. -/
noncomputable def edgeRs (K0 r1 τ : ℝ) : ℝ := min (r1 / 4) (τ / (2 * edgeKgen K0 r1))

theorem edgeK_pos {K0 r1 : ℝ} (hK0 : 0 < K0) (hr : 0 < r1) : 0 < edgeKgen K0 r1 := by
  unfold edgeKgen; positivity

theorem edgeRs_pos {K0 r1 τ : ℝ} (hK0 : 0 < K0) (hr : 0 < r1) (hτ : 0 < τ) :
    0 < edgeRs K0 r1 τ := by
  have := edgeK_pos hK0 hr
  unfold edgeRs; exact lt_min (by positivity) (by positivity)

section Taylor
variable {f : ℂ → ℂ} {c e a r1 K0 τ : ℝ}

/-- Cauchy's estimate for the second derivative at the centre, on radius `ρ < r₁`. -/
theorem edge_second_le (hf : DifferentiableOn ℂ f (ball (c : ℂ) r1))
    (hK : ∀ h ∈ ball (c : ℂ) r1, ‖f h‖ ≤ K0) (ha : deriv (deriv f) c = (a : ℂ))
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < r1) : |a| ≤ 2 * K0 / ρ ^ 2 := by
  have hsub : closedBall (c : ℂ) ρ ⊆ ball (c : ℂ) r1 := closedBall_subset_ball hρ1
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hρ
    ((hf.mono hsub).diffContOnCl_ball Subset.rfl)
    (fun z hz => hK z (hsub (sphere_subset_closedBall hz)))
  rw [iteratedDeriv_succ, iteratedDeriv_one, ha, Complex.norm_real, Real.norm_eq_abs] at h
  simpa [Nat.factorial] using h

/-- `|x''(h_e)| ≤ K`, when `r₁ ≤ 1`. -/
theorem edge_second_le_K (hK0 : 0 < K0) (hr : 0 < r1) (hr1 : r1 ≤ 1)
    (hf : DifferentiableOn ℂ f (ball (c : ℂ) r1))
    (hK : ∀ h ∈ ball (c : ℂ) r1, ‖f h‖ ≤ K0) (ha : deriv (deriv f) c = (a : ℂ)) :
    |a| ≤ edgeKgen K0 r1 := by
  refine (edge_second_le hf hK ha (half_pos hr) (half_lt_self hr)).trans ?_
  have h2 : (1 : ℝ) ≤ 2 / r1 := by rw [le_div_iff₀ hr]; linarith
  have e1 : 2 * K0 / (r1 / 2) ^ 2 = 2 * K0 * (2 / r1) ^ 2 := by field_simp
  rw [e1, edgeKgen]
  have h3 : (2 / r1) ^ 2 ≤ (2 / r1) ^ 3 := pow_le_pow_right₀ h2 (by norm_num)
  have h4 : 0 ≤ (2 / r1) ^ 2 := by positivity
  nlinarith

/-- A quadratic Taylor factorization with a holomorphic relative remainder and a linear bound. -/
theorem edge_taylor (hK0 : 0 < K0) (hr : 0 < r1) (hτ : 0 < τ)
    (hf : DifferentiableOn ℂ f (ball (c : ℂ) r1))
    (hK : ∀ h ∈ ball (c : ℂ) r1, ‖f h‖ ≤ K0) (he : f c = (e : ℂ)) (hd : deriv f c = 0)
    (ha : deriv (deriv f) c = (a : ℂ)) (hτa : τ ≤ |a|) :
    ∃ ε : ℂ → ℂ, DifferentiableOn ℂ ε (ball (c : ℂ) r1) ∧
      (∀ h ∈ ball (c : ℂ) r1, f h = e + a / 2 * (h - c) ^ 2 * (1 + ε h)) ∧
      ∀ h ∈ ball (c : ℂ) (r1 / 2), ‖ε h‖ ≤ edgeKgen K0 r1 / (3 * τ) * ‖h - c‖ := by
  have hcB : ball (c : ℂ) r1 ∈ 𝓝 (c : ℂ) := ball_mem_nhds _ hr
  set g1 := dslope f c with hg1
  set g2 := dslope g1 c with hg2
  set g3 := dslope g2 c with hg3
  have d1 : DifferentiableOn ℂ g1 (ball (c : ℂ) r1) := (Complex.differentiableOn_dslope hcB).2 hf
  have d2 : DifferentiableOn ℂ g2 (ball (c : ℂ) r1) := (Complex.differentiableOn_dslope hcB).2 d1
  have d3 : DifferentiableOn ℂ g3 (ball (c : ℂ) r1) := (Complex.differentiableOn_dslope hcB).2 d2
  have g1c : g1 c = 0 := by rw [hg1, dslope_same, hd]
  have E1 : ∀ h, f h = e + (h - c) * g1 h := fun h => by
    have := sub_smul_dslope f (c : ℂ) h
    rw [smul_eq_mul, he] at this
    rw [hg1, this]; ring
  have E2 : ∀ h, g1 h = (h - c) * g2 h := fun h => by
    have := sub_smul_dslope g1 (c : ℂ) h
    rw [smul_eq_mul, g1c, sub_zero] at this
    exact this.symm
  have E3 : ∀ h, g2 h = g2 c + (h - c) * g3 h := fun h => by
    have := sub_smul_dslope g2 (c : ℂ) h
    rw [smul_eq_mul] at this
    rw [hg3, this]; ring
  -- `g₂(c) = a/2`
  have g2c : g2 c = a / 2 := by
    have hev : deriv f =ᶠ[𝓝 (c : ℂ)] fun h => (h - c) * (2 * g2 h + (h - c) * deriv g2 h) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (c : ℂ)) hr)] with h hh
      have hdg : HasDerivAt g2 (deriv g2 h) h :=
        ((d2 h hh).differentiableAt (isOpen_ball.mem_nhds hh)).hasDerivAt
      have hs : HasDerivAt (fun h : ℂ => h - c) 1 h := (hasDerivAt_id h).sub_const _
      have ht := (hs.mul (hs.mul hdg)).const_add (e : ℂ)
      have hfe : f = fun h => (e : ℂ) + ((fun h : ℂ => h - c) * ((fun h : ℂ => h - c) * g2)) h := by
        funext h'; rw [E1 h', E2 h']; rfl
      rw [← hfe] at ht
      rw [ht.deriv]
      simp only [Pi.mul_apply]
      ring
    have hdg2 : DifferentiableAt ℂ (deriv g2) (c : ℂ) :=
      ((d2.deriv isOpen_ball) _ (mem_ball_self hr)).differentiableAt hcB
    have hdg : DifferentiableAt ℂ g2 (c : ℂ) := (d2 _ (mem_ball_self hr)).differentiableAt hcB
    have hs : HasDerivAt (fun h : ℂ => h - c) 1 (c : ℂ) := (hasDerivAt_id _).sub_const _
    have hG : DifferentiableAt ℂ (fun h => 2 * g2 h + (h - c) * deriv g2 h) (c : ℂ) :=
      (hdg.const_mul 2).add (hs.differentiableAt.mul hdg2)
    have h1 := (hs.mul hG.hasDerivAt).deriv
    have h2 : deriv (deriv f) c = 2 * g2 c := by
      rw [hev.deriv_eq]
      refine h1.trans ?_
      simp
    rw [ha] at h2
    rw [h2]; ring
  have ha0 : a ≠ 0 := fun h => by rw [h, abs_zero] at hτa; linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have E : ∀ h, f h = e + a / 2 * (h - c) ^ 2 + (h - c) ^ 3 * g3 h := fun h => by
    rw [E1 h, E2 h, E3 h, g2c]; ring
  -- the bound of `g₃`
  have hKp := edgeK_pos hK0 hr
  set ρ := 3 * r1 / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < r1 := by rw [hρdef]; linarith
  have hsub : closedBall (c : ℂ) ρ ⊆ ball (c : ℂ) r1 := closedBall_subset_ball hρ1
  have hs3 : ∀ h ∈ sphere (c : ℂ) ρ, ‖g3 h‖ ≤ edgeKgen K0 r1 / 6 := by
    intro h hh
    have hn : ‖h - c‖ = ρ := by rwa [mem_sphere_iff_norm] at hh
    have h1 : (h - c) ^ 3 * g3 h = f h - e - a / 2 * (h - c) ^ 2 := by rw [E h]; ring
    have h2 : ρ ^ 3 * ‖g3 h‖ ≤ K0 + K0 + |a| / 2 * ρ ^ 2 := by
      have := congrArg norm h1
      rw [norm_mul, norm_pow, hn] at this
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        (hK h (hsub (sphere_subset_closedBall hh))) ?_)) (le_of_eq ?_))
      · rw [← he]; exact hK _ (mem_ball_self hr)
      · rw [norm_mul, norm_pow, hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_ofNat]
    have h3 := edge_second_le hf hK ha hρ hρ1
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : ρ ^ 3 * ‖g3 h‖ ≤ 3 * K0 := by linarith
    have h5 : 3 * K0 ≤ ρ ^ 3 * (edgeKgen K0 r1 / 6) := by
      have : ρ ^ 3 * (edgeKgen K0 r1 / 6) = 27 / 8 * K0 := by
        rw [hρdef, edgeKgen]; field_simp; norm_num
      rw [this]; linarith
    exact le_of_mul_le_mul_left (h4.trans h5) (by positivity)
  have hb3 : ∀ h ∈ closedBall (c : ℂ) ρ, ‖g3 h‖ ≤ edgeKgen K0 r1 / 6 := by
    intro h hh
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (c : ℂ) ρ) isBounded_ball
      ((d3.mono hsub).diffContOnCl_ball Subset.rfl) (fun z hz => hs3 z ?_) ?_
    · rwa [frontier_ball _ hρ.ne'] at hz
    · rwa [closure_ball _ hρ.ne']
  refine ⟨fun h => 2 / a * ((h - c) * g3 h), ?_, fun h _ => ?_, fun h hh => ?_⟩
  · exact ((differentiableOn_id.sub_const _).mul d3).const_mul _
  · rw [E h]; field_simp; ring
  · have hh' : h ∈ closedBall (c : ℂ) ρ := by
      rw [mem_ball_iff_norm] at hh
      rw [mem_closedBall_iff_norm, hρdef]; linarith
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    calc 2 / |a| * (‖h - c‖ * ‖g3 h‖) ≤ 2 / τ * (‖h - c‖ * (edgeKgen K0 r1 / 6)) := by
          gcongr
          exact hb3 h hh'
      _ = _ := by field_simp; ring

/-- `|√(1+ε) - 1| ≤ |ε|` and `1/2 ≤ |√(1+ε)|` for the root with nonnegative real part. -/
theorem sqrt_one_add_bounds {ε : ℂ} (hε : ‖ε‖ ≤ 1 / 6) :
    ‖(1 + ε) ^ (2⁻¹ : ℂ) - 1‖ ≤ ‖ε‖ ∧ 1 / 2 ≤ ‖(1 + ε) ^ (2⁻¹ : ℂ)‖ ∧
      ((1 + ε) ^ (2⁻¹ : ℂ)) ^ 2 = 1 + ε := by
  set S := (1 + ε) ^ (2⁻¹ : ℂ)
  have hsq : S ^ 2 = 1 + ε := by
    have := Complex.cpow_nat_inv_pow (1 + ε) two_ne_zero
    rwa [Nat.cast_ofNat] at this
  have hre : 0 ≤ S.re := by
    rw [Complex.cpow_inv_two_re]; positivity
  have h1 : 1 ≤ ‖S + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simpa using hre
  have h2 : ‖S - 1‖ * ‖S + 1‖ = ‖ε‖ := by
    rw [← norm_mul]; congr 1; linear_combination hsq
  have h3 : ‖S - 1‖ ≤ ‖ε‖ := by nlinarith [norm_nonneg (S - 1)]
  refine ⟨h3, ?_, hsq⟩
  have := norm_sub_norm_le (1 : ℂ) (1 - S)
  rw [norm_one, sub_sub_cancel, norm_sub_rev] at this
  linarith

/-- A quadratic coordinate centered at `c`, respecting conjugation and close to translation. -/
theorem edge_psi (hK0 : 0 < K0) (hr : 0 < r1) (hτ : 0 < τ)
    (hf : DifferentiableOn ℂ f (ball (c : ℂ) r1))
    (hK : ∀ h ∈ ball (c : ℂ) r1, ‖f h‖ ≤ K0) (he : f c = (e : ℂ)) (hd : deriv f c = 0)
    (ha : deriv (deriv f) c = (a : ℂ)) (hτa : τ ≤ |a|)
    (hconj : ∀ h ∈ ball (c : ℂ) r1, f (conj h) = conj (f h)) :
    ∃ ψ : ℂ → ℂ, ψ c = 0 ∧
      (∀ h ∈ ball (c : ℂ) (edgeRs K0 r1 τ), f h = e + a / 2 * ψ h ^ 2) ∧
      (∀ h ∈ ball (c : ℂ) (edgeRs K0 r1 τ), ψ (conj h) = conj (ψ h)) ∧
      ∀ h ∈ ball (c : ℂ) (edgeRs K0 r1 τ), ∀ h' ∈ ball (c : ℂ) (edgeRs K0 r1 τ),
        ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖ := by
  obtain ⟨ε, hεd, hεf, hεb⟩ := edge_taylor hK0 hr hτ hf hK he hd ha hτa
  have hKp := edgeK_pos hK0 hr
  set K := edgeKgen K0 r1 with hKdef
  set rs := edgeRs K0 r1 τ with hrs
  have hrs1 : rs ≤ r1 / 4 := min_le_left _ _
  have hrs2 : K * rs ≤ τ / 2 := by
    have : rs ≤ τ / (2 * K) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hsub : ball (c : ℂ) rs ⊆ ball (c : ℂ) r1 := ball_subset_ball (by linarith)
  have hsub2 : ball (c : ℂ) rs ⊆ ball (c : ℂ) (r1 / 2) := ball_subset_ball (by linarith)
  have hq : K / (3 * τ) * rs ≤ 1 / 6 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  have hε6 : ∀ h ∈ ball (c : ℂ) rs, ‖ε h‖ ≤ 1 / 6 := fun h hh =>
    (hεb h (hsub2 hh)).trans ((mul_le_mul_of_nonneg_left
      (mem_ball_iff_norm.1 hh).le (by positivity)).trans hq)
  -- Cauchy's estimate for `ε'`
  have hε' : ∀ h ∈ ball (c : ℂ) rs, ‖deriv ε h‖ ≤ 2 * K / (3 * τ) := by
    intro h hh
    have hh4 : ‖h - c‖ < r1 / 4 := (mem_ball_iff_norm.1 hh).trans_le hrs1
    have hin : ∀ ρ : ℝ, 0 < ρ → ρ < r1 / 4 → ‖deriv ε h‖ ≤ K / (3 * τ) * (r1 / 2) / ρ := by
      intro ρ hρ hρ1
      have hs : closedBall h ρ ⊆ ball (c : ℂ) (r1 / 2) := by
        intro x hx
        rw [mem_closedBall_iff_norm] at hx
        rw [mem_ball_iff_norm]
        have := norm_add_le (x - h) (h - c)
        rw [sub_add_sub_cancel] at this
        linarith
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
        ((hεd.mono (hs.trans (ball_subset_ball (by linarith)))).diffContOnCl_ball Subset.rfl) ?_
      intro x hx
      have hx' := hs (sphere_subset_closedBall hx)
      exact (hεb x hx').trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 hx').le
        (by positivity))
    have hlim : Filter.Tendsto (fun ρ : ℝ => K / (3 * τ) * (r1 / 2) / ρ) (𝓝[<] (r1 / 4))
        (𝓝 (K / (3 * τ) * (r1 / 2) / (r1 / 4))) :=
      ((continuousAt_const.div continuousAt_id (by simp only [id_eq]; positivity)).tendsto).mono_left
        nhdsWithin_le_nhds
    have hle := ge_of_tendsto hlim (by
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < r1 / 4 by positivity)] with ρ hρ
      exact hin ρ hρ.1 hρ.2)
    refine hle.trans (le_of_eq ?_)
    field_simp; norm_num
  have hslit : ∀ h ∈ ball (c : ℂ) rs, 1 + ε h ∈ Complex.slitPlane := by
    intro h hh
    left
    have := (Complex.abs_re_le_norm (ε h)).trans (hε6 h hh)
    rw [abs_le] at this
    simp only [Complex.add_re, Complex.one_re]
    linarith [this.1]
  have ha0 : a ≠ 0 := fun h => by rw [h, abs_zero] at hτa; linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hbar : ∀ h ∈ ball (c : ℂ) r1, conj h ∈ ball (c : ℂ) r1 := by
    intro h hh
    rw [mem_ball_iff_norm] at hh ⊢
    rwa [← Complex.conj_ofReal c, ← map_sub, Complex.norm_conj]
  have hεc : ∀ h ∈ ball (c : ℂ) rs, h ≠ c → ε (conj h) = conj (ε h) := by
    intro h hh hne
    have h1 := hεf h (hsub hh)
    have h2 := hεf _ (hbar h (hsub hh))
    rw [hconj h (hsub hh), h1] at h2
    simp only [map_add, map_mul, map_sub, map_pow, map_div₀, Complex.conj_ofReal, map_one,
      Complex.conj_ofNat] at h2
    have hne' : conj h - (c : ℂ) ≠ 0 := by
      intro h0
      apply hne
      have := congrArg conj h0
      simp only [map_sub, Complex.conj_conj, Complex.conj_ofReal, map_zero] at this
      exact sub_eq_zero.1 this
    have h3 : (a : ℂ) / 2 * (conj h - c) ^ 2 ≠ 0 :=
      mul_ne_zero (div_ne_zero haC two_ne_zero) (pow_ne_zero _ hne')
    have h4 := mul_left_cancel₀ h3 (add_left_cancel h2)
    exact (add_left_cancel h4).symm
  refine ⟨fun h => (h - c) * (1 + ε h) ^ (2⁻¹ : ℂ), by simp, fun h hh => ?_, fun h hh => ?_, ?_⟩
  · rw [hεf h (hsub hh), mul_pow, (sqrt_one_add_bounds (hε6 h hh)).2.2]; ring
  · by_cases hne : h = c
    · subst hne; simp
    · have harg : (1 + ε h).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi (hslit h hh)
      have := Complex.conj_cpow (1 + ε h) (2⁻¹ : ℂ) harg
      simp only [map_add, map_one, map_inv₀, Complex.conj_ofNat] at this
      show (conj h - c) * (1 + ε (conj h)) ^ (2⁻¹ : ℂ) = conj ((h - c) * (1 + ε h) ^ (2⁻¹ : ℂ))
      rw [map_mul, map_sub, Complex.conj_ofReal, hεc h hh hne, this]
  · intro h hh h' hh'
    have hder : ∀ x ∈ ball (c : ℂ) rs, HasDerivWithinAt
        (fun x : ℂ => (x - c) * (1 + ε x) ^ (2⁻¹ : ℂ) - x)
        (((1 + ε x) ^ (2⁻¹ : ℂ) - 1) +
          (x - c) * (2⁻¹ * (1 + ε x) ^ (2⁻¹ - 1 : ℂ) * deriv ε x)) (ball (c : ℂ) rs) x := by
      intro x hx
      have hdε : HasDerivAt ε (deriv ε x) x :=
        ((hεd x (hsub hx)).differentiableAt (isOpen_ball.mem_nhds (hsub hx))).hasDerivAt
      have h1 := (hdε.const_add 1).cpow_const (c := (2⁻¹ : ℂ)) (hslit x hx)
      have h2 := ((hasDerivAt_id x).sub_const (c : ℂ)).mul h1
      have h3 := h2.sub (hasDerivAt_id x)
      refine (h3.congr_deriv ?_).hasDerivWithinAt
      simp only [id_eq]
      ring
    have hbd : ∀ x ∈ ball (c : ℂ) rs, ‖((1 + ε x) ^ (2⁻¹ : ℂ) - 1) +
          (x - c) * (2⁻¹ * (1 + ε x) ^ (2⁻¹ - 1 : ℂ) * deriv ε x)‖ ≤ 1 / 2 := by
      intro x hx
      obtain ⟨b1, b2, b3⟩ := sqrt_one_add_bounds (hε6 x hx)
      have hne : 1 + ε x ≠ 0 := Complex.slitPlane_ne_zero (hslit x hx)
      have hxr : ‖x - c‖ ≤ rs := (mem_ball_iff_norm.1 hx).le
      have e1 : (1 + ε x) ^ (2⁻¹ - 1 : ℂ) = ((1 + ε x) ^ (2⁻¹ : ℂ))⁻¹ := by
        have hS0 : (1 + ε x) ^ (2⁻¹ : ℂ) ≠ 0 := by
          intro h0; rw [h0, norm_zero] at b2; norm_num at b2
        rw [Complex.cpow_sub _ _ hne, Complex.cpow_one, div_eq_iff hne]
        nth_rewrite 3 [← b3]
        rw [pow_two, inv_mul_cancel_left₀ hS0]
      have b4 : ‖(2⁻¹ : ℂ) * (1 + ε x) ^ (2⁻¹ - 1 : ℂ)‖ ≤ 1 := by
        rw [e1, norm_mul, norm_inv, norm_inv, Complex.norm_ofNat]
        have := inv_anti₀ (by norm_num) b2
        norm_num at this ⊢
        linarith
      have b5 : ‖(x - c) * (2⁻¹ * (1 + ε x) ^ (2⁻¹ - 1 : ℂ) * deriv ε x)‖
          ≤ rs * (2 * K / (3 * τ)) := by
        rw [norm_mul, norm_mul]
        refine mul_le_mul hxr ?_ (by positivity) (le_trans (norm_nonneg _) hxr)
        calc _ ≤ 1 * (2 * K / (3 * τ)) := mul_le_mul b4 (hε' x hx) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      have b6 : ‖ε x‖ ≤ K / (3 * τ) * rs := (hεb x (hsub2 hx)).trans
        (mul_le_mul_of_nonneg_left hxr (by positivity))
      have b7 : rs * (2 * K / (3 * τ)) = 2 * (K / (3 * τ) * rs) := by ring
      calc _ ≤ _ := norm_add_le _ _
        _ ≤ K / (3 * τ) * rs + rs * (2 * K / (3 * τ)) := add_le_add (b1.trans b6) b5
        _ ≤ 1 / 2 := by rw [b7]; linarith
    have := (convex_ball (c : ℂ) rs).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd hh' hh
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

end Taylor

section Inverse
variable {ψ : ℂ → ℂ} {c rs : ℝ}

/-- The two-sided bounds of `ψ` and `Im ψ` on `𝔻_*`. -/
theorem edge_psi_bounds (h0 : ψ c = 0)
    (hconj : ∀ h ∈ ball (c : ℂ) rs, ψ (conj h) = conj (ψ h))
    (hL : ∀ h ∈ ball (c : ℂ) rs, ∀ h' ∈ ball (c : ℂ) rs,
      ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖) {h : ℂ} (hh : h ∈ ball (c : ℂ) rs) :
    ‖ψ h - (h - c)‖ ≤ 1 / 2 * ‖h - c‖ ∧ |(ψ h).im - h.im| ≤ 1 / 2 * |h.im| := by
  have hr : 0 < rs := pos_of_mem_ball hh
  have hb : conj h ∈ ball (c : ℂ) rs := by
    rw [mem_ball_iff_norm] at hh ⊢
    rwa [← Complex.conj_ofReal c, ← map_sub, Complex.norm_conj]
  constructor
  · have := hL h hh c (mem_ball_self hr)
    rwa [h0, sub_zero] at this
  · have := hL h hh _ hb
    rw [hconj h hh, Complex.sub_conj, Complex.sub_conj, ← sub_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_mul,
      abs_two] at this
    linarith

/-- An inverse of the quadratic coordinate, with norm and imaginary-part bounds. -/
theorem edge_psi_inverse (h0 : ψ c = 0)
    (hconj : ∀ h ∈ ball (c : ℂ) rs, ψ (conj h) = conj (ψ h))
    (hL : ∀ h ∈ ball (c : ℂ) rs, ∀ h' ∈ ball (c : ℂ) rs,
      ‖ψ h - ψ h' - (h - h')‖ ≤ 1 / 2 * ‖h - h'‖) {ζ : ℂ} (hζ : ‖ζ‖ < rs / 2)
    (hζi : 0 ≤ ζ.im) :
    ∃ h ∈ ball (c : ℂ) rs, ψ h = ζ ∧ 2 / 3 * ‖ζ‖ ≤ ‖h - c‖ ∧ ‖h - c‖ ≤ 2 * ‖ζ‖ ∧
      2 / 3 * ζ.im ≤ h.im ∧ h.im ≤ 2 * ζ.im := by
  have hsub : closedBall (c : ℂ) (2 * ‖ζ‖) ⊆ ball (c : ℂ) rs :=
    closedBall_subset_ball (by linarith)
  have happ : ApproximatesLinearOn ψ (ContinuousLinearMap.id ℂ ℂ)
      (ball (c : ℂ) rs) (1 / 2 : NNReal) := by
    intro x hx y hy
    simpa using hL x hx y hy
  let R : (ContinuousLinearMap.id ℂ ℂ).NonlinearRightInverse :=
    { toFun := id, nnnorm := 1, bound' := fun y => by simp, right_inv' := fun _ => rfl }
  have hs := happ.surjOn_closedBall_of_nonlinearRightInverse R (ε := 2 * ‖ζ‖) (b := (c : ℂ))
    (by positivity) hsub
  have hmem : ζ ∈ closedBall (ψ c) (((R.nnnorm : ℝ)⁻¹ - (1 / 2 : NNReal)) * (2 * ‖ζ‖)) := by
    rw [h0, mem_closedBall_iff_norm, sub_zero]
    refine le_of_eq ?_
    simp only [R, NNReal.coe_one, NNReal.coe_div, NNReal.coe_ofNat]
    ring
  obtain ⟨h, hh, hψ⟩ := hs hmem
  have hhr := hsub hh
  obtain ⟨b1, b2⟩ := edge_psi_bounds h0 hconj hL hhr
  rw [hψ] at b1 b2
  refine ⟨h, hhr, hψ, ?_, mem_closedBall_iff_norm.1 hh, ?_⟩
  · have := norm_le_norm_add_norm_sub' ζ (h - c)
    linarith
  · rw [abs_le] at b2
    rcases abs_cases h.im with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at b2 <;>
      constructor <;> linarith [b2.1, b2.2]

end Inverse

end AnisotropicLocalLaws
