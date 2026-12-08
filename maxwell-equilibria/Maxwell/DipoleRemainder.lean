import Maxwell.Dipole

/-! The uniform order-four remainder in the manuscript's dipole expansion. -/

open Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace Maxwell.Dipole

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

private theorem dipoleField_smooth (q : Fin 3 → ℝ) (a : Fin 3 → V) (z : ℝ × V)
    (h : ∀ i, z.2-z.1 • a i ≠ 0) :
    ContDiffAt ℝ 1 (fun z : ℝ × V => dipoleField q a z.1 z.2) z := by
  unfold dipoleField
  apply ContDiffAt.sum
  intro i _
  have hn : ContDiffAt ℝ 1 (fun z : ℝ × V => ‖z.2-z.1 • a i‖) z :=
    (by fun_prop : ContDiffAt ℝ 1 (fun z : ℝ × V => z.2-z.1 • a i) z).norm ℝ (h i)
  have hr : ‖z.2-z.1 • a i‖ ≠ 0 := norm_ne_zero_iff.mpr (h i)
  have hp : (‖z.2-z.1 • a i‖ + 1) * ‖z.2-z.1 • a i‖^3 ≠ 0 := by positivity
  have hi : ContDiffAt ℝ 1 (fun z : ℝ × V => ⟪z.2,a i⟫) z :=
    contDiffAt_snd.inner ℝ contDiffAt_const
  unfold correction
  dsimp only
  fun_prop (disch := positivity)

private theorem dipoleField_local_bound (q : Fin 3 → ℝ) (a : Fin 3 → V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ e : V, ‖e‖ = 1 →
      (∀ i, e-t • a i ≠ 0) ∧ ‖dipoleField q a t e - dipoleField q a 0 e‖ ≤ C * t := by
  let g (z : ℝ × V) := dipoleField q a z.1 z.2
  let D (t : ℝ) (e : V) := fderiv ℝ g (t,e) (1,0)
  have hzero (e : V) (he : e ∈ Metric.sphere (0:V) 1) (i : Fin 3) :
      (0:ℝ × V).1 = 0 ∧ e - (0:ℝ) • a i ≠ 0 := by
    refine ⟨rfl, ?_⟩
    have hu := mem_sphere_zero_iff_norm.mp he
    simpa using norm_ne_zero_iff.mp (hu.trans_ne (by norm_num))
  have hc (e : V) (he : e ∈ Metric.sphere (0:V) 1) :
      ContinuousAt (fun z : ℝ × V => ‖D z.1 z.2‖) (0,e) := by
    have hd := (dipoleField_smooth q a (0,e) (fun i => (hzero e he i).2)).continuousAt_fderiv
      one_ne_zero
    exact (hd.clm_apply continuousAt_const).norm
  obtain ⟨M,hM⟩ := (isCompact_sphere (0:V) 1).bddAbove_image
    (f := fun e => ‖D 0 e‖) (fun e he => ((hc e he).comp
      (by fun_prop : ContinuousAt (Prod.mk (0:ℝ)) e)).continuousWithinAt)
  let C := max M 0 + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e ∈ Metric.sphere (0:V) 1,
      ‖D t e‖ < C ∧ ∀ i, e-t • a i ≠ 0 := by
    apply (isCompact_sphere (0:V) 1).eventually_forall_of_forall_eventually
    intro e he
    have hle := hM (mem_image_of_mem _ he)
    have hlt : ‖D 0 e‖ < C := lt_of_le_of_lt (hle.trans (le_max_left M 0))
      (lt_add_one _)
    apply ((hc e he).eventually_lt continuousAt_const hlt).and
    apply eventually_all.mpr
    intro i
    exact ContinuousAt.eventually_ne
      (g := fun z : ℝ × V => z.2-z.1 • a i) (by fun_prop) (hzero e he i).2
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨C,hC,?_⟩
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with t ht ht₀ e he
  have htδ : t < δ := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos ht₀] using ht
  have h (s : ℝ) (hs : s ∈ Icc 0 t) := hδ' (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt htδ) e (mem_sphere_zero_iff_norm.mpr he)
  refine ⟨(h t ⟨ht₀.le,le_rfl⟩).2,?_⟩
  have hder (s) (hs : s ∈ Icc 0 t) : HasDerivWithinAt (fun s => dipoleField q a s e)
      (D s e) (Icc 0 t) s := by
    have hF := (dipoleField_smooth q a (s,e) (h s hs).2).differentiableAt one_ne_zero
    have hcurve : HasDerivAt (fun s : ℝ => (s,e)) (1,0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s e)
    exact (hF.hasFDerivAt.comp_hasDerivAt s hcurve).hasDerivWithinAt
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' hder
    (fun s hs => (h s (Ico_subset_Icc_self hs)).1.le) t ⟨ht₀.le,le_rfl⟩

/-- A bound uniform over the unit sphere, with error at most a fixed
constant times the reciprocal radius to the fourth power. -/
theorem uniform_fourth_order_remainder (q : Fin 3 → ℝ) (a : Fin 3 → V)
    (hQ : ∑ i, q i = 0) :
    let p := ∑ i, q i • a i
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℝ in atTop, ∀ e : V, ‖e‖ = 1 →
      ‖(∑ i, (-q i / ‖R • e-a i‖^3) • (R • e-a i)) -
          (R⁻¹)^3 • (p - (3 * ⟪e,p⟫_ℝ) • e)‖ ≤ C * (R⁻¹)^4 := by
  intro p
  obtain ⟨C,hC,h⟩ := dipoleField_local_bound q a
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_inv_atTop_zero.eventually h, eventually_gt_atTop (0:ℝ)] with R hR hR₀ e he
  have ht : 0 < R⁻¹ := inv_pos.mpr hR₀
  obtain ⟨hn,hδ⟩ := hR ht e he
  have hscale := rescale_force q a (R • e) R⁻¹ ht
  rw [smul_smul, inv_mul_cancel₀ hR₀.ne', one_smul,
    neutral_farField q a hQ R⁻¹ e he hn] at hscale
  have heq :
      (∑ i, (-q i / ‖R • e-a i‖^3) • (R • e-a i)) = (R⁻¹)^3 • dipoleField q a R⁻¹ e := by
    rw [← one_smul ℝ (∑ i, (-q i / ‖R • e-a i‖^3) • (R • e-a i)),
      ← show (R⁻¹)^2 * (1 / (R⁻¹)^2) = 1 by field_simp [hR₀.ne'],
      mul_smul, ← hscale, ← mul_smul]
    congr 1
  rw [heq, ← dipoleField_zero q a e he, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos ht _)]
  exact (mul_le_mul_of_nonneg_left hδ (by positivity)).trans_eq (by ring)

/-- The far-field error after rescaling the gradient by the cube of the
radius, in the form used by the winding proof. -/
theorem uniform_dipole_after_expansion (q : Fin 3 → ℝ) (a : Fin 3 → V)
    (hQ : ∑ i, q i = 0) (ε : ℝ) (hε : 0 < ε) :
    let p := ∑ i, q i • a i
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ e : V, ‖e‖ = 1 →
      ‖(t⁻¹ ^ 3) • (∑ i, (-q i / ‖(t⁻¹ • e)-a i‖^3) • ((t⁻¹ • e)-a i)) -
        (p - (3 * ⟪e,p⟫_ℝ) • e)‖ < ε := by
  intro p
  obtain ⟨C,_,hC⟩ := dipoleField_local_bound q a
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, C*t < ε :=
    (show Continuous (fun t : ℝ => C*t) from continuous_const.mul continuous_id)
      |>.continuousAt.eventually_lt (show ContinuousAt (fun _ : ℝ => ε) 0 from continuousAt_const)
        (by rwa [mul_zero])
  filter_upwards [hC,hnear] with t ht htε ht₀ e he
  obtain ⟨hn,hh⟩ := ht ht₀ e he
  have hscale := rescale_force q a (t⁻¹ • e) t ht₀
  rw [smul_smul, mul_inv_cancel₀ ht₀.ne', one_smul, neutral_farField q a hQ t e he hn] at hscale
  have hterm : (t⁻¹^3) = t⁻¹*(1/t^2) := by field_simp
  rw [hterm, mul_smul, ← hscale, smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul,
    ← dipoleField_zero q a e he]
  exact hh.trans_lt htε

/-- With the real axis along the nonzero dipole, the normalized leading
field is the double circle of radius \`3/2\` centered at \`-1/2\`. -/
theorem aligned_dipole_loop {p : ℝ} (hp : 0 < p) (u : Circle) :
    ((p:ℂ) - (3 * ⟪(u:ℂ),(p:ℂ)⟫_ℝ) • (u:ℂ)) / (‖(p:ℂ)‖ : ℂ) =
      -(1 + 3*(u:ℂ)^2) / 2 := by
  rw [complex_dipole, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  simp only [Complex.conj_ofReal]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

end
end Maxwell.Dipole
