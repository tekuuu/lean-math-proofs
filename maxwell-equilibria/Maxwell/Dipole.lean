/-
Adapted from Ian Qvist and the Left to Solve contributors' accepted three-charge Maxwell proof
(PR 48385, d65335e4e534e186550b87b3aa9592082dc5a287).
SPDX-License-Identifier: Apache-2.0
This adaptation isolates the far-field expansion and uses the existing
physical potential and isolation lemmas of this project.
See references/third-party/left-to-solve-Apache-2.0.txt.
-/
import Maxwell.Asymptotics
import Maxwell.Local
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

open Set Filter InnerProductSpace
open scoped BigOperators Gradient RealInnerProductSpace Topology

namespace Maxwell.Dipole

private abbrev E := Space

def equilibria (q : Fin 3 → ℝ) (a : Fin 3 → E) : Set E := {x | Equilibrium q a x}

theorem mem_equilibria_iff (q : Fin 3 → ℝ) (a : Fin 3 → E) (x : E) :
    x ∈ equilibria q a ↔ x ∉ Set.range a ∧
      (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) = 0 := by
  change (_ ∧ _) ↔ _
  exact and_congr_right fun hx => by rw [(potential_gradient q a x hx).gradient]

private theorem continuous_sum_at {W : Type*} [NormedAddCommGroup W] {X : Type*} [TopologicalSpace X] {x : X}
    {s : Finset (Fin 3)} {f : Fin 3 → X → W} (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ s, f i y) x := tendsto_finsetSum _ h


theorem eventually_not_equilibrium_at_site (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : Function.Injective a) (i : Fin 3) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝 (a i), x ∉ equilibria q a := by
  let f (j : Fin 3) (x : E) := (-q j / ‖x - a j‖ ^ 3) • (x - a j)
  let rest (x : E) := ∑ j ∈ Finset.univ.erase i, f j x
  have hc : ContinuousAt rest (a i) := by
    apply continuous_sum_at
    intro j hj
    have hr : ‖a i - a j‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (ha.ne (Finset.ne_of_mem_erase hj).symm))
    dsimp [f]
    fun_prop (disch := exact pow_ne_zero _ hr)
  have hc' : ContinuousAt (fun x => ‖rest x‖ * ‖x - a i‖ ^ 2) (a i) :=
    hc.norm.mul ((continuousAt_id.sub continuousAt_const).norm.pow 2)
  have hne : ‖rest (a i)‖ * ‖a i - a i‖ ^ 2 ≠ |q i| := by simpa using (abs_pos.mpr hq).ne
  filter_upwards [hc'.eventually_ne hne] with x hx
  intro he
  obtain ⟨hsrc, hzero⟩ := (mem_equilibria_iff q a x).mp he
  have hn : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hsrc ⟨i,h.symm⟩)
  have heq : rest x = -f i x := eq_neg_of_add_eq_zero_left
    ((Finset.sum_erase_add Finset.univ (fun j => f j x) (Finset.mem_univ i)).trans hzero)
  apply hx
  rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) 3)]
  field_simp


theorem equilibria_closed (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : Function.Injective a)
    (hq : ∀ i, q i ≠ 0) : IsClosed (equilibria q a) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro x hx
  by_cases hx' : x ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hx'
    exact eventually_not_equilibrium_at_site q a ha i (hq i)
  have hc : ContinuousAt (fun x => ∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) x := by
    apply continuous_sum_at
    intro i _
    have hn : ‖x - a i‖ ≠ 0 := norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun h => hx' ⟨i, h.symm⟩)
    fun_prop (disch := exact pow_ne_zero _ hn)
  have hne : (∑ i, (-q i / ‖x - a i‖ ^ 3) • (x - a i)) ≠ 0 :=
    fun h => hx ((mem_equilibria_iff q a x).mpr ⟨hx', h⟩)
  exact (hc.eventually_ne hne).mono fun y hy he => hy ((mem_equilibria_iff q a y).mp he).2

section FarFieldExpansion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def correction (b e : V) (t : ℝ) : ℝ :=
  let r := ‖e - t • b‖
  (2 * ⟪e, b⟫_ℝ - t * ‖b‖ ^ 2) * (r^2 + r + 1) / ((r+1) * r^3)


private theorem radial_identity (b e : V) (t : ℝ) (he : ‖e‖ = 1) (hn : e - t • b ≠ 0) :
    1 / ‖e - t • b‖ ^ 3 = 1 + t * correction b e t := by
  let r := ‖e - t • b‖
  have hr : 0 < r := norm_pos_iff.mpr hn
  have hsq : r^2 = 1 - 2*t*⟪e,b⟫_ℝ + t^2*‖b‖^2 := by
    dsimp [r]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he, real_inner_comm b e]
    ring
  change 1 / r^3 = 1 + t * ((2 * ⟪e,b⟫_ℝ - t * ‖b‖^2) * (r^2+r+1) / ((r+1)*r^3))
  field_simp [hr.ne', show r+1 ≠ 0 by positivity]
  linear_combination -(r^2+r+1) * hsq

noncomputable def farField (q : Fin 3 → ℝ) (a : Fin 3 → V) (t : ℝ) (e : V) :=
  ∑ i, (-q i / ‖e - t • a i‖ ^ 3) • (e - t • a i)

noncomputable def dipoleField (q : Fin 3 → ℝ) (a : Fin 3 → V) (t : ℝ) (e : V) :=
  ∑ i, ((q i / ‖e - t • a i‖^3) • a i - (q i * correction (a i) e t) • e)

theorem neutral_farField (q : Fin 3 → ℝ) (a : Fin 3 → V) (hQ : ∑ i, q i = 0)
    (t : ℝ) (e : V) (he : ‖e‖ = 1) (hn : ∀ i, e - t • a i ≠ 0) :
    farField q a t e = t • dipoleField q a t e := by
  have h (i : Fin 3) : (-q i / ‖e-t • a i‖^3) • (e-t • a i) =
      t • ((q i / ‖e-t • a i‖^3) • a i - (q i * correction (a i) e t) • e) -
      q i • e := by
    have hi := radial_identity (a i) e t he (hn i)
    simp only [one_div] at hi
    simp only [smul_sub, smul_smul, div_eq_mul_inv, hi]
    module
  simp only [farField, h, Finset.sum_sub_distrib, ← Finset.smul_sum,
    ← Finset.sum_smul, hQ, zero_smul, sub_zero, dipoleField]

theorem dipoleField_zero (q : Fin 3 → ℝ) (a : Fin 3 → V) (e : V) (he : ‖e‖ = 1) :
    dipoleField q a 0 e =
    (∑ i, q i • a i) - (3 * ⟪e, ∑ i, q i • a i⟫_ℝ) • e := by
  simp only [dipoleField, correction, zero_smul, sub_zero, he, one_pow, div_one,
    zero_mul, inner_sum, real_inner_smul_right, Finset.sum_sub_distrib,
    ← Finset.sum_smul, Finset.mul_sum]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  ring

end FarFieldExpansion




theorem rescale_force {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (q : Fin 3 → ℝ) (a : Fin 3 → V) (x : V)
    (t : ℝ) (ht : 0 < t) :
    farField q a t (t • x) =
      (1 / t^2) • ∑ i, (-q i / ‖x - a i‖^3) • (x - a i) := by
  rw [farField, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, smul_smul, mul_pow]
  congr 1
  by_cases hn : ‖x-a i‖ = 0
  · simp [hn]
  · field_simp

theorem complex_dipole (p : ℂ) (u : Circle) :
    p - (3 * ⟪(u:ℂ),p⟫_ℝ) • (u:ℂ) =
      -p/2 + (-3 * starRingEnd ℂ p / 2) * (u:ℂ)^2 := by
  have hn : (u:ℂ).re^2 + (u:ℂ).im^2 = 1 := by
    simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe u
  apply Complex.ext
  · simp [Complex.inner, Complex.mul_re, Complex.mul_im, pow_two]
    linear_combination -(3/2 * p.re) * hn
  · simp [Complex.inner, Complex.mul_re, Complex.mul_im, pow_two]
    linear_combination -(3/2 * p.im) * hn

/-- Uniform convergence of the rescaled neutral field on the unit sphere.
For positive reciprocal radius, the field in the theorem is the
physical gradient multiplied by the cube of the radius. -/
theorem uniform_dipole {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (q : Fin 3 → ℝ) (a : Fin 3 → V)
    (hQ : ∑ i, q i = 0) (ε : ℝ) (hε : 0 < ε) :
    let p := ∑ i, q i • a i
    ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ e : V, ‖e‖ = 1 →
      ‖(t⁻¹ ^ 3) • (∑ i, (-q i / ‖(t⁻¹ • e)-a i‖^3) • ((t⁻¹ • e)-a i))
        - (p - (3 * ⟪e,p⟫_ℝ) • e)‖ < ε := by
  intro p
  have hnear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ e ∈ Metric.sphere (0:V) 1,
      ‖dipoleField q a t e - (p-(3*⟪e,p⟫_ℝ) • e)‖ < ε ∧
        ∀ i, e-t • a i ≠ 0 := by
    apply (isCompact_sphere (0:V) 1).eventually_forall_of_forall_eventually
    intro e he
    have hu : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp he
    have hc : ContinuousAt (fun z : ℝ × V => dipoleField q a z.1 z.2) (0,e) := by
      apply continuous_sum_at
      intro i _
      unfold correction
      fun_prop (disch := simp [hu])
    have hnorm : ContinuousAt (fun z : ℝ × V =>
        ‖dipoleField q a z.1 z.2 - (p-(3*⟪z.2,p⟫_ℝ) • z.2)‖) (0,e) := by
      fun_prop
    have hv : ‖dipoleField q a 0 e - (p-(3*⟪e,p⟫_ℝ) • e)‖ < ε := by
      simpa [dipoleField_zero q a e hu, p] using hε
    apply (hnorm.eventually_lt continuousAt_const hv).and
    apply Filter.eventually_all.mpr
    intro i
    exact ContinuousAt.eventually_ne
      (g := fun z : ℝ × V => z.2-z.1 • a i) (by fun_prop)
      (by simp [norm_ne_zero_iff.mp (hu.trans_ne (by norm_num))])
  filter_upwards [hnear] with t hh ht e he
  have hu := hh e (mem_sphere_zero_iff_norm.mpr he)
  have hscale := rescale_force q a (t⁻¹ • e) t ht
  rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, neutral_farField q a hQ t e he hu.2] at hscale
  have hterm : (t⁻¹^3) = t⁻¹*(1/t^2) := by field_simp
  rw [hterm,mul_smul, ← hscale, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  exact hu.1

/-- The neutral equilibrium set is compact, without an isolation hypothesis. -/
theorem equilibria_compact (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) (hQ : ∑ i, q i = 0) :
    IsCompact (equilibria q a) := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨equilibria_closed q a ha.injective hq, ?_⟩
  let p : E := ∑ i, q i • a i
  have hp : 0 < ‖p‖ := norm_pos_iff.mpr (neutral_dipole_nonzero ha (hq 0) hQ)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (uniform_dipole q a hQ ‖p‖ hp)
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨δ⁻¹, fun x hx => ?_⟩
  by_contra! hr
  have hr' : 0 < ‖x‖ := lt_trans (inv_pos.mpr hδ) hr
  let t := ‖x‖⁻¹
  have ht : 0 < t := inv_pos.mpr hr'
  have hsmall : t < δ := (inv_lt_comm₀ hr' hδ).mpr hr
  have htb : t ∈ Metric.ball (0:ℝ) δ := by simpa [Real.dist_eq, abs_of_pos ht] using hsmall
  have hunit : ‖t • x‖ = 1 := by simp [norm_smul, t, hr'.ne']
  have h := hball htb ht (t • x) hunit
  rw [smul_smul,inv_mul_cancel₀ ht.ne',one_smul,((mem_equilibria_iff q a x).mp hx).2,
    smul_zero,zero_sub,norm_neg] at h
  change ‖p-(3*⟪t • x,p⟫_ℝ) • (t • x)‖ < ‖p‖ at h
  have hs := dipole_leading_norm_sq p (t • x) hunit
  nlinarith [sq_nonneg ⟪t • x,p⟫_ℝ, norm_nonneg (p-(3*⟪t • x,p⟫_ℝ) • (t • x))]

theorem equilibria_finite (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) (hQ : ∑ i, q i = 0)
    (hnd : ∀ x ∈ equilibria q a, NondegenerateAt (potential q a) x) :
    (equilibria q a).Finite := by
  apply (equilibria_compact q a ha hq hQ).finite
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  rw [Filter.inf_principal_eq_bot]
  exact equilibrium_isolated_of_nondegenerate hx (hnd x hx)

end Maxwell.Dipole

#print axioms Maxwell.Dipole.uniform_dipole
#print axioms Maxwell.Dipole.equilibria_compact
