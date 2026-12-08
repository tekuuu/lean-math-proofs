import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Stokes' theorem for a planar disc, using polar coordinates and the
rectangular divergence theorem. The circle is oriented counterclockwise. -/

open Set MeasureTheory Filter
open scoped Interval Real Topology

namespace Maxwell.Stokes

noncomputable section

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E →L[ℝ] ℝ

def exterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Form E) (x u v : E) : ℝ :=
  fderiv ℝ ω x u v - fderiv ℝ ω x v u

def pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ω : Form F) (g : E → F) : Form E :=
  fun x => (ω (g x)).comp (fderiv ℝ g x)

theorem exterior_pullback {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ω : Form F} {g : E → F} {x : E}
    (hω : DifferentiableAt ℝ ω (g x)) (hg : ContDiffAt ℝ 2 g x) (u v : E) :
    exterior (pullback ω g) x u v =
      exterior ω (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  have hg₁ := hg.differentiableAt (by decide)
  have hg₂ : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hωg := hω.hasFDerivAt.comp x hg₁.hasFDerivAt
  have hp := (hωg.clm_comp hg₂.hasFDerivAt).fderiv
  simp only [Function.comp_apply] at hp
  have hs := hg.isSymmSndFDerivAt (by simp) u v
  unfold exterior pullback
  rw [hp]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply, hs]
  ring

theorem exterior_complex (ω : Form ℂ) (z u v : ℂ) :
    exterior ω z u v = (u.re * v.im - u.im * v.re) * exterior ω z 1 Complex.I := by
  have coord (w : ℂ) : w.re • (1:ℂ) + w.im • Complex.I = w := by
    apply Complex.ext <;> simp
  conv_lhs =>
    rw [← coord u, ← coord v]
  simp only [exterior, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  ring

def polar (c : ℂ) (p : ℝ × ℝ) : ℂ :=
  c + Complex.polarCoord.symm p

def polarDeriv (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).comp (fderivPolarCoordSymm p)

private theorem polar_eq (c : ℂ) (p : ℝ × ℝ) :
    polar c p = c + Complex.equivRealProdCLM.symm (polarCoord.symm p) := rfl

theorem polar_smooth (c : ℂ) : ContDiff ℝ 2 (polar c) := by
  rw [show polar c = _ from funext (polar_eq c)]
  exact contDiff_const.add (Complex.equivRealProdCLM.symm.contDiff.comp (by
    change ContDiff ℝ 2 (fun p : ℝ × ℝ => (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
    fun_prop))

theorem polar_hasDeriv (c : ℂ) (p : ℝ × ℝ) :
    HasFDerivAt (polar c) (polarDeriv p) p := by
  rw [show polar c = _ from funext (polar_eq c)]
  exact ((Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).hasFDerivAt.comp _
    (hasFDerivAt_polarCoord_symm p)).const_add c

private theorem polarDeriv_radial (p : ℝ × ℝ) :
    polarDeriv p (1,0) = ⟨Real.cos p.2, Real.sin p.2⟩ := by
  simp [polarDeriv, fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap,
    Complex.equivRealProdCLM_symm_apply]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, zero_add,
      add_zero, sub_zero]

theorem polarDeriv_angular (p : ℝ × ℝ) :
    polarDeriv p (0,1) = ⟨-p.1 * Real.sin p.2, p.1 * Real.cos p.2⟩ := by
  simp [polarDeriv, fderivPolarCoordSymm, Matrix.toLin_finTwoProd_toContinuousLinearMap,
    Complex.equivRealProdCLM_symm_apply]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, zero_add, add_zero, sub_zero, neg_zero]

theorem polar_exterior (ω : Form ℂ) (hω : ContDiff ℝ 1 ω) (c : ℂ) (p : ℝ × ℝ) :
    exterior (pullback ω (polar c)) p (1,0) (0,1) =
      p.1 * exterior ω (polar c p) 1 Complex.I := by
  rw [exterior_pullback (hω.differentiable one_ne_zero _) (polar_smooth c).contDiffAt,
    (polar_hasDeriv c p).fderiv, exterior_complex _ (polar c p), polarDeriv_radial,
    polarDeriv_angular]
  have htrig := Real.sin_sq_add_cos_sq p.2
  change (Real.cos p.2 * (p.1 * Real.cos p.2) - Real.sin p.2 * (-p.1 * Real.sin p.2)) * _ = _
  rw [show Real.cos p.2 * (p.1 * Real.cos p.2) - Real.sin p.2 * (-p.1 * Real.sin p.2) =
      p.1 by linear_combination p.1 * htrig]

/-- Circulation along the positively oriented circle about `c` of radius `r`. -/
def circleIntegral (ω : Form ℂ) (c : ℂ) (r : ℝ) : ℝ :=
  ∫ θ in (-π)..π, ω (polar c (r, θ)) (polarDeriv (r, θ) (0,1))

theorem polar_dist (c : ℂ) (r θ : ℝ) : dist (polar c (r,θ)) c = |r| := by
  rw [polar, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm]

private theorem circleIntegral_congr {ω η : Form ℂ} (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (h : EqOn ω η (Metric.sphere c r)) :
    circleIntegral ω c r = circleIntegral η c r := by
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp
  rw [h (show polar c (r,θ) ∈ Metric.sphere c r by
    rw [Metric.mem_sphere, polar_dist, abs_of_nonneg hr])]

private theorem polar_integral_disc (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    (∫ p : ℝ × ℝ in Icc (0,-π) (r,π), p.1 * f (polar c p)) =
      ∫ z in Metric.closedBall c r, f z := by
  let F : ℂ → ℝ := (Metric.closedBall c r).indicator f
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← integral_add_left_eq_self F c, ← Complex.integral_comp_polarCoord_symm]
  let T := Ioc (0:ℝ) r ×ˢ Ioo (-π) π
  have ht : T ⊆ polarCoord.target := fun _ ⟨hp,hq⟩ => ⟨hp.1,hq⟩
  have hmeas : MeasurableSet T := measurableSet_Ioc.prod measurableSet_Ioo
  have hae : T =ᵐ[(volume : Measure (ℝ × ℝ))] Icc (0,-π) (r,π) := by
    rw [Icc_prod_eq, Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioo_ae_eq_Icc
  rw [← setIntegral_congr_set hae, ← inter_eq_right.mpr ht, ← setIntegral_indicator hmeas]
  apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  change T.indicator (fun p => p.1 * f (polar c p)) p = p.1 • F (c + Complex.polarCoord.symm p)
  have hn : ‖Complex.polarCoord.symm p‖ = p.1 :=
    (Complex.norm_polarCoord_symm p).trans (abs_of_pos hp.1)
  have he : c + Complex.polarCoord.symm p ∈ Metric.closedBall c r ↔ p.1 ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
  by_cases h : p.1 ≤ r
  · have hm : p ∈ T := ⟨⟨hp.1,h⟩,hp.2⟩
    dsimp only [F]
    rw [indicator_of_mem hm, smul_eq_mul, indicator_of_mem (he.mpr h)]
    rfl
  · have hm : p ∉ T := fun hp => h hp.1.2
    dsimp only [F]
    rw [indicator_of_notMem hm, indicator_of_notMem (fun hh => h (he.mp hh)), smul_zero]

/-- Stokes' theorem for a disc. The planar area measure is Lebesgue measure;
the boundary uses the increasing polar angle. -/
theorem disc_stokes (ω : Form ℂ) (hω : ContDiff ℝ 1 ω) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    circleIntegral ω c r = ∫ z in Metric.closedBall c r, exterior ω z 1 Complex.I := by
  let η := pullback ω (polar c)
  have hη : ContDiff ℝ 1 η := by
    exact (hω.comp ((polar_smooth c).of_le (by decide))).clm_comp
      ((polar_smooth c).fderiv_right (by decide))
  let f := fun p : ℝ × ℝ => η p (0,1)
  let g := fun p : ℝ × ℝ => -η p (1,0)
  let f' := fun p => (ContinuousLinearMap.apply ℝ ℝ (0,1)).comp (fderiv ℝ η p)
  let g' := fun p => -((ContinuousLinearMap.apply ℝ ℝ (1,0)).comp (fderiv ℝ η p))
  have hf (p) : HasFDerivAt f (f' p) p := by
    simpa only [f, f', Function.comp_def, ContinuousLinearMap.apply_apply] using
      (ContinuousLinearMap.apply ℝ ℝ ((0,1):ℝ × ℝ)).hasFDerivAt.comp p
      (hη.differentiable one_ne_zero p).hasFDerivAt
  have hg (p) : HasFDerivAt g (g' p) p :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1,0):ℝ × ℝ)).hasFDerivAt.comp p
      (hη.differentiable one_ne_zero p).hasFDerivAt).neg
  have he (p : ℝ × ℝ) :
      f' p (1,0) + g' p (0,1) = p.1 * exterior ω (polar c p) 1 Complex.I := by
    simpa only [f', g', ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.apply_apply, ← sub_eq_add_neg, exterior] using polar_exterior ω hω c p
  have hc (v : ℂ) : Continuous (fun z => fderiv ℝ ω z 1 v) :=
    ((hω.continuous_fderiv (by decide)).clm_apply continuous_const).clm_apply continuous_const
  have hcurl : Continuous (fun z => exterior ω z 1 Complex.I) := (hc Complex.I).sub
    (((hω.continuous_fderiv (by decide)).clm_apply continuous_const).clm_apply continuous_const)
  have hint : IntegrableOn (fun p => f' p (1,0) + g' p (0,1)) (Icc (0,-π) (r,π)) := by
    simp_rw [he]
    exact (continuous_fst.mul (hcurl.comp (polar_smooth c).continuous)).continuousOn.integrableOn_compact isCompact_Icc
  have hRect := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g f' g'
    (0,-π) (r,π) ⟨hr.le, by linarith [Real.pi_pos]⟩
    ((show Continuous f from hη.continuous.clm_apply continuous_const).continuousOn)
    ((show Continuous g from (hη.continuous.clm_apply continuous_const).neg).continuousOn)
    (fun p _ => hf p) (fun p _ => hg p) hint
  have hside (t : ℝ) : g (t,π) = g (t,-π) := by
    simp only [g, η, pullback, ContinuousLinearMap.comp_apply, (polar_hasDeriv c _).fderiv,
      polarDeriv_radial, polar, Complex.polarCoord_symm_apply, Real.cos_pi, Real.sin_pi,
      Real.cos_neg, Real.sin_neg, neg_zero]
  have hzero (t : ℝ) : f (0,t) = 0 := by
    change pullback ω (polar c) (0,t) (0,1) = 0
    rw [pullback, ContinuousLinearMap.comp_apply, (polar_hasDeriv c _).fderiv]
    have hd : polarDeriv (0,t) (0,1) = 0 := by
      rw [polarDeriv_angular]
      exact Complex.ext (by simp) (by simp)
    rw [hd, map_zero]
  change (∫ p : ℝ × ℝ in Icc (0,-π) (r,π), f' p (1,0) + g' p (0,1)) =
    (((∫ x in 0..r, g (x,π)) - ∫ x in 0..r, g (x,-π)) +
      ∫ y in (-π)..π, f (r,y)) - ∫ y in (-π)..π, f (0,y) at hRect
  simp_rw [he, hside, sub_self, zero_add, hzero, intervalIntegral.integral_zero, sub_zero] at hRect
  rw [← polar_integral_disc _ c r, hRect]
  simp only [circleIntegral, f, η, pullback, ContinuousLinearMap.comp_apply, (polar_hasDeriv c _).fderiv]

/-- The boundary circulation of a closed form on a disc with finitely many
disjoint interior discs removed. All circulations are counterclockwise, so
the hole circulations occur on the other side of the equality. -/
theorem perforated_disc_stokes {ι : Type*} [Fintype ι] (ω : Form ℂ)
    (b : ι → ℂ) (ρ : ι → ℝ) (hρ : ∀ i, 0 < ρ i)
    (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hi : ∀ i, Metric.closedBall (b i) (ρ i) ⊆ Metric.ball c r)
    (hd : Pairwise (fun i j => Disjoint (Metric.closedBall (b i) (ρ i))
      (Metric.closedBall (b j) (ρ j))))
    (hω : ∀ z ∉ range b, ContDiffAt ℝ 1 ω z)
    (hclosed : ∀ z ∉ range b, exterior ω z 1 Complex.I = 0) :
    circleIntegral ω c r = ∑ i, circleIntegral ω (b i) (ρ i) := by
  classical
  let bump (i : ι) : ContDiffBump (b i) := ⟨ρ i / 4, ρ i / 2,
    by linarith only [hρ i], by linarith only [hρ i]⟩
  let mask (z : ℂ) : ℝ := ∏ i, (1 - bump i z)
  let η : Form ℂ := fun z => mask z • ω z
  have hmask : ContDiff ℝ 1 mask :=
    contDiff_prod fun i _ => contDiff_const.sub (bump i).contDiff
  have hη : ContDiff ℝ 1 η := by
    apply contDiff_iff_contDiffAt.2
    intro z
    by_cases hz : z ∈ range b
    · obtain ⟨i,rfl⟩ := hz
      have hball : ∀ᶠ w in 𝓝 (b i), w ∈ Metric.ball (b i) (ρ i / 4) :=
        Metric.ball_mem_nhds _ (by linarith only [hρ i])
      have hzero : η =ᶠ[𝓝 (b i)] (fun _ => 0) := hball.mono fun w hw => by
        have hb : bump i w = 1 := (bump i).one_of_mem_closedBall (Metric.ball_subset_closedBall hw)
        have hm : mask w = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hb])
        simp [η, hm]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
    · exact hmask.contDiffAt.smul (hω z hz)
  have hηω (z : ℂ) (hz : ∀ i, ρ i ≤ dist z (b i)) : η =ᶠ[𝓝 z] ω := by
    have he (i : ι) : ∀ᶠ w in 𝓝 z, ρ i / 2 < dist w (b i) := by
      have hc : ContinuousAt (fun w => dist w (b i)) z :=
        (continuous_id.dist continuous_const).continuousAt
      exact hc.eventually (lt_mem_nhds (by linarith only [hρ i, hz i]))
    filter_upwards [eventually_all.2 he] with w hw
    have hb (i : ι) : bump i w = 0 := (bump i).zero_of_le_dist (hw i).le
    simp [η, mask, hb]
  have hou : EqOn ω η (Metric.sphere c r) := by
    intro z hz
    have he := hηω z fun i => le_of_not_gt fun h =>
      (Metric.mem_sphere.mp hz).not_lt (hi i (Metric.mem_closedBall.mpr h.le))
    exact he.eq_of_nhds.symm
  have hholes (i : ι) : EqOn ω η (Metric.sphere (b i) (ρ i)) := by
    intro z hz
    have he := hηω z fun j => by
      by_cases hij : i = j
      · subst j
        exact (Metric.mem_sphere.mp hz).ge
      · exact le_of_not_gt fun h => Set.disjoint_left.mp (hd hij)
          (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp hz).le)
          (Metric.mem_closedBall.mpr h.le)
    exact he.eq_of_nhds.symm
  rw [circleIntegral_congr c hr.le hou, disc_stokes η hη c hr]
  simp_rw [fun i => circleIntegral_congr (b i) (hρ i).le (hholes i),
    fun i => disc_stokes η hη (b i) (hρ i)]
  let U := ⋃ i, Metric.closedBall (b i) (ρ i)
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => Metric.isClosed_closedBall.measurableSet
  have hsub : U ⊆ Metric.closedBall c r :=
    iUnion_subset fun i => (hi i).trans Metric.ball_subset_closedBall
  have hcurl : Continuous (fun z => exterior η z 1 Complex.I) := by
    unfold exterior
    exact ((hη.continuous_fderiv (by decide)).clm_apply continuous_const |>.clm_apply
      continuous_const).sub
      ((hη.continuous_fderiv (by decide)).clm_apply continuous_const |>.clm_apply continuous_const)
  have hzero : (∫ z in Metric.closedBall c r \ U, exterior η z 1 Complex.I) = 0 := by
    apply setIntegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with z hz
    have hdist (i : ι) : ρ i < dist z (b i) :=
      lt_of_not_ge fun he => hz.2 (mem_iUnion_of_mem i (Metric.mem_closedBall.mpr he))
    have hn : z ∉ range b := by
      rintro ⟨i,rfl⟩
      simpa only [dist_self, (hρ i).not_gt] using hdist i
    unfold exterior
    rw [(hηω z fun i => (hdist i).le).fderiv_eq]
    exact hclosed z hn
  rw [setIntegral_sdiff hU (hcurl.continuousOn.integrableOn_compact (isCompact_closedBall c r)) hsub,
    sub_eq_zero] at hzero
  rw [hzero, integral_iUnion_fintype (fun _ => Metric.isClosed_closedBall.measurableSet) hd
    (fun i => hcurl.continuousOn.integrableOn_compact (isCompact_closedBall (b i) (ρ i)))]

end
end Maxwell.Stokes
