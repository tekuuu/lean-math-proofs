import Maxwell.Topology.AngularForm
import Maxwell.Topology.Winding
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Circulation of the angular form equals the change of angle along a
nonvanishing curve. -/

open Set MeasureTheory Filter
open scoped BigOperators Interval Real Topology unitInterval

namespace Maxwell.Stokes

open Winding

noncomputable section

private theorem exp_log_im {z : ℂ} (hz : z ≠ 0) :
    ((Circle.exp (Complex.log z).im : Circle) : ℂ) = z / (‖z‖ : ℂ) := by
  rw [Circle.coe_exp, Complex.log_im, eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr hz),
    mul_comm, Complex.norm_mul_exp_arg_mul_I]

/-- For a smooth nonvanishing curve on the unit interval, integrating the
angular form gives the change of a continuous argument. -/
theorem integral_angular_eq_loopAngle (g : ℝ → ℂ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 g t)
    (hn : ∀ t ∈ Icc (0:ℝ) 1, g t ≠ 0) :
    (∫ t in (0:ℝ)..1, angularForm (g t) (deriv g t)) =
      loopAngle ⟨fun t : unitInterval => g t, (show ContinuousOn g (Icc 0 1) from
        fun t ht => (hg t ht).continuousAt.continuousWithinAt).domRestrict⟩ := by
  let G : C(unitInterval, ℂ) := ⟨fun t => g t, (show ContinuousOn g (Icc 0 1) from
    fun t ht => (hg t ht).continuousAt.continuousWithinAt).domRestrict⟩
  have hG (t : unitInterval) : G t ≠ 0 := hn t t.2
  let γ := direction G hG
  let θ : C(unitInterval, ℝ) :=
    Circle.isCoveringMap_exp.liftPath γ (γ 0).val.arg (Circle.exp_arg _).symm
  have hθ (t : unitInterval) : Circle.exp (θ t) = γ t :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ (γ 0).val.arg (Circle.exp_arg _).symm) t
  let Θ : ℝ → ℝ := IccExtend zero_le_one θ
  have hΘ : Continuous Θ := by unfold Θ; fun_prop
  have hΘval (t : unitInterval) : Θ t = θ t := IccExtend_val _ _ _
  have hder (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
      HasDerivAt Θ (angularForm (g t) (deriv g t)) t := by
    let x : unitInterval := ⟨t,Ioo_subset_Icc_self ht⟩
    let branch (s : ℝ) := Θ t + (Complex.log (g s / g t)).im
    have ht₀ := hn t x.2
    have hslit : g t / g t ∈ Complex.slitPlane := by rw [div_self ht₀]; exact Complex.one_mem_slitPlane
    have hbranch : HasDerivAt branch (angularForm (g t) (deriv g t)) t := by
      have hd := (((hg t x.2).differentiableAt one_ne_zero).hasDerivAt.div_const (g t)).clog_real hslit
      have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd).const_add (Θ t)
      simpa only [branch, Function.comp_def, div_self ht₀, div_one, Complex.imCLM_apply,
        angularForm_apply] using him
    have hbt : branch t = Θ t := by simp [branch, ht₀]
    have hN : Ioo (Θ t - π/2) (Θ t + π/2) ∈ 𝓝 (Θ t) :=
      isOpen_Ioo.mem_nhds ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    have hbN : ∀ᶠ s in 𝓝 t, branch s ∈ Ioo (Θ t - π/2) (Θ t + π/2) :=
      hbranch.continuousAt.eventually (hbt.symm ▸ hN)
    have hθN : ∀ᶠ s in 𝓝 t, Θ s ∈ Ioo (Θ t - π/2) (Θ t + π/2) :=
      hΘ.continuousAt hN
    have hsN : Icc (0:ℝ) 1 ∈ 𝓝 t :=
      mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have heq : branch =ᶠ[𝓝 t] Θ := by
      filter_upwards [hbN,hθN,hsN] with s hb hs hI
      let y : unitInterval := ⟨s,hI⟩
      have hsy : Θ s = θ y := hΘval y
      have htx : Θ t = θ x := hΘval x
      apply Circle.exp_injOn_Icc (a := Θ t - π/2) (b := Θ t + π/2)
        (by linarith [Real.pi_pos]) (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self hs)
      simp only [branch, hsy, htx, Circle.exp_add, hθ]
      apply Subtype.ext
      change (g t / ↑‖g t‖) * ↑(Circle.exp (Complex.log (g s / g t)).im) =
        g s / ↑‖g s‖
      have hs₀ := hn s hI
      rw [exp_log_im (div_ne_zero hs₀ ht₀), norm_div, Complex.ofReal_div]
      field_simp [ht₀, hs₀, show (‖g t‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr ht₀,
        show (‖g s‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hs₀]
    exact hbranch.congr_of_eventuallyEq heq.symm
  have hcont : ContinuousOn (fun t => angularForm (g t) (deriv g t)) (Icc 0 1) := by
    intro t ht
    have h₁ := (angularForm_smooth (hn t ht)).continuousAt.comp (hg t ht).continuousAt
    have h₂ : ContinuousAt (deriv g) t := by
      simpa only [fderiv_apply_one_eq_deriv] using
        ((hg t ht).continuousAt_fderiv one_ne_zero).clm_apply
          (show ContinuousAt (fun _ : ℝ => (1:ℝ)) t from continuousAt_const)
    exact (h₁.clm_apply h₂).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΘ.continuousOn hder
    (hcont.intervalIntegrable_of_Icc zero_le_one)]
  change Θ 1 - Θ 0 = loopAngle G
  rw [loopAngle, dite_eq_left hG, angleChange_of_lift γ θ hθ]
  exact congrArg₂ (· - ·) (hΘval 1) (hΘval 0)

theorem circleIntegral_eq_loopAngle (F : C(ℂ,ℂ)) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ∀ z ∈ Metric.sphere c r, ContDiffAt ℝ 1 F z)
    (hn : ∀ z ∈ Metric.sphere c r, F z ≠ 0) :
    circleIntegral (pullback angularForm F) c r =
      loopAngle (F.comp (ContinuousMap.const unitInterval c + modelLoop (r:ℂ) 1)) := by
  let L := 2 * Real.pi
  let γ (t : ℝ) := polar c (r,L*t)
  let g (t : ℝ) := F (γ t)
  have hrad (t : ℝ) : γ t ∈ Metric.sphere c r := by
    change polar c (r,L*t) ∈ Metric.sphere c r
    rw [Metric.mem_sphere, polar_dist, abs_of_pos hr]
  have hγ (t : ℝ) : ContDiffAt ℝ 1 γ t :=
    ((polar_smooth c).of_le (by decide)).contDiffAt.comp t (by fun_prop)
  have hg (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) := (hf _ (hrad t)).comp t (hγ t)
  have hgn (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) := hn _ (hrad t)
  have he := integral_angular_eq_loopAngle g hg hgn
  have hg' (t : ℝ) : deriv g t =
      L • fderiv ℝ F (γ t) (polarDeriv (r,L*t) (0,1)) := by
    have ht : HasDerivAt (fun t : ℝ => (r,L*t)) (0,L) t := by
      simpa using (hasDerivAt_const t r).prodMk ((hasDerivAt_id t).const_mul L)
    have hd := (polar_hasDeriv c (r,L*t)).comp_hasDerivAt t ht
    have hF := (hf _ (hrad t)).differentiableAt one_ne_zero
    have he : HasDerivAt g (fderiv ℝ F (γ t) (polarDeriv (r,L*t) (0,L))) t :=
      hF.hasFDerivAt.comp_hasDerivAt t hd
    rw [he.deriv, show ((0,L) : ℝ × ℝ) = L • (0,1) by simp, map_smul, map_smul]
  let f (s : ℝ) := (pullback angularForm F) (polar c (r,s)) (polarDeriv (r,s) (0,1))
  have hperiod : Function.Periodic f L := by
    intro s
    simp [f, L, polar, Complex.polarCoord_symm_apply, polarDeriv_angular,
      Real.sin_add_two_pi, Real.cos_add_two_pi, Complex.sin_add_two_pi, Complex.cos_add_two_pi]
  have hleft : (∫ t in (0:ℝ)..1, angularForm (g t) (deriv g t)) =
      circleIntegral (pullback angularForm F) c r := by
    simp_rw [hg', map_smul]
    change (∫ t in (0:ℝ)..1, L * f (L*t)) = ∫ s in (-π)..π, f s
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left,
      mul_zero, mul_one]
    simpa [L, show -Real.pi + (2 * Real.pi) = Real.pi by ring] using
      hperiod.intervalIntegral_add_eq 0 (-π)
  rw [hleft] at he
  rw [he]
  congr 1
  ext t : 1
  have hpolar : γ t = c + (r:ℂ) * Complex.exp ((↑(L*(t:ℝ)):ℂ) * Complex.I) := by
    change c + Complex.polarCoord.symm (r,L*(t:ℝ)) = _
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]
  change F (γ t) = F (c + modelLoop (r:ℂ) 1 t)
  rw [hpolar]
  simp [L, modelLoop, Circle.coe_exp, mul_assoc]

/-- The index balance obtained from the closed angular form, with Stokes'
theorem on the perforated disc as the global step. -/
theorem signed_index_balance (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hsmooth : ∀ z ∉ B, ContDiffAt ℝ 2 F z)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ R : ℝ, ∀ r ≥ R, loopAngle (F.comp (modelLoop (r:ℂ) 1)) =
      (∑ b ∈ B, if p b then (1:ℤ) else -1) * (2*Real.pi) := by
  classical
  let M := ∑ b ∈ B, ‖b‖
  refine ⟨M + 1, fun r hr => ?_⟩
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hr₀ : 0 < r := by linarith only [hM,hr]
  let b : B → ℂ := Subtype.val
  have hbr (i : B) : ‖b i‖ < r := by
    have h := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun j _ => norm_nonneg j) i.2
    change ‖b i‖ ≤ M at h
    linarith only [h,hr]
  have hlocal (i : B) : ∃ ε > (0:ℝ), ∀ ρ ∈ Ioo 0 ε,
      loopAngle (F.comp (ContinuousMap.const unitInterval (b i) + modelLoop (ρ:ℂ) 1)) =
        (if p (b i) then (1:ℤ) else -1) * (2*Real.pi) := by
    obtain ⟨c,d,hc,hd,hm⟩ := hm (b i) i.2
    exact local_index_of_dominant_mode F (b i) (p (b i)) hc hd hm
  choose ε hε hindex using hlocal
  have hsmall (i : B) : ∀ᶠ ρ : ℝ in 𝓝 0, ∀ j : B, i ≠ j →
      3 * ρ < dist (b i) (b j) := by
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    · have hpos : 0 < dist (b i) (b j) := dist_pos.mpr (fun h => hij (Subtype.ext h))
      have hzero : 3 * (0:ℝ) < dist (b i) (b j) := by rwa [mul_zero]
      filter_upwards [(show ContinuousAt (fun s : ℝ => 3*s) 0 by fun_prop).eventually_lt
        (show ContinuousAt (fun _ : ℝ => dist (b i) (b j)) 0 from continuousAt_const) hzero]
        with s hs
      exact fun _ => hs
  have hchoose (i : B) : ∃ ρ > (0:ℝ), ρ < ε i ∧ ρ < r - ‖b i‖ ∧
      ∀ j : B, i ≠ j → 3 * ρ < dist (b i) (b j) := by
    have h := (hsmall i).and (gt_mem_nhds (hε i))
    have h' := h.and (gt_mem_nhds (sub_pos.mpr (hbr i)))
    obtain ⟨ρ, ⟨⟨h₁,h₂⟩, h₃⟩, hpos⟩ := (h'.filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ))) |>.exists
    exact ⟨ρ,hpos,h₂,h₃,h₁⟩
  choose ρ hρ hρε hρr hdist using hchoose
  have hi (i : B) : Metric.closedBall (b i) (ρ i) ⊆ Metric.ball (0:ℂ) r := by
    intro z hz
    have h := dist_triangle z (b i) 0
    rw [Metric.mem_ball]
    simp only [dist_zero_right] at h ⊢
    linarith only [h,Metric.mem_closedBall.mp hz,hρr i]
  have hd : Pairwise (fun i j : B => Disjoint (Metric.closedBall (b i) (ρ i))
      (Metric.closedBall (b j) (ρ j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hiz hjz
    have h := dist_triangle_left (b i) (b j) z
    have hji := hdist j i hij.symm
    rw [dist_comm (b j) (b i)] at hji
    linarith only [h, hdist i j hij, hji, hρ i, hρ j, Metric.mem_closedBall.mp hiz,
      Metric.mem_closedBall.mp hjz]
  have hb (z : ℂ) : z ∉ range b ↔ z ∉ B := by simp [b]
  let ω := pullback angularForm F
  have hs := perforated_disc_stokes ω b ρ hρ 0 hr₀ hi hd
    (fun z h => angularPullback_smooth (hsmooth z ((hb z).mp h))
      (fun he => ((hb z).mp h) (hz z he)))
    (fun z h => angularPullback_closed (hsmooth z ((hb z).mp h))
      (fun he => ((hb z).mp h) (hz z he)))
  have houter (z : ℂ) (h : z ∈ Metric.sphere (0:ℂ) r) : z ∉ B := by
    intro hz
    exact (Metric.mem_sphere.mp h).not_lt
      (hi ⟨z,hz⟩ (Metric.mem_closedBall_self (hρ ⟨z,hz⟩).le))
  have hhole (i : B) (z : ℂ) (h : z ∈ Metric.sphere (b i) (ρ i)) : z ∉ B := by
    intro hz
    let j : B := ⟨z,hz⟩
    have hij : i ≠ j := fun he => (hρ i).ne' (by
      have hn : b i = z := congrArg b he
      simpa [hn] using (Metric.mem_sphere.mp h).symm)
    exact Set.disjoint_left.mp (hd hij)
      (Metric.mem_closedBall.mpr (Metric.mem_sphere.mp h).le)
      (Metric.mem_closedBall_self (hρ j).le)
  rw [circleIntegral_eq_loopAngle F 0 hr₀
    (fun z h => (hsmooth z (houter z h)).of_le (by decide))
    (fun z h he => houter z h (hz z he))] at hs
  let k (z : ℂ) : ℤ := if p z then 1 else -1
  have hsum : (∑ i : B, circleIntegral ω (b i) (ρ i)) =
      ∑ i : B, (k (b i) : ℝ) * (2*Real.pi) := by
    apply Finset.sum_congr rfl
    intro i _
    exact (circleIntegral_eq_loopAngle F (b i) (hρ i)
      (fun z h => (hsmooth z (hhole i z h)).of_le (by decide))
      (fun z h he => hhole i z h (hz z he))).trans (hindex i (ρ i) ⟨hρ i,hρε i⟩)
  rw [hsum, ← Finset.sum_mul] at hs
  change _ = (∑ i : B, (k (i : ℂ) : ℝ)) * (2*Real.pi) at hs
  rw [Finset.sum_coe_sort B (fun z => (k z : ℝ)), ← Int.cast_sum] at hs
  simpa [k] using hs

end
end Maxwell.Stokes
