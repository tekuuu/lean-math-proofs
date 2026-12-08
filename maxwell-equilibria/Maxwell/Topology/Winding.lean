/-
Adapted from Ian Qvist and the Left to Solve contributors' accepted three-charge Maxwell proof
(PR 48385, d65335e4e534e186550b87b3aa9592082dc5a287).
SPDX-License-Identifier: Apache-2.0
This adaptation isolates the reusable winding and signed-zero cancellation
arguments and updates them for the Mathlib version pinned in this project.
See references/third-party/left-to-solve-Apache-2.0.txt.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open Set Filter InnerProductSpace
open scoped BigOperators Topology unitInterval RealInnerProductSpace

namespace Maxwell.Winding

private noncomputable def angleLift (γ : C(unitInterval, Circle)) : C(unitInterval, ℝ) :=
  Circle.isCoveringMap_exp.liftPath γ (γ 0).val.arg (Circle.exp_arg _).symm


noncomputable def angleChange (γ : C(unitInterval, Circle)) : ℝ :=
  angleLift γ 1 - angleLift γ 0

private theorem lift_lifts (γ : C(unitInterval, Circle)) :
    Circle.exp ∘ angleLift γ = γ :=
  Circle.isCoveringMap_exp.liftPath_lifts ..


theorem angleChange_of_lift (γ : C(unitInterval, Circle)) (θ : C(unitInterval, ℝ))
    (h : ∀ t, Circle.exp (θ t) = γ t) : angleChange γ = θ 1 - θ 0 := by
  let a := (γ 0).val.arg
  let F : C(unitInterval, ℝ) := ⟨fun t => θ t - θ 0 + a, by fun_prop⟩
  have hF : F = angleLift γ := by
    apply (Circle.isCoveringMap_exp.eq_liftPath_iff' _).mpr
    refine ⟨funext fun t => ?_, by simp [F, a]⟩
    change Circle.exp (θ t - θ 0 + a) = γ t
    rw [Circle.exp_add, Circle.exp_sub, h, h, Circle.exp_arg]
    simp
  change angleLift γ 1 - angleLift γ 0 = _
  rw [← hF]
  dsimp [F]
  ring

noncomputable def along (F : C(unitInterval × unitInterval, Circle))
    (p : unitInterval → unitInterval × unitInterval) (hp : Continuous p) :=
  F.comp (⟨p,hp⟩ : C(unitInterval, unitInterval × unitInterval))



theorem square_angleChange (F : C(unitInterval × unitInterval, Circle)) :
    angleChange (along F (fun t => (t,0)) (by fun_prop)) -
    angleChange (along F (fun t => (t,1)) (by fun_prop)) +
    (angleChange (along F (fun t => (1,t)) (by fun_prop)) -
     angleChange (along F (fun t => (0,t)) (by fun_prop))) = 0 := by
  let γ := along F (fun t => (0,t)) (by fun_prop)
  have h₀ : ∀ t, F (0,t) = Circle.exp (angleLift γ t) := fun t =>
    (congrFun (lift_lifts γ) t).symm
  let Θ := Circle.isCoveringMap_exp.liftHomotopy F (angleLift γ) h₀
  have hΘ : ∀ z, Circle.exp (Θ z) = F z := fun z =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F (angleLift γ) h₀) z
  have hedge (p : unitInterval → unitInterval × unitInterval) (hp : Continuous p) :
      angleChange (along F p hp) = Θ (p 1) - Θ (p 0) :=
    angleChange_of_lift _ (Θ.comp ⟨p,hp⟩) fun t => hΘ (p t)
  simp only [hedge]
  ring


theorem angleChange_homotopy (F : C(unitInterval × unitInterval, Circle))
    (h : ∀ t, F (t,0) = F (t,1)) :
    angleChange (along F (fun t => (1,t)) (by fun_prop)) =
    angleChange (along F (fun t => (0,t)) (by fun_prop)) := by
  have he : along F (fun t => (t,0)) (by fun_prop) =
      along F (fun t => (t,1)) (by fun_prop) := ContinuousMap.ext h
  have hh := square_angleChange F
  rw [he, sub_self, zero_add, sub_eq_zero] at hh
  exact hh


theorem angleChange_mul (γ η : C(unitInterval, Circle)) :
    angleChange (γ * η) = angleChange γ + angleChange η := by
  rw [angleChange_of_lift _ (angleLift γ + angleLift η)]
  · simp [angleChange]
    ring
  · intro t
    change Circle.exp (angleLift γ t + angleLift η t) = γ t * η t
    rw [Circle.exp_add]
    exact congrArg₂ (· * ·) (congrFun (lift_lifts γ) t) (congrFun (lift_lifts η) t)


theorem angleChange_model (k : ℤ) (a : ℝ) :
    angleChange (⟨fun t => Circle.exp (a + k * (2 * Real.pi) * (t : ℝ)), by fun_prop⟩ :
      C(unitInterval, Circle)) = k * (2 * Real.pi) := by
  rw [angleChange_of_lift _ (⟨fun t => a + k * (2 * Real.pi) * (t : ℝ), by fun_prop⟩ :
    C(unitInterval, ℝ)) (fun _ => rfl)]
  simp



noncomputable def direction {X : Type*} [TopologicalSpace X] (f : C(X, ℂ)) (h : ∀ x, f x ≠ 0) :
    C(X, Circle) where
  toFun x := ⟨f x / (‖f x‖ : ℂ), mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr (h x)])⟩
  continuous_toFun := Continuous.subtype_mk (f.continuous.div (by fun_prop)
    (fun x => by simpa using norm_ne_zero_iff.mpr (h x))) _


theorem angleChange_perturbation (f g : C(unitInterval, ℂ)) (hf : f 0 = f 1) (hg : g 0 = g 1)
    (h : ∀ t, ‖g t - f t‖ < ‖f t‖) (hf0 : ∀ t, f t ≠ 0) (hg0 : ∀ t, g t ≠ 0) :
    angleChange (direction g hg0) = angleChange (direction f hf0) := by
  let L : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun z => f z.2 + (z.1 : ℝ) • (g z.2 - f z.2), by fun_prop⟩
  have hL (z : unitInterval × unitInterval) : L z ≠ 0 := by
    have hmul : ‖(z.1 : ℝ) • (g z.2 - f z.2)‖ < ‖f z.2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg z.1.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) z.1.2.2).trans_lt (h z.2)
    intro hz
    have heq : f z.2 = -((z.1 : ℝ) • (g z.2 - f z.2)) := eq_neg_of_add_eq_zero_left hz
    exact (ne_of_lt hmul) (by simpa using (congrArg norm heq).symm)
  let F := direction L hL
  have hclosed (t : unitInterval) : F (t,0) = F (t,1) := by
    apply Circle.ext
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f 0 + _ • (g 0 - f 0) = f 1 + _ • (g 1 - f 1)
    rw [hf, hg]
  have h₁ : along F (fun t => (1,t)) (by fun_prop) = direction g hg0 := by
    ext t : 2
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f t + (1 : ℝ) • (g t - f t) = g t
    simp
  have h₀ : along F (fun t => (0,t)) (by fun_prop) = direction f hf0 := by
    ext t : 2
    apply congrArg (fun z : ℂ => z / (‖z‖ : ℂ))
    change f t + (0 : ℝ) • (g t - f t) = f t
    simp
  simpa only [h₀,h₁] using angleChange_homotopy F hclosed


noncomputable def modelLoop (c : ℂ) (k : ℤ) : C(unitInterval, ℂ) :=
  ⟨fun t => c * ((Circle.exp (k * (2 * Real.pi) * (t : ℝ))) : ℂ), by fun_prop⟩

theorem modelLoop_ne_zero {c : ℂ} (hc : c ≠ 0) (k : ℤ) : ∀ t, modelLoop c k t ≠ 0 :=
  fun _ => mul_ne_zero hc (Circle.coe_ne_zero _)

theorem modelLoop_closed (c : ℂ) (k : ℤ) : modelLoop c k 0 = modelLoop c k 1 := by
  change c * ↑(Circle.exp (_ * (0:ℝ))) = c * ↑(Circle.exp (_ * (1:ℝ)))
  rw [mul_zero, mul_one, Circle.exp_int_mul_two_pi, Circle.exp_zero]

theorem modelLoop_angleChange {c : ℂ} (hc : c ≠ 0) (k : ℤ) :
    angleChange (direction (modelLoop c k) (modelLoop_ne_zero hc k)) = k * (2 * Real.pi) := by
  let c₀ : Circle := ⟨c / (‖c‖ : ℂ), mem_sphere_zero_iff_norm.mpr
    (by simp [norm_ne_zero_iff.mpr hc])⟩
  let a := (c₀ : ℂ).arg
  convert angleChange_model k a using 2
  apply ContinuousMap.ext
  intro t
  apply Circle.ext
  change (c * ↑(Circle.exp _) / ↑‖c * ↑(Circle.exp _)‖ : ℂ) =
    ↑(Circle.exp (a + _))
  rw [norm_mul, Circle.norm_coe, mul_one, Circle.exp_add, Circle.coe_mul,
    show Circle.exp a = c₀ from Circle.exp_arg c₀]
  change _ = (c / (‖c‖ : ℂ)) * _
  ring


theorem angleChange_of_dominant_mode (g : C(unitInterval, ℂ)) (hg : g 0 = g 1)
    {c : ℂ} (hc : c ≠ 0) (k : ℤ) (hg0 : ∀ t, g t ≠ 0)
    (h : ∀ t, ‖g t - modelLoop c k t‖ < ‖modelLoop c k t‖) :
    angleChange (direction g hg0) = k * (2 * Real.pi) :=
  (angleChange_perturbation _ _ (modelLoop_closed c k) hg h _ hg0).trans
    (modelLoop_angleChange hc k)
theorem remove_halfPlane_zeros (B : Finset ℂ) (F : C(ℂ,ℂ))
    (hzero : ∀ z, F z = 0 → z ∈ B)
    (hhalf : ∀ b ∈ B, ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 b, 0 ≤ ⟪c,F z⟫_ℝ) :
    ∃ G : C(ℂ,ℂ), (∀ z, G z ≠ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → G z = F z := by
  classical
  induction B using Finset.induction_on generalizing F with
  | empty =>
    exact ⟨F,fun z hz => Finset.notMem_empty z (hzero z hz),0,fun _ _ => rfl⟩
  | @insert b B hb ih =>
    obtain ⟨c,hc,hh⟩ := hhalf b (Finset.mem_insert_self b B)
    have havoid : ∀ᶠ z in 𝓝 b, z ∉ B :=
      B.finite_toSet.isClosed.isOpen_compl.mem_nhds hb
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hh.and havoid)
    let ρ (z : ℂ) := max 0 (r/2-dist z b)
    let F' : C(ℂ,ℂ) := ⟨fun z => F z + ρ z • c, by dsimp [ρ]; fun_prop⟩
    have houter {z : ℂ} (hz : r/2 ≤ dist z b) : F' z = F z := by
      change F z + max 0 (r/2-dist z b) • c = F z
      rw [max_eq_left (sub_nonpos.mpr hz), zero_smul, add_zero]
    have hzero' (z : ℂ) (hz : F' z = 0) : z ∈ B := by
      by_cases h : r/2 ≤ dist z b
      · rw [houter h] at hz
        rcases Finset.mem_insert.mp (hzero z hz) with rfl | hm
        · simp at h
          linarith
        · exact hm
      · have ht := lt_of_not_ge h
        have hinner := (hball (Metric.mem_ball.mpr (lt_trans ht (by linarith)))).1
        have hρ : 0 < ρ z := lt_of_lt_of_le (sub_pos.mpr ht) (le_max_right _ _)
        have hp := mul_pos hρ (real_inner_self_pos.mpr hc)
        change F z + ρ z • c = 0 at hz
        have he := congrArg (fun w : ℂ => ⟪c,w⟫_ℝ) hz
        simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at he
        linarith
    have hhalf' (d : ℂ) (hd : d ∈ B) :
        ∃ c : ℂ, c ≠ 0 ∧ ∀ᶠ z in 𝓝 d, 0 ≤ ⟪c,F' z⟫_ℝ := by
      obtain ⟨v,hv,hv'⟩ := hhalf d (Finset.mem_insert_of_mem hd)
      have hdist : r ≤ dist d b := le_of_not_gt fun h => (hball (Metric.mem_ball.mpr h)).2 hd
      have hn : ∀ᶠ z in 𝓝 d, r/2 < dist z b :=
        continuousAt_const.eventually_lt (continuous_id.dist continuous_const).continuousAt
          (by linarith)
      exact ⟨v,hv, (hv'.and hn).mono fun z h => (houter h.2.le).symm ▸ h.1⟩
    obtain ⟨G,hG,R,hR⟩ := ih F' hzero' hhalf'
    refine ⟨G,hG,max R (‖b‖+r),fun z hz => (hR z (le_of_max_le_left hz)).trans (houter ?_)⟩
    have ht := norm_sub_norm_le z b
    rw [dist_eq_norm]
    linarith [le_of_max_le_right hz]


theorem angleChange_global_field (G : C(ℂ,ℂ)) (hG : ∀ z, G z ≠ 0)
    (γ : C(unitInterval,ℂ)) (hγ : γ 0 = γ 1) :
    angleChange ((direction G hG).comp γ) = 0 := by
  let D := direction G hG
  let H : C(unitInterval × unitInterval,Circle) :=
    D.comp ⟨fun p => (p.1 : ℝ) • γ p.2, by fun_prop⟩
  have hh := angleChange_homotopy H (fun t => by
    change D ((t:ℝ) • γ 0) = D ((t:ℝ) • γ 1)
    rw [hγ])
  have h1 : along H (fun t => (1,t)) (by fun_prop) = D.comp γ := by
    ext t : 1
    change D ((1:ℝ) • γ t) = D (γ t)
    rw [one_smul]
  have h0 : along H (fun t => (0,t)) (by fun_prop) = ContinuousMap.const _ (D 0) := by
    ext t : 1
    change D ((0:ℝ) • γ t) = D 0
    rw [zero_smul]
  rw [h1,h0] at hh
  rw [hh, angleChange_of_lift _ (ContinuousMap.const _ ((D 0 : ℂ).arg))]
  · simp
  · exact fun _ => Circle.exp_arg _

noncomputable def signedCoord (positive : Bool) (z : ℂ) : ℂ :=
  if positive then z else starRingEnd ℂ z

private theorem signedCoord_norm (p : Bool) (z : ℂ) : ‖signedCoord p z‖ = ‖z‖ := by
  cases p <;> simp [signedCoord]

private theorem signedCoord_continuous (p : Bool) : Continuous (signedCoord p) := by
  cases p <;> unfold signedCoord <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop




theorem cancelled_zero_halfPlane (F A : ℂ → ℂ) (b c : ℂ) (p : Bool) (d : ℝ)
    (_hc : c ≠ 0) (hd : d < ‖c‖) (hA : ContinuousAt A b) (hA0 : A b ≠ 0)
    (h : ∀ᶠ z in 𝓝 b, ‖F z - c * signedCoord p (z-b)‖ ≤ d * ‖z-b‖) :
    ∀ᶠ z in 𝓝 b, 0 ≤ ⟪c*A b, F z * starRingEnd ℂ (signedCoord p (z-b)) * A z⟫_ℝ := by
  have hc' : ContinuousAt (fun z => d * ‖A z‖ + ‖c‖ * ‖A z-A b‖) b := by fun_prop
  have hh : d * ‖A b‖ + ‖c‖ * ‖A b-A b‖ < ‖c*A b‖ := by
    simpa [norm_mul] using mul_lt_mul_of_pos_right hd (norm_pos_iff.mpr hA0)
  filter_upwards [h, hc'.eventually_lt continuousAt_const hh] with z hz he
  let w := signedCoord p (z-b)
  let v := c*A b
  let u := F z * starRingEnd ℂ w * A z
  let r := ‖z-b‖
  have hw : ‖w‖ = r := signedCoord_norm _ _
  have hsq : w * starRingEnd ℂ w = ((r^2:ℝ):ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
  have hid : u - (r^2) • v =
      (F z - c*w) * starRingEnd ℂ w * A z + (r^2) • (c*(A z-A b)) := by
    dsimp [u,v]
    simp only [Complex.ofReal_pow] at *
    linear_combination c * A z * hsq
  have hbound : ‖u - (r^2) • v‖ ≤ (r^2) * ‖v‖ := by
    rw [hid]
    calc
      _ ≤ _ := norm_add_le _ _
      _ = ‖F z - c*w‖ * (r*‖A z‖) + r^2*(‖c‖*‖A z-A b‖) := by
        simp [hw, Real.norm_eq_abs, mul_assoc]
      _ ≤ (d*r) * (r*‖A z‖) + r^2*(‖c‖*‖A z-A b‖) :=
        add_le_add_left (mul_le_mul_of_nonneg_right hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))) _
      _ = r^2 * (d*‖A z‖ + ‖c‖*‖A z-A b‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he.le (sq_nonneg r)
  have hh' := (real_inner_le_norm v ((r^2) • v-u)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hbound) (norm_nonneg v))
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hh'
  change 0 ≤ ⟪v,u⟫_ℝ
  linarith only [hh']



theorem cancel_signed_zeros (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ G : C(ℂ,ℂ), (∀ z, G z ≠ 0) ∧ ∃ R : ℝ, ∀ z, R ≤ ‖z‖ →
      G z = F z * ∏ b ∈ B, starRingEnd ℂ (signedCoord (p b) (z-b)) := by
  classical
  let K (b z : ℂ) := starRingEnd ℂ (signedCoord (p b) (z-b))
  have hK (b : ℂ) : Continuous (K b) := by
    exact Complex.continuous_conj.comp ((signedCoord_continuous _).comp (continuous_id.sub continuous_const))
  have hn {b z : ℂ} (h : z ≠ b) : K b z ≠ 0 := by
    have hnorm : ‖K b z‖ = ‖z-b‖ := by simp [K,signedCoord_norm]
    exact norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  let T : C(ℂ,ℂ) := ⟨fun z => F z * ∏ b ∈ B, K b z, by fun_prop⟩
  apply remove_halfPlane_zeros B T
  · intro z h
    by_contra h'
    exact (mul_ne_zero (fun h => h' (hz z h)) (Finset.prod_ne_zero_iff.mpr
      (fun b hb => hn (b := b) (z := z) (fun e => h' (e.symm ▸ hb))))) h
  · intro b hb
    let A (z : ℂ) := ∏ j ∈ B.erase b, K j z
    obtain ⟨c,d,hc,hd,hm⟩ := hm b hb
    have hA : Continuous A := by dsimp [A]; fun_prop
    have hA0 : A b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj =>
      hn (Finset.ne_of_mem_erase hj).symm
    refine ⟨c*A b,mul_ne_zero hc hA0,?_⟩
    filter_upwards [cancelled_zero_halfPlane F A b c (p b) d hc hd hA.continuousAt hA0 hm] with z h
    convert h using 2
    change F z * ∏ j ∈ B, K j z = F z * K b z * A z
    rw [← Finset.prod_erase_mul _ _ hb]
    dsimp [A]
    ring


noncomputable def loopAngle (f : C(unitInterval,ℂ)) : ℝ := by
  classical exact if h : ∀ t, f t ≠ 0 then angleChange (direction f h) else 0

theorem loopAngle_mul (f g : C(unitInterval,ℂ)) (hf : ∀ t, f t ≠ 0) (hg : ∀ t, g t ≠ 0) :
    loopAngle (f*g) = loopAngle f + loopAngle g := by
  have hfg : ∀ t, (f*g) t ≠ 0 := fun t => mul_ne_zero (hf t) (hg t)
  have he : direction (f*g) hfg = direction f hf * direction g hg := by
    ext t : 2
    change f t * g t / (↑‖f t * g t‖ : ℂ) = f t / ↑‖f t‖ * (g t / ↑‖g t‖)
    rw [norm_mul,Complex.ofReal_mul]
    ring
  simp [loopAngle,hf,hg,he,angleChange_mul]

private theorem loopAngle_prod {ι : Type*} (B : Finset ι) (f : ι → C(unitInterval,ℂ))
    (hf : ∀ b ∈ B, ∀ t, f b t ≠ 0) :
    loopAngle (∏ b ∈ B, f b) = ∑ b ∈ B, loopAngle (f b) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,Finset.sum_empty]
    have he : (1 : C(unitInterval,ℂ)) = modelLoop 1 0 := by ext; simp [modelLoop]
    rw [he]
    simp [loopAngle, modelLoop_ne_zero one_ne_zero,modelLoop_angleChange one_ne_zero]
  | @insert a B ha ih =>
    have hB := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha,Finset.sum_insert ha,loopAngle_mul,ih hB]
    · exact hf a (Finset.mem_insert_self _ _)
    · intro t
      simpa using Finset.prod_ne_zero_iff.mpr (fun b hb => hB b hb t)

private theorem conjugate_modelLoop (r : ℝ) (t : unitInterval) :
    starRingEnd ℂ (modelLoop (r:ℂ) 1 t) = modelLoop (r:ℂ) (-1) t := by
  change starRingEnd ℂ ((r:ℂ) * ↑(Circle.exp _)) = (r:ℂ) * ↑(Circle.exp _)
  rw [map_mul,Complex.conj_ofReal,← Circle.coe_inv_eq_conj,← Circle.exp_neg]
  congr 3
  push_cast
  ring



theorem translated_model_angleChange (b c : ℂ) (k : ℤ) (h : ‖b‖ < ‖c‖) :
    let g := ContinuousMap.const unitInterval b + modelLoop c k
    ∃ hg : ∀ t, g t ≠ 0, angleChange (direction g hg) = k * (2 * Real.pi) := by
  intro g
  have hr (t : unitInterval) : ‖modelLoop c k t‖ = ‖c‖ := by
    change ‖c * ((Circle.exp _) : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hg (t : unitInterval) : g t ≠ 0 := by
    intro hz
    have he : b = -modelLoop c k t := eq_neg_of_add_eq_zero_left hz
    have hh := congrArg norm he
    rw [norm_neg,hr] at hh
    exact h.ne hh
  refine ⟨hg, angleChange_of_dominant_mode g ?_ (norm_pos_iff.mp ((norm_nonneg _).trans_lt h))
    k hg ?_⟩
  · change b + modelLoop c k 0 = b + modelLoop c k 1
    rw [modelLoop_closed]
  · intro t
    change ‖b + modelLoop c k t - modelLoop c k t‖ < _
    simpa only [add_sub_cancel_right, hr] using h

theorem cancelFactor_angle (b : ℂ) {r : ℝ} (hr : ‖b‖ < r) (p : Bool) :
    let γ := modelLoop (r:ℂ) 1
    let f : C(unitInterval,ℂ) := ⟨fun t => starRingEnd ℂ (signedCoord p (γ t-b)),
      Complex.continuous_conj.comp ((signedCoord_continuous _).comp (γ.continuous.sub continuous_const))⟩
    (∀ t, f t ≠ 0) ∧ loopAngle f = (if p then (-1:ℤ) else 1) * (2*Real.pi) := by
  intro γ f
  have hr0 := lt_of_le_of_lt (norm_nonneg b) hr
  have aux (v : ℂ) (hv : ‖v‖ = ‖b‖) (k : ℤ)
      (he : f = ContinuousMap.const _ (-v) + modelLoop (r:ℂ) k) :
      (∀ t, f t ≠ 0) ∧ loopAngle f = k * (2*Real.pi) := by
    obtain ⟨hn,hh⟩ := translated_model_angleChange (-v) (r:ℂ) k
      (by simpa [hv,abs_of_pos hr0] using hr)
    rw [he]
    exact ⟨hn,by simpa only [loopAngle, dite_eq_left hn] using hh⟩
  cases p
  · apply aux b rfl 1
    ext t : 1
    simp [f,signedCoord,γ,sub_eq_add_neg,add_comm]
  · apply aux (starRingEnd ℂ b) (RCLike.norm_conj _) (-1)
    ext t : 1
    simp [f,signedCoord,γ,conjugate_modelLoop,sub_eq_add_neg,add_comm]



/-- A linear mode that strictly dominates the error determines the winding on
every sufficiently small positively oriented circle around the center. -/
theorem local_index_of_dominant_mode (F : C(ℂ,ℂ)) (b : ℂ) (p : Bool)
    {c : ℂ} {d : ℝ} (hc : c ≠ 0) (hd : d < ‖c‖)
    (hm : ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord p (z-b)‖ ≤ d*‖z-b‖) :
    ∃ ε > (0:ℝ), ∀ r ∈ Ioo 0 ε,
      let γ := ContinuousMap.const unitInterval b + modelLoop (r:ℂ) 1
      loopAngle (F.comp γ) = (if p then (1:ℤ) else -1) * (2*Real.pi) := by
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨ε,hε,?_⟩
  intro r hr γ
  let k : ℤ := if p then 1 else -1
  let m := modelLoop ((r:ℂ)*c) k
  have hγ (t : unitInterval) : γ t - b = modelLoop (r:ℂ) 1 t := by
    change b + modelLoop (r:ℂ) 1 t - b = _
    abel
  have hrad (t : unitInterval) : ‖γ t - b‖ = r := by
    rw [hγ]
    change ‖(r:ℂ) * ((Circle.exp _) : ℂ)‖ = _
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
  have hmode (t : unitInterval) : m t = c * signedCoord p (γ t - b) := by
    rw [hγ]
    cases p
    · change modelLoop ((r:ℂ)*c) (-1) t = c * starRingEnd ℂ (modelLoop (r:ℂ) 1 t)
      rw [conjugate_modelLoop]
      simp [modelLoop,mul_left_comm,mul_comm,mul_assoc]
    · change modelLoop ((r:ℂ)*c) 1 t = c * modelLoop (r:ℂ) 1 t
      simp [modelLoop,mul_left_comm,mul_comm,mul_assoc]
  have hsmall (t : unitInterval) : ‖F.comp γ t - m t‖ < ‖m t‖ := by
    have hm := hnear (y := γ t) (by rw [dist_eq_norm,hrad]; exact hr.2)
    rw [hmode,norm_mul,signedCoord_norm,hrad]
    rw [hrad] at hm
    exact hm.trans_lt (mul_lt_mul_of_pos_right hd hr.1)
  have hn (t : unitInterval) : F.comp γ t ≠ 0 := by
    intro he
    simpa [he] using hsmall t
  have hclosed : F.comp γ 0 = F.comp γ 1 := by
    change F (b+modelLoop (r:ℂ) 1 0) = F (b+modelLoop (r:ℂ) 1 1)
    rw [modelLoop_closed]
  rw [loopAngle,dite_eq_left hn]
  exact angleChange_of_dominant_mode _ hclosed (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') hc)
    k hn hsmall

theorem signed_index_balance (B : Finset ℂ) (p : ℂ → Bool) (F : C(ℂ,ℂ))
    (hz : ∀ z, F z = 0 → z ∈ B)
    (hm : ∀ b ∈ B, ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ z in 𝓝 b, ‖F z-c*signedCoord (p b) (z-b)‖ ≤ d*‖z-b‖) :
    ∃ R : ℝ, ∀ r ≥ R, loopAngle (F.comp (modelLoop (r:ℂ) 1)) =
      (∑ b ∈ B, if p b then (1:ℤ) else -1) * (2*Real.pi) := by
  classical
  obtain ⟨G,hG,S,hS⟩ := cancel_signed_zeros B p F hz hm
  let M := ∑ b ∈ B, ‖b‖
  refine ⟨max S (M+1),fun r hr => ?_⟩
  have hM : M+1 ≤ r := le_of_max_le_right hr
  have hpos : 0 < r := by
    have h : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hb (b : ℂ) (hm : b ∈ B) : ‖b‖ < r := by
    have h := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun i _ => norm_nonneg i) hm
    change ‖b‖ ≤ M at h
    linarith
  let γ := modelLoop (r:ℂ) 1
  have hγ (t : unitInterval) : ‖γ t‖ = r := by
    change ‖(r:ℂ) * ((Circle.exp _) : ℂ)‖ = r
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
  let K (b : ℂ) : C(unitInterval,ℂ) := ⟨fun t => starRingEnd ℂ (signedCoord (p b) (γ t-b)),
    Complex.continuous_conj.comp ((signedCoord_continuous _).comp (γ.continuous.sub continuous_const))⟩
  have hKn (b : ℂ) (hm : b ∈ B) := (cancelFactor_angle b (hb b hm) (p b)).1
  have hnF (t : unitInterval) : F.comp γ t ≠ 0 := by
    intro he
    have h := hb _ (hz _ he)
    rw [hγ] at h
    exact lt_irrefl _ h
  have hE : G.comp γ = (F.comp γ) * ∏ b ∈ B, K b := by
    ext t : 1
    simpa [K] using hS (γ t) ((hγ t).symm ▸ le_of_max_le_left hr)
  have h0 : loopAngle (G.comp γ) = 0 := by
    rw [loopAngle, dite_eq_left (show ∀ t, G.comp γ t ≠ 0 from fun t => hG _)]
    exact
      angleChange_global_field G hG γ (modelLoop_closed _ _)
  rw [hE,loopAngle_mul _ _ hnF (fun t => by
    rw [ContinuousMap.prod_apply]
    exact Finset.prod_ne_zero_iff.mpr (fun b hb => hKn b hb t)),loopAngle_prod B K hKn] at h0
  have hi (b : ℂ) (h : b ∈ B) :
      loopAngle (K b) = -((if p b then (1:ℤ) else -1):ℝ) * (2*Real.pi) := by
    rw [(cancelFactor_angle b (hb b h) (p b)).2]
    cases p b <;> norm_num
  rw [Finset.sum_congr rfl hi] at h0
  push_cast
  rw [← Finset.sum_mul, Finset.sum_neg_distrib] at h0
  change loopAngle (F.comp γ) = _
  norm_num at h0 ⊢
  linarith



theorem complex_linear_decomposition (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = ((L 1 - Complex.I * L Complex.I)/2)*z +
      ((L 1 + Complex.I * L Complex.I)/2)*(starRingEnd ℂ z) := by
  have he : z = z.re • (1:ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [he, map_add, map_smul, map_smul]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im] <;> ring


theorem complex_linear_determinant (u v : ℂ) :
    ‖(u - Complex.I * v)/2‖^2 - ‖(u + Complex.I * v)/2‖^2 =
      u.re*v.im - u.im*v.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem derivative_dominates_mode (f : ℂ → ℂ) {z : ℂ} {L : ℂ →L[ℝ] ℂ}
    (hf : HasFDerivAt f L z) (hz : f z = 0)
    (D : ℝ) (hD : D = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re)
    (hn : D ≠ 0) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖f w - c*signedCoord (decide (0<D)) (w-z)‖ ≤ d*‖w-z‖ := by
  let A := (L 1 - Complex.I * L Complex.I)/2
  let B := (L 1 + Complex.I * L Complex.I)/2
  have hAB : ‖A‖^2 - ‖B‖^2 = D := (complex_linear_determinant _ _).trans hD.symm
  have approx (p : Bool) (c e : ℂ) (hgap : ‖e‖ < ‖c‖)
      (hlin : ∀ x, ‖L x - c*signedCoord p x‖ = ‖e‖*‖x‖) :
      ∃ d : ℝ, d < ‖c‖ ∧ ∀ᶠ w in 𝓝 z, ‖f w-c*signedCoord p (w-z)‖ ≤ d*‖w-z‖ := by
    let ε := (‖c‖-‖e‖)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hgap)
    refine ⟨ε+‖e‖,by dsimp [ε]; linarith,?_⟩
    filter_upwards [hf.isLittleO.bound hε] with w hw
    change ‖f w - f z - L (w-z)‖ ≤ ε*‖w-z‖ at hw
    rw [hz,sub_zero] at hw
    calc
      _ ≤ ‖f w-L (w-z)‖ + ‖L (w-z)-c*signedCoord p (w-z)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f w) (L (w-z)) (c*signedCoord p (w-z))
      _ ≤ _ := by rw [hlin,add_mul]; exact add_le_add_left hw _
  by_cases hp : 0 < D
  · have hgap : ‖B‖ < ‖A‖ := by nlinarith [norm_nonneg A,norm_nonneg B]
    obtain ⟨d,hd,hh⟩ := approx true A B hgap (fun x => by
      rw [complex_linear_decomposition L x]
      simp [A,B,signedCoord])
    exact ⟨A,d,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),hd,by simpa [hp] using hh⟩
  · have hgap : ‖A‖ < ‖B‖ := by nlinarith [norm_nonneg A,norm_nonneg B,lt_of_le_of_ne (le_of_not_gt hp) hn]
    obtain ⟨d,hd,hh⟩ := approx false B A hgap (fun x => by
      rw [complex_linear_decomposition L x]
      simp [A,B,signedCoord])
    exact ⟨B,d,norm_pos_iff.mp ((norm_nonneg _).trans_lt hgap),hd,by simpa [hp] using hh⟩


end Maxwell.Winding

#print axioms Maxwell.Winding.signed_index_balance
