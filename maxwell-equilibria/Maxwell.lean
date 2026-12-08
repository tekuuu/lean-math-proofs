import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set InnerProductSpace
open scoped BigOperators Gradient RealInnerProductSpace

namespace Maxwell

noncomputable section

abbrev Space := EuclideanSpace ℝ (Fin 3)

def potential (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x : Space) : ℝ :=
  ∑ i, q i / dist x (a i)

def Equilibrium (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x : Space) : Prop :=
  x ∉ range a ∧ ∇ (potential q a) x = 0

def NondegenerateAt (V : Space → ℝ) (x : Space) : Prop :=
  ∀ v ≠ (0 : Space), ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0

def HessianSaddleWithin (V : Space → ℝ) (x : Space) (D : Submodule ℝ Space) : Prop :=
  (∃ v ∈ D, iteratedFDeriv ℝ 2 V x ![v, v] < 0) ∧
  (∃ w ∈ D, 0 < iteratedFDeriv ℝ 2 V x ![w, w])

/-- The Hessian bilinear form has zero kernel on the specified directions. -/
def NondegenerateWithinAt (V : Space → ℝ) (x : Space) (D : Submodule ℝ Space) : Prop :=
  ∀ v ∈ D, v ≠ 0 → ∃ w ∈ D, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0

/-- The Morse index is the greatest dimension of a strictly negative subspace. -/
def HessianMorseIndex (V : Space → ℝ) (x : Space) (n : ℕ) : Prop :=
  IsGreatest {k : ℕ | ∃ S : Submodule ℝ Space, Module.finrank ℝ S = k ∧
    ∀ v ∈ S, v ≠ 0 → iteratedFDeriv ℝ 2 V x ![v, v] < 0} n

def NeutralThreeChargeTheorem : Prop :=
  ∀ (q : Fin 3 → ℝ) (a : Fin 3 → Space), AffineIndependent ℝ a →
    (∀ i, q i ≠ 0) → (∑ i, q i) = 0 →
    (∃! x, Equilibrium q a x) ∧
    ∀ x, Equilibrium q a x →
      let D := (affineSpan ℝ (range a)).direction
      x ∈ affineSpan ℝ (range a) ∧
        NondegenerateWithinAt (potential q a) x D ∧
        HessianSaddleWithin (potential q a) x D ∧
        NondegenerateAt (potential q a) x ∧
        HessianSaddleWithin (potential q a) x ⊤ ∧
        ((∃! i, q i < 0) → HessianMorseIndex (potential q a) x 2) ∧
        ((∃! i, 0 < q i) → HessianMorseIndex (potential q a) x 1)

def heron (u v w : ℝ) : ℝ := 2 * (u*v + u*w + v*w) - (u^2 + v^2 + w^2)

def moment (n : ℕ) (a b c r s : ℝ) : ℝ := a + b*r^n + c*s^n

def ClosedEdgeDiscInfeasible : Prop :=
  ∀ (a b r s : ℝ), let c := 1 - a - b
    let J := heron (a^2) (b^2*r^2) (c^2*s^2)
    a < 0 → 0 < b → 0 < c → 0 < r → 0 < s → 0 < J →
    9 * J * moment 2 a b c r s ≤ 8*a*b*c*r^2*s^2 →
    moment 3 a b c r s < 0

theorem heron_wedge (u v w : ℝ) : heron u v w = 4*u*v - (w-u-v)^2 := by
  unfold heron
  ring

theorem planar_barycentric_force {a : Fin 3 → Space} (ha : AffineIndependent ℝ a)
    {q r : Fin 3 → ℝ} (hq : ∀ i, q i ≠ 0) (hr : ∀ i, 0 < r i) (x : Space)
    (hf : (∑ i, (q i / r i^3) • (x - a i)) = 0) :
    ∃ C : ℝ, C ≠ 0 ∧ ∃ l : Fin 3 → ℝ,
      (∑ i, l i) = 1 ∧ (∑ i, l i • a i) = x ∧
        (∀ i, q i = C * l i * r i^3) := by
  let w : Fin 3 → ℝ := fun i => q i / r i^3
  let C : ℝ := ∑ i, w i
  have hforce : C • x = ∑ i, w i • a i := by
    change (∑ i, w i • (x - a i)) = 0 at hf
    simp_rw [smul_sub] at hf
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul, sub_eq_zero] at hf
    exact hf
  have hC : C ≠ 0 := by
    intro heq
    have hzero : (∑ i, w i • a i) = 0 := by rw [← hforce, heq, zero_smul]
    have hi := ha.eq_zero_of_sum_eq_zero heq hzero (0 : Fin 3) (Finset.mem_univ _)
    exact (div_ne_zero (hq 0) (pow_ne_zero _ (hr 0).ne')) hi
  refine ⟨C, hC, fun i => C⁻¹ * w i, ?_, ?_, ?_⟩
  · rw [← Finset.mul_sum, inv_mul_cancel₀ hC]
  · simp_rw [mul_smul]
    rw [← Finset.smul_sum, ← hforce, ← mul_smul, inv_mul_cancel₀ hC, one_smul]
  · intro i
    dsimp [w]
    field_simp [(hr i).ne']

/-- Derivative of distance to a fixed point, away from that point. -/
theorem norm_sub_derivative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a x : E} (hne : x ≠ a) :
    HasFDerivAt (fun y : E => ‖y-a‖) (‖x-a‖⁻¹ • innerSL ℝ (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hs : HasFDerivAt (fun y : E => ‖y-a‖^2) (2 • innerSL ℝ (x-a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · ext v
    simp only [Real.sqrt_sq (norm_nonneg _), smul_apply, smul_eq_mul]
    field_simp [hn]
    simp [mul_comm]

-- The squared-norm/square-root differentiation follows the Left to Solve R1 reduction.
private lemma single_charge_gradient (q : ℝ) {a x : Space} (hne : x ≠ a) :
    HasGradientAt (fun y => q / dist y a) ((-q / ‖x-a‖^3) • (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hd := norm_sub_derivative hne
  have hderiv := ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hderiv using 1
  · funext y
    simp [dist_eq_norm, div_eq_mul_inv]
  · ext v
    simp [toDual_apply_apply, div_eq_mul_inv, smul_smul]
    field_simp [hn]
    simp

theorem potential_gradient (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x : Space)
    (hx : x ∉ range a) :
    HasGradientAt (potential q a) (∑ i, (-q i / ‖x-a i‖^3) • (x-a i)) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  unfold potential
  rw [map_sum]
  exact HasFDerivAt.fun_sum fun i _ =>
    (single_charge_gradient (q i) (fun h => hx ⟨i, h.symm⟩)).hasFDerivAt

theorem equilibrium_planar_and_barycentric {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) {x : Space}
    (hx : Equilibrium q a x) :
    x ∈ affineSpan ℝ (range a) ∧
    ∃ C : ℝ, C ≠ 0 ∧ ∃ l : Fin 3 → ℝ,
      (∑ i, l i) = 1 ∧ (∑ i, l i • a i) = x ∧
        (∀ i, q i = C * l i * ‖x-a i‖^3) := by
  have hr (i : Fin 3) : 0 < ‖x-a i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx.1 ⟨i, h.symm⟩)
  have hgrad := (potential_gradient q a x hx.1).gradient.symm.trans hx.2
  have hforce : (∑ i, (q i / ‖x-a i‖^3) • (x-a i)) = 0 := by
    simpa only [neg_div, neg_smul, Finset.sum_neg_distrib, neg_eq_zero] using hgrad
  obtain ⟨C, hC, l, hl, hlx, hlq⟩ := planar_barycentric_force ha hq hr x hforce
  refine ⟨?_, C, hC, l, hl, hlx, hlq⟩
  have hp := affineCombination_mem_affineSpan hl a
  simpa [Finset.affineCombination_eq_linear_combination _ _ _ hl, hlx] using hp

theorem neutral_dipole_nonzero {a : Fin 3 → Space} (ha : AffineIndependent ℝ a)
    {q : Fin 3 → ℝ} (hq : q 0 ≠ 0) (hQ : ∑ i, q i = 0) :
    ∑ i, q i • a i ≠ 0 := by
  intro hp
  exact hq (ha.eq_zero_of_sum_eq_zero hQ hp 0 (Finset.mem_univ _))

private def D (s : ℝ) : ℝ := 1 + s^2

private lemma D_pos (s : ℝ) : 0 < D s := by
  unfold D
  positivity

private lemma dD (s : ℝ) : HasDerivAt D (2*s) s := by
  convert ((hasDerivAt_id s).pow 2).const_add 1 using 1
  · rfl
  · norm_num

private lemma dPow (p s : ℝ) :
    HasDerivAt (fun x => D x ^ p) (p * D s ^ (p-1) * (2*s)) s :=
  (Real.hasDerivAt_rpow_const (Or.inl (D_pos s).ne')).comp s (dD s)

private lemma shiftPow (s p : ℝ) : D s ^ p = D s ^ (p-1) * D s := by
  rw [Real.rpow_sub_one (D_pos s).ne']
  field_simp [(D_pos s).ne']

def perpendicular (s : ℝ) : ℝ := (2-s^2) * D s ^ (-1/4 : ℝ)
def traceOnLine (s : ℝ) : ℝ := D s ^ (3/4 : ℝ)
def slope (A B s : ℝ) : ℝ := (A*s+B) * D s ^ (-1/4 : ℝ)

private lemma dPerpendicular (s : ℝ) :
    HasDerivAt perpendicular ((-3/2*s*(s^2+2)) * D s ^ (-5/4 : ℝ)) s := by
  have h := (((hasDerivAt_id s).pow 2).const_sub 2).mul (dPow (-1/4) s)
  convert h using 1
  · rfl
  · norm_num
    rw [shiftPow s (-(1/4))]
    norm_num [D]
    ring

private lemma dPerpendicular' (s : ℝ) :
    HasDerivAt (fun x => (-3/2*x*(x^2+2)) * D x ^ (-5/4 : ℝ))
      ((-3/4*(4+s^4)) * D s ^ (-9/4 : ℝ)) s := by
  have h₀ := (((hasDerivAt_id s).const_mul (-3/2)).mul
    (((hasDerivAt_id s).pow 2).add_const 2))
  have h := h₀.mul (dPow (-5/4) s)
  convert h using 1
  · rfl
  · norm_num
    rw [shiftPow s (-(5/4))]
    norm_num [D]
    ring

theorem perpendicular_strictConcave : StrictConcaveOn ℝ univ perpendicular := by
  apply strictConcaveOn_univ_of_deriv2_neg
  · exact continuous_iff_continuousAt.mpr fun x => (dPerpendicular x).continuousAt
  · have h : deriv perpendicular = fun x => (-3/2*x*(x^2+2)) * D x ^ (-5/4 : ℝ) :=
      funext fun x => (dPerpendicular x).deriv
    intro x
    change deriv (deriv perpendicular) x < 0
    rw [h, (dPerpendicular' x).deriv]
    have := Real.rpow_pos_of_pos (D_pos x) (-9/4 : ℝ)
    have : 0 ≤ x^4 := by positivity
    exact mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos (D_pos x) _)

private lemma dTrace (s : ℝ) :
    HasDerivAt traceOnLine ((3/2*s) * D s ^ (-1/4 : ℝ)) s := by
  convert dPow (3/4) s using 1
  · rfl
  · norm_num
    ring

private lemma dTrace' (s : ℝ) :
    HasDerivAt (fun x => (3/2*x) * D x ^ (-1/4 : ℝ))
      ((3/4*(2+s^2)) * D s ^ (-5/4 : ℝ)) s := by
  have h := ((hasDerivAt_id s).const_mul (3/2)).mul (dPow (-1/4) s)
  convert h using 1
  · rfl
  · norm_num
    rw [shiftPow s (-(1/4))]
    norm_num [D]
    ring

theorem trace_strictConvex : StrictConvexOn ℝ univ traceOnLine := by
  apply strictConvexOn_univ_of_deriv2_pos
  · exact continuous_iff_continuousAt.mpr fun x => (dTrace x).continuousAt
  · have h : deriv traceOnLine = fun x => (3/2*x) * D x ^ (-1/4 : ℝ) :=
      funext fun x => (dTrace x).deriv
    intro x
    change 0 < deriv (deriv traceOnLine) x
    rw [h, (dTrace' x).deriv]
    exact mul_pos (by positivity) (Real.rpow_pos_of_pos (D_pos x) _)

private lemma dSlope (A B s : ℝ) :
    HasDerivAt (slope A B) ((A*(2+s^2)-B*s)/2 * D s ^ (-5/4 : ℝ)) s := by
  have h := (((hasDerivAt_id s).const_mul A).add_const B).mul (dPow (-1/4) s)
  convert h using 1
  · rfl
  · norm_num
    rw [shiftPow s (-(1/4))]
    norm_num [D]
    ring

theorem slope_strictMono {A B : ℝ} (hA : 0 < A) (hB : B^2 < 8*A^2) :
    StrictMono (slope A B) := by
  apply strictMono_of_hasDerivAt_pos (dSlope A B)
  intro s
  have hs : 0 < A * (2+s^2) - B*s := by
    by_contra! h
    have hm := mul_nonpos_of_nonneg_of_nonpos hA.le h
    nlinarith [sq_nonneg (2*A*s-B)]
  exact mul_pos (by linarith) (Real.rpow_pos_of_pos (D_pos s) _)

/-- Directional Hessian of the unit-height force at coordinate s, for a possibly
unnormalized direction (ex, ey). -/
def directional (ex ey s : ℝ) : ℝ :=
  (3*(ex*s+ey)^2-(ex^2+ey^2)*D s) * D s ^ (-1/4 : ℝ)

private lemma vertical_direction (s : ℝ) : directional 0 1 s = perpendicular s := by
  unfold directional perpendicular D
  ring

theorem neutral_hessian_signs {h x y w : ℝ} (hxy : x ≠ y)
    (hw : 0 < w) (hw' : w < 1) (hh : h = w*x+(1-w)*y) :
    w*directional 0 1 x+(1-w)*directional 0 1 y-directional 0 1 h < 0 ∧
      0 < w*traceOnLine x+(1-w)*traceOnLine y-traceOnLine h := by
  have hw₁ : 0 < 1-w := by linarith
  have hw_sum : w+(1-w) = 1 := by ring
  have hneg := perpendicular_strictConcave.2 (mem_univ x) (mem_univ y) hxy hw hw₁ hw_sum
  have hpos := trace_strictConvex.2 (mem_univ x) (mem_univ y) hxy hw hw₁ hw_sum
  simp only [smul_eq_mul, ← hh] at hneg hpos
  simpa only [vertical_direction, sub_neg, sub_pos] using And.intro hneg hpos

private lemma support_direction (h s : ℝ) :
    directional (h-Real.sqrt 2) (1+Real.sqrt 2*h) s =
    3*(h-s) * slope (2*Real.sqrt 2*h-1) (h+2*Real.sqrt 2) s := by
  have hsqrt : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  unfold directional slope
  rw [← mul_assoc]
  congr 1
  unfold D
  ring_nf
  rw [hsqrt]
  ring

theorem support_cancels {A B h x y w : ℝ}
    (hA : 0 < A) (hB : B^2 < 8*A^2) (hw : 0 < w) (hw' : w < 1)
    (hxy : x ≠ y) (hh : h = w*x+(1-w)*y) :
    w*((h-x)*slope A B x)+(1-w)*((h-y)*slope A B y) < 0 := by
  have hm := slope_strictMono hA hB
  have one_sub_pos : 0 < 1-w := by linarith
  have hx : x ≠ h := by
    intro hx
    have heq : (1-w)*(y-x) = h-x := by rw [hh]; ring
    rw [← hx, sub_self] at heq
    exact mul_ne_zero one_sub_pos.ne' (sub_ne_zero.mpr hxy.symm) heq
  have hy : y ≠ h := by
    intro hy
    have heq : w*(x-y) = h-y := by rw [hh]; ring
    rw [← hy, sub_self] at heq
    exact mul_ne_zero hw.ne' (sub_ne_zero.mpr hxy) heq
  have bound (s : ℝ) (hs : s ≠ h) : (h-s)*slope A B s < (h-s)*slope A B h := by
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · exact mul_lt_mul_of_pos_left (hm hlt) (sub_pos.mpr hlt)
    · exact mul_lt_mul_of_neg_left (hm hgt) (sub_neg.mpr hgt)
  have hsum := add_lt_add (mul_lt_mul_of_pos_left (bound x hx) hw)
    (mul_lt_mul_of_pos_left (bound y hy) one_sub_pos)
  have hzero : w*((h-x)*slope A B h)+(1-w)*((h-y)*slope A B h) = 0 := by
    calc
      _ = (h-(w*x+(1-w)*y))*slope A B h := by ring
      _ = 0 := by rw [← hh, sub_self, zero_mul]
  exact hzero ▸ hsum

/-- The scalar force-line result used in the strict edge-disc argument.
u is the factor on the single negative charge term after normalization. -/
private theorem negative_direction_nonnegative_center {h x y w u : ℝ}
    (h₀ : 0 ≤ h) (hxy : x ≠ y) (hw : 0 < w) (hw' : w < 1) (hu : 1 ≤ u)
    (hh : h = w*x+(1-w)*y) :
    ∃ ex ey : ℝ,
      w*directional ex ey x+(1-w)*directional ex ey y-u*directional ex ey h < 0 := by
  have hrt : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt_pos : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hrt_ge : 1 ≤ Real.sqrt (2 : ℝ) := by nlinarith
  by_cases hc : h ≤ Real.sqrt 2
  · refine ⟨0, 1, ?_⟩
    simp only [vertical_direction]
    have hj := perpendicular_strictConcave.2
      (mem_univ x) (mem_univ y) hxy hw (show 0 < 1-w by linarith)
      (show w+(1-w)=1 by ring)
    simp only [smul_eq_mul, ← hh] at hj
    have hF : 0 ≤ perpendicular h := by
      unfold perpendicular
      exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (D_pos h).le _)
    linarith [mul_le_mul_of_nonneg_right hu hF]
  · have hgt := lt_of_not_ge hc
    let A := 2*Real.sqrt 2*h-1
    let B := h+2*Real.sqrt 2
    have hA : 0 < A := by dsimp [A]; nlinarith [mul_pos hrt_pos (sub_pos.2 hgt)]
    have hB : 0 < B := by dsimp [B]; positivity
    have hBA : B < Real.sqrt 2*A := by dsimp [A, B]; nlinarith [show (Real.sqrt 2)^2*h = 2*h by rw [hrt]]
    have hB₂ : B^2 < 8*A^2 := by
      have h₂ := mul_pos (sub_pos.mpr hBA) (add_pos (mul_pos hrt_pos hA) hB)
      nlinarith [mul_pos (show (0 : ℝ) < 6 by norm_num) (sq_pos_of_pos hA),
        show (Real.sqrt 2)^2*A^2 = 2*A^2 by rw [hrt]]
    refine ⟨h-Real.sqrt 2, 1+Real.sqrt 2*h, ?_⟩
    simp only [support_direction, sub_self, mul_zero, zero_mul, sub_zero]
    change w*(3*(h-x)*slope A B x)+(1-w)*(3*(h-y)*slope A B y) < 0
    linarith [support_cancels hA hB₂ hw hw' hxy hh]

private theorem directional_reflection (ex ey s : ℝ) :
    directional (-ex) ey s = directional ex ey (-s) := by
  unfold directional D
  rw [neg_sq, neg_sq]
  ring

theorem negative_direction_on_force_line {h x y w u : ℝ}
    (hxy : x ≠ y) (hw : 0 < w) (hw' : w < 1) (hu : 1 ≤ u)
    (hh : h = w*x+(1-w)*y) :
    ∃ ex ey : ℝ,
      w*directional ex ey x+(1-w)*directional ex ey y-u*directional ex ey h < 0 := by
  by_cases h₀ : 0 ≤ h
  · exact negative_direction_nonnegative_center h₀ hxy hw hw' hu hh
  · have hn : 0 ≤ -h := by linarith
    have hxy' : -x ≠ -y := fun he => hxy (neg_injective he)
    have hh' : -h = w*(-x)+(1-w)*(-y) := by rw [hh]; ring
    obtain ⟨ex, ey, he⟩ := negative_direction_nonnegative_center hn hxy' hw hw' hu hh'
    exact ⟨-ex, ey, by simpa only [directional_reflection] using he⟩

theorem edge_threshold_sign {J m₂ product : ℝ} (hp : product < 0) :
    9*J*m₂ ≤ 8*product ↔ (8:ℝ)/9 ≤ J*m₂/product := by
  rw [le_div_iff_of_neg hp]
  constructor <;> intro h <;> linarith

end
end Maxwell

#print axioms Maxwell.planar_barycentric_force
#print axioms Maxwell.heron_wedge
#print axioms Maxwell.perpendicular_strictConcave
#print axioms Maxwell.trace_strictConvex
#print axioms Maxwell.slope_strictMono
#print axioms Maxwell.negative_direction_on_force_line
#print axioms Maxwell.equilibrium_planar_and_barycentric
#print axioms Maxwell.neutral_dipole_nonzero
#print axioms Maxwell.neutral_hessian_signs
#print axioms Maxwell.edge_threshold_sign
