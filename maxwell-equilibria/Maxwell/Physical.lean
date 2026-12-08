import Maxwell
import Mathlib.Analysis.InnerProductSpace.Orthogonal

open Set Filter InnerProductSpace
open scoped BigOperators Gradient RealInnerProductSpace Topology

namespace Maxwell

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Hessian operator of a single point charge, expressed in its displacement. -/
def sourceHessian (q : ℝ) (z : E) : E →L[ℝ] E :=
  (3*q/‖z‖^5) • (innerSL ℝ z).smulRight z - (q/‖z‖^3) • ContinuousLinearMap.id ℝ E

theorem sourceHessian_apply (q : ℝ) (z v : E) :
    sourceHessian q z v =
      (3*q/‖z‖^5*⟪z,v⟫) • z - (q/‖z‖^3) • v := by
  simp [sourceHessian, smul_smul]

theorem sourceGradient_derivative (q : ℝ) {a x : E} (hx : x ≠ a) :
    HasFDerivAt (fun y : E => (-q/‖y-a‖^3) • (y-a)) (sourceHessian q (x-a)) x := by
  have hn : ‖x-a‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hdist := (norm_sub_derivative hx).pow 3
  have hcoeff := ((hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt x hdist).const_mul (-q)
  have h := hcoeff.smul ((hasFDerivAt_id x).sub_const a)
  convert h using 1
  · funext y
    simp [div_eq_mul_inv]
  · ext v
    rw [sourceHessian_apply]
    simp only [Function.comp_apply, id_eq]
    set z : E := x-a
    simp [smul_smul, div_eq_mul_inv, add_comm, sub_eq_add_neg, neg_smul, pow_succ]
    congr 1
    congr 1
    field_simp [hn]

/-- Hessian operator of the three-source potential off the sites. -/
def potentialHessian (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x : Space) : Space →L[ℝ] Space :=
  ∑ i, sourceHessian (q i) (x-a i)

theorem gradient_derivative (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x : Space)
    (hx : x ∉ range a) : HasFDerivAt (∇ (potential q a)) (potentialHessian q a x) x := by
  have hOpen : IsOpen (range a)ᶜ := (Set.finite_range a).isClosed.isOpen_compl
  exact (HasFDerivAt.fun_sum
    (fun i (_ : i ∈ Finset.univ) => sourceGradient_derivative (q i)
      (fun h => hx ⟨i, h.symm⟩))).congr_of_eventuallyEq
      ((hOpen.eventually_mem hx).mono fun y hy => (potential_gradient q a y hy).gradient)

theorem hessian_eq_inner (q : Fin 3 → ℝ) (a : Fin 3 → Space) (x v w : Space)
    (hx : x ∉ range a) :
    iteratedFDeriv ℝ 2 (potential q a) x ![v,w] = ⟪potentialHessian q a x v,w⟫ := by
  let L := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.hasFDerivAt.comp x (gradient_derivative q a x hx)
  have h' : HasFDerivAt (fderiv ℝ (potential q a)) (L.comp (potentialHessian q a x)) x := by
    convert h using 1
    funext y
    simp [L, gradient]
  rw [iteratedFDeriv_two_apply, h'.fderiv]
  rfl

theorem sourceHessian_bilinear (q : ℝ) (z v w : E) :
    ⟪sourceHessian q z v,w⟫ =
      (3*q/‖z‖^5)*⟪z,v⟫*⟪z,w⟫-(q/‖z‖^3)*⟪v,w⟫ := by
  rw [sourceHessian_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left]

theorem tangent_displacement {a : Fin 3 → Space} {x : Space}
    (hx : x ∈ affineSpan ℝ (range a)) (i : Fin 3) :
    x-a i ∈ (affineSpan ℝ (range a)).direction :=
  AffineSubspace.vsub_mem_direction hx
    (subset_affineSpan ℝ (range a) ⟨i,rfl⟩)

theorem potentialHessian_tangent (q : Fin 3 → ℝ) {a : Fin 3 → Space} {x v : Space}
    (hx : x ∈ affineSpan ℝ (range a)) (hv : v ∈ (affineSpan ℝ (range a)).direction) :
    potentialHessian q a x v ∈ (affineSpan ℝ (range a)).direction := by
  unfold potentialHessian
  rw [sum_apply]
  exact Submodule.sum_mem _ fun i _ => by
    rw [sourceHessian_apply]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (tangent_displacement hx i))
      (Submodule.smul_mem _ _ hv)

theorem potentialHessian_normal (q : Fin 3 → ℝ) {a : Fin 3 → Space} {x v : Space}
    (hx : x ∈ affineSpan ℝ (range a))
    (hv : v ∈ (affineSpan ℝ (range a)).directionᗮ) :
    potentialHessian q a x v = (-(∑ i, q i/‖x-a i‖^3)) • v := by
  unfold potentialHessian
  rw [sum_apply, neg_smul, Finset.sum_smul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sourceHessian_apply, (Submodule.mem_orthogonal _ _).mp hv _ (tangent_displacement hx i)]
  simp

/-- Force-vector representation of the three-dimensional directional second
derivative. The force vector omits the source strength. -/
theorem sourceHessian_force_quadratic (q : ℝ) {z : E} (hz : z ≠ 0) (e : E) :
    let f := (‖z‖^3)⁻¹ • z
    ⟪sourceHessian q z e,e⟫ =
      q * ((3*⟪f,e⟫^2-‖f‖^2*‖e‖^2)/Real.sqrt ‖f‖) := by
  dsimp only
  let r := ‖z‖
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hf : ‖(r^3)⁻¹ • z‖ = (r^2)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (r^3)⁻¹)]
    change (r^3)⁻¹ * r = (r^2)⁻¹
    field_simp
  have hroot : Real.sqrt ((r^2)⁻¹) = r⁻¹ := by
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  rw [sourceHessian_bilinear, real_inner_smul_left, hf, hroot, real_inner_self_eq_norm_sq]
  change (3*q/r^5)*⟪z,e⟫*⟪z,e⟫ - (q/r^3)*‖e‖^2 =
    q * ((3*((r^3)⁻¹*⟪z,e⟫)^2-((r^2)⁻¹)^2*‖e‖^2)/r⁻¹)
  field_simp

end
end Maxwell

#print axioms Maxwell.sourceGradient_derivative
#print axioms Maxwell.hessian_eq_inner
#print axioms Maxwell.potentialHessian_tangent
#print axioms Maxwell.potentialHessian_normal
#print axioms Maxwell.sourceHessian_force_quadratic
