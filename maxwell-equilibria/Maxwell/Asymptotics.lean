import Maxwell.Physical
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set Filter InnerProductSpace
open scoped BigOperators Gradient RealInnerProductSpace Topology

namespace Maxwell

noncomputable section

/-- The leading planar dipole vector has a direction-independent lower
bound on its norm. -/
theorem dipole_leading_norm_sq (p u : Space) (hu : ‖u‖ = 1) :
    ‖p-(3*⟪u,p⟫) • u‖^2 = ‖p‖^2+3*⟪u,p⟫^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm p u, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
  ring

/-- A punctured neighborhood of a nonzero source has no equilibria.
The regularized gradient multiplies by the cube of the distance to the
site and has invertible derivative at the site. -/
theorem no_equilibria_near_site {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    (ha : Function.Injective a) (i : Fin 3) (hq : q i ≠ 0) :
    ∀ᶠ x in 𝓝[≠] (a i), ¬Equilibrium q a x := by
  let others : Space → Space := fun x =>
    ∑ j ∈ Finset.univ.erase i, (-q j/‖x-a j‖^3) • (x-a j)
  let g : Space → Space := fun x => (-q i) • (x-a i) + ‖x-a i‖^3 • others x
  have ho : DifferentiableAt ℝ others (a i) := by
    apply DifferentiableAt.fun_sum
    intro j hj
    exact (sourceGradient_derivative (q j) (fun h =>
      (Finset.mem_erase.mp hj).1 (ha h).symm)).differentiableAt
  have hsub : HasFDerivAt (fun x : Space => x-a i) (ContinuousLinearMap.id ℝ Space) (a i) :=
    (hasFDerivAt_id (a i)).sub_const (a i)
  have hpow : HasFDerivAt (fun x : Space => ‖x-a i‖^3) (0 : Space →L[ℝ] ℝ) (a i) := by
    have H := (hasFDerivAt_norm_rpow (a i-a i) (p := (3:ℝ)) (by norm_num)).comp (f := fun y : Space => y-a i)
      (a i) hsub
    convert H using 1
    · funext y
      exact (Real.rpow_natCast ‖y-a i‖ 3).symm
    · simp
  have hg : HasFDerivAt g ((-q i) • ContinuousLinearMap.id ℝ Space) (a i) := by
    have h := (hsub.const_smul (-q i)).add (hpow.smul ho.hasFDerivAt)
    convert h using 1
    ext y
    simp [smul_apply, neg_smul]
  let L : Space →L[ℝ] Space := (-q i) • ContinuousLinearMap.id ℝ Space
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro z hz
    have h : (-q i) • z = 0 := hz
    exact (smul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hq)
  obtain ⟨K,hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hi
    L.range.closed_of_finiteDimensional
  have hlocal := hg.eventually_ne (c := (0:Space)) ⟨K,hK⟩
  refine hlocal.mono fun y hy he => hy ?_
  have hfield := (potential_gradient q a y he.1).gradient.symm.trans he.2
  let force : Fin 3 → Space := fun j => (-q j/‖y-a j‖^3) • (y-a j)
  change ∑ j, force j = 0 at hfield
  rw [← Finset.sum_erase_add _ force (Finset.mem_univ i)] at hfield
  change others y + force i = 0 at hfield
  have hri : ‖y-a i‖ ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => he.1 ⟨i,h.symm⟩)
  have hcancel : ‖y-a i‖^3 • force i = (-q i) • (y-a i) := by
    change ‖y-a i‖^3 • ((-q i/‖y-a i‖^3) • (y-a i)) = _
    rw [smul_smul]
    congr 1
    field_simp
  change (-q i) • (y-a i) + ‖y-a i‖^3 • others y = 0
  rw [← hcancel, ← smul_add, add_comm (force i), hfield, smul_zero]

end
end Maxwell

#print axioms Maxwell.dipole_leading_norm_sq
#print axioms Maxwell.no_equilibria_near_site
