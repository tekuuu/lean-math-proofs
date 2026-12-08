/-
Adapted from Ian Qvist and the Left to Solve contributors' accepted three-charge Maxwell proof
(PR 48385, d65335e4e534e186550b87b3aa9592082dc5a287).
SPDX-License-Identifier: Apache-2.0
This adaptation uses the original affine chart and site regularization,
then applies the winding balance with exact neutral local signs.
See references/third-party/left-to-solve-Apache-2.0.txt.
-/
import Maxwell.DipoleRemainder
import Maxwell.Topology.Circulation
import Maxwell.Topology.Winding

open Set Filter InnerProductSpace
open scoped BigOperators Topology unitInterval RealInnerProductSpace

namespace Maxwell.NeutralIndex

open Maxwell.Winding Maxwell.Dipole

private abbrev E := Space

noncomputable def planeAxes (a : Fin 3 → E) (ha : AffineIndependent ℝ a) :
    ℂ ≃ₗᵢ[ℝ] (affineSpan ℝ (Set.range a)).direction := by
  let K := (affineSpan ℝ (Set.range a)).direction
  have hr : Module.finrank ℝ K = 2 := by
    exact (congrArg (fun L : Submodule ℝ E => Module.finrank ℝ L)
      (direction_affineSpan ℝ (Set.range a))).trans (ha.finrank_vectorSpan (Fintype.card_fin 3))
  exact Complex.isometryOfOrthonormal ((stdOrthonormalBasis ℝ K).reindex (finCongr hr))

noncomputable def planePoint (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (z : ℂ) : E :=
  (planeAxes a ha z : E) + a 0

theorem range_planePoint (a : Fin 3 → E) (ha : AffineIndependent ℝ a) :
    Set.range (planePoint a ha) = (affineSpan ℝ (Set.range a) : Set E) := by
  let P := affineSpan ℝ (Set.range a)
  have h₀ : a 0 ∈ P := subset_affineSpan ℝ _ (Set.mem_range_self _)
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (planeAxes a ha z).2 h₀
  · intro hx
    let d : P.direction := ⟨x-a 0,P.vsub_mem_direction hx h₀⟩
    refine ⟨(planeAxes a ha).symm d, ?_⟩
    simp [planePoint, d]

theorem planePoint_isometry (a : Fin 3 → E) (ha : AffineIndependent ℝ a) :
    Isometry (planePoint a ha) := by
  apply Isometry.of_dist_eq
  intro z w
  rw [planePoint, planePoint, dist_add_right]
  exact (planeAxes a ha).dist_map z w


noncomputable def siteCoordinate (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (i : Fin 3) : ℂ :=
  (planeAxes a ha).symm ⟨a i-a 0,
    (affineSpan ℝ (Set.range a)).vsub_mem_direction (subset_affineSpan ℝ _ (Set.mem_range_self i))
      (subset_affineSpan ℝ _ (Set.mem_range_self 0))⟩

theorem planePoint_site (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (i : Fin 3) :
    planePoint a ha (siteCoordinate a ha i) = a i := by
  simp [planePoint, siteCoordinate]


theorem plane_force (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a) (z : ℂ) :
    (planeAxes a ha (∑ i, (-q i / ‖z-siteCoordinate a ha i‖^3) • (z-siteCoordinate a ha i)) : E) =
    ∑ i, (-q i / ‖planePoint a ha z-a i‖^3) • (planePoint a ha z-a i) := by
  rw [map_sum]
  simp only [Submodule.coe_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hdiff : (planeAxes a ha (z-siteCoordinate a ha i) : E) = planePoint a ha z-a i := by
    simp [planePoint, siteCoordinate, map_sub]
    abel
  have hd : ‖z-siteCoordinate a ha i‖ = ‖planePoint a ha z-a i‖ := by
    rw [← hdiff]
    exact ((planeAxes a ha).norm_map _).symm
  rw [map_smul, Submodule.coe_smul, hd, hdiff]


theorem plane_equilibrium_iff (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    (z : ℂ) : planePoint a ha z ∈ equilibria q a ↔ z ∉ Set.range (siteCoordinate a ha) ∧
    (∑ i, (-q i / ‖z-siteCoordinate a ha i‖^3) • (z-siteCoordinate a ha i)) = 0 := by
  rw [mem_equilibria_iff, ← plane_force]
  have hs : planePoint a ha z ∈ Set.range a ↔ z ∈ Set.range (siteCoordinate a ha) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(planePoint_isometry a ha).injective ((planePoint_site a ha i).trans hi)⟩
    · rintro ⟨i,rfl⟩
      exact ⟨i,(planePoint_site a ha i).symm⟩
  rw [hs]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply (planeAxes a ha).injective
    apply Subtype.ext
    simpa only [map_zero, Submodule.coe_zero] using h
  · intro h
    rw [h, map_zero, Submodule.coe_zero]

theorem neutral_chart_moment (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    (hq : q 0 ≠ 0) (hQ : ∑ i, q i = 0) : (∑ i, q i • siteCoordinate a ha i) ≠ 0 := by
  intro h
  have he := congrArg (fun z : ℂ => (planeAxes a ha z : E)) h
  simp only [map_sum, map_smul, map_zero, Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero,
    siteCoordinate, LinearIsometryEquiv.apply_symm_apply, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, hQ, zero_smul, sub_zero] at he
  exact neutral_dipole_nonzero ha hq hQ he
noncomputable def regularForce (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (z : ℂ) : ℂ :=
  ∑ i, ((-q i) * ∏ j ∈ Finset.univ.erase i, ‖z-s j‖^3) • (z-s i)

theorem regularForce_continuous (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) :
    Continuous (regularForce q s) := by
  unfold regularForce
  fun_prop

theorem regularForce_smooth_off_sites (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) {z : ℂ}
    (hz : z ∉ range s) : ContDiffAt ℝ 2 (regularForce q s) z := by
  have hnorm (j : Fin 3) : ContDiffAt ℝ 2 (fun w : ℂ => ‖w-s j‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.mpr fun h => hz ⟨j,h.symm⟩)
  unfold regularForce
  apply ContDiffAt.sum
  intro i _
  exact (contDiffAt_const.mul (contDiffAt_prod fun j _ => (hnorm j).pow 3)).smul
    (contDiffAt_id.sub contDiffAt_const)

theorem regularForce_off_sites (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) {z : ℂ}
    (hz : z ∉ range s) :
    regularForce q s z = (∏ j, ‖z-s j‖^3) •
      ∑ i, (-q i / ‖z-s i‖^3) • (z-s i) := by
  rw [regularForce, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i), smul_smul]
  congr 1
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩)
  field_simp [hn]

/-- The positive factor used to extend the gradient across the sites
leaves the pullback of the angular form exactly unchanged off the zeros. -/
theorem regularForce_angular_pullback (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) {z : ℂ}
    (hz : z ∉ range s)
    (hn : (∑ i, (-q i / ‖z-s i‖^3) • (z-s i)) ≠ 0) (v : ℂ) :
    Stokes.pullback Stokes.angularForm (regularForce q s) z v =
      Stokes.pullback Stokes.angularForm
        (fun w => ∑ i, (-q i / ‖w-s i‖^3) • (w-s i)) z v := by
  let f (w : ℂ) : ℂ := ∑ i, (-q i / ‖w-s i‖^3) • (w-s i)
  let k (w : ℂ) : ℝ := ∏ i, ‖w-s i‖^3
  have hs (j : Fin 3) : z-s j ≠ 0 := sub_ne_zero.mpr (fun h => hz ⟨j,h.symm⟩)
  have hd (j : Fin 3) : ContDiffAt ℝ 1 (fun w : ℂ => ‖w-s j‖) z :=
    (contDiffAt_id.sub contDiffAt_const).norm ℝ (hs j)
  have hk : ContDiffAt ℝ 1 k z := contDiffAt_prod fun i _ => (hd i).pow 3
  have hf : ContDiffAt ℝ 1 f z := by
    apply ContDiffAt.sum
    intro i _
    exact (contDiffAt_const.div ((hd i).pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (hs i)))).smul
      (contDiffAt_id.sub contDiffAt_const)
  have hk₀ : k z ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (norm_ne_zero_iff.mpr (hs i)))
  have hopen : ∀ᶠ w in 𝓝 z, w ∉ range s :=
    (finite_range s).isClosed.isOpen_compl.mem_nhds hz
  have he : regularForce q s =ᶠ[𝓝 z] (fun w => k w • f w) :=
    hopen.mono fun _ hw => regularForce_off_sites q s hw
  change Stokes.pullback Stokes.angularForm (regularForce q s) z v =
    Stokes.pullback Stokes.angularForm f z v
  simp only [Stokes.pullback, ContinuousLinearMap.comp_apply]
  rw [he.eq_of_nhds, he.fderiv_eq]
  exact Stokes.angularPullback_real_smul (hf.differentiableAt one_ne_zero)
    (hk.differentiableAt one_ne_zero) hn hk₀ v

theorem regularForce_site (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (i : Fin 3) :
    regularForce q s (s i) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : j = i
  · simp [hj]
  · have he : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    have hh : (∏ k ∈ Finset.univ.erase j, ‖s i - s k‖^3) = 0 :=
      Finset.prod_eq_zero he (by simp)
    simp [hh]

theorem regularForce_zero_iff (q : Fin 3 → ℝ) (a : Fin 3 → EuclideanSpace ℝ (Fin 3))
    (ha : AffineIndependent ℝ a) (z : ℂ) :
    regularForce q (siteCoordinate a ha) z = 0 ↔
      z ∈ range (siteCoordinate a ha) ∨ planePoint a ha z ∈ equilibria q a := by
  by_cases hz : z ∈ range (siteCoordinate a ha)
  · obtain ⟨i,rfl⟩ := hz
    simp [regularForce_site]
  · rw [regularForce_off_sites _ _ hz, plane_equilibrium_iff, or_iff_right hz,
      and_iff_right hz, smul_eq_zero, or_iff_right]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hz ⟨i,h.symm⟩))

private theorem normCube_deriv_zero (b : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (fun z : ℂ => ‖z-b‖^3) 0 b := by
  rw [hasFDerivAt_iff_isLittleO]
  simp only [sub_self, norm_zero, zero_pow (by decide : 3 ≠ 0), sub_zero,
    zero_apply]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have h : ContinuousAt (fun z : ℂ => ‖z-b‖^2) b := by fun_prop
  filter_upwards [h.eventually_lt (g := fun _ => ε) continuousAt_const (by simpa using hε)] with z hz
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
  exact mul_le_mul_of_nonneg_right hz.le (norm_nonneg _)

theorem regularForce_hasFDerivAt_site (q : Fin 3 → ℝ) (s : Fin 3 → ℂ)
    (hs : Function.Injective s) (i : Fin 3) :
    HasFDerivAt (regularForce q s)
      (((-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i - s j‖^3) • ContinuousLinearMap.id ℝ ℂ)
      (s i) := by
  classical
  let f (j : Fin 3) (z : ℂ) := ((-q j) * ∏ k ∈ Finset.univ.erase j, ‖z-s k‖^3) • (z-s j)
  have own : HasFDerivAt (f i)
      (((-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i - s j‖^3) • ContinuousLinearMap.id ℝ ℂ)
      (s i) := by
    have hc : DifferentiableAt ℝ (fun z : ℂ => (-q i) * ∏ j ∈ Finset.univ.erase i,
        ‖z-s j‖^3) (s i) := by
      apply DifferentiableAt.const_mul
      apply HasFDerivAt.differentiableAt
      apply HasFDerivAt.finsetProd
      intro j hj
      exact (((differentiableAt_id.sub_const _).norm ℝ
        (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm))).pow 3).hasFDerivAt
    simpa only [f,id_eq, sub_self, ContinuousLinearMap.smulRight_zero, add_zero] using hc.hasFDerivAt.fun_smul ((hasFDerivAt_id (𝕜 := ℝ) (s i)).sub_const (s i))
  have other (j : Fin 3) (hj : j ≠ i) : HasFDerivAt (𝕜 := ℝ) (f j) 0 (s i) := by
    let B := (Finset.univ.erase j).erase i
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨Ne.symm hj,Finset.mem_univ _⟩
    let g (z : ℂ) := ((-q j) * ∏ k ∈ B, ‖z-s k‖^3) • (z-s j)
    have hg : DifferentiableAt ℝ g (s i) := by
      unfold g
      apply DifferentiableAt.smul (c := fun z : ℂ => (-q j) * ∏ k ∈ B, ‖z-s k‖^3) (f := fun z : ℂ => z-s j) _ (differentiableAt_id.sub_const (s j))
      apply DifferentiableAt.const_mul
      apply HasFDerivAt.differentiableAt
      apply HasFDerivAt.finsetProd
      intro k hk
      exact (((differentiableAt_id.sub_const _).norm ℝ
        (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hk).symm))).pow 3).hasFDerivAt
    have he : f j = fun z => ‖z-s i‖^3 • g z := by
      funext z
      simp only [f,g,B]
      rw [← Finset.prod_erase_mul _ _ hi, smul_smul]
      congr 1
      ring
    rw [he]
    simpa only [sub_self,norm_zero,zero_pow (by decide : 3 ≠ 0),zero_smul,ContinuousLinearMap.zero_smulRight,add_zero,zero_add] using (normCube_deriv_zero (s i)).fun_smul hg.hasFDerivAt
  have h := own.add (HasFDerivAt.fun_sum (u := Finset.univ.erase i)
    (fun j hj => other j (Finset.ne_of_mem_erase hj)))
  have he : regularForce q s = (f i + fun z => ∑ j ∈ Finset.univ.erase i, f j z) := by
    funext z
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [he]
  simpa only [Finset.sum_const_zero,add_zero] using h

private theorem unit_direction_smul (v : ℂ) (d : ℝ) (hd : 0 < d) :
    (d • v) / (↑‖d • v‖ : ℂ) = v / ↑‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hd, Complex.ofReal_mul, Complex.real_smul]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hd.ne')

private theorem regular_site_mode (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (hs : Function.Injective s)
    (i : Fin 3) (hq : q i ≠ 0) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧ ∀ᶠ w in 𝓝 (s i),
      ‖regularForce q s w - c*signedCoord true (w-s i)‖ ≤ d*‖w-s i‖ := by
  let k := (-q i) * ∏ j ∈ Finset.univ.erase i, ‖s i-s j‖^3
  have hk : k ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hq) (Finset.prod_ne_zero_iff.mpr fun j hj =>
    pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs.ne (Finset.ne_of_mem_erase hj).symm))))
  have he : k^2 = ((k • ContinuousLinearMap.id ℝ ℂ) 1).re * ((k • ContinuousLinearMap.id ℝ ℂ) Complex.I).im -
      ((k • ContinuousLinearMap.id ℝ ℂ) 1).im * ((k • ContinuousLinearMap.id ℝ ℂ) Complex.I).re := by
    simp [pow_two]
  simpa only [decide_eq_true (sq_pos_of_ne_zero hk)] using derivative_dominates_mode _
    (regularForce_hasFDerivAt_site q s hs i) (regularForce_site q s i) _ he (pow_ne_zero _ hk)

/-- The positive local winding at a site for the continuously regularized field. -/
theorem site_index_one (q : Fin 3 → ℝ) (s : Fin 3 → ℂ) (hs : Function.Injective s)
    (i : Fin 3) (hq : q i ≠ 0) :
    let F : C(ℂ,ℂ) := ⟨regularForce q s,regularForce_continuous q s⟩
    ∃ ε > (0:ℝ), ∀ r ∈ Ioo 0 ε,
      loopAngle (F.comp (ContinuousMap.const unitInterval (s i) + modelLoop (r:ℂ) 1)) =
        2*Real.pi := by
  intro F
  obtain ⟨c,d,hc,hd,hm⟩ := regular_site_mode q s hs i hq
  simpa using local_index_of_dominant_mode F (s i) true hc hd hm

/-- A symmetric two by two form with both signs has strictly negative determinant. -/
private theorem neg_det_of_indefinite {A B C : ℝ}
    (hneg : ∃ x y, A*x^2+2*B*x*y+C*y^2 < 0)
    (hpos : ∃ x y, 0 < A*x^2+2*B*x*y+C*y^2) : A*C-B^2 < 0 := by
  obtain ⟨x,y,hx⟩ := hneg
  obtain ⟨u,v,hu⟩ := hpos
  by_contra! h
  rcases lt_trichotomy A 0 with hA | hA | hA
  · have hh : A*(A*u^2+2*B*u*v+C*v^2) < 0 := mul_neg_of_neg_of_pos hA hu
    have he : A*(A*u^2+2*B*u*v+C*v^2) = (A*u+B*v)^2+(A*C-B^2)*v^2 := by ring
    exact (not_lt_of_ge (add_nonneg (sq_nonneg _) (mul_nonneg h (sq_nonneg _)))) (he ▸ hh)
  · subst A
    have hB : B = 0 := by nlinarith [sq_nonneg B]
    subst B
    simp only [zero_mul, mul_zero, zero_add] at hx hu
    rcases le_or_gt C 0 with hC | hC
    · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hC (sq_nonneg _))) hu
    · exact (not_lt_of_ge (mul_nonneg hC.le (sq_nonneg _))) hx
  · have hh : A*(A*x^2+2*B*x*y+C*y^2) < 0 := mul_neg_of_pos_of_neg hA hx
    have he : A*(A*x^2+2*B*x*y+C*y^2) = (A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
    exact (not_lt_of_ge (add_nonneg (sq_nonneg _) (mul_nonneg h (sq_nonneg _)))) (he ▸ hh)

private theorem chart_linearization (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    {z : ℂ} (hz : planePoint a ha z ∈ equilibria q a)
    (hsaddle : HessianSaddleWithin (potential q a) (planePoint a ha z)
      (affineSpan ℝ (range a)).direction) :
    ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun w => ∑ i, (-q i / ‖w-siteCoordinate a ha i‖^3) • (w-siteCoordinate a ha i)) L z ∧
      (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re < 0 := by
  let s := siteCoordinate a ha
  let x := planePoint a ha z
  let T := planeAxes a ha
  let L := ∑ i, sourceHessian (q i) (z-s i)
  have hsrc := ((plane_equilibrium_iff q a ha z).mp hz).1
  refine ⟨L, HasFDerivAt.fun_sum (fun i _ => sourceGradient_derivative (q i)
      (fun e => hsrc ⟨i,e.symm⟩)),?_⟩
  have hT (u v : ℂ) : ⟪(T u : E),(T v : E)⟫_ℝ = ⟪u,v⟫_ℝ := T.inner_map_map u v
  have hx (i : Fin 3) : planePoint a ha z-a i = (T (z-s i) : E) := by
    simp [planePoint,T,s,siteCoordinate,map_sub]
    abel
  have hbil (u v : ℂ) :
      iteratedFDeriv ℝ 2 (potential q a) x ![(T u : E),(T v : E)] = ⟪L u,v⟫_ℝ := by
    rw [hessian_eq_inner _ _ _ _ _ hz.1]
    simp only [L,potentialHessian,sum_apply,sum_inner,hx, sourceHessian_bilinear,hT,
      show ∀ w : ℂ, ‖(T w : E)‖ = ‖w‖ from T.norm_map]
  have hs (u v : ℂ) : ⟪L u,v⟫_ℝ = ⟪L v,u⟫_ℝ := by
    simp only [L,sum_apply,sum_inner,sourceHessian_bilinear,real_inner_comm u v]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hsym : (L 1).im = (L Complex.I).re := by simpa [Complex.inner] using hs 1 Complex.I
  have hrep (w : ℂ) : w = w.re • (1:ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  have hform (w : ℂ) :
      ⟪L w,w⟫_ℝ = (L 1).re*w.re^2+2*(L 1).im*w.re*w.im+(L Complex.I).im*w.im^2 := by
    conv_lhs => rw [hrep w, map_add,map_smul,map_smul]
    simp [Complex.inner, ← hsym]
    ring
  obtain ⟨⟨u,hu,hun⟩,⟨v,hv,hvp⟩⟩ := hsaddle
  let u' : ℂ := T.symm ⟨u,hu⟩
  let v' : ℂ := T.symm ⟨v,hv⟩
  have hU : (T u' : E) = u := by simp [u']
  have hV : (T v' : E) = v := by simp [v']
  rw [← hU,hbil,hform] at hun
  rw [← hV,hbil,hform] at hvp
  rw [← hsym, ← pow_two]
  exact neg_det_of_indefinite ⟨u'.re,u'.im,hun⟩ ⟨v'.re,v'.im,hvp⟩

private theorem regular_equilibrium_mode (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : AffineIndependent ℝ a) {z : ℂ} (hz : planePoint a ha z ∈ equilibria q a)
    (hsaddle : HessianSaddleWithin (potential q a) (planePoint a ha z)
      (affineSpan ℝ (range a)).direction) :
    ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖regularForce q (siteCoordinate a ha) w - c*signedCoord false (w-z)‖ ≤ d*‖w-z‖ := by
  let s := siteCoordinate a ha
  let f (w : ℂ) := ∑ i, (-q i / ‖w-s i‖^3) • (w-s i)
  obtain ⟨hsrc,hzero⟩ := (plane_equilibrium_iff q a ha z).mp hz
  obtain ⟨L,hL,hD⟩ := chart_linearization q a ha hz hsaddle
  let D := (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re
  let κ (w : ℂ) := ∏ i, ‖w-s i‖^3
  have hs (i : Fin 3) : z ≠ s i := fun e => hsrc ⟨i,e.symm⟩
  have hk : 0 < κ z := Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hs i))) _
  have hκ : DifferentiableAt ℝ κ z := by
    apply HasFDerivAt.differentiableAt
    apply HasFDerivAt.finsetProd
    intro i _
    exact (((differentiableAt_id.sub_const _).norm ℝ (sub_ne_zero.mpr (hs i))).pow 3).hasFDerivAt
  have hder : HasFDerivAt (regularForce q s) (κ z • L) z := by
    have hprod := hκ.hasFDerivAt.smul hL
    simp only [hzero,ContinuousLinearMap.smulRight_zero,add_zero] at hprod
    apply hprod.congr_of_eventuallyEq
    filter_upwards [(Set.finite_range s).isClosed.isOpen_compl.mem_nhds hsrc] with w hw
    exact regularForce_off_sites _ _ hw
  have he : κ z ^2 * D = ((κ z • L) 1).re * ((κ z • L) Complex.I).im -
      ((κ z • L) 1).im * ((κ z • L) Complex.I).re := by
    simp [D,Complex.mul_re,Complex.mul_im]
    ring
  have hn : κ z^2 * D < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hk) hD
  simpa only [decide_eq_false (not_lt_of_gt hn)] using
    derivative_dominates_mode _ hder ((regularForce_zero_iff q a ha z).mpr (Or.inr hz))
      _ he hn.ne

/-- The negative local winding at a physical saddle for the regularized field. -/
theorem saddle_index_neg_one (q : Fin 3 → ℝ) (a : Fin 3 → E) (ha : AffineIndependent ℝ a)
    {z : ℂ} (hz : Equilibrium q a (planePoint a ha z))
    (hs : HessianSaddleWithin (potential q a) (planePoint a ha z)
      (affineSpan ℝ (range a)).direction) :
    let F : C(ℂ,ℂ) := ⟨regularForce q (siteCoordinate a ha),regularForce_continuous q _⟩
    ∃ ε > (0:ℝ), ∀ r ∈ Ioo 0 ε,
      loopAngle (F.comp (ContinuousMap.const unitInterval z + modelLoop (r:ℂ) 1)) =
        -(2*Real.pi) := by
  intro F
  obtain ⟨c,d,hc,hd,hm⟩ := regular_equilibrium_mode q a ha hz hs
  simpa using local_index_of_dominant_mode F z false hc hd hm

private theorem unit_mode_dominance (q : Fin 3 → ℝ) (s : Fin 3 → ℂ)
    (hQ : ∑ i, q i = 0) (hp : (∑ i, q i • s i) ≠ 0) :
    let p := ∑ i, q i • s i
    let c := -3 * starRingEnd ℂ p / 2
    c ≠ 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 < t → ∀ u : Circle,
      ‖(t⁻¹^3) • (∑ i, (-q i / ‖(t⁻¹ • (u:ℂ))-s i‖^3) • ((t⁻¹ • (u:ℂ))-s i)) -
        c*(u:ℂ)^2‖ < ‖c‖ := by
  intro p c
  have hpn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hgap : ‖-p/2‖+‖p‖/2 < ‖c‖ := by
    norm_num [c,norm_div,norm_mul,norm_neg,RCLike.norm_conj]
    linarith
  refine ⟨norm_pos_iff.mp ((add_nonneg (norm_nonneg _) (by positivity)).trans_lt hgap),?_⟩
  filter_upwards [uniform_dipole_after_expansion q s hQ (‖p‖/2) (by positivity)] with t ht ht0 u
  have hnear := ht ht0 (u:ℂ) (Circle.norm_coe _)
  rw [complex_dipole] at hnear
  have ht' := norm_add_le
    ((t⁻¹^3) • (∑ i, (-q i / ‖(t⁻¹ • (u:ℂ))-s i‖^3) • ((t⁻¹ • (u:ℂ))-s i)) -
      (-p/2+c*(u:ℂ)^2)) (-p/2)
  rw [show (t⁻¹^3) • (∑ i, (-q i / ‖(t⁻¹ • (u:ℂ))-s i‖^3) • ((t⁻¹ • (u:ℂ))-s i)) -
      (-p/2+c*(u:ℂ)^2)+(-p/2) =
    (t⁻¹^3) • (∑ i, (-q i / ‖(t⁻¹ • (u:ℂ))-s i‖^3) • ((t⁻¹ • (u:ℂ))-s i)) -
      c*(u:ℂ)^2 by abel] at ht'
  linarith only [hnear,ht',hgap]

theorem outer_index_two (q : Fin 3 → ℝ) (s : Fin 3 → ℂ)
    (hQ : ∑ i, q i = 0) (hp : (∑ i, q i • s i) ≠ 0) :
    let F : C(ℂ,ℂ) := ⟨regularForce q s, regularForce_continuous q s⟩
    ∀ᶠ r : ℝ in atTop, loopAngle (F.comp (modelLoop (r:ℂ) 1)) = 2*(2*Real.pi) := by
  intro F
  let p := ∑ i, q i • s i
  let c := -3 * starRingEnd ℂ p / 2
  obtain ⟨hc,hh⟩ := unit_mode_dominance q s hQ hp
  filter_upwards [tendsto_inv_atTop_zero.eventually hh, eventually_gt_atTop (∑ i, ‖s i‖)] with r hr hR
  have hr0 : 0 < r := (Finset.sum_nonneg fun i _ => norm_nonneg (s i)).trans_lt hR
  let d := r^3
  have hd : 0 < d := pow_pos hr0 3
  have hm := hr (inv_pos.mpr hr0)
  let k : ℤ := 2
  let γ := modelLoop (r:ℂ) 1
  let u (t : unitInterval) := Circle.exp (2*Real.pi*(t:ℝ))
  have hγ (t : unitInterval) : γ t = r • (u t:ℂ) := by
    change (r:ℂ) * ↑(Circle.exp ((1:ℤ)*(2*Real.pi)*(t:ℝ))) = (r:ℂ)* ↑(u t)
    simp [u]
  have hs (t : unitInterval) (i : Fin 3) : γ t ≠ s i := by
    have hnorm : ‖γ t‖ = r := by rw [hγ,norm_smul,Real.norm_eq_abs,abs_of_pos hr0,Circle.norm_coe,mul_one]
    intro he
    rw [he] at hnorm
    have h := Finset.single_le_sum (f := fun i => ‖s i‖) (fun i _ => norm_nonneg (s i)) (Finset.mem_univ i)
    linarith
  let f (z : ℂ) := ∑ i, (-q i / ‖z-s i‖^3) • (z-s i)
  let g : C(unitInterval,ℂ) := ⟨fun t => d • f (γ t),by
    apply continuous_const.fun_smul
    apply continuous_finsetSum
    intro i _
    fun_prop (disch := exact fun t => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs t i))))⟩
  have hmode (t : unitInterval) : modelLoop c k t = c*(u t:ℂ)^k := by
    change c*↑(Circle.exp ((k:ℝ)*(2*Real.pi)*(t:ℝ))) = c*(u t:ℂ)^k
    rw [mul_assoc,Circle.exp_intCast_mul,Circle.coe_zpow]
  have hsmall (t : unitInterval) : ‖g t-modelLoop c k t‖ < ‖modelLoop c k t‖ := by
    change ‖d • f (γ t)-_‖ < _
    rw [hmode,hγ,norm_mul,norm_zpow,Circle.norm_coe,one_zpow,mul_one]
    simpa only [inv_inv, d, k, zpow_ofNat] using hm (u t)
  have hg (t : unitInterval) : g t ≠ 0 := by
    intro he
    have hh := hsmall t
    simp [he] at hh
  have hv (t : unitInterval) : f (γ t) ≠ 0 := fun he => hg t (by change d • f (γ t) = 0; rw [he,smul_zero])
  let κ (t : unitInterval) := ∏ i, ‖γ t-s i‖^3
  have hκ (t : unitInterval) : 0 < κ t := Finset.prod_pos fun i _ =>
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hs t i))) _
  have hF (t : unitInterval) : F.comp γ t = κ t • f (γ t) :=
    regularForce_off_sites _ _ (by rintro ⟨i,hi⟩; exact hs t i hi.symm)
  have hn (t : unitInterval) : F.comp γ t ≠ 0 := by rw [hF]; exact smul_ne_zero (hκ t).ne' (hv t)
  have he : direction (F.comp γ) hn = direction g hg := by
    ext t : 2
    change F.comp γ t / ↑‖F.comp γ t‖ = (d • f (γ t)) / ↑‖d • f (γ t)‖
    rw [hF,unit_direction_smul _ _ (hκ t),unit_direction_smul _ _ hd]
  change loopAngle (F.comp γ) = 2*(2*Real.pi)
  rw [loopAngle,dite_eq_left hn,he,angleChange_of_dominant_mode g
    (by change d • f (γ 0) = d • f (γ 1); rw [show γ 0 = γ 1 from modelLoop_closed _ _]) hc k hg hsmall]
  norm_num [k]
/-- The exact neutral count, using finiteness and the two signs at each
physical equilibrium. Neither existence nor a bound on the count is a hypothesis. -/
theorem existsUnique_of_local_classification (q : Fin 3 → ℝ) (a : Fin 3 → E)
    (ha : AffineIndependent ℝ a) (hq : ∀ i, q i ≠ 0) (hQ : ∑ i, q i = 0)
    (hnd : ∀ x, Equilibrium q a x → NondegenerateAt (potential q a) x)
    (hsaddle : ∀ x, Equilibrium q a x →
      HessianSaddleWithin (potential q a) x (affineSpan ℝ (range a)).direction) :
    ∃! x, Equilibrium q a x := by
  classical
  let s := siteCoordinate a ha
  let φ := planePoint a ha
  have hφ := (planePoint_isometry a ha).injective
  have hs : Function.Injective s := by
    intro i j he
    apply ha.injective
    simpa only [s,planePoint_site] using congrArg (planePoint a ha) he
  let C := ((equilibria_finite q a ha hq hQ hnd).preimage hφ.injOn).toFinset
  let S := Finset.univ.image s
  let B := S ∪ C
  let F : C(ℂ,ℂ) := ⟨regularForce q s,regularForce_continuous q s⟩
  have hC (z : ℂ) : z ∈ C ↔ Equilibrium q a (φ z) := by simp [C,φ,equilibria]
  have hS (z : ℂ) : z ∈ S ↔ z ∈ range s := by simp [S,Set.mem_range]
  have dis : Disjoint S C := Finset.disjoint_left.mpr fun z hz he =>
    ((plane_equilibrium_iff q a ha z).mp ((hC z).mp he)).1 ((hS z).mp hz)
  let p (z : ℂ) : Bool := decide (z ∈ S)
  have hm (z : ℂ) (hb : z ∈ B) : ∃ c : ℂ, ∃ d : ℝ, c ≠ 0 ∧ d < ‖c‖ ∧
      ∀ᶠ w in 𝓝 z, ‖F w - c*signedCoord (p z) (w-z)‖ ≤ d*‖w-z‖ := by
    rcases Finset.mem_union.mp hb with h | h
    · have hp : p z = true := decide_eq_true h
      rw [hp]
      obtain ⟨i,rfl⟩ := (hS z).mp h
      exact regular_site_mode q s hs i (hq i)
    · have hp : p z = false := decide_eq_false (fun he => Finset.disjoint_left.mp dis he h)
      rw [hp]
      exact regular_equilibrium_mode q a ha ((hC z).mp h) (hsaddle _ ((hC z).mp h))
  have hz (z : ℂ) (he : F z = 0) : z ∈ B := by
    rw [show B = S ∪ C from rfl, Finset.mem_union, hS, hC]
    exact (regularForce_zero_iff q a ha z).mp he
  have hsmooth (z : ℂ) (hz : z ∉ B) : ContDiffAt ℝ 2 F z := by
    apply regularForce_smooth_off_sites
    intro h
    exact hz (Finset.mem_union_left C ((hS z).2 h))
  obtain ⟨R,hR⟩ := Stokes.signed_index_balance B p F hz hsmooth hm
  obtain ⟨r,hr,ho⟩ := ((eventually_ge_atTop R).and
    (outer_index_two q s hQ (neutral_chart_moment q a ha (hq 0) hQ))).exists
  change loopAngle (F.comp (modelLoop (r:ℂ) 1)) = 2*(2*Real.pi) at ho
  rw [hR r hr] at ho
  have hsum : (∑ z ∈ B, if p z then (1:ℤ) else -1) = 2 := by
    exact_mod_cast (mul_right_cancel₀ (show 2*Real.pi ≠ 0 by positivity) ho)
  rw [show B = S ∪ C from rfl,Finset.sum_union dis] at hsum
  have h1 : (∑ z ∈ S, if p z then (1:ℤ) else -1) = 3 := by
    calc
      _ = ∑ _ ∈ S, (1 : ℤ) := Finset.sum_congr rfl fun z hz =>
        ite_eq_left (decide_eq_true hz)
      _ = 3 := by simp [S,Finset.card_image_of_injective _ hs]
  have h2 : (∑ z ∈ C, if p z then (1:ℤ) else -1) = -(C.card:ℤ) := by
    calc
      _ = ∑ _ ∈ C, (-1 : ℤ) := Finset.sum_congr rfl fun z hz =>
        ite_eq_right (by simpa [p] using fun he => Finset.disjoint_left.mp dis he hz)
      _ = _ := by simp
  rw [h1,h2] at hsum
  have hcard : C.card = 1 := by omega
  obtain ⟨z,hzC⟩ := Finset.card_eq_one.mp hcard
  refine ⟨φ z,(hC z).mp (by simp [hzC]),?_⟩
  intro y hy
  have hp := (equilibrium_planar_and_barycentric ha hq hy).1
  obtain ⟨w,rfl⟩ : y ∈ range φ := by rwa [range_planePoint]
  have hw := (hC w).mpr hy
  rw [hzC,Finset.mem_singleton] at hw
  exact congrArg φ hw

end Maxwell.NeutralIndex

#print axioms Maxwell.NeutralIndex.existsUnique_of_local_classification
