import Maxwell.Physical
import Maxwell.ForcePlane
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Set Filter InnerProductSpace
open scoped BigOperators Gradient RealInnerProductSpace Topology

namespace Maxwell

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def coords (b : OrthonormalBasis (Fin 2) ℝ E) : E →ₗ[ℝ] Plane where
  toFun z := (b.repr z 0,b.repr z 1)
  map_add' z w := by simp
  map_smul' k z := by simp

private theorem coords_injective (b : OrthonormalBasis (Fin 2) ℝ E) :
    Function.Injective (coords b) := by
  intro z w h
  apply b.repr.injective
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private theorem coords_surjective (b : OrthonormalBasis (Fin 2) ℝ E) :
    Function.Surjective (coords b) := by
  intro z
  refine ⟨b.repr.symm (WithLp.toLp 2 ![z.1,z.2]), ?_⟩
  ext <;> simp [coords]

private theorem coords_inner (b : OrthonormalBasis (Fin 2) ℝ E) (z e : E) :
    planeDot (coords b z) (coords b e) = ⟪z,e⟫ := by
  rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
  simp [coords, planeDot, dotProduct, Fin.sum_univ_two, mul_comm]

private theorem coords_norm (b : OrthonormalBasis (Fin 2) ℝ E) (z : E) :
    squareNorm (coords b z) = ‖z‖^2 := by
  rw [← real_inner_self_eq_norm_sq, ← coords_inner b]
  unfold squareNorm planeDot
  ring

/-- The trace of the planar source Hessian in an orthonormal basis. -/
theorem planar_source_trace (b : OrthonormalBasis (Fin 2) ℝ E) (q : ℝ)
    {z : E} (hz : z ≠ 0) :
    ∑ i, ⟪sourceHessian q z (b i),b i⟫ = q/‖z‖^3 := by
  have hnorm (i : Fin 2) : ⟪b i,b i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one i, one_pow]
  have hs : ⟪z,b 0⟫^2+⟪z,b 1⟫^2 = ‖z‖^2 := by
    simpa [coords, squareNorm, OrthonormalBasis.repr_apply_apply, real_inner_comm] using
      coords_norm b z
  rw [Fin.sum_univ_two, sourceHessian_bilinear, sourceHessian_bilinear, hnorm, hnorm]
  have hr : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp
  linear_combination 3*q*hs

private theorem sqrt_pow_inverse {z : ℝ} (hz : 0 ≤ z) :
    (z^2)^(-1/4 : ℝ) = (Real.sqrt z)⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hz, ← Real.rpow_natCast_mul (n := 2) hz]
  norm_num

private theorem coords_quadratic (b : OrthonormalBasis (Fin 2) ℝ E) (f e : E) :
    forceQuadratic (coords b f) (coords b e) =
      (3*⟪f,e⟫^2-‖f‖^2*‖e‖^2)/Real.sqrt ‖f‖ := by
  unfold forceQuadratic
  rw [coords_inner, coords_norm, coords_norm, sqrt_pow_inverse (norm_nonneg f), div_eq_mul_inv]

private theorem wedge_zero_multiple {z w : Plane} (hz : z ≠ 0)
    (h : wedge z w = 0) : ∃ t : ℝ, w = t • z := by
  unfold wedge at h
  by_cases h₁ : z.1 = 0
  · have h₂ : z.2 ≠ 0 := fun he => hz (Prod.ext h₁ he)
    have h₃ : w.1 = 0 := by
      rw [h₁, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left h₂
    refine ⟨w.2/z.2, Prod.ext ?_ ?_⟩
    · simp [h₁,h₃]
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
  · refine ⟨w.1/z.1, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith only [h]

/-- The force-line negative direction is a negative direction of the
actual Hessian in the charge plane. -/
private theorem mixed_equilibrium_direction_and_trace {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    (ha : AffineIndependent ℝ a) (hq₀ : q 0 < 0) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    (htot : 0 ≤ ∑ i, q i) {x : Space} (hx : Equilibrium q a x) :
    (∃ e ∈ (affineSpan ℝ (range a)).direction,
      iteratedFDeriv ℝ 2 (potential q a) x ![e,e] < 0) ∧
    ((∑ i, q i) = 0 → 0 < ∑ i, q i / ‖x-a i‖^3) := by
  have hq (i : Fin 3) : q i ≠ 0 := by
    fin_cases i
    · exact hq₀.ne
    · exact hq₁.ne'
    · exact hq₂.ne'
  have hp := (equilibrium_planar_and_barycentric ha hq hx).1
  let D := (affineSpan ℝ (range a)).direction
  have hd : Module.finrank ℝ D = 2 := by
    calc
      _ = Module.finrank ℝ (vectorSpan ℝ (range a)) :=
        congrArg (fun S : Submodule ℝ Space => Module.finrank ℝ S) (direction_affineSpan ℝ (range a))
      _ = 2 := ha.finrank_vectorSpan (Fintype.card_fin 3)
  let b : OrthonormalBasis (Fin 2) ℝ D := hd ▸ stdOrthonormalBasis ℝ D
  let r (i : Fin 3) := ‖x-a i‖
  have hne (i : Fin 3) : x-a i ≠ 0 := sub_ne_zero.mpr fun h => hx.1 ⟨i,h.symm⟩
  have hr (i : Fin 3) : 0 < r i := norm_pos_iff.mpr (hne i)
  let f (i : Fin 3) : D := ⟨(r i^3)⁻¹ • (x-a i), Submodule.smul_mem _ _ (tangent_displacement hp i)⟩
  have hf : (-q 0) • f 0 = q 1 • f 1+q 2 • f 2 := by
    have hgrad := (potential_gradient q a x hx.1).gradient.symm.trans hx.2
    rw [Fin.sum_univ_three] at hgrad
    apply Subtype.ext
    change (-q 0) • ((r 0^3)⁻¹ • (x-a 0)) =
      q 1 • ((r 1^3)⁻¹ • (x-a 1))+q 2 • ((r 2^3)⁻¹ • (x-a 2))
    rw [smul_smul, smul_smul, smul_smul]
    simp only [div_eq_mul_inv, r, neg_mul, neg_smul] at hgrad ⊢
    apply eq_of_sub_eq_zero
    abel_nf at hgrad ⊢
    exact hgrad
  have hf₁ : coords b (f 1) ≠ 0 := by
    intro h
    have hfzero : f 1 = 0 := (coords_injective b) (by simpa using h)
    have hfzero' := congrArg Subtype.val hfzero
    exact (smul_ne_zero (inv_ne_zero (pow_ne_zero 3 (hr 1).ne')) (hne 1)) hfzero'
  have hind : wedge (coords b (f 1)) (coords b (f 2)) ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := wedge_zero_multiple hf₁ h
    have h₂ : f 2 = t • f 1 := (coords_injective b) (by simpa using ht)
    have h₀ : f 0 = ((-q 0)⁻¹*(q 1+q 2*t)) • f 1 := by
      rw [h₂, smul_smul, ← add_smul] at hf
      rw [mul_smul, ← hf, inv_smul_smul₀ (neg_ne_zero.mpr hq₀.ne)]
    have hqf (i : Fin 3) : x-a i = (r i)^3 • (f i).val := by
      change _ = (r i)^3 • ((r i^3)⁻¹ • (x-a i))
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero 3 (hr i).ne'), one_smul]
    apply (affineIndependent_iff_not_collinear.mp ha)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x,(f 1).val,?_⟩
    rintro _ ⟨i,rfl⟩
    have aux (s : ℝ) (hh : f i = s • f 1) :
        ∃ t : ℝ, a i = t • (f 1).val +ᵥ x := by
      refine ⟨-(r i^3*s), ?_⟩
      have h' := hqf i
      rw [hh] at h'
      change x-a i = r i^3 • (s • (f 1).val) at h'
      rw [smul_smul] at h'
      change a i = (-(r i^3*s)) • (f 1).val + x
      rw [neg_smul, ← h']
      abel
    fin_cases i
    · exact aux _ h₀
    · exact aux 1 (by simp)
    · exact aux t h₂
  have hc : (-q 0) • coords b (f 0) =
      q 1 • coords b (f 1)+q 2 • coords b (f 2) := by
    simpa only [map_smul,map_add] using congrArg (coords b) hf
  have htot' : -q 0 ≤ q 1+q 2 := by rw [Fin.sum_univ_three] at htot; linarith only [htot]
  have hline := force_plane_direction_and_neutral_trace (neg_pos.mpr hq₀) hq₁ hq₂ htot' hc hind
  constructor
  · obtain ⟨e, he⟩ := hline.1
    obtain ⟨v, hv⟩ := coords_surjective b e
    refine ⟨v.val,v.property, ?_⟩
    have heq (i : Fin 3) :
        ⟪sourceHessian (q i) (x-a i) v.val,v.val⟫ =
          q i*forceQuadratic (coords b (f i)) (coords b v) := by
      rw [coords_quadratic, sourceHessian_force_quadratic (q i) (hne i)]
      rfl
    rw [hessian_eq_inner q a x _ _ hx.1, potentialHessian, sum_apply, sum_inner,
      Fin.sum_univ_three, heq, heq, heq, hv]
    simpa only [neg_neg] using he
  · intro hneutral
    rw [Fin.sum_univ_three] at hneutral
    have hstrict := hline.2 (by linarith only [hneutral])
    have hnorm_i (i : Fin 3) : forceTrace (coords b (f i)) = (r i^3)⁻¹ := by
      have hnorm_f : ‖f i‖ = (r i^2)⁻¹ := by
        change ‖(r i^3)⁻¹ • (x-a i)‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos (hr i) 3))]
        change (r i^3)⁻¹*r i = _
        field_simp [(hr i).ne']
      rw [forceTrace, coords_norm, ← Real.rpow_natCast_mul (n := 2) (norm_nonneg (f i))]
      norm_num only [Nat.cast_ofNat, show (2:ℝ)*(3/4) = 3/2 by norm_num]
      rw [hnorm_f, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (n := 2) (hr i).le]
      norm_num [Real.rpow_natCast]
    simp only [neg_neg, hnorm_i] at hstrict
    rw [Fin.sum_univ_three]
    change 0 < q 0/r 0^3 + q 1/r 1^3 + q 2/r 2^3
    simpa only [div_eq_mul_inv] using hstrict

theorem mixed_equilibrium_negative_tangent {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    (ha : AffineIndependent ℝ a) (hq₀ : q 0 < 0) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    (htot : 0 ≤ ∑ i, q i) {x : Space} (hx : Equilibrium q a x) :
    ∃ e ∈ (affineSpan ℝ (range a)).direction,
      iteratedFDeriv ℝ 2 (potential q a) x ![e,e] < 0 :=
  (mixed_equilibrium_direction_and_trace ha hq₀ hq₁ hq₂ htot hx).1

theorem neutral_normal_coefficient_pos {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    (ha : AffineIndependent ℝ a) (hq₀ : q 0 < 0) (hq₁ : 0 < q 1) (hq₂ : 0 < q 2)
    (htot : (∑ i, q i) = 0) {x : Space} (hx : Equilibrium q a x) :
    0 < ∑ i, q i / ‖x-a i‖^3 :=
  (mixed_equilibrium_direction_and_trace ha hq₀ hq₁ hq₂ htot.ge hx).2 htot

/-- A spatial point and its barycentric coefficients give canonical
charges for which the physical Coulomb gradient vanishes there. -/
theorem canonical_equilibrium {a : Fin 3 → Space} {x : Space} (hx : x ∉ range a)
    (l : Fin 3 → ℝ) (hl : ∑ i, l i = 1) (haffine : ∑ i, l i • a i = x) :
    Equilibrium (fun i => l i * ‖x-a i‖^3) a x := by
  refine ⟨hx, ?_⟩
  rw [(potential_gradient _ a x hx).gradient]
  have hterm (i : Fin 3) : -(l i * ‖x - a i‖ ^ 3) / ‖x - a i‖ ^ 3 = -l i := by
    have hr : ‖x-a i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hx ⟨i,h.symm⟩)
    field_simp
  simp only [hterm, neg_smul, Finset.sum_neg_distrib, neg_eq_zero]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hl, one_smul, haffine, sub_self]

/-- The mixed-sign canonical Hessian condition implies the strict sign
of the cubic moment, directly for the physical potential. -/
theorem canonical_hessian_implies_negative_moment {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∉ range a)
    (l : Fin 3 → ℝ) (hl : ∑ i, l i = 1) (haffine : ∑ i, l i • a i = x)
    (hl₀ : l 0 < 0) (hl₁ : 0 < l 1) (hl₂ : 0 < l 2)
    (hPSD : ∀ e ∈ (affineSpan ℝ (range a)).direction, 0 ≤
      iteratedFDeriv ℝ 2 (potential (fun i => l i*‖x-a i‖^3) a) x ![e,e]) :
    ∑ i, l i*‖x-a i‖^3 < 0 := by
  by_contra! htot
  have hr (i : Fin 3) : 0 < ‖x-a i‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hx ⟨i,h.symm⟩)
  obtain ⟨e,he,hn⟩ := mixed_equilibrium_negative_tangent ha
    (mul_neg_of_neg_of_pos hl₀ (pow_pos (hr 0) 3))
    (mul_pos hl₁ (pow_pos (hr 1) 3)) (mul_pos hl₂ (pow_pos (hr 2) 3)) htot
    (canonical_equilibrium hx l hl haffine)
  exact (not_lt_of_ge (hPSD e he)) hn

/-- A nondegenerate physical equilibrium is isolated in the full space. -/
theorem equilibrium_isolated_of_nondegenerate {q : Fin 3 → ℝ} {a : Fin 3 → Space}
    {x : Space} (hx : Equilibrium q a x) (hnd : NondegenerateAt (potential q a) x) :
    ∀ᶠ y in 𝓝[≠] x, ¬Equilibrium q a y := by
  let L := potentialHessian q a x
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro v hv
    by_contra! hn
    obtain ⟨w,hw⟩ := hnd v hn
    exact hw (by rw [hessian_eq_inner q a x v w hx.1]; change ⟪L v,w⟫ = 0; rw [hv,inner_zero_left])
  obtain ⟨K,hK⟩ := L.antilipschitz_of_injective_of_isClosed_range hinj
    L.range.closed_of_finiteDimensional
  have h := (gradient_derivative q a x hx.1).eventually_ne (c := (0 : Space)) ⟨K,hK⟩
  exact h.mono fun y hy hey => hy hey.2

end
end Maxwell

#print axioms Maxwell.mixed_equilibrium_negative_tangent
#print axioms Maxwell.equilibrium_isolated_of_nondegenerate
#print axioms Maxwell.canonical_equilibrium
#print axioms Maxwell.canonical_hessian_implies_negative_moment
#print axioms Maxwell.planar_source_trace
#print axioms Maxwell.neutral_normal_coefficient_pos
