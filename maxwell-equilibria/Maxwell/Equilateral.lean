import Maxwell.Neutral

/-! The example following Section 4 of the manuscript. -/

open Set
open scoped BigOperators Gradient

namespace Maxwell

noncomputable section

private def point (x y : ℝ) : Space := WithLp.toLp 2 ![x, y, 0]

def equilateralSites : Fin 3 → Space :=
  ![point (-1) 0, point 1 0, point 0 (Real.sqrt 3)]

def equilateralCharges : Fin 3 → ℝ := ![1, 1, -2]

private theorem sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)

theorem equilateralSites_affineIndependent : AffineIndependent ℝ equilateralSites := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw hd
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_three] at hd
  rw [Fin.sum_univ_three] at hw
  have h0 := congrArg (fun v : Space => v 0) hd
  have h1 := congrArg (fun v : Space => v 1) hd
  simp [equilateralSites, point, PiLp.add_apply, PiLp.smul_apply] at h0 h1
  intro i
  fin_cases i
  · change w 0 = 0
    linarith only [h0, hw, h1]
  · change w 1 = 0
    linarith only [h0, hw, h1]
  · exact h1

theorem equilateralSites_distances :
    dist (equilateralSites 0) (equilateralSites 1) = 2 ∧
    dist (equilateralSites 0) (equilateralSites 2) = 2 ∧
    dist (equilateralSites 1) (equilateralSites 2) = 2 := by
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₄ : Real.sqrt 4 = 2 := by
    simpa only [show (2:ℝ)^2 = 4 by norm_num] using Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)
  norm_num [dist_eq_norm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, h₃,
    Fin.sum_univ_three, PiLp.sub_apply, point, equilateralSites, h₄]

private theorem norms_axis (u : ℝ) (hu : 0 ≤ u) :
    ‖point 0 (-u) - equilateralSites 0‖ = Real.sqrt (1 + u^2) ∧
    ‖point 0 (-u) - equilateralSites 1‖ = Real.sqrt (1 + u^2) ∧
    ‖point 0 (-u) - equilateralSites 2‖ = u + Real.sqrt 3 := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Fin.sum_univ_three,
    PiLp.sub_apply, point, equilateralSites, sq_abs]
  rw [show -u - Real.sqrt 3 = -(u + Real.sqrt 3) by ring, neg_sq, Real.sqrt_sq (by positivity)]

private theorem axis_not_site (u : ℝ) (hu : 0 ≤ u) :
    point 0 (-u) ∉ range equilateralSites := by
  rintro ⟨i, h⟩
  have hn (i : Fin 3) : 0 < ‖point 0 (-u) - equilateralSites i‖ := by
    obtain ⟨h0,h1,h2⟩ := norms_axis u hu
    fin_cases i
    · change 0 < ‖point 0 (-u) - equilateralSites 0‖
      rw [h0]; positivity
    · change 0 < ‖point 0 (-u) - equilateralSites 1‖
      rw [h1]; positivity
    · change 0 < ‖point 0 (-u) - equilateralSites 2‖
      rw [h2]; positivity
  simpa [h] using hn i

/-- The vertical electric field on the negative symmetry axis. -/
def equilateralAxisField (u : ℝ) : ℝ :=
  2 / (u + Real.sqrt 3)^2 - 2*u / (Real.sqrt (1+u^2))^3

theorem equilateral_gradient_on_axis (u : ℝ) (hu : 0 ≤ u) :
    gradient (potential equilateralCharges equilateralSites) (point 0 (-u)) =
      point 0 (-equilateralAxisField u) := by
  obtain ⟨h0,h1,h2⟩ := norms_axis u hu
  rw [(potential_gradient _ _ _ (axis_not_site u hu)).gradient, Fin.sum_univ_three,
    h0, h1, h2]
  ext i
  fin_cases i <;>
    simp [equilateralCharges, equilateralSites, point, equilateralAxisField,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply] <;>
    field_simp <;> ring

private theorem axis_field_positive : 0 < equilateralAxisField 0 := by
  simp only [equilateralAxisField, zero_add, mul_zero, zero_div, sub_zero]
  positivity

private theorem axis_field_negative : equilateralAxisField 1 < 0 := by
  have h₃ : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₃' : 1 < Real.sqrt 3 := by nlinarith [sqrt_three_pos]
  have h₂' : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h₂'' : Real.sqrt 2 < 2 := by nlinarith
  have hd : Real.sqrt 2 ^ 3 < (1 + Real.sqrt 3)^2 := by
    calc
      Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by linear_combination Real.sqrt 2 * h₂
      _ < (1 + Real.sqrt 3)^2 := by nlinarith only [h₂'', h₃', h₃]
  have h := div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 2) (by positivity : 0 < Real.sqrt 2 ^ 3) hd
  have hv : equilateralAxisField 1 = 2 / (1+Real.sqrt 3)^2 - 2 / (Real.sqrt 2)^3 := by
    norm_num [equilateralAxisField]
  rw [hv]
  exact sub_neg.mpr h

/-- The example has an equilibrium strictly below the horizontal side of the
triangle. Since all sites have nonnegative second coordinate, this is exterior. -/
theorem equilateral_exterior_equilibrium :
    ∃ u ∈ Ioo (0 : ℝ) 1, Equilibrium equilateralCharges equilateralSites (point 0 (-u)) := by
  have hcont : ContinuousOn equilateralAxisField (Icc (0 : ℝ) 1) := by
    unfold equilateralAxisField
    apply ContinuousOn.sub
    · exact continuousOn_const.div (by fun_prop) (fun u hu => by
        have := hu.1
        positivity)
    · exact (by fun_prop : Continuous (fun u : ℝ => 2*u)).continuousOn.div
        (by fun_prop) (fun u _ => by positivity)
  obtain ⟨u, hu, hz⟩ := intermediate_value_Icc' zero_le_one hcont
    ⟨axis_field_negative.le, axis_field_positive.le⟩
  have hu0 : 0 < u := hu.1.lt_of_ne (fun h => axis_field_positive.ne' (by simpa [← h] using hz))
  have hu1 : u < 1 := hu.2.lt_of_ne (fun h => axis_field_negative.ne (by simpa [h] using hz))
  refine ⟨u, ⟨hu0, hu1⟩, axis_not_site u hu.1, ?_⟩
  rw [equilateral_gradient_on_axis u hu.1, hz, neg_zero]
  ext i
  fin_cases i <;> rfl

theorem equilateral_unique_equilibrium : ∃! x, Equilibrium equilateralCharges equilateralSites x := by
  exact (neutralThreeChargeTheorem _ _ equilateralSites_affineIndependent
    (by intro i; fin_cases i <;> norm_num [equilateralCharges])
    (by norm_num [Fin.sum_univ_three, equilateralCharges])).1

theorem equilateral_equilibrium_outside_triangle :
    ∃ x, Equilibrium equilateralCharges equilateralSites x ∧
      x ∉ convexHull ℝ (range equilateralSites) := by
  obtain ⟨u,hu,he⟩ := equilateral_exterior_equilibrium
  let upper : Set Space := {x | 0 ≤ x 1}
  have hupper : Convex ℝ upper := by
    intro x hx y hy a b ha hb _
    change 0 ≤ (a • x + b • y : Space) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hsites : range equilateralSites ⊆ upper := by
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> simp [upper, equilateralSites, point]
  refine ⟨point 0 (-u),he,fun h => ?_⟩
  have hx := convexHull_min hsites hupper h
  change 0 ≤ -u at hx
  linarith only [hu.1,hx]

/-- Multiplication by \`-1/2\` gives the normalization with third charge 1,
and preserves the equilibrium set. -/
theorem equilateral_normalized_equilibria (x : Space) :
    Equilibrium ![-(1/2), -(1/2), 1] equilateralSites x ↔
      Equilibrium equilateralCharges equilateralSites x := by
  have he : ![-(1/2), -(1/2), (1:ℝ)] = fun i => -(1/2) * equilateralCharges i := by
    funext i
    fin_cases i <;> norm_num [equilateralCharges]
  rw [he]
  simp only [Equilibrium]
  refine and_congr_right fun hx => ?_
  rw [(potential_gradient _ _ _ hx).gradient, (potential_gradient _ _ _ hx).gradient]
  have h (i : Fin 3) :
      (-( -(1/2) * equilateralCharges i) / ‖x-equilateralSites i‖^3) •
        (x-equilateralSites i) =
      (-(1/2):ℝ) • ((-equilateralCharges i / ‖x-equilateralSites i‖^3) •
        (x-equilateralSites i)) := by
    rw [smul_smul, div_eq_mul_inv, div_eq_mul_inv]
    congr 1
    ring
  simp_rw [h, ← Finset.smul_sum]
  norm_num [smul_eq_zero]

end
end Maxwell
