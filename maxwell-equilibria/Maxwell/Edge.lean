import Maxwell.ForcePlane

namespace Maxwell

noncomputable section

theorem squareNorm_smul (k : ℝ) (z : Plane) :
    squareNorm (k • z) = k^2*squareNorm z := by
  simp only [squareNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem wedge_smul (k l : ℝ) (z v : Plane) :
    wedge (k • z) (l • v) = k*l*wedge z v := by
  simp only [wedge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem forceQuadratic_unit (r : ℝ) (hr : 0 < r) (u e : Plane) (hu : squareNorm u = 1) :
    forceQuadratic ((r^2)⁻¹ • u) e = (r^3)⁻¹ * (3*planeDot u e^2-squareNorm e) := by
  have hpow : (r^2) ^ (1/2 : ℝ) = r := by
    rw [← Real.rpow_natCast_mul (n := 2) hr.le]
    norm_num
  rw [forceQuadratic_smul, scale_formula (by positivity), Real.inv_rpow (by positivity),
    hpow]
  unfold forceQuadratic
  rw [hu, Real.one_rpow, mul_one, one_mul, ← mul_inv, ← pow_succ]

/-- Trace-one real symmetric matrices of order two and nonnegative determinant
have nonnegative quadratic form. -/
theorem nonnegative_form_of_trace_one {A B C : ℝ}
    (htr : A+C=1) (hd : 0 ≤ A*C-B^2) (x y : ℝ) :
    0 ≤ A*x^2+2*B*x*y+C*y^2 := by
  have hA : 0 ≤ A := by
    by_contra! h
    have hC : 0 < C := by linarith
    nlinarith [mul_neg_of_neg_of_pos h hC, sq_nonneg B]
  rcases hA.eq_or_lt with h | h
  · have ha : A = 0 := h.symm
    have hb : B = 0 := by rw [ha, zero_mul, zero_sub, neg_nonneg] at hd; nlinarith
    have hc : C = 1 := by linarith
    simp [ha, hb, hc, sq_nonneg]
  · have hm : 0 ≤ (A*x+B*y)^2+(A*C-B^2)*y^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
    have hmul : A*(A*x^2+2*B*x*y+C*y^2) = (A*x+B*y)^2+(A*C-B^2)*y^2 := by ring
    rw [← hmul] at hm
    exact nonneg_of_mul_nonneg_right hm h

/-- Pairwise-wedge formula for the determinant of a weighted sum of three
planar rank-one matrices. -/
theorem determinant_wedges (a b c : ℝ) (u v w : Plane) :
    (a*u.1^2+b*v.1^2+c*w.1^2)*(a*u.2^2+b*v.2^2+c*w.2^2)
      -(a*u.1*u.2+b*v.1*v.2+c*w.1*w.2)^2 =
    a*b*wedge u v^2+a*c*wedge u w^2+b*c*wedge v w^2 := by
  unfold wedge
  ring

set_option maxHeartbeats 700000 in
/-- The polynomial obstruction in the mixed-sign chamber. The proof
constructs the three displacements in coordinates and uses the verified
negative direction, including at the semidefinite boundary. -/
theorem closedEdgeDiscInfeasible : ClosedEdgeDiscInfeasible := by
  intro a b r s
  dsimp only
  let c := 1-a-b
  let J := heron (a^2) (b^2*r^2) (c^2*s^2)
  change a<0 → 0<b → 0<c → 0<r → 0<s → 0<J →
    9*J*moment 2 a b c r s ≤ 8*a*b*c*r^2*s^2 → moment 3 a b c r s<0
  intro ha hb hc hr hs hJ hed
  have ha' : a ≠ 0 := ha.ne
  have hsum : a+b+c=1 := by dsimp [c]; ring
  let p := (c^2*s^2-a^2-b^2*r^2)/(2*a)
  have hp : 2*a*p = c^2*s^2-a^2-b^2*r^2 := by dsimp [p]; field_simp
  have hfJ : J = 4*a^2*(b^2*r^2-p^2) := by
    dsimp only [J]
    rw [heron_wedge, ← hp]
    ring
  have htp : 0 < b^2*r^2-p^2 := by
    by_contra! h
    exact (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤4*a^2) h))
      (hfJ ▸ hJ)
  let t := Real.sqrt (b^2*r^2-p^2)
  have ht : 0 < t := Real.sqrt_pos.2 htp
  have ht2 : t^2 = b^2*r^2-p^2 := Real.sq_sqrt htp.le
  have hJt : J = 4*a^2*t^2 := by rw [ht2, hfJ]
  have huv : (-a-p)^2+t^2 = c^2*s^2 := by nlinarith [hp, ht2]
  let u : Plane := (1,0)
  let v : Plane := (p/(b*r),t/(b*r))
  let w : Plane := ((-a-p)/(c*s),-t/(c*s))
  have hu : squareNorm u = 1 := by norm_num [u, squareNorm]
  have hv : squareNorm v = 1 := by
    dsimp only [v, squareNorm]
    simp only [div_pow, ← add_div, ht2]
    field_simp
    ring
  have hw : squareNorm w = 1 := by
    dsimp only [w, squareNorm]
    simp only [div_pow, neg_sq, ← add_div, huv]
    field_simp
  let f₂ : Plane := (r^2)⁻¹ • v
  let f₃ : Plane := (s^2)⁻¹ • w
  have hforce : (-a) • u = (b*r^3) • f₂ + (c*s^3) • f₃ := by
    have h₂ : (b*r^3)*(r^2)⁻¹ = b*r := by field_simp
    have h₃ : (c*s^3)*(s^2)⁻¹ = c*s := by field_simp
    dsimp only [f₂, f₃]
    rw [smul_smul, smul_smul, h₂, h₃]
    have hbr : b*r ≠ 0 := mul_ne_zero hb.ne' hr.ne'
    have hcs : c*s ≠ 0 := mul_ne_zero hc.ne' hs.ne'
    apply Prod.ext <;>
      simp [u,v,w,div_eq_mul_inv, ← mul_assoc, mul_comm] <;>
      field_simp [hbr,hcs] <;> ring
  have huvW : wedge u v = t/(b*r) := by simp [wedge,u,v]
  have huwW : wedge u w = -t/(c*s) := by simp [wedge,u,w]
  have hvwW : wedge v w = a*t/(b*r*(c*s)) := by
    dsimp only [wedge,v,w]
    field_simp
    ring
  have hind : wedge f₂ f₃ ≠ 0 := by
    dsimp only [f₂,f₃]
    rw [wedge_smul, hvwW]
    exact mul_ne_zero (mul_ne_zero (by positivity) (by positivity))
      (div_ne_zero (mul_ne_zero ha' ht.ne') (by positivity))
  let X := a*u.1^2+b*v.1^2+c*w.1^2
  let Y := a*u.1*u.2+b*v.1*v.2+c*w.1*w.2
  let Z := a*u.2^2+b*v.2^2+c*w.2^2
  have htrace : X+Z=1 := by
    unfold X Z
    unfold squareNorm at hu hv hw
    linear_combination a*hu + b*hv + c*hw + hsum
  have hdet : 4*(a*b*c*r^2*s^2)*(X*Z-Y^2)=J*moment 2 a b c r s := by
    dsimp only [X,Y,Z]
    rw [determinant_wedges, huvW, huwW, hvwW, hJt]
    unfold moment
    field_simp
    ring
  let P := a*b*c*r^2*s^2
  have hP : P<0 := by
    unfold P
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos ha hb) hc) (by positivity)) (by positivity)
  have hpp : 0 < -4*P := by linarith
  have hdet' : 2 ≤ 9*(X*Z-Y^2) := by
    have hh : (J*moment 2 a b c r s)*9 ≤ 8*P := by
      convert hed using 1 <;> ring
    change 4*P*(X*Z-Y^2)=J*moment 2 a b c r s at hdet
    rw [← hdet] at hh
    apply (le_of_mul_le_mul_left _ hpp)
    linarith
  have hform (e : Plane) : 0 ≤
      a*(3*planeDot u e^2-squareNorm e)+b*(3*planeDot v e^2-squareNorm e)+
        c*(3*planeDot w e^2-squareNorm e) := by
    have hd : 0 ≤ (3*X-1)*(3*Z-1)-(3*Y)^2 := by
      calc
        0 ≤ 9*(X*Z-Y^2)-2 := by linarith only [hdet']
        _ = (3*X-1)*(3*Z-1)-(3*Y)^2 := by linear_combination 3*htrace
    have ht' : (3*X-1)+(3*Z-1)=1 := by linarith only [htrace]
    have h := nonnegative_form_of_trace_one ht' hd e.1 e.2
    convert h using 1
    dsimp only [X,Y,Z,planeDot,squareNorm]
    linear_combination -(e.1^2+e.2^2)*hsum
  by_contra! hm
  have htot : -a ≤ b*r^3+c*s^3 := by unfold moment at hm; linarith
  obtain ⟨e, he⟩ := force_plane_negative_direction (by linarith : 0 < -a)
    (show 0 < b*r^3 by positivity) (show 0 < c*s^3 by positivity) htot hforce hind
  have hunit : forceQuadratic u e = 3*planeDot u e^2-squareNorm e := by
    unfold forceQuadratic
    rw [hu, Real.one_rpow, one_mul, mul_one]
  dsimp only [f₂, f₃] at he
  rw [hunit, forceQuadratic_unit r hr v e hv, forceQuadratic_unit s hs w e hw] at he
  have hr' : r^3*(r^3)⁻¹=1 := mul_inv_cancel₀ (by positivity)
  have hs' : s^3*(s^3)⁻¹=1 := mul_inv_cancel₀ (by positivity)
  have heq (d z X : ℝ) (hz : z*z⁻¹=1) : d*z*(z⁻¹*X)=d*X := by
    calc
      _ = d*(z*z⁻¹)*X := by ring
      _ = _ := by rw [hz,mul_one]
  rw [heq _ _ _ hr', heq _ _ _ hs', neg_neg] at he
  exact (not_lt_of_ge (hform e)) he

end
end Maxwell

#print axioms Maxwell.closedEdgeDiscInfeasible
