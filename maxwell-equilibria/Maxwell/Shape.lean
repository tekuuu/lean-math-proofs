import Maxwell.Disc

/-! Heron's identity and the determinant expression in Section 6. -/

open Set
open scoped BigOperators

namespace Maxwell

noncomputable section

/-- The three oriented sides of a triangle have equal squared wedges.
Their common squared wedge is a quarter of the Heron polynomial. -/
theorem triangle_wedges (v w : Plane) :
    let z := -(v+w)
    let J := heron (squareNorm v) (squareNorm w) (squareNorm z)
    4*wedge v w^2 = J ∧ 4*wedge v z^2 = J ∧ 4*wedge w z^2 = J := by
  dsimp [wedge, squareNorm, heron]
  exact ⟨by ring, by ring, by ring⟩

/-- Strict positivity of the Heron polynomial yields the strict triangle
inequalities for the square roots of the three given squared lengths. -/
theorem heron_triangle_inequalities {A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hJ : 0 < heron A B C) :
    |Real.sqrt A - Real.sqrt B| < Real.sqrt C ∧
      Real.sqrt C < Real.sqrt A + Real.sqrt B := by
  have ha := Real.sq_sqrt hA.le
  have hb := Real.sq_sqrt hB.le
  have hp : 0 < 2 * Real.sqrt A * Real.sqrt B := by positivity
  have hc : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  rw [heron_wedge] at hJ
  have he : (C-A-B)^2 < (2 * Real.sqrt A * Real.sqrt B)^2 := by
    have ht : (2 * Real.sqrt A * Real.sqrt B)^2 = 4*A*B := by
      rw [mul_pow, mul_pow, ha, hb]
      ring
    rw [ht]
    linarith only [hJ]
  have h := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hp.le).mp (by simpa using he))
  constructor
  · apply (sq_lt_sq₀ (abs_nonneg _) hc.le).mp
    rw [sq_abs, Real.sq_sqrt hC.le]
    nlinarith only [h.1,ha,hb]
  · apply (sq_lt_sq₀ hc.le (by positivity)).mp
    rw [Real.sq_sqrt hC.le]
    nlinarith only [h.2,ha,hb]

/-- Realize the three squared lengths by oriented edges with nonzero wedge. -/
theorem triangle_of_heron_pos {A B C : ℝ}
    (hA : 0 < A) (hJ : 0 < heron A B C) :
    ∃ v w : Plane, squareNorm v = A ∧ squareNorm w = B ∧
      squareNorm (-(v+w)) = C ∧ wedge v w ≠ 0 := by
  let a := Real.sqrt A
  have ha : 0 < a := Real.sqrt_pos.mpr hA
  have ha₂ : a^2 = A := Real.sq_sqrt hA.le
  let x := (C-A-B)/(2*a)
  have hx : 2*a*x = C-A-B := by
    dsimp [x]
    field_simp
  have hfact : heron A B C = 4*A*(B-x^2) := by
    rw [heron_wedge, ← hx, ← ha₂]
    ring
  have hp : 0 < B-x^2 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*A) h))
      (hfact ▸ hJ)
  let y := Real.sqrt (B-x^2)
  have hy : 0 < y := Real.sqrt_pos.mpr hp
  have hy₂ : y^2 = B-x^2 := Real.sq_sqrt hp.le
  refine ⟨(a,0),(x,y),?_,?_,?_,?_⟩
  · simp [squareNorm, ha₂]
  · simp [squareNorm, hy₂]
  · change (-(a+x))^2 + (-(0+y))^2 = C
    nlinarith only [ha₂, hx, hy₂]
  · simpa [wedge] using mul_ne_zero ha.ne' hy.ne'

/-- Dividing the oriented edges by the signed barycentric coordinates
realizes the distances from the origin at three noncollinear sites. -/
theorem realize_planar_sites (l r : Fin 3 → ℝ) (hl : ∑ i, l i = 1)
    (hl₀ : ∀ i, l i ≠ 0) (hr : ∀ i, 0 < r i)
    (hJ : 0 < heron (l 0^2*r 0^2) (l 1^2*r 1^2) (l 2^2*r 2^2)) :
    ∃ sites : Fin 3 → Plane, AffineIndependent ℝ sites ∧
      (∑ i, l i • sites i) = 0 ∧ ∀ i, squareNorm (sites i) = r i^2 := by
  obtain ⟨v,w,hv,hw,hz,hvw⟩ := triangle_of_heron_pos
    (mul_pos (sq_pos_of_ne_zero (hl₀ 0)) (pow_pos (hr 0) 2)) hJ
  let z := -(v+w)
  let edges : Fin 3 → Plane := ![v,w,z]
  let sites (i : Fin 3) : Plane := -(l i)⁻¹ • edges i
  have hEdge (i : Fin 3) : squareNorm (edges i) = l i^2*r i^2 := by
    fin_cases i
    · exact hv
    · exact hw
    · exact hz
  refine ⟨sites, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype]
    intro k hk hsites i
    rw [Finset.weightedVSub_eq_linear_combination _ hk, Fin.sum_univ_three] at hsites
    rw [Fin.sum_univ_three] at hk hl
    have hx := congrArg Prod.fst hsites
    have hy := congrArg Prod.snd hsites
    simp only [sites, edges, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      z, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_zero, Prod.snd_zero, smul_eq_mul] at hx hy
    change k 0 * (-(l 0)⁻¹ * v.1) + k 1 * (-(l 1)⁻¹ * w.1) +
      k 2 * (-(l 2)⁻¹ * (-(v+w)).1) = 0 at hx
    change k 0 * (-(l 0)⁻¹ * v.2) + k 1 * (-(l 1)⁻¹ * w.2) +
      k 2 * (-(l 2)⁻¹ * (-(v+w)).2) = 0 at hy
    rw [Prod.fst_neg, Prod.fst_add] at hx
    rw [Prod.snd_neg, Prod.snd_add] at hy
    let a := k 0/(l 0)-k 2/(l 2)
    let b := k 1/(l 1)-k 2/(l 2)
    have ex : a*v.1 + b*w.1 = 0 := by
      dsimp [a,b]
      simp only [div_eq_mul_inv]
      linear_combination -hx
    have ey : a*v.2 + b*w.2 = 0 := by
      dsimp [a,b]
      simp only [div_eq_mul_inv]
      linear_combination -hy
    have ha : a = 0 := (mul_eq_zero.mp (show a * wedge v w = 0 by
      unfold wedge
      linear_combination w.2*ex-w.1*ey)).resolve_right hvw
    have hb : b = 0 := (mul_eq_zero.mp (show b * wedge v w = 0 by
      unfold wedge
      linear_combination v.1*ey-v.2*ex)).resolve_right hvw
    have h0 : k 0 = (k 2/l 2)*l 0 := by
      rw [← div_eq_iff (hl₀ 0)]
      exact sub_eq_zero.mp ha
    have h1 : k 1 = (k 2/l 2)*l 1 := by
      rw [← div_eq_iff (hl₀ 1)]
      exact sub_eq_zero.mp hb
    have h2 : k 2 = (k 2/l 2)*l 2 := by field_simp [hl₀]
    have hs : k 2/l 2 = 0 := by
      linear_combination hk-h0-h1-h2-(k 2/l 2)*hl
    fin_cases i
    · simpa [hs] using h0
    · simpa [hs] using h1
    · simpa [hs] using h2
  · have hscaled (i : Fin 3) : l i • sites i = -edges i := by
      change l i • (-(l i)⁻¹ • edges i) = -edges i
      rw [smul_smul, mul_neg, mul_inv_cancel₀ (hl₀ i), neg_one_smul]
    rw [Fin.sum_univ_three, hscaled, hscaled, hscaled]
    change -v + -w + -(-(v+w)) = 0
    abel
  · intro i
    change squareNorm (-(l i)⁻¹ • edges i) = r i^2
    rw [squareNorm_smul, hEdge, neg_sq]
    field_simp [hl₀]

set_option maxHeartbeats 500000 in
/-- The Heron and determinant calculation before the normalization of the
first radius. Unit displacements are in the Euclidean plane. -/
theorem shape_deficit {l r : Fin 3 → ℝ} {u : Fin 3 → ℂ}
    (hl : ∑ i, l i = 1) (hl₀ : ∀ i, l i ≠ 0) (hr : ∀ i, r i ≠ 0)
    (hu : ∀ i, ‖u i‖ = 1) (hw : ∑ i, (l i * r i) • u i = 0) :
    let B (i : Fin 3) := l i^2*r i^2
    let J := heron (B 0) (B 1) (B 2)
    let m₂ := ∑ i, l i * r i^2
    1-‖anisotropy l u‖^2 = J*m₂ / (l 0*l 1*l 2*r 0^2*r 1^2*r 2^2) := by
  intro B J m₂
  let v (i : Fin 3) : Plane := ((u i).re, (u i).im)
  let w (i : Fin 3) : Plane := (l i * r i) • v i
  have hsum : w 2 = -(w 0+w 1) := by
    have hw' := hw
    rw [Fin.sum_univ_three] at hw'
    have hx := congrArg Complex.re hw'
    have hy := congrArg Complex.im hw'
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      Complex.zero_re, Complex.zero_im, smul_eq_mul] at hx hy
    apply Prod.ext
    · simpa [w,v] using (show l 2*r 2*(u 2).re = -(l 0*r 0*(u 0).re+l 1*r 1*(u 1).re) by
        linarith only [hx])
    · simpa [w,v] using (show l 2*r 2*(u 2).im = -(l 0*r 0*(u 0).im+l 1*r 1*(u 1).im) by
        linarith only [hy])
  have hlen (i : Fin 3) : squareNorm (w i) = B i := by
    have h := Complex.sq_norm (u i)
    rw [hu, one_pow, Complex.normSq_apply] at h
    have hn : squareNorm (v i) = 1 := by
      unfold squareNorm
      dsimp [v]
      nlinarith only [h]
    rw [show w i = (l i*r i) • v i from rfl, squareNorm_smul, hn]
    dsimp only [B]
    ring
  obtain ⟨h01,h02,h12⟩ := triangle_wedges (w 0) (w 1)
  rw [← hsum, hlen, hlen, hlen] at h01 h02 h12
  change 4*wedge (w 0) (w 1)^2 = J at h01
  change 4*wedge (w 0) (w 2)^2 = J at h02
  change 4*wedge (w 1) (w 2)^2 = J at h12
  have hterm (i j : Fin 3) (hij : 4*wedge (w i) (w j)^2 = J) :
      4*(l i*l j*wedge (v i) (v j)^2) = J/(l i*l j*r i^2*r j^2) := by
    have hne : l i*l j*r i^2*r j^2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hl₀ i) (hl₀ j)) (pow_ne_zero _ (hr i)))
        (pow_ne_zero _ (hr j))
    rw [eq_div_iff hne]
    simp only [w, wedge_smul] at hij
    linear_combination hij
  have hdet : momentXX l u * momentYY l u - momentXY l u^2 =
      l 0*l 1*wedge (v 0) (v 1)^2 + l 0*l 2*wedge (v 0) (v 2)^2 + l 1*l 2*wedge (v 1) (v 2)^2 := by
    unfold momentXX momentYY momentXY
    simp only [Fin.sum_univ_three]
    convert determinant_wedges (l 0) (l 1) (l 2) (v 0) (v 1) (v 2) using 1
  rw [← anisotropy_det hl hu, hdet]
  repeat rw [mul_add]
  rw [hterm 0 1 h01, hterm 0 2 h02, hterm 1 2 h12]
  simp only [m₂, Fin.sum_univ_three]
  field_simp [hl₀, hr]
  ring

/-- The same determinant identity for distances from a point of a physical
charge plane and its barycentric coordinates. -/
theorem physical_shape_deficit {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) {l : Fin 3 → ℝ} (hl : ∑ i, l i = 1) (hl₀ : ∀ i, l i ≠ 0)
    (haffine : ∑ i, l i • a i = x) :
    let r (i : Fin 3) := ‖x-a i‖
    let B (i : Fin 3) := l i^2*r i^2
    let J := heron (B 0) (B 1) (B 2)
    let m₂ := ∑ i, l i * r i^2
    1-‖anisotropy l (unitDisplacement a ha x hx)‖^2 =
      J*m₂ / (l 0*l 1*l 2*r 0^2*r 1^2*r 2^2) := by
  intro r B J m₂
  let D := (affineSpan ℝ (range a)).direction
  let d (i : Fin 3) : D := ⟨x-a i,tangent_displacement hx i⟩
  have hr (i : Fin 3) : r i ≠ 0 := norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr fun h => hsite ⟨i,h.symm⟩)
  have hsum : ∑ i, l i • d i = 0 := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, d, smul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_smul, hl, one_smul, haffine, sub_self]
  have hterm (i : Fin 3) : (l i*r i) • unitDisplacement a ha x hx i =
      (NeutralIndex.planeAxes a ha).symm (l i • d i) := by
    rw [unitDisplacement, smul_smul, ← show r i = ‖x-a i‖ by rfl, mul_assoc,
      mul_inv_cancel₀ (hr i), mul_one, map_smul]
  apply shape_deficit hl hl₀ hr (norm_unitDisplacement ha hx hsite)
  simp only [hterm, ← map_sum, hsum, map_zero]

private theorem complex_multiple_of_wedge_zero {u v : ℂ} (hu : u ≠ 0)
    (h : u.re*v.im - u.im*v.re = 0) : ∃ t : ℝ, v = t • u := by
  by_cases hr : u.re = 0
  · have hi : u.im ≠ 0 := fun h => hu (Complex.ext hr h)
    have hz : v.re = 0 := by
      rw [hr, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hi
    refine ⟨v.im/u.im, Complex.ext ?_ ?_⟩
    · simp [hr,hz]
    · simp only [Complex.smul_im, smul_eq_mul]
      field_simp
  · refine ⟨v.re/u.re, Complex.ext ?_ ?_⟩
    · simp only [Complex.smul_re, smul_eq_mul]
      field_simp
    · simp only [Complex.smul_im, smul_eq_mul]
      field_simp
      linarith only [h]

/-- For a noncollinear triple, the physical weighted displacements form
a nondegenerate triangle. This proves the strict Heron bound in Section 6. -/
theorem physical_heron_positive {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) {l : Fin 3 → ℝ} (hl : ∑ i, l i = 1) (hl₀ : ∀ i, l i ≠ 0)
    (haffine : ∑ i, l i • a i = x) :
    let B (i : Fin 3) := l i^2*‖x-a i‖^2
    0 < heron (B 0) (B 1) (B 2) := by
  intro B
  let e := NeutralIndex.planeAxes a ha
  let d (i : Fin 3) : (affineSpan ℝ (range a)).direction :=
    ⟨x-a i,tangent_displacement hx i⟩
  let w (i : Fin 3) : ℂ := l i • e.symm (d i)
  have he (i : Fin 3) : (e (w i) : Space) = l i • (x-a i) := by
    change (e (l i • e.symm (d i)) : Space) = l i • (x-a i)
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, Submodule.coe_smul]
  have hsum : w 2 = -(w 0+w 1) := by
    have h : ∑ i, l i • d i = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, d, smul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_smul, hl, one_smul, haffine, sub_self]
    have h' := congrArg e.symm h
    change e.symm (∑ i, l i • d i) = e.symm 0 at h'
    rw [map_sum, map_zero] at h'
    simp_rw [map_smul] at h'
    change (∑ i, w i) = 0 at h'
    rw [Fin.sum_univ_three] at h'
    exact eq_neg_of_add_eq_zero_right h'
  have hn : w 0 ≠ 0 := by
    intro h
    have h' := he 0
    rw [h, map_zero, Submodule.coe_zero, eq_comm, smul_eq_zero] at h'
    rcases h' with h' | h'
    · exact hl₀ 0 h'
    · exact hsite ⟨0,(sub_eq_zero.mp h').symm⟩
  have hind : (w 0).re*(w 1).im - (w 0).im*(w 1).re ≠ 0 := by
    intro hz
    obtain ⟨t,ht⟩ := complex_multiple_of_wedge_zero hn hz
    have hmultiple (i : Fin 3) : ∃ s : ℝ, w i = s • w 0 := by
      fin_cases i
      · exact ⟨1, (one_smul _ _).symm⟩
      · exact ⟨t,ht⟩
      · refine ⟨-(1+t),?_⟩
        change w 2 = _
        rw [hsum, ht, neg_smul, add_smul, one_smul]
    apply (affineIndependent_iff_not_collinear.mp ha)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨x,(e (w 0) : Space),?_⟩
    rintro _ ⟨i,rfl⟩
    obtain ⟨s,hs⟩ := hmultiple i
    have hd := he i
    rw [hs, map_smul, Submodule.coe_smul] at hd
    have hdisp := congrArg (fun z : Space => (l i)⁻¹ • z) hd
    simp only [smul_smul, inv_mul_cancel₀ (hl₀ i), one_smul] at hdisp
    refine ⟨-((l i)⁻¹*s),?_⟩
    change a i = -((l i)⁻¹*s) • (e (w 0) : Space) + x
    rw [neg_smul, hdisp]
    abel
  let v (i : Fin 3) : Plane := ((w i).re,(w i).im)
  have hlen (i : Fin 3) : squareNorm (v i) = B i := by
    unfold squareNorm
    change (w i).re^2+(w i).im^2 = _
    rw [pow_two, pow_two, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
      show w i = l i • e.symm (d i) from rfl, norm_smul, e.symm.norm_map,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have hv : v 2 = -(v 0+v 1) := by
    apply Prod.ext <;> simp [v,hsum]
  have hJ := (triangle_wedges (v 0) (v 1)).1
  rw [← hv, hlen, hlen, hlen] at hJ
  rw [← hJ]
  exact mul_pos (by norm_num) (sq_pos_of_ne_zero hind)

private def embedPlane : Plane →ₗ[ℝ] Space where
  toFun v := WithLp.toLp 2 ![v.1,v.2,0]
  map_add' v w := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply]
  map_smul' c v := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]

set_option maxHeartbeats 500000 in
/-- Section 6's four-variable result, proved by realizing physical sites,
checking the disc threshold, and applying the geometric result of Section 5. -/
theorem closedEdgeDiscInfeasible_via_geometry : ClosedEdgeDiscInfeasible := by
  intro a b r s
  dsimp only
  let c := 1-a-b
  let J := heron (a^2) (b^2*r^2) (c^2*s^2)
  change a<0 → 0<b → 0<c → 0<r → 0<s → 0<J →
    9*J*moment 2 a b c r s ≤ 8*a*b*c*r^2*s^2 → moment 3 a b c r s<0
  intro ha hb hc hr hs hJ hed
  let l : Fin 3 → ℝ := ![a,b,c]
  let radii : Fin 3 → ℝ := ![1,r,s]
  have hl : ∑ i, l i = 1 := by simp [l, c, Fin.sum_univ_three]
  have hl₀ (i : Fin 3) : l i ≠ 0 := by
    fin_cases i
    · exact ha.ne
    · exact hb.ne'
    · exact hc.ne'
  have hr₀ (i : Fin 3) : 0 < radii i := by
    fin_cases i
    · exact zero_lt_one
    · exact hr
    · exact hs
  obtain ⟨v,hv,hw,hd⟩ := realize_planar_sites l radii hl hl₀ hr₀
    (by simpa [l,radii,J] using hJ)
  let sites := embedPlane ∘ v
  have h_inj : Function.Injective embedPlane := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Space => z 0) h) (congrArg (fun z : Space => z 1) h)
  have haffine : AffineIndependent ℝ sites := hv.map' embedPlane.toAffineMap h_inj
  have hw₀ : ∑ i, l i • sites i = 0 := by
    change (∑ i, l i • embedPlane (v i)) = 0
    simp_rw [← map_smul, ← map_sum, hw, map_zero]
  have hplane : (0:Space) ∈ affineSpan ℝ (range sites) := by
    have h := affineCombination_mem_affineSpan hl sites
    rw [Finset.affineCombination_eq_linear_combination _ sites l hl, hw₀] at h
    exact h
  have hnorm (i : Fin 3) : ‖(0:Space)-sites i‖ = radii i := by
    apply (sq_eq_sq₀ (norm_nonneg _) (hr₀ i).le).mp
    rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simpa [sites,embedPlane,squareNorm] using hd i
  have hsite : (0:Space) ∉ range sites := by
    rintro ⟨i,he⟩
    have hi := hnorm i
    rw [he, sub_zero, norm_zero] at hi
    exact (hr₀ i).ne' hi.symm
  let P := a*b*c*r^2*s^2
  have hneg : P < 0 := by
    unfold P
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ha hb) hc)
        (pow_pos hr 2)) (pow_pos hs 2)
  have hdeficit : 1 - ‖anisotropy l (unitDisplacement sites haffine 0 hplane)‖^2 =
      J*moment 2 a b c r s / P := by
    have h := physical_shape_deficit haffine hplane hsite hl hl₀ hw₀
    dsimp only at h
    simp only [hnorm] at h
    simpa [l,radii,J,P,Fin.sum_univ_three,moment] using h
  have hed' : 9*J*moment 2 a b c r s ≤ 8*P := by
    convert hed using 1
    dsimp only [P]
    ring
  have hbound := (edge_threshold_sign hneg).mp hed'
  rw [← hdeficit] at hbound
  have hXi : ‖anisotropy l (unitDisplacement sites haffine 0 hplane)‖ ≤ 1/3 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by nlinarith only [hbound])
  have hm := closed_edge_disc_negative_moment haffine hplane hsite l hl hw₀ ⟨ha,hb,hc,hXi⟩
  simp only [hnorm] at hm
  simpa [l, radii, Fin.sum_univ_three, moment] using hm

end
end Maxwell
