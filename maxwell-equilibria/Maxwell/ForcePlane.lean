import Maxwell

namespace Maxwell

noncomputable section

abbrev Plane := ℝ × ℝ

def squareNorm (z : Plane) : ℝ := z.1^2 + z.2^2
def planeDot (z v : Plane) : ℝ := z.1*v.1 + z.2*v.2
def wedge (z v : Plane) : ℝ := z.1*v.2 - z.2*v.1

def forceQuadratic (f e : Plane) : ℝ :=
  (3 * planeDot f e ^ 2 - squareNorm f * squareNorm e) *
    squareNorm f ^ (-1/4 : ℝ)

theorem squareNorm_nonnegative (z : Plane) : 0 ≤ squareNorm z := by
  unfold squareNorm
  positivity

theorem scale_pos {k : ℝ} (hk : k ≠ 0) : 0 < k^2 * (k^2) ^ (-1/4 : ℝ) :=
  mul_pos (sq_pos_of_ne_zero hk) (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hk) _)

theorem scale_formula {k : ℝ} (hk : 0 < k) :
    k^2 * (k^2) ^ (-1/4 : ℝ) = k * k ^ (1/2 : ℝ) := by
  calc
    _ = k^((2:ℝ)+2*(-1/4)) := by
      have hexp := Real.rpow_natCast_mul (n := 2) hk.le (-1/4)
      norm_num at hexp
      have htwo : k ^ (2:ℝ) = k ^ (2:ℕ) := by exact_mod_cast Real.rpow_natCast k 2
      rw [Real.rpow_add hk, htwo]
      norm_num
      rw [← hexp]
      exact Or.inl rfl
    _ = k^((1:ℝ)+1/2) := by norm_num
    _ = _ := by rw [Real.rpow_add hk, Real.rpow_one]

theorem forceQuadratic_smul (k : ℝ) (f e : Plane) :
    forceQuadratic (k • f) e = (k^2 * (k^2) ^ (-1/4 : ℝ)) * forceQuadratic f e := by
  have hnorm : squareNorm (k • f) = k^2 * squareNorm f := by
    simp only [squareNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hdot : planeDot (k • f) e = k * planeDot f e := by
    simp only [planeDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  unfold forceQuadratic
  rw [hnorm, hdot, Real.mul_rpow (sq_nonneg k) (squareNorm_nonnegative f)]
  ring

theorem forceQuadratic_on_line (d s : ℝ) (e : Plane) :
    forceQuadratic (d • (s, (1 : ℝ))) e =
      (d^2 * (d^2) ^ (-1/4 : ℝ)) * directional e.1 e.2 s := by
  rw [forceQuadratic_smul]
  congr 1
  change (3*(s*e.1+1*e.2)^2-(s^2+(1:ℝ)^2)*(e.1^2+e.2^2)) *
    (s^2+(1:ℝ)^2)^(-1/4 : ℝ) =
    (3*(e.1*s+e.2)^2-(e.1^2+e.2^2)*(1+s^2))*(1+s^2)^(-1/4 : ℝ)
  norm_num
  rw [add_comm (s^2) 1]
  ring

private def rotation (u v : ℝ) (z : Plane) : Plane :=
  (u*z.1+v*z.2, -v*z.1+u*z.2)

private theorem rotated_norm (u v : ℝ) (z : Plane) :
    squareNorm (rotation u v z) = (u^2+v^2)*squareNorm z := by
  unfold squareNorm rotation
  ring

private theorem rotated_dot (u v : ℝ) (z e : Plane) :
    planeDot (rotation u v z) (rotation u v e) = (u^2+v^2)*planeDot z e := by
  unfold planeDot rotation
  ring

private theorem rotated_quadratic (u v : ℝ) (f e : Plane) :
    forceQuadratic (rotation u v f) (rotation u v e) =
      ((u^2+v^2)^2 * (u^2+v^2) ^ (-1/4 : ℝ)) * forceQuadratic f e := by
  unfold forceQuadratic
  rw [rotated_norm, rotated_norm, rotated_dot,
    Real.mul_rpow (by positivity : 0 ≤ u^2+v^2) (squareNorm_nonnegative f)]
  ring

/-- Trace of the planar matrix associated with a single force vector. -/
def forceTrace (f : Plane) : ℝ := squareNorm f ^ (3/4 : ℝ)

/-- The force-line calculation gives a negative direction and, at neutrality,
a strictly positive trace. In the neutral case both use the same line
coordinates and the two scalar Jensen inequalities. -/
theorem force_plane_direction_and_neutral_trace {c b₂ b₃ : ℝ} {f₁ f₂ f₃ : Plane}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (htotal : c ≤ b₂+b₃)
    (hforce : c • f₁ = b₂ • f₂+b₃ • f₃) (hind : wedge f₂ f₃ ≠ 0) :
    (∃ e : Plane, -c*forceQuadratic f₁ e + b₂*forceQuadratic f₂ e +
      b₃*forceQuadratic f₃ e < 0) ∧
    (c = b₂+b₃ → 0 < -c*forceTrace f₁ + b₂*forceTrace f₂ + b₃*forceTrace f₃) := by
  let u := f₂.1-f₃.1
  let v := f₂.2-f₃.2
  let L := u^2+v^2
  let d := wedge f₂ f₃
  have hd : d ≠ 0 := hind
  have hL : 0 < L := by
    by_contra! hn
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, show L = u^2+v^2 from rfl]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, show L = u^2+v^2 from rfl]
    have he : f₂ = f₃ := Prod.ext (sub_eq_zero.mp hu) (sub_eq_zero.mp hv)
    apply hind
    simp [he, wedge, mul_comm]
  let x := (rotation u v f₂).1/d
  let y := (rotation u v f₃).1/d
  have hx : rotation u v f₂ = d • (x,(1:ℝ)) := by
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul, x]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul, mul_one, rotation, u, v, d, wedge]
      ring
  have hy : rotation u v f₃ = d • (y,(1:ℝ)) := by
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul, y]
      field_simp
    · simp only [Prod.smul_snd, smul_eq_mul, mul_one, rotation, u, v, d, wedge]
      ring
  have hxy : x ≠ y := by
    intro h
    have h₁ := congrArg Prod.fst (hx.trans (h ▸ hy).symm)
    change u*f₂.1+v*f₂.2 = u*f₃.1+v*f₃.2 at h₁
    have hz : L = 0 := by dsimp [L, u, v] at *; nlinarith
    exact hL.ne' hz
  let w := b₂/(b₂+b₃)
  let k := (b₂+b₃)/c
  let h := w*x+(1-w)*y
  have hs : 0 < b₂+b₃ := add_pos hb₂ hb₃
  have hw : 0 < w := div_pos hb₂ hs
  have hw' : w < 1 := (div_lt_one hs).2 (by linarith)
  have hk : 1 ≤ k := (le_div_iff₀ hc).2 (by simpa using htotal)
  have hk' : 0 < k := by linarith
  have hrot : c • rotation u v f₁ = b₂ • rotation u v f₂ + b₃ • rotation u v f₃ := by
    have h₁ := congrArg Prod.fst hforce
    have h₂ := congrArg Prod.snd hforce
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂
    apply Prod.ext <;>
      simp only [rotation, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    · linear_combination u*h₁ + v*h₂
    · linear_combination -v*h₁ + u*h₂
  have hb₂' : (b₂+b₃)*w = b₂ := by dsimp [w]; field_simp
  have hb₃' : (b₂+b₃)*(1-w) = b₃ := by dsimp [w]; field_simp; ring
  have hck : c*k = b₂+b₃ := by dsimp [k]; field_simp
  have hmean : (b₂+b₃)*h = b₂*x+b₃*y := by
    calc
      _ = ((b₂+b₃)*w)*x+((b₂+b₃)*(1-w))*y := by unfold h; ring
      _ = _ := by rw [hb₂', hb₃']
  have hz : rotation u v f₁ = k • (d • (h,(1:ℝ))) := by
    rw [hx, hy] at hrot
    have h₁ := congrArg Prod.fst hrot
    have h₂ := congrArg Prod.snd hrot
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at h₁ h₂
    apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · apply mul_left_cancel₀ hc.ne'
      rw [h₁, ← mul_assoc c k, hck]
      linear_combination -d*hmean
    · apply mul_left_cancel₀ hc.ne'
      rw [h₂, ← mul_assoc c k, hck]
      ring
  have hU : 1 ≤ k ^ (1/2 : ℝ) := Real.one_le_rpow hk (by norm_num)
  obtain ⟨ex, ey, hsign⟩ :
      ∃ ex ey : ℝ, w*directional ex ey x+(1-w)*directional ex ey y-
        k^(1/2 : ℝ)*directional ex ey h < 0 := by
    by_cases hk₁ : k = 1
    · exact ⟨0,1,by simpa [hk₁] using (neutral_hessian_signs hxy hw hw' (h := h) rfl).1⟩
    · exact negative_direction_on_force_line hxy hw hw' hU (h := h) rfl
  let e' : Plane := (ex,ey)
  let e : Plane := L⁻¹ • rotation u (-v) e'
  have he : rotation u v e = e' := by
    apply Prod.ext <;> simp only [e, rotation, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      field_simp [hL.ne'] <;> dsimp [L] <;> ring
  have hRi (f : Plane) :
      forceQuadratic (rotation u v f) e' =
        (L^2*L^(-1/4 : ℝ))*forceQuadratic f e := by
    rw [← he, rotated_quadratic]
  have hneg :
      -c*forceQuadratic (rotation u v f₁) e' +
      b₂*forceQuadratic (rotation u v f₂) e' +
      b₃*forceQuadratic (rotation u v f₃) e' < 0 := by
    rw [hz, hx, hy, forceQuadratic_smul k, scale_formula hk',
      forceQuadratic_on_line, forceQuadratic_on_line, forceQuadratic_on_line]
    have hm := mul_neg_of_pos_of_neg (mul_pos hs (scale_pos hd)) hsign
    change (b₂+b₃)*(d^2*(d^2)^(-1/4 : ℝ)) *
      (w*directional e'.1 e'.2 x+(1-w)*directional e'.1 e'.2 y-
        k^(1/2 : ℝ)*directional e'.1 e'.2 h) < 0 at hm
    convert hm using 1
    ring_nf
    linear_combination
      (d^2*(d^2)^(-1/4 : ℝ)*directional e'.1 e'.2 x)*(-hb₂') +
      (d^2*(d^2)^(-1/4 : ℝ)*directional e'.1 e'.2 y)*(-hb₃') +
      (d^2*(d^2)^(-1/4 : ℝ)*k^(1/2 : ℝ)*directional e'.1 e'.2 h)*(-hck)
  rw [hRi, hRi, hRi] at hneg
  have hscale : 0 < L^2*L^(-1/4 : ℝ) :=
    mul_pos (sq_pos_of_pos hL) (Real.rpow_pos_of_pos hL _)
  constructor
  · refine ⟨e, ?_⟩
    by_contra! hnonneg
    apply (not_lt_of_ge (mul_nonneg hscale.le hnonneg))
    convert hneg using 1
    ring
  · intro hneutral
    have hk₁ : k = 1 := by
      change (b₂+b₃)/c = 1
      rw [← hneutral, div_self hc.ne']
    have hTrace := (neutral_hessian_signs hxy hw hw' (h := h) rfl).2
    have hrotTrace (f : Plane) :
        forceTrace (rotation u v f) = L^(3/4 : ℝ) * forceTrace f := by
      rw [forceTrace, rotated_norm, Real.mul_rpow hL.le (squareNorm_nonnegative f), forceTrace]
    have hlineTrace (s : ℝ) :
        forceTrace (d • (s,(1:ℝ))) = (d^2)^(3/4 : ℝ) * traceOnLine s := by
      have heq : squareNorm (d • (s,(1:ℝ))) = d^2 * (1+s^2) := by
        simp only [squareNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [forceTrace, heq, Real.mul_rpow (by positivity) (by positivity)]
      rfl
    have hpos :
        0 < -c*forceTrace (rotation u v f₁) + b₂*forceTrace (rotation u v f₂) +
          b₃*forceTrace (rotation u v f₃) := by
      rw [hz, hx, hy, hk₁, one_smul, hlineTrace, hlineTrace, hlineTrace]
      have hm := mul_pos
        (mul_pos hs (Real.rpow_pos_of_pos (sq_pos_of_ne_zero hd) (3/4 : ℝ))) hTrace
      convert hm using 1
      ring_nf
      linear_combination
        ((d^2)^(3/4 : ℝ)*traceOnLine x)*(-hb₂') +
        ((d^2)^(3/4 : ℝ)*traceOnLine y)*(-hb₃') +
        ((d^2)^(3/4 : ℝ)*traceOnLine h)*(-hneutral)
    rw [hrotTrace, hrotTrace, hrotTrace] at hpos
    have hp : 0 < L^(3/4 : ℝ) * (-c*forceTrace f₁ + b₂*forceTrace f₂ + b₃*forceTrace f₃) := by
      convert hpos using 1
      ring
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hL.le _) hn)) hp

/-- The negative-direction conclusion used for a general mixed-sign
equilibrium with nonnegative total charge. -/
theorem force_plane_negative_direction {c b₂ b₃ : ℝ} {f₁ f₂ f₃ : Plane}
    (hc : 0 < c) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (htotal : c ≤ b₂+b₃)
    (hforce : c • f₁ = b₂ • f₂+b₃ • f₃) (hind : wedge f₂ f₃ ≠ 0) :
    ∃ e : Plane, -c*forceQuadratic f₁ e + b₂*forceQuadratic f₂ e +
      b₃*forceQuadratic f₃ e < 0 :=
  (force_plane_direction_and_neutral_trace hc hb₂ hb₃ htotal hforce hind).1

end
end Maxwell

#print axioms Maxwell.force_plane_negative_direction
