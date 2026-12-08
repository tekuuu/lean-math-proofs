import Maxwell.Edge
import Maxwell.NeutralIndex

/-! The anisotropy and Hessian description of the closed edge discs
in Section 5 of the manuscript. -/

open Set
open scoped BigOperators RealInnerProductSpace

namespace Maxwell

open NeutralIndex

noncomputable section

/-- The complex anisotropy of weighted unit displacement vectors.
Squaring a unit complex number doubles its argument. -/
def anisotropy (l : Fin 3 → ℝ) (u : Fin 3 → ℂ) : ℂ :=
  ∑ i, (l i : ℂ) * u i ^ 2

/-- The entries of the symmetric matrix `M = ∑ λᵢ uᵢ uᵢᵀ`. -/
def momentXX (l : Fin 3 → ℝ) (u : Fin 3 → ℂ) : ℝ :=
  ∑ i, l i * (u i).re ^ 2

def momentXY (l : Fin 3 → ℝ) (u : Fin 3 → ℂ) : ℝ :=
  ∑ i, l i * (u i).re * (u i).im

def momentYY (l : Fin 3 → ℝ) (u : Fin 3 → ℂ) : ℝ :=
  ∑ i, l i * (u i).im ^ 2

theorem moment_trace {l : Fin 3 → ℝ} {u : Fin 3 → ℂ}
    (hl : ∑ i, l i = 1) (hu : ∀ i, ‖u i‖ = 1) :
    momentXX l u + momentYY l u = 1 := by
  rw [momentXX, momentYY, ← Finset.sum_add_distrib, ← hl]
  apply Finset.sum_congr rfl
  intro i _
  have h := Complex.sq_norm (u i)
  rw [hu i, one_pow, Complex.normSq_apply] at h
  have he : (u i).re ^ 2 + (u i).im ^ 2 = 1 := by nlinarith only [h]
  rw [← mul_add, he, mul_one]

theorem anisotropy_re (l : Fin 3 → ℝ) (u : Fin 3 → ℂ) :
    (anisotropy l u).re = momentXX l u - momentYY l u := by
  rw [anisotropy, momentXX, momentYY, ← Finset.sum_sub_distrib, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_two, Complex.mul_re]
  ring

theorem anisotropy_im (l : Fin 3 → ℝ) (u : Fin 3 → ℂ) :
    (anisotropy l u).im = 2 * momentXY l u := by
  rw [anisotropy, momentXY, Finset.mul_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [pow_two, Complex.mul_re, Complex.mul_im]
  ring

theorem anisotropy_det {l : Fin 3 → ℝ} {u : Fin 3 → ℂ}
    (hl : ∑ i, l i = 1) (hu : ∀ i, ‖u i‖ = 1) :
    4 * (momentXX l u * momentYY l u - momentXY l u ^ 2) = 1 - ‖anisotropy l u‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, anisotropy_re, anisotropy_im]
  nlinarith only [congrArg (fun t : ℝ => t ^ 2) (moment_trace hl hu)]

/-- The roots of the characteristic polynomial of the canonical Hessian. -/
theorem canonical_roots {l : Fin 3 → ℝ} {u : Fin 3 → ℂ}
    (hl : ∑ i, l i = 1) (hu : ∀ i, ‖u i‖ = 1) (t : ℝ) :
    (3 * momentXX l u - 1 - t) * (3 * momentYY l u - 1 - t) -
      (3 * momentXY l u) ^ 2 = 0 ↔
    t = (1 + 3 * ‖anisotropy l u‖) / 2 ∨ t = (1 - 3 * ‖anisotropy l u‖) / 2 := by
  have he :
      4 * ((3 * momentXX l u - 1 - t) * (3 * momentYY l u - 1 - t) -
        (3 * momentXY l u) ^ 2) =
      (2 * t - 1 - 3 * ‖anisotropy l u‖) * (2 * t - 1 + 3 * ‖anisotropy l u‖) := by
    linear_combination 9 * anisotropy_det hl hu - 12 * (1 + t) * moment_trace hl hu
  constructor
  · intro h
    rw [h, mul_zero, eq_comm, mul_eq_zero] at he
    exact he.imp (by intro h; linarith) (by intro h; linarith)
  · rintro (h | h)
    · rw [show 2 * t - 1 - 3 * ‖anisotropy l u‖ = 0 by linarith only [h], zero_mul] at he
      linarith only [he]
    · rw [show 2 * t - 1 + 3 * ‖anisotropy l u‖ = 0 by linarith only [h], mul_zero] at he
      linarith only [he]

private theorem trace_one_form_iff {A B C : ℝ} (ht : A + C = 1) :
    (∀ x y : ℝ, 0 ≤ A*x^2 + 2*B*x*y + C*y^2) ↔ 0 ≤ A*C - B^2 := by
  refine ⟨fun h => ?_, fun h => nonnegative_form_of_trace_one ht h⟩
  have hA : 0 ≤ A := by simpa using h 1 0
  rcases hA.eq_or_lt with he | hp
  · have hn (x : ℝ) : 0 ≤ 2 * B * x + C := by simpa [← he] using h x 1
    have heB := hn (-B * (|C| + 1) / B^2)
    by_cases hb : B = 0
    · simp [← he, hb]
    · have hx : 2 * B * (-B * (|C| + 1) / B^2) = -2 * (|C| + 1) := by
        field_simp
      rw [hx] at heB
      linarith only [heB, le_abs_self C, abs_nonneg C]
  · have hy := h (-B) A
    have heq : A * (-B)^2 + 2*B*(-B)*A + C*A^2 = A * (A*C - B^2) := by ring
    rw [heq] at hy
    exact nonneg_of_mul_nonneg_right hy hp

theorem anisotropy_le_iff_nonnegative {l : Fin 3 → ℝ} {u : Fin 3 → ℂ}
    (hl : ∑ i, l i = 1) (hu : ∀ i, ‖u i‖ = 1) :
    ‖anisotropy l u‖ ≤ 1 / 3 ↔
      ∀ x y : ℝ, 0 ≤ (3 * momentXX l u - 1) * x^2 +
        2 * (3 * momentXY l u) * x * y + (3 * momentYY l u - 1) * y^2 := by
  rw [trace_one_form_iff (by linarith only [moment_trace hl hu])]
  have he :
      4 * ((3 * momentXX l u - 1) * (3 * momentYY l u - 1) - (3 * momentXY l u)^2) =
      1 - 9 * ‖anisotropy l u‖^2 := by
    linear_combination 9 * anisotropy_det hl hu - 12 * moment_trace hl hu
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1 / 3)]
  constructor <;> intro h <;> nlinarith only [he, h]

/-- A unit displacement in the oriented orthonormal coordinates of the charge plane. -/
def unitDisplacement (a : Fin 3 → Space) (ha : AffineIndependent ℝ a) (x : Space)
    (hx : x ∈ affineSpan ℝ (range a)) (i : Fin 3) : ℂ :=
  ‖x - a i‖⁻¹ • (planeAxes a ha).symm ⟨x - a i, tangent_displacement hx i⟩

theorem norm_unitDisplacement {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) (i : Fin 3) :
    ‖unitDisplacement a ha x hx i‖ = 1 := by
  have hr : 0 < ‖x - a i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hsite ⟨i, h.symm⟩)
  rw [unitDisplacement, norm_smul, (planeAxes a ha).symm.norm_map, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr)]
  exact inv_mul_cancel₀ hr.ne'

private theorem canonical_quadratic {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) {l : Fin 3 → ℝ} (hl : ∑ i, l i = 1) (z : ℂ) :
    let e : Space := planeAxes a ha z
    let u := unitDisplacement a ha x hx
    iteratedFDeriv ℝ 2 (potential (fun i => l i * ‖x-a i‖^3) a) x ![e,e] =
      (3 * momentXX l u - 1) * z.re^2 + 2 * (3 * momentXY l u) * z.re * z.im +
        (3 * momentYY l u - 1) * z.im^2 := by
  intro e u
  rw [hessian_eq_inner _ _ _ _ _ hsite]
  simp only [potentialHessian, sum_apply, sum_inner]
  have hnorm : ‖e‖ = ‖z‖ := (planeAxes a ha).norm_map z
  have hsource (i : Fin 3) :
      ⟪sourceHessian (l i * ‖x - a i‖^3) (x - a i) e, e⟫ =
        l i * (3 * ((u i).re * z.re + (u i).im * z.im)^2 - (z.re^2 + z.im^2)) := by
    let d := (planeAxes a ha).symm ⟨x-a i, tangent_displacement hx i⟩
    have hr : ‖x-a i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h => hsite ⟨i, h.symm⟩)
    have hi : ⟪x-a i, e⟫ = ⟪d,z⟫ := by
      rw [← (planeAxes a ha).inner_map_map]
      simp [d, e]
    have hid : ⟪d,z⟫ = ‖x-a i‖ * ((u i).re * z.re + (u i).im * z.im) := by
      change ⟪d,z⟫ = ‖x-a i‖ *
        (((‖x-a i‖⁻¹:ℝ) • d).re * z.re + ((‖x-a i‖⁻¹:ℝ) • d).im * z.im)
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul]
      field_simp
      ring
    rw [sourceHessian_bilinear, hi, hid, real_inner_self_eq_norm_sq, hnorm,
      Complex.sq_norm, Complex.normSq_apply]
    field_simp
  simp_rw [hsource]
  simp only [momentXX, momentXY, momentYY]
  have hcombine : (∑ i, l i * (3 * ((u i).re * z.re + (u i).im * z.im)^2 -
      (z.re^2 + z.im^2))) =
      3 * (∑ i, l i * (u i).re^2) * z.re^2 +
      2 * (3 * ∑ i, l i * (u i).re * (u i).im) * z.re * z.im +
      3 * (∑ i, l i * (u i).im^2) * z.im^2 -
      (∑ i, l i) * (z.re^2 + z.im^2) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hcombine, hl]
  ring

/-- The manuscript's anisotropy criterion for the physical Coulomb Hessian. -/
theorem canonical_hessian_iff_anisotropy {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) {l : Fin 3 → ℝ} (hl : ∑ i, l i = 1) :
    ‖anisotropy l (unitDisplacement a ha x hx)‖ ≤ 1 / 3 ↔
      ∀ e ∈ (affineSpan ℝ (range a)).direction, 0 ≤
        iteratedFDeriv ℝ 2 (potential (fun i => l i * ‖x-a i‖^3) a) x ![e,e] := by
  rw [anisotropy_le_iff_nonnegative hl (norm_unitDisplacement ha hx hsite)]
  constructor
  · intro h e he
    let z := (planeAxes a ha).symm ⟨e, he⟩
    have hq := canonical_quadratic ha hx hsite hl z
    simp only [z, LinearIsometryEquiv.apply_symm_apply] at hq
    rw [hq]
    exact h z.re z.im
  · intro h r s
    let z : ℂ := ⟨r,s⟩
    have hq := h (planeAxes a ha z) (planeAxes a ha z).property
    rw [canonical_quadratic ha hx hsite hl z] at hq
    exact hq

/-- The closed edge disc in the chamber opposite site 0, described by the
weak sublevel of the doubled-angle anisotropy in that chamber. -/
def InClosedEdgeDisc {a : Fin 3 → Space} {x : Space} (ha : AffineIndependent ℝ a)
    (hx : x ∈ affineSpan ℝ (range a)) (l : Fin 3 → ℝ) : Prop :=
  l 0 < 0 ∧ 0 < l 1 ∧ 0 < l 2 ∧ ‖anisotropy l (unitDisplacement a ha x hx)‖ ≤ 1 / 3

/-- The anisotropy sublevel agrees with Kintali's weak shape threshold
\`H = 4 det M ≥ 8/9\` in the specified edge chamber. -/
theorem closed_edge_disc_iff_shape_threshold {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) {l : Fin 3 → ℝ} (hl : ∑ i, l i = 1) :
    let u := unitDisplacement a ha x hx
    InClosedEdgeDisc ha hx l ↔ l 0 < 0 ∧ 0 < l 1 ∧ 0 < l 2 ∧
      8/9 ≤ 4 * (momentXX l u * momentYY l u - momentXY l u^2) := by
  intro u
  have hu := norm_unitDisplacement ha hx hsite
  have hdet := anisotropy_det hl hu
  change (l 0 < 0 ∧ 0 < l 1 ∧ 0 < l 2 ∧ ‖anisotropy l u‖ ≤ 1/3) ↔ _
  rw [hdet, ← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/3)]
  have he : ‖anisotropy l u‖^2 ≤ (1/3:ℝ)^2 ↔ 8/9 ≤ 1 - ‖anisotropy l u‖^2 := by
    constructor <;> intro h <;> linarith only [h]
  rw [he]

/-- The strict cubic-moment inequality on the closed edge disc. The weak
anisotropy bound includes its level-set boundary. -/
theorem closed_edge_disc_negative_moment {a : Fin 3 → Space} {x : Space}
    (ha : AffineIndependent ℝ a) (hx : x ∈ affineSpan ℝ (range a))
    (hsite : x ∉ range a) (l : Fin 3 → ℝ) (hl : ∑ i, l i = 1)
    (haffine : ∑ i, l i • a i = x) (hdisc : InClosedEdgeDisc ha hx l) :
    ∑ i, l i * ‖x-a i‖^3 < 0 := by
  rcases hdisc with ⟨h₀,h₁,h₂,hd⟩
  exact canonical_hessian_implies_negative_moment ha hsite l hl haffine h₀ h₁ h₂
    ((canonical_hessian_iff_anisotropy ha hx hsite hl).mp hd)

end
end Maxwell
