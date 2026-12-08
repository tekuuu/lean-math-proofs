import Maxwell.Topology.DiscStokes
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The angular form in the manuscript and its pullback along a field. -/

open scoped Real

namespace Maxwell.Stokes

noncomputable section

private def imaginaryProduct : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM).comp (ContinuousLinearMap.mul ℝ ℂ)

/-- The angular form `(-y dx + x dy)/(x²+y²)`, expressed as the imaginary
part of the derivative divided by the complex coordinate. -/
def angularForm : Form ℂ := fun z => imaginaryProduct z⁻¹

theorem angularForm_apply (z v : ℂ) :
    angularForm z v = (v / z).im := by
  simp [angularForm, imaginaryProduct, ContinuousLinearMap.mul_apply', div_eq_mul_inv, mul_comm]

theorem angularForm_coordinates (z v : ℂ) :
    angularForm z v = (-z.im * v.re + z.re * v.im) / (z.re^2+z.im^2) := by
  rw [angularForm_apply, div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im,
    Complex.normSq_apply]
  ring

theorem angularForm_smooth {z : ℂ} (hz : z ≠ 0) : ContDiffAt ℝ 1 angularForm z :=
  imaginaryProduct.contDiff.contDiffAt.comp z (contDiffAt_inv ℝ hz)

theorem angularForm_closed {z : ℂ} (hz : z ≠ 0) (u v : ℂ) :
    exterior angularForm z u v = 0 := by
  have hinv := (hasDerivAt_inv hz).hasFDerivAt.restrictScalars ℝ
  have h := (imaginaryProduct.hasFDerivAt.comp z hinv).fderiv
  change fderiv ℝ angularForm z =
    imaginaryProduct.comp (((1 : ℂ →L[ℂ] ℂ).smulRight (-(z^2)⁻¹)).restrictScalars ℝ) at h
  unfold exterior
  rw [h]
  simp only [imaginaryProduct, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
    ContinuousLinearMap.mul_apply', smul_eq_mul]
  rw [show u * -(z^2)⁻¹ * v = v * -(z^2)⁻¹ * u by ring, sub_self]

theorem angularPullback_smooth {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hz : f z ≠ 0) :
    ContDiffAt ℝ 1 (pullback angularForm f) z :=
  ((angularForm_smooth hz).comp z (hf.of_le (by decide))).clm_comp
    (hf.fderiv_right (by decide))

theorem angularPullback_closed {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiffAt ℝ 2 f z) (hz : f z ≠ 0) :
    exterior (pullback angularForm f) z 1 Complex.I = 0 := by
  rw [exterior_pullback (angularForm_smooth hz |>.differentiableAt one_ne_zero) hf,
    angularForm_closed hz]

/-- A nonzero real factor changes only the real part of the logarithmic
derivative, so the angular pullback is unchanged. -/
theorem angularPullback_real_smul {f : ℂ → ℂ} {a : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (ha : DifferentiableAt ℝ a z)
    (hz : f z ≠ 0) (ha₀ : a z ≠ 0) (v : ℂ) :
    pullback angularForm (fun w => a w • f w) z v = pullback angularForm f z v := by
  simp only [pullback, ContinuousLinearMap.comp_apply, angularForm_apply]
  rw [fderiv_fun_smul ha hf]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Complex.real_smul]
  have hne : (a z : ℂ) ≠ 0 := by exact_mod_cast ha₀
  have he :
      ((↑(a z) * fderiv ℝ f z v + ↑(fderiv ℝ a z v) * f z) / (↑(a z) * f z) : ℂ) =
        fderiv ℝ f z v / f z + ((fderiv ℝ a z v / a z : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [he, Complex.add_im, Complex.ofReal_im, add_zero]

end
end Maxwell.Stokes
