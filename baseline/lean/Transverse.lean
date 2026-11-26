import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Transverse

/-- The certificate is pointwise on the parameter, hence integrates for arbitrary laws. -/
theorem regular_majorant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (risk exposure : Ω → ℝ) {δ T : ℝ} (hT : 0 ≤ T)
    (hR : Integrable risk μ) (hW : Integrable exposure μ)
    (hp : ∀ᵐ x ∂μ, risk x ≤ T * exposure x)
    (hb : (∫ x, exposure x ∂μ) ≤ δ) :
    (∫ x, risk x ∂μ) ≤ T * δ := by
  have h := integral_mono_ae hR (hW.const_mul T) hp
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left hb hT)

/-- Drift cancellation is literal subtraction of a tangent direction. -/
theorem drift_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z v s : E) (c : ℝ) (hv : ⟪s,v⟫ = 0) :
    ⟪s,z+c • v⟫ = ⟪s,z⟫ := by
  rw [inner_add_right, real_inner_smul_right, hv, mul_zero, add_zero]

/-- Exact rescaling of the least-squares excess in a real inner-product space. -/
theorem moving_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z n : E) {ρ δ η : ℝ} (hη : 0 < η) (he : η = ρ * δ + δ^2/2) :
    (‖δ • z + ρ • n‖^2 - ‖ρ • n‖^2)/2 ≤ η ↔
    (ρ*δ/η)*⟪z,n⟫ + (1-ρ*δ/η)*‖z‖^2 ≤ 1 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  have h : (1-ρ*δ/η)*η = δ^2/2 := by
    field_simp
    linarith
  constructor
  · intro h1
    apply ((mul_le_mul_iff_of_pos_right hη).mp ?_)
    rw [add_mul, mul_right_comm (ρ*δ/η), div_mul_cancel₀ _ hη.ne',
      mul_right_comm (1-ρ*δ/η), h]
    linarith
  · intro h1
    have h2 := mul_le_mul_of_nonneg_right h1 hη.le
    rw [add_mul, mul_right_comm (ρ*δ/η), div_mul_cancel₀ _ hη.ne',
      mul_right_comm (1-ρ*δ/η), h] at h2
    linarith

def slow : ℝ := 205014/29875
def fast : ℝ := 2095744/268875

theorem two_cut_bounds {s f η : ℝ}
    (first : s/8+9*f/32 ≤ 61*η/20)
    (second : 473*s/384+4779*f/8192 ≤ 13*η) :
    s+f ≤ (slow+fast)*η := by
  unfold slow fast
  linarith only [first,second]

theorem optimal_vertex :
    0 < slow ∧ 0 < fast ∧ slow/8+9*fast/32 = 61/20 ∧
    473*slow/384+4779*fast/8192 = 13 ∧
    361*slow/384+1323*fast/8192 < 201/20 := by
  norm_num [slow,fast]

theorem one_shoulder_strict {s f : ℝ}
    (first : s/8+9*f/32 ≤ 61/20)
    (second : 473*s/384+4779*f/8192 ≤ 13)
    (only_one : s=0 ∨ f=0) : s+f < slow+fast := by
  unfold slow fast
  rcases only_one with h|h <;> linarith

end Transverse
end

#print axioms Transverse.regular_majorant
#print axioms Transverse.drift_invariant
#print axioms Transverse.moving_budget
#print axioms Transverse.two_cut_bounds
#print axioms Transverse.optimal_vertex
#print axioms Transverse.one_shoulder_strict
