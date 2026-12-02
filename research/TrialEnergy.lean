import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Quadratic energy on an affine constraint. A correction is specified
by its restricted Euler equation; no invertibility assumption is hidden. -/
namespace TrialEnergy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem exactDrop (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (sym : ∀ x y, B x y = B y x) (W : Submodule ℝ E)
    (u d : E) (hd : d ∈ W) (stationary : ∀ h ∈ W, B (u + d) h = 0) :
    B (u + d) (u + d) = B u u - B d d := by
  have he := stationary d hd
  simp only [map_add, LinearMap.add_apply] at he ⊢
  rw [sym d u]
  linarith

/-- Every admissible displacement from the corrected trial raises the energy
by exactly its quadratic energy. Positivity on W gives global minimality. -/
theorem minimumOnSlice (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (sym : ∀ x y, B x y = B y x) (W : Submodule ℝ E)
    (pos : ∀ h ∈ W, 0 ≤ B h h) (v : E)
    (stationary : ∀ h ∈ W, B v h = 0) :
    ∀ h ∈ W, B (v + h) (v + h) = B v v + B h h ∧ B v v ≤ B (v + h) (v + h) := by
  intro h hh
  have hv := stationary h hh
  have hp := pos h hh
  simp only [map_add, LinearMap.add_apply]
  rw [sym h v, hv]
  constructor <;> linarith

/-- Scalar residual estimate for a stationary step: taking t as its norm,
coercivity yields the lower premise and the projected residual gives the upper. -/
theorem residualBound (energy c t residual : ℝ) (hc : 0 < c)
    (coercive : c * t ^ 2 ≤ energy) (residualPair : energy ≤ residual * t) :
    0 ≤ energy ∧ energy ≤ residual ^ 2 / c := by
  constructor
  · exact (mul_nonneg hc.le (sq_nonneg t)).trans coercive
  · apply (le_div_iff₀ hc).2
    have low := mul_le_mul_of_nonneg_left coercive hc.le
    have high := mul_le_mul_of_nonneg_left residualPair hc.le
    nlinarith [sq_nonneg (c * t - residual)]

end TrialEnergy
#print axioms TrialEnergy.exactDrop
#print axioms TrialEnergy.minimumOnSlice


#print axioms TrialEnergy.residualBound
