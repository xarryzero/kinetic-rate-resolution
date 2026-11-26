import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sharp size of a rank-one subtraction from a positive semidefinite form,
when the prescribed functional is represented by a vector of positive energy. -/

namespace PointGram

theorem rankOneThreshold {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    (hpos : ∀ x, 0 ≤ B x x) (v : E) (hv : 0 < B v v) (p : ℝ) :
    (∀ x, p * (B v x)^2 ≤ B x x) ↔ p ≤ 1 / B v v := by
  constructor
  · intro h
    have atv := h v
    apply (le_div_iff₀ hv).2
    by_contra! h'
    have hgt := mul_lt_mul_of_pos_right h' hv
    nlinarith only [atv, hgt]
  · intro hp x
    let t := B v x / B v v
    have he := hpos (x - t • v)
    simp [map_sub, map_smul, hsym x v, smul_eq_mul] at he
    have ht : t * B v v = B v x := div_mul_cancel₀ _ hv.ne'
    have hc : (B v x)^2 ≤ B x x * B v v := by
      calc
        (B v x)^2 = (2 * t * B v x - t * (t * B v v)) * B v v := by
          rw [ht]
          calc
            (B v x)^2 = (B v x) * (t * B v v) := by rw [ht, pow_two]
            _ = _ := by ring
        _ ≤ B x x * B v v := by
          apply mul_le_mul_of_nonneg_right _ hv.le
          linarith
    calc
      p * (B v x)^2 ≤ (1 / B v v) * (B v x)^2 :=
        mul_le_mul_of_nonneg_right hp (sq_nonneg _)
      _ ≤ B x x := by
        rw [div_mul_eq_mul_div, one_mul]
        exact (div_le_iff₀ hv).2 hc

end PointGram

#print axioms PointGram.rankOneThreshold
