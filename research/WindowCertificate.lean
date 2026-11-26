import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Algebraic checks for the supplemental interval example and for widening a
point certificate. The expectation step for arbitrary laws is given in the
text by integration. These lemmas are separate from the three core proofs. -/
namespace WindowCertificate

/-- Integrating a pointwise lower bound on an event gives the certificate.
This version allows any positive linear expectation represented by an operator. -/
theorem widen {α : Type*} (E : (α → ℝ) → ℝ) (I : Set α) [DecidablePred (· ∈ I)]
    (q : α → ℝ) (m U : ℝ) (hm : 0 < m)
    (mono : ∀ f g : α → ℝ, (∀ x, f x ≤ g x) → E f ≤ E g)
    (scale : ∀ c : ℝ, ∀ f : α → ℝ, E (fun x => c * f x) = c * E f)
    (nonneg : ∀ x, 0 ≤ q x) (onWindow : ∀ x ∈ I, m ≤ q x)
    (cost : E q ≤ U) : E (fun x => if x ∈ I then 1 else 0) ≤ U / m := by
  let ind : α → ℝ := fun x => if x ∈ I then 1 else 0
  have h : E (fun x => m * ind x) ≤ E q := by
    apply mono
    intro x
    by_cases hx : x ∈ I
    · simpa [ind, hx] using onWindow x hx
    · simpa [ind, hx] using nonneg x
  have h' : m * E ind ≤ U := (scale m ind ▸ h).trans cost
  exact (le_div_iff₀ hm).2 (by simpa [mul_comm] using h')

noncomputable def Q (y : ℝ) : ℝ := (y^2 - 9/4)^2 / 4
theorem majorant_nonnegative (y : ℝ) : 0 ≤ Q y := by unfold Q; positivity
theorem majorant_on_interval (y : ℝ) (h : y^2 ≤ 1/4) : 1 ≤ Q y := by
  unfold Q
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 17/4-y^2 by linarith)]
theorem certificate_cost : ((31/16 : ℝ) - 9/2 * 1 + 81/16) / 4 = 5/8 := by norm_num
theorem witness_second : (5/8 : ℝ)*(1/2)^2 + 3/8*(3/2)^2 = 1 := by norm_num
theorem witness_fourth : (5/8 : ℝ)*(1/2)^4 + 3/8*(3/2)^4 = 31/16 := by norm_num
theorem outside_second : (240/289 : ℝ)*(9/16) + 49/289*(22/7) = 1 := by norm_num
theorem outside_fourth : (240/289 : ℝ)*(9/16)^2 + 49/289*(22/7)^2 = 31/16 := by norm_num
theorem point_kernel (u : ℝ) (hu : u ≤ 1/4) :
    37/20 ≤ 1 + u + (16/15)*(u-1)^2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ 13/15 - (16/15)*u by linarith)]
theorem strict_gap : (20/37 : ℝ) < 5/8 := by norm_num

end WindowCertificate
#print axioms WindowCertificate.widen
#print axioms WindowCertificate.majorant_nonnegative
#print axioms WindowCertificate.majorant_on_interval
#print axioms WindowCertificate.certificate_cost
#print axioms WindowCertificate.witness_second
#print axioms WindowCertificate.witness_fourth
#print axioms WindowCertificate.outside_second
#print axioms WindowCertificate.outside_fourth
#print axioms WindowCertificate.point_kernel
#print axioms WindowCertificate.strict_gap
