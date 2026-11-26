import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace GridCertificate
open Finset
open scoped BigOperators

theorem convex_exponential {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p+q=1) (x y : ℝ) :
    Real.exp (p*x+q*y) ≤ p*Real.exp x+q*Real.exp y := by
  exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) hp hq hs

/-- Paired exponentials give a cancellation-free enclosure on any finite rate cell. -/
theorem exponential_chord {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : p+q=1) (x y : ℝ) :
    0 ≤ p*Real.exp x+q*Real.exp y-Real.exp (p*x+q*y) ∧
    p*Real.exp x+q*Real.exp y-Real.exp (p*x+q*y) ≤
      (Real.exp (x/2)-Real.exp (y/2))^2 := by
  have h := convex_exponential hp hq hs x y
  have h' := convex_exponential hq hp (by linarith) x y
  have hm := convex_exponential (p:=1/2) (q:=1/2) (by norm_num) (by norm_num)
    (by norm_num) (p*x+q*y) (q*x+p*y)
  have he : 1/2*(p*x+q*y)+1/2*(q*x+p*y)=(x+y)/2 := by
    rw [show q=1-p by linarith]
    ring
  rw [he] at hm
  have square (v : ℝ) : (Real.exp (v/2))^2 = Real.exp v := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have cross : Real.exp (x/2)*Real.exp (y/2)=Real.exp ((x+y)/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hx := congrArg (fun v : ℝ => v*Real.exp x) hs
  have hy := congrArg (fun v : ℝ => v*Real.exp y) hs
  constructor
  · linarith
  · change (p+q)*Real.exp x=1*Real.exp x at hx
    change (p+q)*Real.exp y=1*Real.exp y at hy
    rw [add_mul,one_mul] at hx hy
    rw [sub_sq, square x, square y, mul_assoc, cross]
    linarith only [hm,h',hx,hy]

/-- The finite witness mixture exactly cancels the excess in every reading. -/
theorem repair_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (y center Δ R : ι → ℝ) (positive : ∀ i, 0 < R i) (i : ι) :
    (y i + Δ i) + (∑ j, Δ j/R j * (center i - (if j=i then R j else 0))) =
    y i + (∑ j, Δ j/R j)*center i := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hh : (∑ j, Δ j/R j * (if j=i then R j else 0)) = Δ i := by
    classical
    simp [mul_ite, (positive i).ne']
  rw [hh]
  ring

/-- A signed row with a one-sided reading error needs compensation only at a positive slope. -/
theorem signed_row {b observed rounded L U ε : ℝ}
    (hl : L ≤ observed) (hu : observed ≤ U)
    (hr : observed ≤ rounded) (he : rounded ≤ observed+ε) :
    b*rounded ≤ max b 0 * (U+ε) - max (-b) 0 * L := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_left hb, max_eq_right (by linarith : -b ≤ 0)]
    simpa using mul_le_mul_of_nonneg_left (he.trans (add_le_add_right hu _)) hb
  · have hneg : b ≤ 0 := le_of_not_ge hb
    rw [max_eq_right hneg, max_eq_left (by linarith : 0 ≤ -b)]
    have h := mul_le_mul_of_nonpos_left (hl.trans hr) hneg
    linarith

end GridCertificate

#print axioms GridCertificate.convex_exponential
#print axioms GridCertificate.exponential_chord
#print axioms GridCertificate.repair_identity
#print axioms GridCertificate.signed_row
