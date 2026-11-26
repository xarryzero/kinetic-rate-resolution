import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace ThreeAtom

noncomputable section

def plusSite (r : ℝ) := (5 + r) / 16
def minusSite (r : ℝ) := (5 - r) / 16
def plusWeight (r : ℝ) := 17/74 - 245/(74*r)
def minusWeight (r : ℝ) := 17/74 + 245/(74*r)
def queriedMass : ℝ := 20/37

/-- Contribution of the unqueried sites to a moment. -/
def pairMoment (r : ℝ) (n : ℕ) : ℝ :=
  plusWeight r * plusSite r ^ n + minusWeight r * minusSite r ^ n

def moment (r : ℝ) (n : ℕ) : ℝ := queriedMass * (1/2)^n + pairMoment r n

theorem sqrtBounds : 24 < Real.sqrt 601 ∧ Real.sqrt 601 < 25 := by
  have hs : Real.sqrt 601 ^ 2 = 601 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 601 := Real.sqrt_nonneg _
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 24 + Real.sqrt 601 by positivity)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.sqrt 601 + 25 by positivity)]

/-- Strictly ordered physical sites; both auxiliary sites are outside the window. -/
theorem sites {r : ℝ} (h24 : 24 < r) (h25 : r < 25) :
    -2 < minusSite r ∧ minusSite r < -(1/2) ∧ 1/2 < plusSite r ∧ plusSite r < 2 := by
  unfold minusSite plusSite
  constructor <;> try linarith
  constructor <;> try linarith
  constructor <;> linarith

theorem positiveWeights {r : ℝ} (hr : 24 < r) :
    0 < minusWeight r ∧ 0 < queriedMass ∧ 0 < plusWeight r := by
  have hr0 : 0 < r := by linarith
  have hden : 0 < 74*r := by positivity
  have hs : 245/(74*r) < 17/74 := (div_lt_iff₀ hden).2 (by linarith)
  unfold minusWeight queriedMass plusWeight
  exact ⟨by positivity, by norm_num, sub_pos.mpr hs⟩

theorem pairZero (r : ℝ) : pairMoment r 0 = 17/37 := by
  unfold pairMoment plusWeight minusWeight
  simp only [pow_zero, mul_one]
  ring

theorem pairOne {r : ℝ} (hr : r ≠ 0) : pairMoment r 1 = -(10/37) := by
  unfold pairMoment plusWeight minusWeight plusSite minusSite
  simp only [pow_one]
  field_simp
  ring

theorem recurrence {r : ℝ} (hr : r^2 = 601) (j : ℕ) :
    pairMoment r (j+2) = (5/8)*pairMoment r (j+1) + (9/4)*pairMoment r j := by
  have hp : plusSite r ^ 2 = 5/8 * plusSite r + 9/4 := by
    unfold plusSite
    nlinarith [hr]
  have hm : minusSite r ^ 2 = 5/8 * minusSite r + 9/4 := by
    unfold minusSite
    nlinarith [hr]
  unfold pairMoment
  simp only [pow_add, pow_one, hp, hm]
  ring

/-- The inverse-rate map is defined at every transformed support site. -/
theorem physicalSurvival {y : ℝ} (lo : -(2 : ℝ) ≤ y) (hi : y ≤ 2) :
    0 < 1/2 + y/5 ∧ 1/2 + y/5 < 1 := by
  constructor <;> linarith

/-- The mass and all four ordinary moments of the three-atom law. -/
theorem normalizationAndMoments {r : ℝ} (hr : r^2 = 601) (h0 : r ≠ 0) :
    moment r 0 = 1 ∧ moment r 1 = 0 ∧ moment r 2 = 1 ∧
      moment r 3 = 0 ∧ moment r 4 = 31/16 := by
  have h2 := recurrence hr 0
  have h3 := recurrence hr 1
  have h4 := recurrence hr 2
  norm_num at h2 h3 h4
  unfold moment queriedMass
  rw [h4, h3, h2, pairZero, pairOne h0]
  norm_num

/-- All support, positivity and reading conditions for the stated radical witness. -/
theorem exactWitness :
    let r := Real.sqrt 601
    (-2 < minusSite r ∧ minusSite r < -(1/2) ∧ 1/2 < plusSite r ∧ plusSite r < 2) ∧
    (0 < minusWeight r ∧ 0 < queriedMass ∧ 0 < plusWeight r) ∧
    (moment r 0 = 1 ∧ moment r 1 = 0 ∧ moment r 2 = 1 ∧
      moment r 3 = 0 ∧ moment r 4 = 31/16) := by
  dsimp only
  obtain ⟨hl, hu⟩ := sqrtBounds
  exact ⟨sites hl hu, positiveWeights hl,
    normalizationAndMoments (Real.sq_sqrt (by norm_num)) (by linarith)⟩

theorem intervalMinusPoint : 5/8 - queriedMass = 25/296 := by
  norm_num [queriedMass]

end
end ThreeAtom
#print axioms ThreeAtom.sqrtBounds
#print axioms ThreeAtom.sites
#print axioms ThreeAtom.positiveWeights
#print axioms ThreeAtom.pairZero
#print axioms ThreeAtom.pairOne
#print axioms ThreeAtom.recurrence
#print axioms ThreeAtom.normalizationAndMoments
#print axioms ThreeAtom.physicalSurvival
#print axioms ThreeAtom.exactWitness
#print axioms ThreeAtom.intervalMinusPoint
