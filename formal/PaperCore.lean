import CompleteFirst
import CompleteSecond
import CompleteThird

namespace PaperCore

/-- The three main theorems of the manuscript, in the order of publication. -/
theorem verified : T1.Main ∧ T2.Theorem2Statement ∧ T3.FullStatement :=
  ⟨CompleteFirst.paperTheorem1, CompleteSecond.paperTheorem2, CompleteThird.paperTheorem3⟩

end PaperCore

#print axioms PaperCore.verified
