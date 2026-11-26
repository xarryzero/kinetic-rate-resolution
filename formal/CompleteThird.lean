import Acceptance3
import PhysicalBasis
import RealNodes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial T3 PhysicalBasis Finset
open scoped Polynomial BigOperators
noncomputable section
namespace CompleteThird

/-- The data-dependent optimizer solves the original measure problem and has
the normalized mass given by the coordinate minimum. -/
theorem realization : Acceptance3.RecoveryBridge := by
  classical
  intro r c a b m hr ha hb hm hx hz hzI hI hw hw1 hwidth hcoer u hu _ _ hrepr hlast hroots
  let L := vertexFunctional c
  have hpos (i) := ha.trans_le (hI i).1
  have hp := positiveSquares c hr hx hz hw hpos m hm hcoer
  obtain ⟨hS,_,hP⟩ := normalizationPositive c hr hx hz hw
  let h := Real.sqrt (S c)
  have hn : h≠0 := (Real.sqrt_pos.mpr hS).ne'
  have hsq : h^2=S c := Real.sq_sqrt hS.le
  have ds : signedScale c ≠ 0 := div_ne_zero hP hn
  let d := signedScale c / u.2
  have dn : d≠0 := div_ne_zero ds hlast.ne'
  let β := fun i => u.1 i * scaledCardinal c i / u.2
  let Q := poly c + ∑ i, C (β i)*removeFactor c i
  obtain ⟨qm,qd⟩ := monicPerturbation c hr β
  change Q.Monic at qm
  change Q.natDegree=r at qd
  have qid : C d * basisCombination c u.1 u.2=Q := monicRecoveryIdentity c u.1 u.2 hlast.ne' ds
  have anchor : Q.eval (c.z:ℝ)=d*h := by
    rw [←qid,eval_mul,eval_C,evaluationCoordinates c hr hx hz hw]
    change d*(h*coordinateEval c u)=_
    rw [hu,mul_one]
  have repro (p : ℝ[X]) (dp : p.natDegree≤r) :
      L (Q*p)=(d*minEnergy c/h)*p.eval (c.z:ℝ) := by
    obtain ⟨y,t,hy⟩ := spanThroughDegree c hr hx hz hw p dp
    change p=basisCombination c y t at hy
    have gram := gramCoordinates c hr hx hz hw hpos u.1 y u.2 t
    change L (basisCombination c u.1 u.2 * basisCombination c y t)=coordinateGram c u (y,t) at gram
    rw [hy,←qid,mul_assoc,←smul_eq_C_mul,map_smul,smul_eq_mul,gram,hrepr,
        evaluationCoordinates c hr hx hz hw]
    change d*(minEnergy c*coordinateEval c (y,t))=(d*minEnergy c/h)*(h*coordinateEval c (y,t))
    field_simp
    ring
  have one : L 1=1 := by simpa [vertex,L] using monomials c hw1 0 (by omega)
  obtain ⟨v,w,i,hi,hiz,hw',hw1',mass,other,quad⟩ :=
    RealNodes.anchoredRecovery hr qm qd L one hp (c.z:ℝ) (d*minEnergy c/h) repro
  have mom (j : ℕ) (dj : j≤2*r) : vertex c j = ∑ i, w i * v i ^ j := by
    have hh := quad (X^j) (by simpa using dj)
    rw [←monomials c hw1 j dj]
    simpa [L,mul_comm] using hh
  have inside (j) : v j ∈ Set.Ioo (0:ℝ) 1 := by
    by_cases hj : j=i
    · rw [hj,hiz]; exact ⟨ha.trans_le hzI.1,hzI.2.trans_lt hb⟩
    · have root := other j hj
      change (poly c+(∑ i, C (β i)*removeFactor c i)).eval (v j)=0 at root
      simp only [eval_add,eval_finset_sum,eval_mul,eval_C] at root
      exact perturbationRootInterior c hr a b hI β (v j)
        (hroots.trans_le (min_le_left ..)) (hroots.trans_le (min_le_right ..)) root
  refine ⟨PhysicalLaw.fromQuadrature c v w i hi hiz inside hw' hw1' mom hwidth,?_⟩
  let e := Equiv.swap (0:Fin (r+1)) i
  have raw := christoffelFromQuadrature c (fun k => v (e k)) (fun k => w (e k))
    (hi.comp e.injective) (by simpa [e] using hiz) (fun k => hw' _) (fun j dj =>
      (mom j dj).trans (Equiv.sum_comp e (fun k => w k*v k^j)).symm)
  have cc : christoffel c=w i := by simpa [e] using raw.2
  rw [cc,mass,anchor,←hsq]
  field_simp
  ring

/-- Manuscript Theorem 3 with uniform constants preceding all admissible
configurations, the unique physical optimizing law, and the signed remainder. -/
theorem paperTheorem3 : T3.FullStatement := Acceptance3.fullOfRecovery realization

end CompleteThird
#print axioms CompleteThird.realization
#print axioms CompleteThird.paperTheorem3
