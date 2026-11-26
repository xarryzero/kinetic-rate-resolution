import T3
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Polynomial Finset T3
open scoped Polynomial BigOperators
namespace PhysicalBasis
noncomputable section

/-- The signed observation vertex defines a genuine linear functional, including
degree zero and zero-width measurement bands. -/
def vertexFunctional {r : ℕ} (c : Config r) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun := Lstar c
  map_add' p q := by
    simp only [Lstar,signedPerturbation,eval_add,coeff_add,mul_add,sum_add_distrib]
    ring
  map_smul' a p := by
    simpa only [RingHom.id_apply, smul_eq_mul,smul_eq_C_mul] using LstarScale c a p

theorem monomials {r : ℕ} (c : Config r) (hw : (∑ i, c.w i)=1) (j : ℕ) (dj : j≤2*r) :
    vertexFunctional c (X^j)=vertex c j := LstarMoment c hw j dj

theorem cardinalIdentity {r : ℕ} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (i : Fin r) :
    Lagrange.basis univ (fun j => (c.x j : ℝ)) i =
      C (Real.sqrt (c.w i)) * basisLower c i := by
  classical
  obtain ⟨hS,hR,hP⟩ := normalizationPositive c hr hx hz hw
  have hs : signedScale c ≠ 0 := div_ne_zero hP (Real.sqrt_pos.mpr hS).ne'
  have hw' := (Real.sqrt_pos.mpr (hw i)).ne'
  have he : Lagrange.basis univ (fun j => (c.x j : ℝ)) i =
      C ((removeFactor c i).eval (c.x i:ℝ))⁻¹ * removeFactor c i := by
    simp only [Lagrange.basis,Lagrange.basisDivisor,removeFactor,prod_mul_distrib,
      Polynomial.eval_prod,eval_sub,eval_X,eval_C, ←map_prod, Finset.prod_inv_distrib]
  rw [he,basisLower,←mul_assoc,←map_mul]
  congr 2
  dsimp [scaledCardinal]
  field_simp [hs,hR i,hw']
  ring

/-- Every polynomial of degree at most r has actual coordinates in the
normalized physical basis, regardless of the relative gaps or weights. -/
theorem spanThroughDegree {r : ℕ} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (p : ℝ[X]) (dp : p.natDegree ≤ r) :
    ∃ (u : Fin r → ℝ) (b : ℝ), p = (∑ i, C (u i)*basisLower c i) + C b*basisLast c := by
  classical
  let P := poly c
  have hm : P.Monic := Lagrange.nodal_monic
  have hdeg : P.natDegree=r := by
    change (Lagrange.nodal univ (fun i => (c.x i:ℝ))).natDegree=r
    simp [Lagrange.natDegree_nodal]
  have hi : Function.Injective (fun i => (c.x i:ℝ)) := Subtype.val_injective.comp hx
  have dl : (p %ₘ P).degree < ((univ : Finset (Fin r)).card : WithBot ℕ) := by
    have hlt := degree_modByMonic_lt p hm
    rw [degree_eq_natDegree hm.ne_zero,hdeg] at hlt
    simpa using hlt
  have he := Lagrange.eq_interpolate (f:=p %ₘ P) hi.injOn dl
  have dq : (p /ₘ P).natDegree=0 := by rw [natDegree_divByMonic _ hm,hdeg]; omega
  let b := (p /ₘ P).coeff 0
  have hq : (p /ₘ P)=C b := eq_C_of_natDegree_eq_zero dq
  obtain ⟨hS,_,hP⟩ := normalizationPositive c hr hx hz hw
  have hs : signedScale c≠0 := div_ne_zero hP (Real.sqrt_pos.mpr hS).ne'
  refine ⟨fun i => (p %ₘ P).eval (c.x i:ℝ)*Real.sqrt (c.w i), b*signedScale c,?_⟩
  calc
    p = (p %ₘ P)+P*C b := by rw [← hq]; exact (modByMonic_add_div p hm).symm
    _ = _ := by
      congr 1
      · conv_lhs => rw [he,Lagrange.interpolate_apply]
        apply sum_congr rfl
        intro i _
        rw [cardinalIdentity c hr hx hz hw i,map_mul,mul_assoc]
      · unfold basisLast
        rw [map_mul]
        simp [P,hs,←mul_assoc,←map_mul,mul_comm,mul_left_comm,mul_assoc]

theorem evaluationCoordinates {r : ℕ} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (x : Fin r → ℝ) (s : ℝ) :
    (basisCombination c x s).eval (c.z:ℝ) =
      Real.sqrt (S c)*(dotProduct (normalizedAnchor c) x+s) := by
  obtain ⟨hS,hR,hP⟩ := normalizationPositive c hr hx hz hw
  have hss := (Real.sqrt_pos.mpr hS).ne'
  have hs : signedScale c ≠ 0 := div_ne_zero hP hss
  have lower (i) : (basisLower c i).eval (c.z:ℝ)=Real.sqrt (S c)*normalizedAnchor c i := by
    have hwi := (Real.sqrt_pos.mpr (hw i)).ne'
    simp only [basisLower,eval_mul,eval_C,scaledCardinal,normalizedAnchor,lag]
    field_simp [hR i,hwi,hss,hs]
    ring
  have last : (basisLast c).eval (c.z:ℝ)=Real.sqrt (S c) := by
    simp [basisLast,signedScale,hP]
  simp only [basisCombination, eval_add,eval_finset_sum,eval_mul,eval_C,lower,last,dotProduct,mul_add,mul_sum]
  congr 1
  · exact sum_congr rfl (fun i _ => by ring)
  · ring

/-- Measured vertex functionals on arbitrary polynomials coincide exactly with
the normalized block bilinear form used in the perturbation proof. -/
theorem gramCoordinates {r : ℕ} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (hpos : ∀ i, 0<(c.x i:ℝ))
    (x y : Fin r → ℝ) (s t : ℝ) :
    vertexFunctional c (basisCombination c x s * basisCombination c y t) =
      dotProduct x y + ξ c*s*t + blockForm c x s y t := by
  classical
  let L := vertexFunctional c
  obtain ⟨g₁,g₂,g₃⟩ := normalizedGram c hr hx hz hw hpos
  have gl i j : L (basisLower c i * basisLower c j) = _ := g₁ i j
  have gk i : L (basisLower c i * basisLast c) = _ := g₂ i
  have gk' i : L (basisLast c * basisLower c i) = column c i := by rw [mul_comm]; exact g₂ i
  have ga : L (basisLast c * basisLast c)=ξ c := by simpa [pow_two] using g₃
  have sc (a b : ℝ) (p q : ℝ[X]) : L ((C a*p)*(C b*q)) = a * L (p*q) * b := by
    rw [show (C a*p)*(C b*q)=C (a*b)*(p*q) by rw [map_mul]; ring,←smul_eq_C_mul,map_smul,smul_eq_mul]
    ring
  change L (_*_) = _
  simp only [basisCombination,add_mul,mul_add,Finset.sum_mul,Finset.mul_sum,map_add,map_sum,
    sc,gl,gk,gk',ga,blockForm,dotProduct]
  simp only [mul_add,add_mul,Finset.sum_add_distrib,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring_nf
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [Finset.sum_comm (f := fun j i => x i * upperBlock c i j * y j)]
  simp only [mul_comm,mul_left_comm,mul_assoc,add_comm,add_left_comm,add_assoc]

theorem positiveSquares {r : ℕ} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (hpos : ∀ i, 0<(c.x i:ℝ))
    (k : ℝ) (hk : 0<k) (hco : ∀ x s, k*(blockSize x s)^2 ≤ normEnergy c x s)
    (p : ℝ[X]) (pn : p≠0) (dp : p.natDegree ≤ r) : 0 < vertexFunctional c (p^2) := by
  obtain ⟨x,s,rep⟩ := spanThroughDegree c hr hx hz hw p dp
  change p=basisCombination c x s at rep
  have hs : 0<blockSize x s := by
    by_contra! hn
    have ⟨_,bs,bx⟩ := blockSizeBounds x s
    have hzero : s=0 := abs_nonpos_iff.mp (bs.trans hn)
    have xzero : x=0 := funext fun i => abs_nonpos_iff.mp ((bx i).trans hn)
    apply pn
    rw [rep,xzero,hzero]
    simp [basisCombination]
  have en := gramCoordinates c hr hx hz hw hpos x x s s
  rw [rep,pow_two,en]
  have e := lt_of_lt_of_le (mul_pos hk (sq_pos_of_pos hs)) (hco x s)
  simpa [normEnergy,pow_two,mul_assoc] using e

/-- All monic perturbations used for physical recovery keep degree r exactly. -/
theorem monicPerturbation {r : ℕ} (c : Config r) (hr : 0<r) (a : Fin r → ℝ) :
    let Q := poly c + ∑ i, C (a i)*removeFactor c i
    Q.Monic ∧ Q.natDegree=r := by
  classical
  have hm : (poly c).Monic := Lagrange.nodal_monic
  have hd : (poly c).natDegree=r := by
    change (Lagrange.nodal univ (fun i => (c.x i:ℝ))).natDegree=r
    simp [Lagrange.natDegree_nodal]
  have hR (i : Fin r) : (removeFactor c i).natDegree=r-1 := by
    change (Lagrange.nodal (univ.erase i) (fun j => (c.x j:ℝ))).natDegree=r-1
    simp [Lagrange.natDegree_nodal]
  have hdeg : (∑ i, C (a i)*removeFactor c i).natDegree≤r-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le ..).trans (hR i).le
  have hs : (∑ i, C (a i)*removeFactor c i).natDegree < (poly c).natDegree := by omega
  exact ⟨hm.add_of_left (degree_lt_degree hs), (natDegree_add_eq_left_of_natDegree_lt hs).trans hd⟩

end
end PhysicalBasis
#print axioms PhysicalBasis.positiveSquares
#print axioms PhysicalBasis.monicPerturbation
#print axioms PhysicalBasis.evaluationCoordinates
#print axioms PhysicalBasis.gramCoordinates
#print axioms PhysicalBasis.monomials
#print axioms PhysicalBasis.cardinalIdentity
#print axioms PhysicalBasis.spanThroughDegree
