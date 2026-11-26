import NodalRecovery
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

open Polynomial
open scoped Polynomial 
namespace RealNodes
noncomputable section

/-- Positive definiteness rules out every monic quadratic with nonpositive
discriminant as a factor, including repeated real factors. -/
theorem noQuadratic {r : ℕ} {F : ℝ[X]} (hdeg : F.natDegree = r+1)
    (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (hort : ∀ q : ℝ[X], q.natDegree < r → L (F*q) = 0)
    (a c : ℝ) (hc : 0 ≤ c) : ¬ ((X-C a)^2+C c) ∣ F := by
  intro ⟨q, hq⟩
  have hF : F ≠ 0 := by intro h; simp [h] at hdeg
  have hqn : q ≠ 0 := by intro h; simp [h] at hq; exact hF hq
  have hd : (((X-C a)^2+C c) : ℝ[X]).natDegree = 2 := by
    rw [natDegree_add_C,natDegree_pow,natDegree_X_sub_C]
  have hgn : (((X-C a)^2+C c) : ℝ[X]) ≠ 0 := by intro h; simp [h] at hd
  have d := congrArg Polynomial.natDegree hq
  rw [hdeg,natDegree_mul hgn hqn,hd] at d
  have dq : q.natDegree < r := by omega
  have dl : ((X-C a)*q).natDegree ≤ r := by
    rw [natDegree_mul (X_sub_C_ne_zero a) hqn,natDegree_X_sub_C]; omega
  have p₁ := hpos _ (mul_ne_zero (X_sub_C_ne_zero a) hqn) dl
  have p₂ := hpos q hqn dq.le
  have he := hort q dq
  have ident : F*q = ((X-C a)*q)^2+(C c)*q^2 := by rw [hq]; ring
  rw [ident,map_add,← smul_eq_C_mul,map_smul,smul_eq_mul] at he
  linarith only [he,p₁,mul_nonneg hc p₂.le]

/-- The nodal polynomial splits over the reals and its entire multiset of
roots is simple. No roots or candidate cubature are supplied as assumptions. -/
theorem splitsSimple {r : ℕ} {F : ℝ[X]} (hdeg : F.natDegree = r+1)
    (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (hort : ∀ q : ℝ[X], q.natDegree < r → L (F*q) = 0) :
    F.Splits (RingHom.id ℝ) ∧ F.roots.Nodup := by
  classical
  have hno := noQuadratic hdeg L hpos hort
  have hn : F ≠ 0 := by intro h; simp [h] at hdeg
  constructor
  · right
    intro g hg hd
    rw [Polynomial.map_id] at hd
    obtain ⟨z, hz⟩ : ∃ z : ℂ, aeval z g = 0 :=
      IsAlgClosed.exists_aeval_eq_zero _ g (degree_pos_of_irreducible hg).ne'
    by_cases him : z.im = 0
    · lift z to ℝ using him
      erw [Polynomial.aeval_ofReal] at hz
      rw [RCLike.ofReal_eq_zero] at hz
      exact degree_eq_one_of_irreducible_of_root hg hz
    · exfalso
      have hfac := dvd_trans (g.quadratic_dvd_of_aeval_eq_zero_im_ne_zero hz him) hd
      apply hno z.re (z.im^2) (sq_nonneg _)
      have e : ((X-C z.re)^2+C (z.im^2) : ℝ[X]) =
          X^2-C (2*z.re)*X+C (‖z‖^2) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [map_add,map_mul,map_pow, map_ofNat]
        ring
      rwa [e]
  · apply Multiset.nodup_iff_count_le_one.2
    intro a
    rw [count_roots]
    by_contra! h
    have d := (le_rootMultiplicity_iff hn).1 (show 2 ≤ F.rootMultiplicity a by omega)
    apply hno a 0 (by rfl)
    simpa using d

/-- Generate real simple nodes and positive weights from the polynomial and
the functional alone. The ordered weights are unique for the returned nodes. -/
theorem generateQuadrature {r : ℕ} (hr : 0 < r) {F : ℝ[X]} (hm : F.Monic)
    (hd : F.natDegree = r+1) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hp : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (ho : ∀ q : ℝ[X], q.natDegree < r → L (F*q) = 0) :
    ∃ v : Fin (r+1) → ℝ, Function.Injective v ∧ F = Lagrange.nodal Finset.univ v ∧
      ∃! w : Fin (r+1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        ∀ p : ℝ[X], p.natDegree ≤ 2*r → L p = ∑ i, p.eval (v i) * w i := by
  classical
  obtain ⟨hs,hn⟩ := splitsSimple hd L hp ho
  let s := F.roots.toFinset
  have hc : Fintype.card s = r+1 := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hn, ←hd]
    simpa using (natDegree_eq_card_roots hs).symm
  let e := (Fintype.equivFinOfCardEq hc).symm
  let v (i : Fin (r+1)) : ℝ := (e i : ℝ)
  have hi : Function.Injective v := Subtype.val_injective.comp e.injective
  have hnod : Lagrange.nodal Finset.univ v = F := by
    calc
      Lagrange.nodal Finset.univ v = ∏ i : s, (X-C (i : ℝ)) := e.prod_comp (fun i : s => X-C (i : ℝ))
      _ = ∏ i ∈ s, (X-C i) := Finset.prod_coe_sort s (fun j : ℝ => (X-C j : ℝ[X]))
      _ = (F.roots.map fun a => X-C a).prod := by
        change (s.val.map _).prod = _
        rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
      _ = F := (eq_prod_roots_of_monic_of_splits_id hm hs).symm
  exact ⟨v,hi,hnod.symm,NodalRecovery.positiveRecovery hr v hi L h1 hp (by rwa [hnod])⟩

/-- An anchored reproducing polynomial generates the real quadrature, including
a distinct node at the specified anchor and its exact positive weight. -/
theorem anchoredRecovery {r : ℕ} (hr : 0<r) {Q : ℝ[X]} (hm : Q.Monic)
    (hd : Q.natDegree = r) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (hp : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0<L (p^2))
    (z scale : ℝ) (he : ∀ p : ℝ[X], p.natDegree ≤ r → L (Q*p)=scale*p.eval z) :
    ∃ (v w : Fin (r+1) → ℝ) (a : Fin (r+1)), Function.Injective v ∧
      v a = z ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ w a=scale/Q.eval z ∧
      (∀ i, i≠a → Q.eval (v i)=0) ∧
      ∀ p : ℝ[X], p.natDegree ≤ 2*r → L p = ∑ i, p.eval (v i)*w i := by
  classical
  let F := (X-C z)*Q
  have hmF : F.Monic := (monic_X_sub_C z).mul hm
  have hdF : F.natDegree=r+1 := by
    rw [show F = _ from rfl,natDegree_mul (X_sub_C_ne_zero z) hm.ne_zero,hd,natDegree_X_sub_C]; omega
  have horth (q : ℝ[X]) (dq : q.natDegree<r) : L (F*q)=0 := by
    have dd : ((X-C z)*q).natDegree ≤ r := by
      exact (natDegree_mul_le ..).trans (by rw [natDegree_X_sub_C]; omega)
    rw [show F*q=Q*((X-C z)*q) by dsimp [F]; ring,he _ dd]
    simp
  obtain ⟨v,hv,hF,w,⟨hw,hw1,hwq⟩,_⟩ := generateQuadrature hr hmF hdF L h1 hp horth
  have evz : F.eval z=0 := by simp [F]
  rw [hF,Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at evz
  obtain ⟨a,_,ha⟩ := evz
  have haz := (sub_eq_zero.mp ha).symm
  have other (i : Fin (r+1)) (hia : i ≠ a) : Q.eval (v i)=0 := by
    have e : F.eval (v i)=0 := by rw [hF]; exact Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have hz' : v i≠z := by rw [←haz]; exact hv.ne hia
    simpa [F,sub_ne_zero.mpr hz'] using e
  have hn : Q.eval z≠0 := by
    intro h
    have hneg := he Q hd.le
    rw [h,mul_zero,←pow_two] at hneg
    exact (hp Q hm.ne_zero hd.le).ne' hneg
  have eq1 := he 1 (by simp)
  simp only [mul_one,eval_one] at eq1
  have hsum := hwq Q (by omega)
  rw [Finset.sum_eq_single a] at hsum
  · refine ⟨v,w,a,hv,haz,hw,hw1,?_,other,hwq⟩
    apply (eq_div_iff hn).2
    rw [haz] at hsum
    rw [mul_comm,←hsum,eq1]
  · intro i _ hia
    simp [other i hia]
  · simp

def hankel (r : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  fun i j => L (X^(i.val+j.val))

def representer (r : ℕ) (L : ℝ[X] →ₗ[ℝ] ℝ) (z : ℝ) : ℝ[X] :=
  let c := (hankel r L)⁻¹.mulVec (fun i => z^i.val)
  ∑ i : Fin (r+1), (c i) • X^i.val

/-- The inverse Hankel matrix constructs the polynomial representing evaluation
at the anchor on every polynomial through degree r. -/
theorem inverseReproduces {r : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ) (z : ℝ)
    (hd : (hankel r L).det ≠ 0) (p : ℝ[X]) (dp : p.natDegree ≤ r) :
    L (representer r L z * p) = p.eval z := by
  classical
  let G := hankel r L
  let v : Fin (r+1) → ℝ := fun i => z^i.val
  let c := G⁻¹.mulVec v
  have hg : G.mulVec c = v := by
    rw [show c=G⁻¹.mulVec v from rfl,Matrix.mulVec_mulVec, G.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]
  have mono (j : Fin (r+1)) : L (representer r L z * X^j.val) = z^j.val := by
    change L ((∑ i : Fin (r+1), (c i) • X^i.val)*X^j.val) = _
    rw [Finset.sum_mul,map_sum]
    have h := congrFun hg j
    change (∑ i, L (X^(j.val+i.val))*c i)=_ at h
    rw [← show v j = z^j.val from rfl,←h]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,map_smul,smul_eq_mul,←pow_add,add_comm i.val,mul_comm]
  have rep : p=∑ j ∈ p.support, C (p.coeff j)*X^j := p.sum_C_mul_X_pow_eq.symm
  conv_lhs => rw [rep]
  conv_rhs => rw [rep]
  rw [Finset.mul_sum,map_sum,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have dj := (le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans dp
  let i : Fin (r+1) := ⟨j,by omega⟩
  have eq := mono i
  change L (representer r L z * X^j)=z^j at eq
  rw [show representer r L z*(C (p.coeff j)*X^j) = C (p.coeff j)*(representer r L z*X^j) by ring,
      ←smul_eq_C_mul,map_smul,smul_eq_mul,eq]
  simp

/-- The Hankel matrix is nonsingular as soon as the truncated square functional
is strictly positive. This statement includes exact singularity detection. -/
theorem hankelNonsingular {r : ℕ} (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hp : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2)) : (hankel r L).det ≠ 0 := by
  classical
  intro h
  obtain ⟨c,hc,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let P : ℝ[X] := ∑ i : Fin (r+1), (c i) • X^i.val
  have coef (j : Fin (r+1)) : P.coeff j.val=c j := by
    simp only [P,finset_sum_coeff,coeff_smul,coeff_X_pow,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [show i.val ≠ j.val from fun hh => hne (Fin.ext hh), Ne.symm (show i.val ≠ j.val from fun hh => hne (Fin.ext hh))]
    · simp
  have pn : P ≠ 0 := by
    intro hz
    apply hc
    funext j
    simpa [hz] using (coef j).symm
  have pd : P.natDegree ≤ r := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_smul_le _ _).trans (by simp; omega)
  have row (j : Fin (r+1)) : L (P*X^j.val)=0 := by
    change L ((∑ i : Fin (r+1), (c i) • X^i.val)*X^j.val)=0
    rw [Finset.sum_mul,map_sum]
    have e := congrFun hv j
    change (∑ i, L (X^(j.val+i.val))*c i)=0 at e
    rw [←e]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_mul_assoc,map_smul,smul_eq_mul,←pow_add,add_comm i.val,mul_comm]
  have zero : L (P^2)=0 := by
    rw [pow_two]
    conv_lhs => arg 2; rhs; change (∑ i : Fin (r+1), (c i) • X^i.val)
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [mul_smul_comm,map_smul,row,smul_zero]
  exact (hp P pn pd).ne' zero

/-- The only extra rank condition after strict positivity is that the evaluation
representer has full degree. Under this condition an anchored real quadrature of
r+1 positive atoms is constructed and its anchor weight is the Christoffel value. -/
theorem hankelQuadrature {r : ℕ} (hr : 0<r) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1=1)
    (hp : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (z : ℝ) (hd : (representer r L z).natDegree=r) :
    ∃ (v w : Fin (r+1) → ℝ) (a : Fin (r+1)), Function.Injective v ∧ v a=z ∧
      (∀ i, 0<w i) ∧ ∑ i, w i=1 ∧ w a=((representer r L z).eval z)⁻¹ ∧
      (∀ i, i≠a → (representer r L z).eval (v i)=0) ∧
      ∀ p : ℝ[X], p.natDegree ≤ 2*r → L p = ∑ i, p.eval (v i)*w i := by
  let Q := representer r L z
  have hQ : Q≠0 := by
    intro h; change Q.natDegree=r at hd; rw [h,natDegree_zero] at hd; omega
  let a := Q.leadingCoeff⁻¹
  have ha : a ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hQ)
  have mon := monic_mul_leadingCoeff_inv hQ
  have deg : (Q*C a).natDegree=r := by rw [natDegree_mul_C_of_isUnit (isUnit_iff_ne_zero.mpr ha)]; exact hd
  have he (p : ℝ[X]) (dp : p.natDegree≤r) : L ((Q*C a)*p)=a*p.eval z := by
    rw [show (Q*C a)*p=C a*(Q*p) by ring,←smul_eq_C_mul,map_smul,smul_eq_mul]
    rw [show L (Q*p)=_ from inverseReproduces L z (hankelNonsingular L hp) p dp]
  obtain ⟨v,w,i,hi,hiz,hw,hw1,hweight,hroots,hex⟩ := anchoredRecovery hr mon deg L h1 hp z a he
  refine ⟨v,w,i,hi,hiz,hw,hw1,?_,?_,hex⟩
  · rw [hweight,eval_mul,eval_C]
    change a/(Q.eval z*a)=(Q.eval z)⁻¹
    by_cases hze : Q.eval z=0
    · simp [hze]
    · field_simp
      ring
  · intro j hj
    have e := hroots j hj
    simpa [eval_mul,eval_C,hQ] using e

end
end RealNodes
#print axioms RealNodes.hankelQuadrature
#print axioms RealNodes.hankelNonsingular
#print axioms RealNodes.inverseReproduces
#print axioms RealNodes.anchoredRecovery
#print axioms RealNodes.generateQuadrature
#print axioms RealNodes.splitsSimple
#print axioms RealNodes.noQuadratic
