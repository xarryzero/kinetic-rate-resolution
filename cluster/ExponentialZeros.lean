import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

open Set Finset
open scoped BigOperators
noncomputable section

namespace ExponentialZeros

def curve {n : ℕ} (a c : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, c i * Real.exp (a i * x)

theorem rolle_nodes {n : ℕ} (f f' : ℝ → ℝ)
    (h : ∀ x, HasDerivAt f (f' x) x) (t : Fin (n+1) → ℝ)
    (ht : StrictMono t) (hz : ∀ i, f (t i) = 0) :
    ∃ s : Fin n → ℝ, StrictMono s ∧ (∀ i, f' (s i) = 0) ∧
      ∀ i, t i.castSucc < s i ∧ s i < t i.succ := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have ex (i : Fin n) :=
    exists_hasDerivAt_eq_zero (ht i.castSucc_lt_succ) hc.continuousOn
      ((hz i.castSucc).trans (hz i.succ).symm) (fun x _ => h x)
  choose s hi hs using ex
  refine ⟨s, fun i j hij => ?_, hs, hi⟩
  exact lt_of_lt_of_le (hi i).2 ((ht.monotone (show i.succ ≤ j.castSucc from hij)).trans (hi j).1.le)

def shifted {n : ℕ} (a : Fin (n+1) → ℝ) (i : Fin n) : ℝ := a i.succ - a 0

def weights {n : ℕ} (a c : Fin (n+1) → ℝ) (i : Fin n) : ℝ := c i.succ * shifted a i

theorem remove_first {n : ℕ} (a c : Fin (n+1) → ℝ) (x : ℝ) :
    curve a c x * Real.exp (-a 0*x) =
    c 0 + curve (shifted a) (fun i => c i.succ) x := by
  unfold curve
  rw [Fin.sum_univ_succ,add_mul,Finset.sum_mul]
  have h (y : ℝ) : Real.exp (y*x)*Real.exp (-a 0*x)=Real.exp ((y-a 0)*x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [mul_assoc, h, sub_self, zero_mul, Real.exp_zero, mul_one, shifted]

theorem normalized_deriv {n : ℕ} (a c : Fin (n+1) → ℝ) (x : ℝ) :
    HasDerivAt (fun y => c 0 + curve (shifted a) (fun i => c i.succ) y)
      (curve (shifted a) (weights a c) x) x := by
  have term (i : Fin n) :
      HasDerivAt (fun y => c i.succ * Real.exp (shifted a i*y))
        (weights a c i * Real.exp (shifted a i*x)) x := by
    have h := (((hasDerivAt_id x).const_mul (shifted a i)).exp).const_mul (c i.succ)
    convert h using 1
    simp [weights, mul_comm, mul_left_comm, mul_assoc]
  exact (HasDerivAt.sum (u:=Finset.univ) (fun i _ => term i)).const_add _

/-- A nonzero real exponential sum with n+1 nonzero terms has at most n distinct zeros. -/
theorem no_full_set (n : ℕ) (a c t : Fin (n+1) → ℝ) (ha : Function.Injective a)
    (hw : ∀ i, c i ≠ 0) (ht : StrictMono t) :
    ¬(∀ i, curve a c (t i)=0) := by
  induction n with
  | zero =>
    intro hz
    have h := hz 0
    simp [curve, hw, Real.exp_ne_zero] at h
  | succ n ih =>
    intro hz
    have hzero (i : Fin (n+1+1)) :
        c 0 + curve (shifted a) (fun j => c j.succ) (t i)=0 := by
      rw [← remove_first, hz, zero_mul]
    obtain ⟨s,hs,hder,_⟩ := rolle_nodes _ _ (normalized_deriv a c) t ht hzero
    apply ih (shifted a) (weights a c) s _ _ hs hder
    · intro i j he
      exact Fin.succ_injective _ (ha (sub_left_inj.mp he))
    · intro i
      exact mul_ne_zero (hw _) (sub_ne_zero.mpr (fun he => (Fin.succ_ne_zero i) (ha he)))


theorem card_simple {n : ℕ} (a c : Fin (n+1) → ℝ) (ha : Function.Injective a)
    (hw : ∀ i, c i ≠ 0) (v : Finset ℝ) (hz : ∀ x∈v, curve a c x = 0) :
    v.card ≤ n := by
  by_contra! h
  let s := v.orderEmbOfFin rfl
  let t (i : Fin (n+1)) := s (i.castLE h)
  exact no_full_set n a c t ha hw (fun _ _ hij => s.strictMono hij)
    (fun i => hz _ (v.orderEmbOfFin_mem rfl _))

/-- Count every specified zero once and each zero with zero derivative once more.
This is the multiplicity bound needed for a certificate with double contacts. -/
theorem simple_and_double {n k : ℕ} (a c : Fin (n+1+1) → ℝ)
    (ha : Function.Injective a) (hw : ∀ i, c i ≠ 0)
    (t : Fin (k+1) → ℝ) (ht : StrictMono t) (hz : ∀ i, curve a c (t i) = 0)
    (D : Finset (Fin (k+1))) (hd : ∀ i∈D, HasDerivAt (curve a c) 0 (t i)) :
    k+1+D.card ≤ n+1 := by
  classical
  have hzero (i : Fin (k+1)) :
      c 0 + curve (shifted a) (fun j => c j.succ) (t i)=0 := by
    rw [← remove_first, hz, zero_mul]
  obtain ⟨s,hs,hds,hbetween⟩ := rolle_nodes _ _ (normalized_deriv a c) t ht hzero
  have hdv (i : Fin (k+1)) (hi : i∈D) : curve (shifted a) (weights a c) (t i)=0 := by
    have hx := (hd i hi).mul (((hasDerivAt_id (t i)).const_mul (-a 0)).exp)
    have he : (fun x => curve a c x * Real.exp (-a 0*x)) =
        (fun x => c 0 + curve (shifted a) (fun j => c j.succ) x) := funext (remove_first a c)
    have hx' : HasDerivAt (fun x => c 0 + curve (shifted a) (fun j => c j.succ) x) 0 (t i) := by
      rw [← he]
      simpa [hz] using hx
    exact (normalized_deriv a c (t i)).unique hx'
  let A := Finset.univ.image s
  let B := D.image t
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro y hA hB
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hB
    by_cases h : j ≤ i.castSucc
    · exact (lt_of_le_of_lt (ht.monotone h) (hbetween i).1).ne eq
    · have hj : i.succ ≤ j := lt_of_not_ge h
      exact (lt_of_lt_of_le (hbetween i).2 (ht.monotone hj)).ne eq.symm
  have upper : (A∪B).card ≤ n := by
    apply card_simple (shifted a) (weights a c)
    · intro i j he
      exact Fin.succ_injective _ (ha (sub_left_inj.mp he))
    · intro i
      exact mul_ne_zero (hw _) (sub_ne_zero.mpr (fun he => (Fin.succ_ne_zero i) (ha he)))
    · intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        exact hds i
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
        exact hdv i hi
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hs.injective,
      Finset.card_image_of_injective _ ht.injective, Finset.card_univ, Fintype.card_fin] at upper
  omega


theorem contacts_exhaust {n : ℕ} (a c : Fin (n+1+1) → ℝ)
    (ha : Function.Injective a) (hw : ∀ i, c i ≠ 0) (D : Finset ℝ)
    (count : D.card+D.card=n+1) (hz : ∀ x∈D, curve a c x=0)
    (hd : ∀ x∈D, HasDerivAt (curve a c) 0 x) {x : ℝ} (hx : curve a c x = 0) :
    x∈D := by
  classical
  by_contra h
  let V := insert x D
  have vc : V.card=D.card+1 := by simp [V,h]
  let t := V.orderEmbOfFin vc
  let J := univ.filter fun i => t i ∈ D
  have him : J.image t=D := by
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hi).2
    · intro hy
      have hv : y∈V := mem_insert_of_mem hy
      obtain ⟨i,hi⟩ : y∈Set.range t := by
        rw [show Set.range t=(V:Set ℝ) from V.range_orderEmbOfFin vc]
        exact hv
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi ▸ hy⟩,hi⟩
  have jc : J.card=D.card := by
    exact (Finset.card_image_of_injective J t.injective).symm.trans (congrArg Finset.card him)
  have zt (i) : curve a c (t i)=0 := by
    have hv : t i∈V := V.orderEmbOfFin_mem vc i
    rcases mem_insert.mp hv with he|hm
    · simpa [he] using hx
    · exact hz _ hm
  have bound := simple_and_double a c ha hw t t.strictMono zt J
    (fun i hi => hd _ (mem_filter.mp hi).2)
  omega

/-- A local positive Hermite interpolant stays nonnegative on the whole real axis
once its double contacts exhaust the counting bound. -/
theorem global_majorant {n : ℕ} (a c : Fin (n+1+1) → ℝ)
    (ha : Function.Injective a) (hw : ∀ i, c i ≠ 0) (D : Finset ℝ)
    (count : D.card+D.card=n+1) (hz : ∀ x∈D, curve a c x=0)
    (hd : ∀ x∈D, HasDerivAt (curve a c) 0 x)
    {l r : ℝ} (hD : ∀ x∈D, x∈Ioo l r) (hl : 0 < curve a c l)
    (hr : 0 < curve a c r) (hlocal : ∀ x∈Icc l r, 0 ≤ curve a c x) :
    ∀ x, 0 ≤ curve a c x := by
  intro x
  have hc : Continuous (curve a c) := by unfold curve; fun_prop
  by_contra! h
  by_cases xl : x < l
  · obtain ⟨y,hy,h0⟩ := intermediate_value_Icc xl.le hc.continuousOn
        (show (0:ℝ) ∈ Icc (curve a c x) (curve a c l) from ⟨h.le,hl.le⟩)
    have hmem := contacts_exhaust a c ha hw D count hz hd h0
    exact (not_le_of_gt (hD y hmem).1) hy.2
  · by_cases xr : r < x
    · obtain ⟨y,hy,h0⟩ := intermediate_value_Icc' xr.le hc.continuousOn
          (show (0:ℝ) ∈ Icc (curve a c x) (curve a c r) from ⟨h.le,hr.le⟩)
      have hmem := contacts_exhaust a c ha hw D count hz hd h0
      exact (not_le_of_gt (hD y hmem).2) hy.1
    · exact (not_le_of_gt h) (hlocal x ⟨le_of_not_gt xl,le_of_not_gt xr⟩)

end ExponentialZeros
end

#print axioms ExponentialZeros.rolle_nodes
#print axioms ExponentialZeros.remove_first
#print axioms ExponentialZeros.normalized_deriv
#print axioms ExponentialZeros.no_full_set

#print axioms ExponentialZeros.card_simple
#print axioms ExponentialZeros.simple_and_double

#print axioms ExponentialZeros.contacts_exhaust
#print axioms ExponentialZeros.global_majorant
