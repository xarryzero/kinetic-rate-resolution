import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

open Finset Set Real
open scoped BigOperators

namespace ExpZeros

def OrderedZeros (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ u : Fin n → ℝ, StrictMono u ∧ ∀ i, f (u i) = 0

/-- Each gap between consecutive equal-level observations contains a stationary point,
and the chosen stationary points retain their strict order. -/
theorem rolle_chain {n : ℕ} {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hz : OrderedZeros (n + 1) f) : OrderedZeros n g := by
  obtain ⟨u, hu, hzero⟩ := hz
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hr (i : Fin n) : ∃ v ∈ Ioo (u i.castSucc) (u i.succ), g v = 0 :=
    exists_hasDerivAt_eq_zero (hu (Fin.castSucc_lt_succ i)) hc.continuousOn
      ((hzero _).trans (hzero _).symm) (fun x _ => hd x)
  choose v hmem hval using hr
  refine ⟨v, ?_, hval⟩
  intro i j hij
  exact (hmem i).2.trans_le ((hu.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hmem j).1.le)

noncomputable def eval {n : ℕ} (a b : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ i, a i * exp (b i * x)

theorem derivative {n : ℕ} (a b : Fin n → ℝ) (x : ℝ) :
    HasDerivAt (eval a b) (eval (fun i => a i * b i) b x) x := by
  have term (i : Fin n) : HasDerivAt (fun z : ℝ => a i * exp (b i * z))
      ((a i * b i) * exp (b i * x)) x := by
    simpa only [id_eq, mul_one, mul_assoc, mul_left_comm, mul_comm] using
      ((((hasDerivAt_id x).const_mul (b i)).exp).const_mul (a i))
  exact HasDerivAt.sum (fun i _ => term i)

/-- A nonzero combination of n+1 exponentials with strictly ordered exponents
and nonzero coefficients cannot have n+1 distinct real zeros. -/
theorem distinct_zero_bound (n : ℕ) (a b : Fin (n+1) → ℝ)
    (ha : ∀ i, a i ≠ 0) (hb : StrictMono b) :
    ¬ OrderedZeros (n+1) (eval a b) := by
  induction n with
  | zero =>
    rintro ⟨u, _, hu⟩
    have h := hu 0
    simp [eval] at h
    exact ha 0 h
  | succ n ih =>
    intro hz
    let t : Fin (n+1+1) → ℝ := fun i => b i - b 0
    have hnorm (x : ℝ) : eval a t x = exp (-(b 0*x)) * eval a b x := by
      simp only [eval, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [show t i * x = -(b 0*x) + b i*x by dsimp [t]; ring, Real.exp_add]
      ring
    have hz' : OrderedZeros (n+1+1) (eval a t) := by
      obtain ⟨u, hu, hv⟩ := hz
      exact ⟨u, hu, fun i => by rw [hnorm, hv, mul_zero]⟩
    let anew : Fin (n+1) → ℝ := fun i => a i.succ * t i.succ
    let bnew : Fin (n+1) → ℝ := fun i => t i.succ
    have deriv_new (x : ℝ) : HasDerivAt (eval a t) (eval anew bnew x) x := by
      have hv : eval (fun i => a i * t i) t x = eval anew bnew x := by
        unfold eval
        rw [Fin.sum_univ_succ]
        simp [t, anew, bnew]
      rw [← hv]
      exact derivative a t x
    have hpos (i : Fin (n+1)) : 0 < t i.succ :=
      sub_pos.mpr (hb (Fin.succ_pos i))
    have hnew (i : Fin (n+1)) : anew i ≠ 0 := mul_ne_zero (ha _) (hpos i).ne'
    have horder : StrictMono bnew := fun _ _ h => sub_lt_sub_right (hb (Fin.succ_lt_succ_iff.mpr h)) _
    exact ih anew bnew hnew horder (rolle_chain deriv_new hz')

/-- Tagged zeros at which a derivative vanishes supply additional derivative zeros
distinct from every open-gap Rolle witness. -/
theorem rolle_tagged {k : ℕ} {f g : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (u : Fin (k+1) → ℝ) (hu : StrictMono u) (hv : ∀ i, f (u i) = 0)
    (tags : Finset (Fin (k+1))) (ht : ∀ i ∈ tags, g (u i) = 0) :
    ∃ Y : Finset ℝ, Y.card = k + tags.card ∧ ∀ z ∈ Y, g z = 0 := by
  classical
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hr (i : Fin k) : ∃ v ∈ Ioo (u i.castSucc) (u i.succ), g v = 0 :=
    exists_hasDerivAt_eq_zero (hu (Fin.castSucc_lt_succ i)) hc.continuousOn
      ((hv _).trans (hv _).symm) (fun x _ => hd x)
  choose v hmem hval using hr
  have hm : StrictMono v := by
    intro i j hij
    exact (hmem i).2.trans_le ((hu.monotone (Fin.succ_le_castSucc_iff.mpr hij)).trans (hmem j).1.le)
  have hdis : Disjoint (Finset.univ.image v) (tags.image u) := by
    rw [Finset.disjoint_left]
    intro z hz ht'
    obtain ⟨i,_, rfl⟩ := mem_image.mp hz
    obtain ⟨j,_,heq⟩ := mem_image.mp ht'
    by_cases h : j ≤ i.castSucc
    · exact (not_lt_of_ge (hu.monotone h)) ((hmem i).1.trans_le heq.ge)
    · have h' : i.succ ≤ j := by exact Nat.lt_of_not_ge h
      exact (not_lt_of_ge (hu.monotone h')) (heq.trans_lt (hmem i).2)
  refine ⟨Finset.univ.image v ∪ tags.image u, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hm.injective,
      Finset.card_image_of_injective _ hu.injective, card_univ, Fintype.card_fin]
  · intro x hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact hval i
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact ht i hi

/-- The exponential zero count includes double contacts (value and first derivative).
Thus Hermite interpolation at mixed simple and double finite nodes is unisolvent. -/
theorem hermite_zero_bound (n k : ℕ) (a b : Fin (n+1+1) → ℝ)
    (ha : ∀ i, a i ≠ 0) (hb : StrictMono b) (u : Fin (k+1) → ℝ)
    (hu : StrictMono u) (hv : ∀ i, eval a b (u i) = 0)
    (tags : Finset (Fin (k+1))) (ht : ∀ i ∈ tags, deriv (eval a b) (u i) = 0) :
    k+1+tags.card ≤ n+1 := by
  classical
  let t : Fin (n+1+1) → ℝ := fun i => b i - b 0
  let anew : Fin (n+1) → ℝ := fun i => a i.succ * t i.succ
  let bnew : Fin (n+1) → ℝ := fun i => t i.succ
  have hnorm (x : ℝ) : eval a t x = exp (-(b 0*x)) * eval a b x := by
    simp only [eval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show t i * x = -(b 0*x) + b i*x by dsimp [t]; ring, Real.exp_add]
    ring
  have deriv_new (x : ℝ) : HasDerivAt (eval a t) (eval anew bnew x) x := by
    have h : eval (fun i => a i*t i) t x = eval anew bnew x := by
      unfold eval
      rw [Fin.sum_univ_succ]
      simp [t,anew,bnew]
    rw [← h]
    exact derivative a t x
  have htag (i : Fin (k+1)) (hi : i ∈ tags) : eval anew bnew (u i) = 0 := by
    have h0 := (derivative a b (u i)).deriv
    have hzero : HasDerivAt (eval a b) 0 (u i) := ht i hi ▸
      (derivative a b (u i)).differentiableAt.hasDerivAt
    have h1 := ((((hasDerivAt_id (u i)).const_mul (b 0)).neg).exp).mul hzero
    have hf : (fun x : ℝ => exp (-(b 0*x))*eval a b x) = eval a t := funext fun x => (hnorm x).symm
    simp only [id_eq, hv, mul_zero, add_zero] at h1
    rw [hf] at h1
    exact (deriv_new _).unique h1
  obtain ⟨Y, hc, hY⟩ := rolle_tagged deriv_new u hu (fun i => by rw [hnorm, hv, mul_zero]) tags htag
  by_contra h
  have hn : n+1 ≤ Y.card := by omega
  let v := Y.orderEmbOfFin rfl
  have hnew (i : Fin (n+1)) : anew i ≠ 0 :=
    mul_ne_zero (ha _) (sub_ne_zero.mpr (hb (Fin.succ_pos i)).ne')
  have horder : StrictMono bnew := fun _ _ hij => sub_lt_sub_right (hb (Fin.succ_lt_succ_iff.mpr hij)) _
  apply distinct_zero_bound n anew bnew hnew horder
  refine ⟨fun i => v (Fin.castLE hn i), fun _ _ hij => v.strictMono hij, ?_⟩
  intro i
  exact hY _ ((Y.orderIsoOfFin rfl) (Fin.castLE hn i)).property

end ExpZeros

#print axioms ExpZeros.rolle_chain
#print axioms ExpZeros.derivative
#print axioms ExpZeros.distinct_zero_bound

#print axioms ExpZeros.rolle_tagged
#print axioms ExpZeros.hermite_zero_bound
