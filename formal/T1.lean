import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Data.Set.Card
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace T1

abbrev X := Set.Icc (0 : ℝ) 1
abbrev Law := Measure X
abbrev Reading (n : ℕ) := Fin n → ℝ

def infinityNode : X := ⟨0, by simp⟩
def physical (μ : Law) : Prop := μ {infinityNode} = 0
def channel (t : ℝ) (x : X) : ℝ := (x : ℝ) ^ t
def moments {n : ℕ} (t : Reading n) (μ : Law) : Reading n :=
  fun i => ∫ x, channel (t i) x ∂μ
def box {n : ℕ} (L U : Reading n) : Set (Reading n) :=
  {v | ∀ i, L i ≤ v i ∧ v i ≤ U i}
def feasible {n : ℕ} (t L U : Reading n) (μ : Law) : Prop :=
  IsProbabilityMeasure μ ∧ moments t μ ∈ box L U
def body {n : ℕ} (t : Reading n) : Set (Reading n) :=
  convexHull ℝ (Set.range (fun (x : X) i => channel (t i) x))
def reward (E : Set X) (μ : Law) : ℝ := μ.real E
def pay {n : ℕ} (c : ℝ) (b t : Reading n) (x : X) : ℝ :=
  c + ∑ i, b i * channel (t i) x
def bound {n : ℕ} (c : ℝ) (b L U : Reading n) : ℝ :=
  c + ∑ i, max (b i * L i) (b i * U i)
def dominates {n : ℕ} (T : Set X) (t : Reading n) (c : ℝ) (b : Reading n) : Prop :=
  ∀ x, T.indicator (fun _ => (1 : ℝ)) x ≤ pay c b t x

def atoms (m : ℕ) (w : Fin m → ℝ≥0) (x : Fin m → X) : Law :=
  ∑ i, (w i : ℝ≥0∞) • Measure.dirac (x i)
def finiteAtoms (μ : Law) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ≥0) (x : Fin m → X), μ = atoms m w x

/-- A physical closed target in compact coordinates: deleting the zero endpoint leaves
a set closed relative to (0,1]; T must be its closure, never an isolated added infinity. -/
def physicalTarget (T : Set X) : Prop :=
  IsClosed T ∧ closure (T \ {infinityNode}) = T

/-- Full target of the finite-error theorem, expressed using its primal and dual
witnesses, rather than a totalized supremum on an empty set. -/
def Main : Prop :=
  ∀ (n : ℕ) (t L U : Reading n), (∀ i, 0 < t i) → StrictMono t → (∀ i, L i ≤ U i) →
  ∀ (T : Set X), physicalTarget T →
    (((body t ∩ box L U).Nonempty →
      ∃ (μ : Law) (w : Fin (n+1) → ℝ≥0) (x : Fin (n+1) → X) (c : ℝ) (b : Reading n),
        μ = atoms (n+1) w x ∧ feasible t L U μ ∧ dominates T t c b ∧
        reward T μ = bound c b L U ∧
        (∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) ∧
        (∀ c' b', dominates T t c' b' → bound c b L U ≤ bound c' b' L U) ∧
        ((interior (body t) ∩ box L U).Nonempty →
          (∀ ε > (0:ℝ), ∃ ν, feasible t L U ν ∧ physical ν ∧ finiteAtoms ν ∧
            reward T μ - ε < reward (T \ {infinityNode}) ν) ∧
          ((∃ ν, feasible t L U ν ∧ physical ν ∧ reward (T \ {infinityNode}) ν = reward T μ) ↔
           ∃ ν, feasible t L U ν ∧ physical ν ∧ reward T ν = reward T μ))) ∧
     ((body t ∩ box L U).Nonempty → ¬(interior (body t) ∩ box L U).Nonempty →
       ∃! μ, feasible t L U μ) ∧
     (¬ (body t ∩ box L U).Nonempty → ∀ μ, ¬ feasible t L U μ))

theorem channel_continuous {t : ℝ} (ht : 0 < t) : Continuous (channel t) :=
  (Real.continuous_rpow_const ht.le).comp continuous_subtype_val

theorem channel_integrable {t : ℝ} (ht : 0 < t) (μ : Law) [IsFiniteMeasure μ] :
    Integrable (channel t) μ := (channel_continuous ht).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem weak_duality {n : ℕ} {t L U b : Reading n} {T : Set X} {c : ℝ}
    (ht : ∀ i, 0 < t i) (hT : MeasurableSet T) (μ : Law)
    (hf : feasible t L U μ) (hq : dominates T t c b) :
    reward T μ ≤ bound c b L U := by
  letI := hf.1
  have hi (i) : Integrable (fun x => b i * channel (t i) x) μ :=
    (channel_integrable (ht i) μ).const_mul _
  have mono := integral_mono ((integrable_const (1:ℝ)).indicator hT)
    ((integrable_const c).add (integrable_finset_sum _ (fun i _ => hi i))) hq
  calc
    reward T μ = ∫ x, T.indicator (fun _ => (1:ℝ)) x ∂μ := by
      simp [reward, integral_indicator hT]
    _ ≤ ∫ x, pay c b t x ∂μ := mono
    _ = c + ∑ i, b i * moments t μ i := by
      unfold pay moments
      rw [integral_add (integrable_const _) (integrable_finset_sum _ (fun i _ => hi i)),
        integral_finset_sum _ (fun i _ => hi i)]
      simp [integral_const_mul]
    _ ≤ bound c b L U := by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro i _
      rcases le_total 0 (b i) with h | h
      · exact (mul_le_mul_of_nonneg_left (hf.2 i).2 h).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left (hf.2 i).1 h).trans (le_max_left _ _)

theorem matching_certifies {n : ℕ} {t L U b : Reading n} {T : Set X} {c : ℝ}
    (ht : ∀ i, 0 < t i) (hT : MeasurableSet T) {μ : Law}
    (hf : feasible t L U μ) (hq : dominates T t c b) (hmatch : reward T μ = bound c b L U) :
    (∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) ∧
    (∀ c' b', dominates T t c' b' → bound c b L U ≤ bound c' b' L U) := by
  exact ⟨fun ν hν => (weak_duality ht hT ν hν hq).trans_eq hmatch.symm,
    fun c' b' h => hmatch.symm.trans_le (weak_duality ht hT μ hf h)⟩

#print axioms T1.channel_continuous
#print axioms T1.channel_integrable
#print axioms T1.weak_duality
#print axioms T1.matching_certifies

/-- A dimension-bounded, positive simplex representation in the original vertices. -/
theorem hull_representation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} {y : V} (hy : y ∈ convexHull ℝ s) :
    ∃ m ≤ Module.finrank ℝ V + 1, ∃ (w : Fin m → ℝ) (p : Fin m → V),
      (∀ i, 0 < w i) ∧ (∀ i, p i ∈ s) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • p i = y := by
  classical
  obtain ⟨ι, hι, p, w, hp, hi, hw, hsum, hy'⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fintype.card ι, hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1), w ∘ e, p ∘ e,
    fun i => hw _, fun i => hp ⟨_, rfl⟩,
    (e.sum_comp w).trans hsum, (e.sum_comp (fun i => w i • p i)).trans hy'⟩

theorem compact_hull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let pts (m : ℕ) := (stdSimplex ℝ (Fin m) × (Fin m → s))
  let eval (m : ℕ) (a : pts m) : V := ∑ i, a.1.1 i • (a.2 i).1
  let d := Module.finrank ℝ V + 1
  have hh : convexHull ℝ s = ⋃ m : Fin (d+1), range (eval m) := by
    ext y
    constructor
    · intro hy
      obtain ⟨m, hm, w, p, hw, hp, h1, hy'⟩ := hull_representation hy
      exact mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le hm⟩,
        ⟨(⟨w, fun i => (hw i).le, h1⟩, fun i => ⟨p i, hp i⟩), hy'⟩⟩
    · intro hy
      obtain ⟨m, a, rfl⟩ := mem_iUnion.mp hy
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => a.1.2.1 i) a.1.2.2
        (fun i _ => subset_convexHull ℝ _ (a.2 i).2)
  rw [hh]
  apply isCompact_iUnion
  intro m
  apply isCompact_range
  unfold eval
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

theorem compact_body {n : ℕ} (t : Reading n) (ht : ∀ i, 0 < t i) :
    IsCompact (body t) := compact_hull (isCompact_range (continuous_pi (fun i => channel_continuous (ht i))))

theorem moments_mem_body {n : ℕ} (t : Reading n) (ht : ∀ i, 0 < t i)
    (μ : Law) [IsProbabilityMeasure μ] : moments t μ ∈ body t := by
  let f (x : X) (i : Fin n) := channel (t i) x
  have hc : Continuous f := continuous_pi (fun i => channel_continuous (ht i))
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  have hv := (convex_convexHull ℝ (range f)).integral_mem (compact_body t ht).isClosed
    (μ := μ) (Filter.Eventually.of_forall (fun x => subset_convexHull ℝ _ (mem_range_self x))) hi
  have he : (∫ x, f x ∂μ) = moments t μ := by
    ext i
    exact ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hi).symm
  exact he ▸ hv

theorem infeasibility {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    (hd : ¬(body t ∩ box L U).Nonempty) (μ : Law) : ¬feasible t L U μ := by
  intro hf
  letI := hf.1
  exact hd ⟨_,moments_mem_body t ht μ,hf.2⟩

theorem atoms_integral (m : ℕ) (w : Fin m → ℝ≥0) (p : Fin m → X) (f : X → ℝ) :
    ∫ x, f x ∂atoms m w p = ∑ i, (w i : ℝ) * f (p i) := by
  unfold atoms
  rw [integral_finset_sum_measure (fun i _ => integrable_dirac.smul_measure (c := (w i : ℝ≥0∞)) ENNReal.coe_ne_top)]
  simp [integral_smul_measure]

theorem atoms_probability (m : ℕ) (w : Fin m → ℝ≥0) (p : Fin m → X)
    (hw : ∑ i, (w i : ℝ) = 1) : IsProbabilityMeasure (atoms m w p) := by
  constructor
  have h₁ : ∑ i, w i = 1 := by exact_mod_cast hw
  simp [atoms, Measure.finset_sum_apply, h₁, ← ENNReal.coe_finset_sum]

theorem body_realized {n : ℕ} (t : Reading n) {y : Reading n} (hy : y ∈ body t) :
    ∃ μ, IsProbabilityMeasure μ ∧ moments t μ = y ∧ finiteAtoms μ := by
  obtain ⟨m, _, w, p, hw, hp, h1, hsum⟩ := hull_representation hy
  choose x hx using hp
  let v (i : Fin m) : ℝ≥0 := ⟨w i,(hw i).le⟩
  refine ⟨atoms m v x, atoms_probability _ _ _ h1, ?_, ⟨m,v,x,rfl⟩⟩
  ext j
  change ∫ a, channel (t j) a ∂atoms m v x = y j
  rw [atoms_integral]
  have h := congrFun hsum j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  simpa only [v, ← hx] using h

def marked {n : ℕ} (t : Reading n) (T : Set X) : Set (Reading n × ℝ) :=
  (Set.range (fun (x : X) => ((fun i => channel (t i) x), (0:ℝ)))) ∪
    (fun (x : X) => ((fun i => channel (t i) x), (1:ℝ))) '' T

theorem marked_compact {n : ℕ} {t : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) : IsCompact (marked t T) := by
  have h : Continuous (fun (x : X) i => channel (t i) x) := continuous_pi (fun i => channel_continuous (ht i))
  exact (isCompact_range (h.prodMk continuous_const)).union (hT.isCompact.image (h.prodMk continuous_const))

theorem law_marked_mem {n : ℕ} {t : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) (μ : Law) [IsProbabilityMeasure μ] :
    (moments t μ,reward T μ) ∈ convexHull ℝ (marked t T) := by
  classical
  let f (x : X) (i : Fin n) := channel (t i) x
  let g := T.indicator (fun _ => (1:ℝ))
  have hc : Continuous f := continuous_pi (fun i => channel_continuous (ht i))
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace f)
  have hj : Integrable g μ := (integrable_const _).indicator hT.measurableSet
  have hh (x) : (f x,g x) ∈ marked t T := by
    by_cases hx : x ∈ T
    · exact Or.inr ⟨x,hx,by simp [f,g,hx]⟩
    · exact Or.inl ⟨x,by simp [f,g,hx]⟩
  have h := (convex_convexHull ℝ _).integral_mem (compact_hull (marked_compact ht hT)).isClosed
    (Filter.Eventually.of_forall (fun x => subset_convexHull ℝ _ (hh x))) (hi.prodMk hj)
  have he : (∫ x, (f x, g x) ∂μ) = (moments t μ, reward T μ) := by
    apply Prod.ext
    · change (ContinuousLinearMap.fst ℝ (Reading n) ℝ) _ = _
      rw [← (ContinuousLinearMap.fst ℝ (Reading n) ℝ).integral_comp_comm (hi.prodMk hj)]
      ext i
      exact ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hi).symm
    · change (ContinuousLinearMap.snd ℝ (Reading n) ℝ) _ = _
      rw [← (ContinuousLinearMap.snd ℝ (Reading n) ℝ).integral_comp_comm (hi.prodMk hj)]
      change (∫ a, g a ∂μ) = _
      simp [g,reward,integral_indicator hT.measurableSet]
  exact he ▸ h


theorem physical_reward (T : Set X) {μ : Law} (h : physical μ) :
    reward (T \ {infinityNode}) μ = reward T μ := by
  simp only [reward,Measure.real_def,measure_diff_null h]

theorem physical_attainment_iff {n : ℕ} (t L U : Reading n) (T : Set X) (r : ℝ) :
    (∃ ν, feasible t L U ν ∧ physical ν ∧ reward (T \ {infinityNode}) ν = r) ↔
      ∃ ν, feasible t L U ν ∧ physical ν ∧ reward T ν = r := by
  constructor <;> rintro ⟨ν,hν,hp,h⟩ <;> refine ⟨ν,hν,hp,?_⟩
  · rwa [physical_reward T hp] at h
  · rwa [physical_reward T hp]

/-- A boundary point of a finite-dimensional convex hull needs no more
than the ambient dimension in the strictly positive simplex representation. -/
theorem boundary_hull_representation {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} {y : V} (hy : y ∈ convexHull ℝ s)
    (hb : y ∉ interior (convexHull ℝ s)) :
    ∃ m ≤ Module.finrank ℝ V, ∃ (w : Fin m → ℝ) (p : Fin m → V),
      (∀ i, 0 < w i) ∧ (∀ i, p i ∈ s) ∧ (∑ i, w i = 1) ∧ ∑ i, w i • p i = y := by
  classical
  obtain ⟨ι, hι, p, w, hp, hi, hw, hsum, hy'⟩ := eq_pos_convex_span_of_mem_convexHull hy
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,?_,w ∘ e,p ∘ e,fun i => hw _,fun i => hp ⟨_,rfl⟩,
    (e.sum_comp w).trans hsum,(e.sum_comp (fun i => w i • p i)).trans hy'⟩
  by_contra! hlarge
  have hd := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  have hcard : Fintype.card ι = Module.finrank ℝ V + 1 := by omega
  let b : AffineBasis ι ℝ V := ⟨p,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr hcard⟩
  apply hb
  apply interior_mono (convexHull_mono (𝕜 := ℝ) hp)
  change y ∈ interior (convexHull ℝ (range b))
  rw [b.interior_convexHull]
  intro i
  have hc := b.coord_apply_combination_of_mem (Finset.mem_univ i) hsum
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hc
  change b.coord i (∑ j, w j • p j) = w i at hc
  rw [← hy',hc]
  exact hw i

theorem top_fiber_boundary {n : ℕ} {s : Set (Reading n × ℝ)} {y : Reading n × ℝ}
    (hmax : ∀ z ∈ s, z.1 = y.1 → z.2 ≤ y.2) : y ∉ interior s := by
  intro h
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
  let z : Reading n × ℝ := (y.1,y.2 + r/2)
  have hz : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball,Prod.dist_eq]
    simp only [z,dist_self, Real.dist_eq, add_sub_cancel_left, max_lt_iff]
    exact ⟨hr,by rw [abs_of_pos (by positivity)]; linarith⟩
  have := hmax z (hball hz) rfl
  change y.2 + r/2 ≤ y.2 at this
  linarith
theorem marked_realized {n : ℕ} (t : Reading n) {T : Set X} (hT : MeasurableSet T)
    {y : Reading n × ℝ} (hy : y ∈ convexHull ℝ (marked t T))
    (hb : y ∉ interior (convexHull ℝ (marked t T))) :
    ∃ m ≤ n+1, ∃ (w : Fin m → ℝ≥0) (x : Fin m → X),
      IsProbabilityMeasure (atoms m w x) ∧ moments t (atoms m w x) = y.1 ∧
      y.2 ≤ reward T (atoms m w x) := by
  classical
  obtain ⟨m, hm, w, p, hw, hp, h1, hsum⟩ := boundary_hull_representation hy hb
  have H (i) : ∃ x, (∀ j, channel (t j) x = (p i).1 j) ∧
      (p i).2 ≤ T.indicator (fun _ => (1:ℝ)) x := by
    rcases hp i with ⟨x,hx⟩ | ⟨x,hx,he⟩
    · exact ⟨x,fun j => congrFun (congrArg Prod.fst hx) j, by
        rw [← hx]; by_cases h : x ∈ T <;> simp [h]⟩
    · exact ⟨x,fun j => congrFun (congrArg Prod.fst he) j, by simp [← he,hx]⟩
  choose x hread hre using H
  let v (i : Fin m) : ℝ≥0 := ⟨w i,(hw i).le⟩
  haveI hv := atoms_probability m v x h1
  refine ⟨m,?_,v,x,hv,?_,?_⟩
  · simpa [Module.finrank_prod, Module.finrank_pi_fintype, Reading, Nat.add_assoc] using hm
  · ext j
    change ∫ a, channel (t j) a ∂atoms m v x = y.1 j
    rw [atoms_integral]
    simpa [v,hread,Prod.fst_sum] using congrArg (fun u : Reading n × ℝ => u.1 j) hsum
  · have h := congrArg Prod.snd hsum
    simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h
    have hI : reward T (atoms m v x) = ∫ a, T.indicator (fun _ => (1:ℝ)) a ∂atoms m v x := by
      simp [reward,integral_indicator hT]
    rw [hI, atoms_integral, ← h]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hre i) (hw i).le)

theorem compact_primal_attained {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) (hB : (body t ∩ box L U).Nonempty) :
    ∃ m ≤ n+1, ∃ (w : Fin m → ℝ≥0) (x : Fin m → X),
      feasible t L U (atoms m w x) ∧ ∀ ν, feasible t L U ν → reward T ν ≤ reward T (atoms m w x) := by
  let S := convexHull ℝ (marked t T) ∩ Prod.fst ⁻¹' box L U
  have hcl : IsClosed (box L U) := by
    simp only [box, Set.setOf_forall]
    exact isClosed_iInter (fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const))
  have hs : IsCompact S := (compact_hull (marked_compact ht hT)).inter_right
    (hcl.preimage continuous_fst)
  obtain ⟨v,hv1,hv2⟩ := hB
  obtain ⟨μ,hμ,hm,_⟩ := body_realized t hv1
  letI := hμ
  have hmember (ν) (hν : feasible t L U ν) : (moments t ν,reward T ν) ∈ S := by
    letI := hν.1
    exact ⟨law_marked_mem ht hT ν,hν.2⟩
  obtain ⟨y,hy,hymax⟩ := hs.exists_isMaxOn ⟨_,hmember μ ⟨hμ,hm ▸ hv2⟩⟩ continuous_snd.continuousOn
  have hb : y ∉ interior (convexHull ℝ (marked t T)) := top_fiber_boundary (fun z hz he =>
    hymax (show z ∈ S from ⟨hz,show z.1 ∈ box L U from he ▸ hy.2⟩))
  obtain ⟨m, hm, w, x, hprob, hread, hcost⟩ := marked_realized t hT.measurableSet hy.1 hb
  exact ⟨m,hm,w,x,⟨hprob,hread ▸ hy.2⟩,fun ν hν => (hymax (hmember ν hν)).trans hcost⟩

#print axioms T1.hull_representation
#print axioms T1.compact_hull
#print axioms T1.compact_body
#print axioms T1.moments_mem_body
#print axioms T1.infeasibility
#print axioms T1.atoms_integral
#print axioms T1.atoms_probability
#print axioms T1.body_realized
#print axioms T1.marked_compact
#print axioms T1.law_marked_mem
#print axioms T1.physical_reward
#print axioms T1.physical_attainment_iff
#print axioms T1.boundary_hull_representation
#print axioms T1.top_fiber_boundary
#print axioms T1.marked_realized
#print axioms T1.compact_primal_attained

def label {n : ℕ} (t : Reading n) (x : X) : Reading n := fun i => channel (t i) x

def lowerPhysical {n : ℕ} (t : Reading n) (T : Set X) : Set (Reading n × ℝ) :=
  {v | ∃ x : X, x ≠ infinityNode ∧ v.1 = label t x ∧ v.2 ≤ T.indicator (fun _ => (1:ℝ)) x}

theorem physical_dense : Dense ({infinityNode}ᶜ : Set X) := by
  exact dense_compl_singleton _

theorem interior_mem_of_mem_interior_closure {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} (hs : Convex ℝ s) {y : V}
    (hy : y ∈ interior (closure s)) : y ∈ interior s := by
  have hcl : IsClosed (affineSpan ℝ s : Set V) :=
    (AffineSubspace.isClosed_direction_iff _).mp (Submodule.closed_of_finiteDimensional _)
  have hle : closure s ⊆ (affineSpan ℝ s : Set V) := closure_minimal (subset_affineSpan _ _) hcl
  have htop : affineSpan ℝ s = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top (show (interior (closure s)).Nonempty from ⟨y,hy⟩)]
    exact affineSpan_le.mpr (interior_subset.trans hle)
  rwa [hs.interior_closure_eq_interior_of_nonempty_interior (hs.interior_nonempty_iff_affineSpan_eq_top.mpr htop)] at hy

theorem lowerPhysical_closure {n : ℕ} {t : Reading n} (ht : ∀ i, 0 < t i) {T : Set X}
    (hT : physicalTarget T) :
    let C := convexHull ℝ (lowerPhysical t T)
    body t ×ˢ Set.Iic (0:ℝ) ⊆ closure C ∧ convexHull ℝ (marked t T) ⊆ closure C := by
  classical
  let C := convexHull ℝ (lowerPhysical t T)
  have hc : Continuous (label t) := continuous_pi (fun i => channel_continuous (ht i))
  have base (r : ℝ) (hr : r ≤ 0) (x : X) : (label t x,r) ∈ closure C := by
    have hm : Set.MapsTo (fun x : X => (label t x,r)) ({infinityNode}ᶜ) C := by
      intro a ha
      exact subset_convexHull ℝ _ ⟨a,ha,rfl,hr.trans (by by_cases h : a ∈ T <;> simp [h])⟩
    exact hm.closure (hc.prodMk continuous_const) (physical_dense x)
  have lifts : Set.range (label t) ×ˢ Iic (0:ℝ) ⊆ closure C := by
    rintro ⟨u,r⟩ ⟨⟨x,rfl⟩,hr⟩
    exact base _ hr x
  constructor
  · have h := convexHull_min lifts (convex_convexHull ℝ _).closure
    rwa [convexHull_prod, (convex_Iic _).convexHull_eq] at h
  · apply convexHull_min _ (convex_convexHull ℝ _).closure
    rintro u (⟨a,rfl⟩ | ⟨a,ha,rfl⟩)
    · exact base 0 le_rfl a
    · have hm : Set.MapsTo (fun x : X => (label t x,(1:ℝ))) (T \ {infinityNode}) C := by
        intro z hz
        exact subset_convexHull ℝ _ ⟨z,hz.2,rfl,by simp [hz.1]⟩
      apply hm.closure (hc.prodMk continuous_const)
      rwa [hT.2]

theorem lowerPhysical_realized {n : ℕ} {t : Reading n} {T : Set X} (hT : MeasurableSet T)
    {y : Reading n × ℝ} (hy : y ∈ convexHull ℝ (lowerPhysical t T)) :
    ∃ μ, IsProbabilityMeasure μ ∧ physical μ ∧ finiteAtoms μ ∧
      moments t μ = y.1 ∧ y.2 ≤ reward T μ := by
  classical
  obtain ⟨m, _, w, p, hw, hp, h1, hsum⟩ := hull_representation hy
  choose x hx hread hre using hp
  let v (i : Fin m) : ℝ≥0 := ⟨w i,(hw i).le⟩
  haveI hv := atoms_probability m v x h1
  refine ⟨atoms m v x,hv,?_,⟨m,v,x,rfl⟩,?_,?_⟩
  · simp [physical, atoms, Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),hx]
  · ext j
    change ∫ a, channel (t j) a ∂atoms m v x = y.1 j
    rw [atoms_integral]
    have h := congrArg (fun u : Reading n × ℝ => u.1 j) hsum
    simpa [v,Prod.fst_sum,hread,label] using h
  · have h := congrArg Prod.snd hsum
    simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul] at h
    have hI : reward T (atoms m v x) = ∫ a, T.indicator (fun _ => (1:ℝ)) a ∂atoms m v x := by
      simp [reward,integral_indicator hT]
    rw [hI, atoms_integral, ← h]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hre i) (hw i).le)

/-- Every feasible compactified law can be approximated in reward by genuine finite-rate
laws satisfying every original exact or inexact reading, provided the box meets the interior. -/
theorem interior_physical_approximation {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : physicalTarget T) (hB : (interior (body t) ∩ box L U).Nonempty)
    {μ : Law} (hf : feasible t L U μ) {ε : ℝ} (he : 0 < ε) :
    ∃ ν, feasible t L U ν ∧ physical ν ∧ finiteAtoms ν ∧ reward T μ - ε < reward (T \ {infinityNode}) ν := by
  letI := hf.1
  obtain ⟨y,hy,hb⟩ := hB
  let C := convexHull ℝ (lowerPhysical t T)
  have hC : Convex ℝ C := convex_convexHull _ _
  obtain ⟨hbase,hmarked⟩ := lowerPhysical_closure ht hT
  have ha : (y,(-1:ℝ)) ∈ interior C := by
    apply interior_mem_of_mem_interior_closure hC
    apply interior_mono hbase
    rw [interior_prod_eq,interior_Iic]
    exact ⟨hy,by norm_num⟩
  have hμ : (moments t μ,reward T μ) ∈ closure C := hmarked (law_marked_mem ht hT.1 μ)
  let θ := min (ε/4) (1/2)
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ1 : 0 ≤ 1-θ := by have hh := min_le_right (ε/4) (1/2:ℝ); dsimp [θ]; linarith
  have ha' := interior_subset (hC.combo_interior_closure_mem_interior ha hμ hθ hθ1 (by ring))
  obtain ⟨ν,hν,hp,hFin,hMom,hRe⟩ := lowerPhysical_realized hT.1.measurableSet ha'
  refine ⟨ν,⟨hν,?_⟩,hp,hFin,?_⟩
  · have hbox : Convex ℝ (box L U) := by
      have h : box L U = Set.Icc L U := Set.ext (fun v => ⟨fun z => ⟨fun i => (z i).1,fun i => (z i).2⟩,
        fun z i => ⟨z.1 i,z.2 i⟩⟩)
      rw [h]; exact convex_Icc _ _
    rw [hMom]
    exact hbox hb hf.2 hθ.le hθ1 (by ring)
  · rw [physical_reward T hp]
    apply lt_of_lt_of_le _ hRe
    change reward T μ - ε < θ * (-1) + (1-θ) * reward T μ
    have hμ1 : reward T μ ≤ 1 := by
      simpa [reward] using (measureReal_mono (μ := μ) (subset_univ T))
    have hε : θ ≤ ε/4 := min_le_left _ _
    nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hμ1)]

open scoped Pointwise

theorem box_convex {n : ℕ} (L U : Reading n) : Convex ℝ (box L U) := by
  have h : box L U = Set.Icc L U := Set.ext (fun v => ⟨fun z => ⟨fun i => (z i).1,fun i => (z i).2⟩,
    fun z i => ⟨z.1 i,z.2 i⟩⟩)
  rw [h]; exact convex_Icc _ _

theorem split_linear_form {n : ℕ} (f : (Reading n × ℝ) →L[ℝ] ℝ) (u : Reading n) (s : ℝ) :
    f (u,s) = (∑ i, f (Pi.single i 1,0) * u i) + f (0,1) * s := by
  classical
  have h : (u,s) = (∑ i, u i • ((Pi.single i (1:ℝ) : Reading n),(0:ℝ))) + s • ((0:Reading n),(1:ℝ)) := by
    ext j
    · simp [Prod.fst_sum,Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [h,map_add,map_sum,map_smul]
  simp only [map_smul, smul_eq_mul, mul_comm]

theorem interior_support_functional {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : physicalTarget T) (hB : (interior (body t) ∩ box L U).Nonempty)
    {μ : Law}
    (hm : ∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) :
    ∃ f : (Reading n × ℝ) →L[ℝ] ℝ, 0 < f (0,1) ∧
      ∀ a ∈ convexHull ℝ (marked t T), ∀ b ∈ box L U,
        f (a - (b,0)) ≤ f (0,reward T μ) := by
  classical
  let C := convexHull ℝ (lowerPhysical t T)
  let B : Set (Reading n × ℝ) := box L U ×ˢ {(0:ℝ)}
  let D := C - B
  have hC : Convex ℝ C := convex_convexHull _ _
  have hD : Convex ℝ D := hC.sub ((box_convex L U).prod (convex_singleton _))
  obtain ⟨y,hy,hb⟩ := hB
  obtain ⟨hbase,hmarked⟩ := lowerPhysical_closure ht hT
  have ha : (y,(-1:ℝ)) ∈ interior C := by
    apply interior_mem_of_mem_interior_closure hC
    apply interior_mono hbase
    rw [interior_prod_eq,interior_Iic]
    exact ⟨hy,by norm_num⟩
  have hA : ((0 : Reading n),(-1:ℝ)) ∈ interior D := by
    let S := (fun v : Reading n × ℝ => v + (y,0)) ⁻¹' interior C
    have hop : IsOpen S := isOpen_interior.preimage (continuous_id.add continuous_const)
    have hsub : S ⊆ D := by
      intro v hv
      exact ⟨v+(y,0),interior_subset hv,(y,0),⟨hb,rfl⟩,by simp⟩
    apply interior_maximal hsub hop
    simpa [S] using ha
  have hnot : ((0 : Reading n),reward T μ) ∉ interior D := by
    apply top_fiber_boundary
    rintro z ⟨a,ha,b,hb,rfl⟩ he
    obtain ⟨ν,hν,_,_,hmo,hre⟩ := lowerPhysical_realized hT.1.measurableSet ha
    have hfst : a.1 = b.1 := sub_eq_zero.mp he
    have hn := hm ν ⟨hν,hmo ▸ hfst ▸ hb.1⟩
    change a.2 - b.2 ≤ _
    rw [show b.2 = 0 from hb.2, sub_zero]
    exact hre.trans hn
  obtain ⟨f,hsep⟩ := geometric_hahn_banach_open_point hD.interior isOpen_interior hnot
  have hpos := hsep _ hA
  rw [split_linear_form f (0:Reading n) (-1), split_linear_form f (0:Reading n) (reward T μ)] at hpos
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero,zero_add,mul_neg,mul_one] at hpos
  have hn : 0 ≤ reward T μ := ENNReal.toReal_nonneg
  have hd : 0 < f (0,1) := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hn]
  refine ⟨f,hd,?_⟩
  have hclose : closure (interior D) ⊆ {v | f v ≤ f (0,reward T μ)} :=
    closure_minimal (fun v hv => (hsep v hv).le) (isClosed_le f.continuous continuous_const)
  rw [hD.closure_interior_eq_closure_of_nonempty_interior ⟨_,hA⟩] at hclose
  intro a ha b hb
  have hsub : C ⊆ {v : Reading n × ℝ | f (v-(b,0)) ≤ f (0,reward T μ)} := by
    intro v hv
    exact hclose (subset_closure (show v-(b,0) ∈ D from ⟨v,hv,(b,0),⟨hb,rfl⟩,rfl⟩))
  exact (closure_minimal hsub (isClosed_le (f.continuous.comp (continuous_id.sub continuous_const))
    continuous_const)) (hmarked ha)

theorem cost_of_separating_form {n : ℕ} {t L U : Reading n} {T : Set X} {R : ℝ}
    (hLU : ∀ i, L i ≤ U i)
    (f : (Reading n × ℝ) →L[ℝ] ℝ) (hd : 0 < f (0,1))
    (hs : ∀ a ∈ convexHull ℝ (marked t T), ∀ b ∈ box L U, f (a-(b,0)) ≤ f (0,R)) :
    ∃ c b, dominates T t c b ∧ R = bound c b L U := by
  classical
  let d := f (0,1)
  let a (i : Fin n) := f (Pi.single i (1:ℝ),0)
  let b (i : Fin n) := -(a i)/d
  let z (i : Fin n) := if 0 ≤ b i then U i else L i
  let c := R - ∑ i, b i * z i

  have hz : z ∈ box L U := by
    intro i
    dsimp [z]
    split <;> simp [hLU i]
  have hcoef (i : Fin n) : b i * d = -a i := div_mul_cancel₀ _ hd.ne'
  have hscale (v : Reading n) : (∑ i, b i * v i) * d = -(∑ i, a i * v i) := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    linear_combination (v i) * (hcoef i)
  refine ⟨c,b,?_,?_⟩
  · intro x
    let r := T.indicator (fun _ => (1:ℝ)) x
    have hx : (label t x,r) ∈ marked t T := by
      by_cases h : x ∈ T
      · exact Or.inr ⟨x,h,by simp [r,h,label] ; rfl⟩
      · exact Or.inl ⟨x,by simp [r,h,label] ; rfl⟩
    have h := hs _ (subset_convexHull ℝ _ hx) z hz
    change f (label t x-z,r-0) ≤ f (0,R) at h
    rw [sub_zero,split_linear_form f (label t x-z) r,split_linear_form f 0 (R)] at h
    change (∑ i, a i * (label t x-z) i) + d*r ≤ (∑ i, a i * (0 : Reading n) i) + d*R at h
    simp only [Pi.sub_apply,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,mul_sub,
      Finset.sum_sub_distrib] at h
    change r ≤ (R - ∑ i, b i * z i) + ∑ i, b i * label t x i
    apply (mul_le_mul_iff_of_pos_right hd).mp
    rw [add_mul,sub_mul,hscale,hscale]
    linarith
  · have hmax (i : Fin n) : max (b i * L i) (b i * U i) = b i * z i := by
      by_cases hi : 0 ≤ b i
      · simp [z,hi,max_eq_right (mul_le_mul_of_nonneg_left (hLU i) hi)]
      · simp [z,hi,max_eq_left (mul_le_mul_of_nonpos_left (hLU i) (le_of_not_ge hi))]
    simp [bound,c,hmax]


/-- The supporting functional gives an attained signed-channel certificate, even if the
box fixes some or every reading exactly. -/
theorem interior_dual_attained {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : physicalTarget T) (hB : (interior (body t) ∩ box L U).Nonempty)
    {μ : Law} (hf : feasible t L U μ)
    (hm : ∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) :
    ∃ c b, dominates T t c b ∧ reward T μ = bound c b L U := by
  classical
  obtain ⟨f,hd,hs⟩ := interior_support_functional ht hT hB hm
  exact cost_of_separating_form (fun i => (hf.2 i).1.trans (hf.2 i).2) f hd hs

theorem atoms_pad {m N : ℕ} (h : m ≤ N) (w : Fin m → ℝ≥0) (x : Fin m → X) :
    ∃ (v : Fin N → ℝ≥0) (p : Fin N → X), atoms N v p = atoms m w x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨Fin.addCases w (fun _ : Fin d => 0), Fin.addCases x (fun _ : Fin d => infinityNode),?_⟩
  simp [atoms,Fin.sum_univ_add]

/-- Complete finite-error theorem for every error box meeting the interior of the compact moment
body, with an attained exact signed-channel bound and a finite physical approximating sequence. -/
theorem interior_finite_error_resolution {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : physicalTarget T) (hB : (interior (body t) ∩ box L U).Nonempty) :
    ∃ (μ : Law) (w : Fin (n+1) → ℝ≥0) (x : Fin (n+1) → X) (c : ℝ) (b : Reading n),
        μ = atoms (n+1) w x ∧ feasible t L U μ ∧ dominates T t c b ∧
        reward T μ = bound c b L U ∧
        (∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) ∧
        (∀ c' b', dominates T t c' b' → bound c b L U ≤ bound c' b' L U) ∧
        (∀ ε > (0:ℝ), ∃ ν, feasible t L U ν ∧ physical ν ∧ finiteAtoms ν ∧
          reward T μ - ε < reward (T \ {infinityNode}) ν) ∧
        ((∃ ν, feasible t L U ν ∧ physical ν ∧ reward (T \ {infinityNode}) ν = reward T μ) ↔
          ∃ ν, feasible t L U ν ∧ physical ν ∧ reward T ν = reward T μ) := by
  obtain ⟨m,hm,w,x,hf,hmax⟩ := compact_primal_attained ht hT.1
    (hB.mono (Set.inter_subset_inter_left _ interior_subset))
  obtain ⟨c,b,hdom,hmatch⟩ := interior_dual_attained ht hT hB hf hmax
  obtain ⟨v,p,hpad⟩ := atoms_pad hm w x
  exact ⟨_,v,p,c,b,hpad.symm,hf,hdom,hmatch,hmax,(matching_certifies ht hT.1.measurableSet hf hdom hmatch).2,
    fun _ he => interior_physical_approximation ht hT hB hf he,physical_attainment_iff _ _ _ _ _⟩

theorem exponential_unisolvence (n : ℕ) {t z : Fin n → ℝ} (ht : StrictMono t) (hz : StrictMono z)
    (w : Fin n → ℝ) (h : ∀ j, ∑ i, w i * Real.exp (t i * z j) = 0) :
    ∀ i, w i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let u (i : Fin (n+1)) := t i - t 0
    let g (y : ℝ) := ∑ i, w i * Real.exp (u i * y)
    let dg (y : ℝ) := ∑ i : Fin n, (w i.succ * u i.succ) * Real.exp (u i.succ * y)
    have hg (j) : g (z j) = 0 := by
      calc
        g (z j) = (∑ i, w i * Real.exp (t i * z j)) * Real.exp (-(t 0 * z j)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [mul_assoc,← Real.exp_add]
          congr 2
          dsimp [u]; ring
        _ = 0 := by rw [h,zero_mul]
    have hder (y) : HasDerivAt g (dg y) y := by
      have hs (i : Fin (n+1)) :
          HasDerivAt (fun a => w i * Real.exp (u i*a)) ((w i*u i)*Real.exp (u i*y)) y := by
        convert (((hasDerivAt_id y).const_mul (u i)).exp.const_mul (w i)) using 1; simp [id_eq,mul_comm,mul_left_comm,mul_assoc]
      have H := HasDerivAt.sum (u := Finset.univ) (fun i _ => hs i)
      convert H using 1
      change dg y = ∑ i, w i * u i * Real.exp (u i * y)
      rw [Fin.sum_univ_succ]
      simp [dg,u]
    have hc : Continuous g := continuous_iff_continuousAt.mpr (fun y => (hder y).continuousAt)
    have hr (i : Fin n) := exists_hasDerivAt_eq_zero (hz (Fin.castSucc_lt_succ i)) hc.continuousOn
      ((hg i.castSucc).trans (hg i.succ).symm) (fun y _ => hder y)
    choose k hk hd using hr
    have hkm : StrictMono k := by
      intro i j hij
      exact (hk i).2.trans ((hz.monotone (show i.succ ≤ j.castSucc from hij)).trans_lt (hk j).1)
    have hum : StrictMono (fun i : Fin n => u i.succ) :=
      fun i j hij => sub_lt_sub_right (ht (Fin.succ_lt_succ_iff.mpr hij)) _
    have hwi := ih hum hkm (fun i => w i.succ*u i.succ) hd
    have hws (i : Fin n) : w i.succ = 0 :=
      (mul_eq_zero.mp (hwi i)).resolve_right (sub_ne_zero.mpr (ht (show (0 : Fin (n+1)) < i.succ by exact Nat.succ_pos _)).ne')
    intro i
    refine Fin.cases ?_ (fun j => hws j) i
    have hh := h 0
    rw [Fin.sum_univ_succ] at hh
    simpa [hws,Real.exp_ne_zero] using hh

theorem positive_power_unisolvence {n : ℕ} {x t : Fin n → ℝ} (hx : StrictMono x)
    (hpos : ∀ i, 0 < x i) (ht : StrictMono t) (w : Fin n → ℝ)
    (h : ∀ j, ∑ i, w i * (x j) ^ (t i) = 0) : ∀ i, w i = 0 := by
  apply exponential_unisolvence _ ht (show StrictMono (fun i => Real.log (x i)) from
    fun i _ hij => Real.log_lt_log (hpos i) (hx hij)) w
  intro j
  simpa only [Real.rpow_def_of_pos (hpos j), mul_comm (Real.log _) _] using h j

theorem positive_power_weights {n : ℕ} {x t : Fin n → ℝ} (hx : StrictMono x)
    (hpos : ∀ i, 0 < x i) (ht : StrictMono t) (w : Fin n → ℝ)
    (h : ∀ j, ∑ i, w i * (x i) ^ (t j) = 0) : ∀ i, w i = 0 := by
  apply exponential_unisolvence _ (show StrictMono (fun i => Real.log (x i)) from
    fun i _ hij => Real.log_lt_log (hpos i) (hx hij)) ht w
  intro j
  simpa only [fun i => Real.rpow_def_of_pos (hpos i)] using h j

/-- Including the constant observation preserves weight uniqueness at the zero endpoint,
where a positive-exponent row vanishes. -/
theorem compact_power_weights {n : ℕ} {x t : Fin (n+1) → ℝ} (hx : StrictMono x)
    (hpos : 0 ≤ x 0) (ht : StrictMono t) (ht0 : t 0 = 0) (w : Fin (n+1) → ℝ)
    (h : ∀ j, ∑ i, w i * (x i) ^ (t j) = 0) : ∀ i, w i = 0 := by
  rcases hpos.eq_or_lt with hx0 | hx0
  · have hz (i : Fin n) : (0 : Fin (n+1)) < i.succ := Nat.succ_pos _
    have hh (j : Fin n) : ∑ i : Fin n, w i.succ * (x i.succ)^(t j.succ) = 0 := by
      have hne : t j.succ ≠ 0 := (ht0 ▸ ht (hz j)).ne'
      simpa only [Fin.sum_univ_succ, ← hx0, Real.zero_rpow hne, mul_zero, zero_add] using h j.succ
    have hw := positive_power_weights (x := x ∘ Fin.succ) (t := t ∘ Fin.succ)
      (hx.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij)) (fun i => hx0 ▸ hx (hz i))
      (ht.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij)) (fun i => w i.succ) hh
    intro i
    refine Fin.cases ?_ (fun j => hw j) i
    have h0 := h 0
    rw [Fin.sum_univ_succ] at h0
    simpa [hw,ht0] using h0
  · exact positive_power_weights hx (fun i => hx0.trans_le (hx.monotone (Fin.zero_le i))) ht w h

theorem compact_power_unisolvence {n : ℕ} {x t : Fin (n+1) → ℝ} (hx : StrictMono x)
    (hpos : 0 ≤ x 0) (ht : StrictMono t) (ht0 : t 0 = 0) (w : Fin (n+1) → ℝ)
    (h : ∀ j, ∑ i, w i * (x j) ^ (t i) = 0) : ∀ i, w i = 0 := by
  rcases hpos.eq_or_lt with hx0 | hx0
  · have hz (i : Fin n) : (0 : Fin (n+1)) < i.succ := Nat.succ_pos _
    have hne (i : Fin n) : t i.succ ≠ 0 := (ht0 ▸ ht (hz i)).ne'
    have hzero := h 0
    rw [Fin.sum_univ_succ] at hzero
    have h0 : w 0 = 0 := by simpa [← hx0,ht0,fun i => Real.zero_rpow (hne i)] using hzero
    have hh (j : Fin n) : ∑ i : Fin n, w i.succ * (x j.succ)^(t i.succ) = 0 := by
      simpa only [Fin.sum_univ_succ,h0,zero_mul,zero_add] using h j.succ
    have hw := positive_power_unisolvence (x := x ∘ Fin.succ) (t := t ∘ Fin.succ)
      (hx.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij)) (fun i => hx0 ▸ hx (hz i))
      (ht.comp (fun _ _ hij => Fin.succ_lt_succ_iff.mpr hij)) (fun i => w i.succ) hh
    exact fun i => Fin.cases h0 (fun j => hw j) i
  · exact positive_power_unisolvence hx (fun i => hx0.trans_le (hx.monotone (Fin.zero_le i))) ht w h

theorem body_has_interior {n : ℕ} {t : Reading n} (ht : ∀ i, 0 < t i) (hmono : StrictMono t) :
    (interior (body t)).Nonempty := by
  let z (i : Fin n) : ℝ := ((i:ℕ)+1:ℝ)/((n:ℝ)+1)
  have hz (i : Fin n) : 0 < z i := by dsimp [z]; positivity
  have hzz (i : Fin n) : z i ≤ 1 := by
    dsimp [z]
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast Nat.add_le_add_right i.isLt.le 1
  have hm : StrictMono z := by
    intro i j hij
    apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ)+1)).mpr
    exact_mod_cast Nat.add_lt_add_right (show i.val < j.val from hij) 1
  let p (i : Fin n) : X := ⟨z i,(hz i).le,hzz i⟩
  let a (i : Fin n) := label t (p i)
  have hi : LinearIndependent ℝ a := by
    apply Fintype.linearIndependent_iff.mpr
    intro w h
    apply positive_power_weights hm hz hmono
    intro j
    simpa [a,label,p,channel] using congrFun h j
  have hspan := hi.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_pi_fintype,Reading])
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  have hle : insert 0 (range a) ⊆ range (label t) := by
    intro v hv
    rcases hv with rfl | ⟨i,rfl⟩
    · exact ⟨infinityNode,funext (fun i => Real.zero_rpow (ht i).ne')⟩
    · exact ⟨p i,rfl⟩
  apply top_unique
  intro v _
  apply affineSpan_mono ℝ hle
  change v ∈ (affineSpan ℝ (insert 0 (range a)) : Set (Reading n))
  rw [affineSpan_insert_zero,hspan]
  trivial

theorem boundary_exposing_contrast {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    (hmono : StrictMono t) (hb : (body t ∩ box L U).Nonempty)
    (hn : ¬(interior (body t) ∩ box L U).Nonempty) :
    ∃ (f : Reading n →L[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧
      (∀ y ∈ body t, f y ≤ c) ∧ (∀ y ∈ box L U, c ≤ f y) ∧
      ∀ μ, feasible t L U μ → ∀ᵐ x ∂μ, f (label t x) = c := by
  have hm : Convex ℝ (body t) := convex_convexHull ℝ _
  have hi := body_has_interior ht hmono
  obtain ⟨f,c,hf,hb'⟩ := geometric_hahn_banach_open hm.interior isOpen_interior (box_convex L U)
    (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hn))
  have hbound : ∀ y ∈ body t, f y ≤ c := by
    have h : closure (interior (body t)) ⊆ {v | f v ≤ c} := closure_minimal
      (fun v hv => (hf v hv).le) (isClosed_le f.continuous continuous_const)
    rw [hm.closure_interior_eq_closure_of_nonempty_interior hi] at h
    exact fun _ h' => h (subset_closure h')
  refine ⟨f,c,?_,hbound,hb',?_⟩
  · rintro rfl
    obtain ⟨u,hu⟩ := hi
    obtain ⟨v,_,hv⟩ := hb
    exact (hf u hu).not_le (hb' v hv)
  · intro μ hμ
    letI := hμ.1
    let g := label t
    have hc : Continuous g := continuous_pi (fun i => channel_continuous (ht i))
    have hg := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace g)
    have hmoment : (∫ x, g x ∂μ) = moments t μ := by
      ext i
      exact ((ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hg).symm
    have he := le_antisymm (hbound _ (moments_mem_body _ ht μ)) (hb' _ hμ.2)
    have hdiff (x) : 0 ≤ c - f (g x) := sub_nonneg.mpr
      (hbound _ (subset_convexHull ℝ _ ⟨x,rfl⟩))
    have hfg : Integrable (fun x => f (g x)) μ := f.integrable_comp hg
    have hzero : (∫ x, c - f (g x) ∂μ) = 0 := by
      rw [integral_sub (integrable_const _) hfg, f.integral_comp_comm hg, hmoment,he]
      simp
    have hz := (integral_eq_zero_iff_of_nonneg hdiff ((integrable_const _).sub hfg)).mp hzero
    filter_upwards [hz] with x hx
    exact (sub_eq_zero.mp hx).symm

/-- A full-size set of distinct zeros would force every including constant coefficient to vanish. -/
theorem power_contact_finset {m : ℕ} (t : Fin (m+1) → ℝ) (ht : StrictMono t) (ht0 : t 0 = 0)
    (w : Fin (m+1) → ℝ) (hw : ∃ i, w i ≠ 0) :
    ∃ s : Finset X, s.card ≤ m ∧ ∀ x, x ∈ s ↔ ∑ i, w i*(x:ℝ)^(t i) = 0 := by
  classical
  let Z : Set X := {x | ∑ i, w i*(x:ℝ)^(t i) = 0}
  have hn (s : Finset X) (hs : (s : Set X) ⊆ Z) : s.card ≠ m+1 := by
    intro h
    let e := s.orderEmbOfFin h
    have hzero := compact_power_unisolvence (x := fun j => (e j : ℝ)) (t := t) e.strictMono
      (e 0).2.1 ht ht0 w (fun j => hs (s.orderEmbOfFin_mem h j))
    obtain ⟨i,hi⟩ := hw
    exact hi (hzero i)
  have hfinite : Z.Finite := by
    by_contra h
    obtain ⟨u,hu,huf,huc⟩ := (show Z.Infinite from h).exists_subset_ncard_eq (m+1)
    exact hn huf.toFinset (by simpa using hu) (by rwa [← Set.ncard_eq_toFinset_card u huf])
  refine ⟨hfinite.toFinset,?_,fun x => hfinite.mem_toFinset⟩
  by_contra! h
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq (show m+1 ≤ hfinite.toFinset.card from h)
  exact hn s (fun x hx => hfinite.mem_toFinset.mp (hs hx)) hc

theorem linear_form_coordinates {n : ℕ} (f : Reading n →L[ℝ] ℝ) (v : Reading n) :
    f v = ∑ i, f (Pi.single i 1) * v i := by
  simpa using split_linear_form (f.comp (ContinuousLinearMap.fst ℝ (Reading n) ℝ)) v 0

theorem active_form {n : ℕ} (f : Reading n →L[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ (m : ℕ) (e : Fin m → Fin n), StrictMono e ∧ (∃ i, f (Pi.single (e i) 1) ≠ 0) ∧
      (∀ i, f (Pi.single (e i) 1) ≠ 0) ∧
      ∀ v, f v = ∑ i, f (Pi.single (e i) 1) * v (e i) := by
  classical
  let s := Finset.univ.filter (fun i : Fin n => f (Pi.single i 1) ≠ 0)
  let e := s.orderIsoOfFin rfl
  have he (i : Fin s.card) : f (Pi.single (e i : Fin n) 1) ≠ 0 := (Finset.mem_filter.mp (e i).2).2
  have h : ∃ i : Fin n, f (Pi.single i 1) ≠ 0 := by
    by_contra! hh
    apply hf
    ext v
    simp [linear_form_coordinates f v,hh]
  obtain ⟨j,hj⟩ := h
  refine ⟨s.card,fun i => (e i).val,e.strictMono,⟨e.symm ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩,he _⟩,he,?_⟩
  intro v
  rw [linear_form_coordinates f v]
  have hsum := e.toEquiv.sum_comp (fun i : s => f (Pi.single (i:Fin n) 1)*v i)
  change _ = ∑ i, (fun j : s => f (Pi.single (j:Fin n) 1)*v j) (e.toEquiv i)
  rw [hsum, Finset.univ_eq_attach,Finset.sum_attach (f := fun i : Fin n => f (Pi.single i 1)*v i)]
  symm
  apply Finset.sum_filter_of_ne
  intro i _ hi hz
  exact hi (by simp [hz])

theorem active_coordinate_equal {n : ℕ} {L U v y : Reading n} (f : Reading n →L[ℝ] ℝ)
    (hy : y ∈ box L U) (hv : v ∈ box L U) (hval : f y = f v)
    (hmin : ∀ z ∈ box L U, f y ≤ f z) (i : Fin n) (hi : f (Pi.single i 1) ≠ 0) : y i = v i := by
  classical
  have changeCoord (p q : Reading n) (hp : p ∈ box L U) (hq : q ∈ box L U) :
      p + Pi.single i (q i-p i) ∈ box L U := by
    intro j
    by_cases hij : i=j
    · subst j
      simpa [Pi.single_apply] using hq i
    · simpa [Pi.single_apply,hij] using hp j
  have hsingle (u : ℝ) : f (Pi.single i u) = u * f (Pi.single i 1) := by
    have he : Pi.single i u = u • (Pi.single i 1 : Reading n) := by
      ext j
      by_cases hj : i=j <;> simp [Pi.single_apply,hj]
    rw [he,map_smul,smul_eq_mul]
  have h1 := hmin _ (changeCoord y v hy hv)
  have h2 := hmin _ (changeCoord v y hv hy)
  rw [map_add,hsingle] at h1 h2
  have he : (y i-v i) * f (Pi.single i 1) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hi)

theorem finite_contact_integral (s : Finset X) {μ : Law} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ s) (f : X → ℝ) (hf : Integrable f μ) :
    ∑ i, μ.real {s.orderEmbOfFin rfl i} * f (s.orderEmbOfFin rfl i) = ∫ x, f x ∂μ := by
  classical
  let e := s.orderIsoOfFin rfl
  have hsum := e.toEquiv.sum_comp (fun q : s => μ.real {(q:X)} * f q)
  change (∑ i, (fun q : s => μ.real {(q:X)} * f q) (e.toEquiv i)) = _
  rw [hsum,Finset.univ_eq_attach,Finset.sum_attach (f := fun q : X => μ.real {q}*f q)]
  have h := integral_finset (μ := μ) s f hf.integrableOn
  rw [Measure.restrict_eq_self_of_ae_mem (s := (s : Set X)) hs] at h
  exact h.symm

theorem strict_cons_zero {m : ℕ} (u : Fin m → ℝ) (hp : ∀ i, 0 < u i) (hu : StrictMono u) :
    StrictMono (Fin.cons 0 u) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => exact hp j
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) hij).elim
    | succ j => exact hu (Fin.succ_lt_succ_iff.mp hij)

theorem boundary_common_nodes {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    (hmono : StrictMono t) (hb : (body t ∩ box L U).Nonempty)
    (hn : ¬(interior (body t) ∩ box L U).Nonempty) :
    ∃ (m : ℕ) (e : Fin m → Fin n) (s : Finset X), StrictMono e ∧ s.card ≤ m ∧
      (∀ μ, feasible t L U μ → ∀ᵐ x ∂μ, x ∈ s) ∧
      ∀ μ ν, feasible t L U μ → feasible t L U ν → ∀ j, moments t μ (e j) = moments t ν (e j) := by
  classical
  obtain ⟨f,c,hne,hM,hB,hface⟩ := boundary_exposing_contrast ht hmono hb hn
  obtain ⟨m,e,he,⟨j,hj⟩,hw,hex⟩ := active_form f hne
  let u : Fin (m+1) → ℝ := Fin.cons 0 (fun i => t (e i))
  let w : Fin (m+1) → ℝ := Fin.cons c (fun i => - f (Pi.single (e i) 1))
  have hs := power_contact_finset u (strict_cons_zero _ (fun i => ht (e i)) (hmono.comp he)) rfl w
    ⟨j.succ,neg_ne_zero.mpr hj⟩
  obtain ⟨s,hcard,hs⟩ := hs
  have zeroed (x : X) : (∑ i, w i*(x:ℝ)^(u i)) = c - f (label t x) := by
    rw [Fin.sum_univ_succ,hex (label t x)]
    simp [w,u,label,channel,← Finset.sum_neg_distrib,sub_eq_add_neg]
  refine ⟨m,e,s,he,hcard,?_,?_⟩
  · intro μ hμ
    filter_upwards [hface μ hμ] with x hx
    apply (hs x).mpr
    rw [zeroed,hx,sub_self]
  · intro μ ν hμ hν j
    letI := hμ.1
    letI := hν.1
    have a := le_antisymm (hM _ (moments_mem_body _ ht μ)) (hB _ hμ.2)
    have b := le_antisymm (hM _ (moments_mem_body _ ht ν)) (hB _ hν.2)
    exact active_coordinate_equal f hμ.2 hν.2 (a.trans b.symm) (fun z hz => a.trans_le (hB z hz)) _ (hw j)

theorem boundary_unique {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    (hmono : StrictMono t) (hb : (body t ∩ box L U).Nonempty)
    (hn : ¬(interior (body t) ∩ box L U).Nonempty) :
    ∃! μ, feasible t L U μ := by
  classical
  obtain ⟨y,hy,hby⟩ := hb
  obtain ⟨μ,hμprob,hμmom,_⟩ := body_realized t hy
  have hμ : feasible t L U μ := ⟨hμprob,hμmom ▸ hby⟩
  letI := hμprob
  obtain ⟨m,e,s,he,hcard,hs,hv⟩ := boundary_common_nodes ht hmono ⟨y,hy,hby⟩ hn
  refine ⟨μ,hμ,?_⟩
  intro ν hν
  letI := hν.1
  have hncard : s.card ≠ 0 := by
    intro h
    have haa := hs μ hμ
    rw [Finset.card_eq_zero.mp h] at haa
    exact (NeZero.ne μ) (by simpa using haa)
  let k := s.card-1
  have hsize : s.card = k+1 := by dsimp [k]; omega
  have hk : k ≤ m := by omega
  let p := s.orderEmbOfFin hsize
  let l (i : Fin k) := e (Fin.castLE hk i)
  let u : Fin (k+1) → ℝ := Fin.cons 0 (fun i => t (l i))
  have hu : StrictMono u := strict_cons_zero _ (fun i => ht _) (fun i j hij => hmono (he hij))
  let w (i : Fin (k+1)) := ν.real {p i} - μ.real {p i}
  have integral_on (ρ : Law) [IsProbabilityMeasure ρ] (hρ : feasible t L U ρ) {q : ℕ}
      (hq : s.card=q) (g : X → ℝ) (hg : Integrable g ρ) :
      ∑ i, ρ.real {s.orderEmbOfFin hq i} * g (s.orderEmbOfFin hq i) = ∫ x, g x ∂ρ := by
    subst q
    exact finite_contact_integral s (hs _ hρ) _ hg
  have mass (ρ : Law) [IsProbabilityMeasure ρ] (hρ : feasible t L U ρ) : ∑ i, ρ.real {p i} = 1 := by
    simpa [p] using integral_on ρ hρ hsize (fun _ => (1:ℝ)) (integrable_const _)
  have ww := compact_power_weights (x := fun i => (p i:ℝ)) (t := u) p.strictMono (p 0).2.1 hu rfl w
  have hh : ∀ i, w i = 0 := by
    apply ww
    intro j
    cases j using Fin.cases with
    | zero => simp [w,u,Finset.sum_sub_distrib,mass ν hν,mass μ hμ]
    | succ j =>
      have hi (ρ : Law) [IsProbabilityMeasure ρ] (hr : feasible t L U ρ) :
          ∑ i, ρ.real {p i} * (p i:ℝ)^(u j.succ) = moments t ρ (l j) :=
        integral_on ρ hr hsize (channel (t (l j))) (channel_integrable (ht _) ρ)
      simp only [w,sub_mul,Finset.sum_sub_distrib,hi μ hμ,hi ν hν,sub_eq_zero]
      exact hv ν μ hν hμ _
  have hweight (i) : ν.real {p i} = μ.real {p i} := sub_eq_zero.mp (hh i)
  apply Measure.ext
  intro A hA
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  let g := A.indicator (fun _ => (1:ℝ))
  have hi (ρ : Law) [IsProbabilityMeasure ρ] (hr : feasible t L U ρ) :
      ∑ i, ρ.real {p i} * g (p i) = ρ.real A := by
    have h := integral_on ρ hr hsize g ((integrable_const _).indicator hA)
    simpa [g,p,integral_indicator hA] using h
  change ν.real A = μ.real A
  rw [← hi ν hν,← hi μ hμ]
  simp only [hweight]

theorem boundary_physical_criterion {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    (hmono : StrictMono t) (hb : (body t ∩ box L U).Nonempty)
    (hn : ¬(interior (body t) ∩ box L U).Nonempty) {μ : Law} (hf : feasible t L U μ) :
    (∃ ν, feasible t L U ν ∧ physical ν) ↔ physical μ := by
  obtain ⟨z,hz,hu⟩ := boundary_unique ht hmono hb hn
  constructor
  · rintro ⟨ν,hν,hp⟩
    rwa [(hu _ hν).trans (hu _ hf).symm] at hp
  · exact fun hp => ⟨μ,hf,hp⟩

theorem marked_upper_of_global_upper {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) {R : ℝ} (hr : ∀ ν, feasible t L U ν → reward T ν ≤ R)
    {a : Reading n × ℝ} (ha : a ∈ convexHull ℝ (marked t T)) (hb : a.1 ∈ box L U) : a.2 ≤ R := by
  let K := convexHull ℝ (marked t T)
  let S := K ∩ Prod.fst ⁻¹' {a.1}
  have hS : IsCompact S := (compact_hull (marked_compact ht hT)).inter_right
    (isClosed_singleton.preimage continuous_fst)
  have hmem : a ∈ S := ⟨ha,rfl⟩
  obtain ⟨y,hy,hmax⟩ := hS.exists_isMaxOn ⟨_,hmem⟩ continuous_snd.continuousOn
  have h₁ : y.1 = a.1 := hy.2
  have htop : y ∉ interior K := top_fiber_boundary (fun z hz he => hmax (show z ∈ S from ⟨hz,he.trans h₁⟩))
  obtain ⟨m,_,w,x,hh,hreading,hcost⟩ := marked_realized t hT.measurableSet hy.1 htop
  exact (hmax hmem).trans (hcost.trans (hr _ ⟨hh,(hreading.trans h₁) ▸ hb⟩))

theorem approximate_support_functional {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) {μ : Law} (hf : feasible t L U μ)
    (hopt : ∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) {ε : ℝ} (he : 0 < ε) :
    ∃ f : (Reading n × ℝ) →L[ℝ] ℝ, 0 < f (0,1) ∧
      ∀ a ∈ convexHull ℝ (marked t T), ∀ b ∈ box L U,
        f (a-(b,0)) ≤ f (0,reward T μ+ε) := by
  letI := hf.1
  let R := reward T μ
  let K := convexHull ℝ (marked t T)
  let H := (box L U) ×ˢ {R+ε}
  have hbox : box L U = Set.Icc L U := Set.ext (fun v => ⟨fun z => ⟨fun i => (z i).1,fun i => (z i).2⟩,
    fun z i => ⟨z.1 i,z.2 i⟩⟩)
  have hcl : IsClosed H := (hbox ▸ isClosed_Icc).prod isClosed_singleton
  have hdisj : Disjoint K H := Set.disjoint_left.mpr (by
    rintro a ha ⟨hb,hr⟩
    have h := marked_upper_of_global_upper ht hT hopt ha hb
    change a.2 = R+ε at hr
    change a.2 ≤ R at h
    linarith)
  obtain ⟨f,u,v,hk,hu,hh⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (compact_hull (marked_compact ht hT)) ((box_convex L U).prod (convex_singleton _)) hcl hdisj
  have hsep (a) (ha : a ∈ K) (b) (hb : b ∈ box L U) : f a < f (b,R+ε) :=
    (hk a ha).trans (hu.trans (hh _ ⟨hb,rfl⟩))
  have hpos := hsep _ (law_marked_mem ht hT μ) _ hf.2
  change f (moments t μ,R) < f (moments t μ,R+ε) at hpos
  rw [split_linear_form f _ R,split_linear_form f _ (R+ε)] at hpos
  refine ⟨f,?_,?_⟩
  · by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h he.le]
  · intro a ha b hb
    have h := (hsep a ha b hb).le
    have hsum : (b,R+ε) = (b,0) + ((0:Reading n),R+ε) := by simp
    rw [hsum,map_add] at h
    rw [map_sub]
    linarith
/-- There is no primal-dual value gap for closed targets, including boundary-only boxes. -/
theorem approximate_dual {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) {μ : Law} (hf : feasible t L U μ)
    (hopt : ∀ ν, feasible t L U ν → reward T ν ≤ reward T μ) {ε : ℝ} (he : 0 < ε) :
    ∃ c b, dominates T t c b ∧ reward T μ + ε = bound c b L U := by
  obtain ⟨f,hd,hs⟩ := approximate_support_functional ht hT hf hopt he
  exact cost_of_separating_form (fun i => (hf.2 i).1.trans (hf.2 i).2) f hd hs

theorem compact_primal_eq_dual_infimum {n : ℕ} {t L U : Reading n}
    (ht : ∀ i, 0 < t i) {T : Set X} (hT : IsClosed T) (hB : (body t ∩ box L U).Nonempty) :
    ∃ (w : Fin (n+1) → ℝ≥0) (x : Fin (n+1) → X),
      feasible t L U (atoms (n+1) w x) ∧
      IsGreatest {r | ∃ ν, feasible t L U ν ∧ reward T ν = r} (reward T (atoms (n+1) w x)) ∧
      IsGLB {r | ∃ c b, dominates T t c b ∧ bound c b L U = r} (reward T (atoms (n+1) w x)) := by
  obtain ⟨m,hm,w,x,hf,hmax⟩ := compact_primal_attained ht hT hB
  obtain ⟨v,p,hpad⟩ := atoms_pad hm w x
  refine ⟨v,p,?_⟩
  rw [hpad]
  refine ⟨hf,⟨⟨_,hf,rfl⟩,?_⟩,⟨?_,?_⟩⟩
  · rintro r ⟨ν,hν,rfl⟩
    exact hmax ν hν
  · rintro r ⟨c,b,hcb,rfl⟩
    exact weak_duality ht hT.measurableSet _ hf hcb
  · intro r hr
    by_contra! hh
    let ε := (r-reward T (atoms m w x))/2
    obtain ⟨c,b,hdom,hcost⟩ := approximate_dual ht hT hf hmax (show 0 < ε by dsimp [ε]; linarith)
    have hl := hr (show bound c b L U ∈ {q | ∃ c b, dominates T t c b ∧ bound c b L U = q} from ⟨c,b,hdom,rfl⟩)
    dsimp [ε] at hcost
    linarith

theorem bound_le_of_box {n : ℕ} {L U b : Reading n} (hLU : ∀ i, L i ≤ U i) (c R : ℝ)
    (h : ∀ z ∈ box L U, c + ∑ i, b i * z i ≤ R) : bound c b L U ≤ R := by
  classical
  let z (i : Fin n) := if 0 ≤ b i then U i else L i
  have hz : z ∈ box L U := by
    intro i
    dsimp [z]
    split <;> simp [hLU i]
  have hmax (i : Fin n) : max (b i*L i) (b i*U i) = b i*z i := by
    by_cases hi : 0 ≤ b i
    · simp [z,hi,max_eq_right (mul_le_mul_of_nonneg_left (hLU i) hi)]
    · simp [z,hi,max_eq_left (mul_le_mul_of_nonpos_left (hLU i) (le_of_not_ge hi))]
  simpa only [bound,hmax] using h z hz

/-- If a closed target avoids the entire exposed zero set, a rescaled exposing contrast
is already an exact dual certificate. -/
theorem boundary_dual_zero {n : ℕ} {t L U : Reading n} (ht : ∀ i, 0 < t i)
    {T : Set X} (hT : IsClosed T) {μ : Law} (hf : feasible t L U μ)
    (f : Reading n →L[ℝ] ℝ) (c : ℝ) (hM : ∀ y ∈ body t, f y ≤ c)
    (hB : ∀ y ∈ box L U, c ≤ f y) (havoids : ∀ x ∈ T, f (label t x) ≠ c) :
    ∃ d b, dominates T t d b ∧ bound d b L U = 0 ∧ reward T μ = 0 := by
  classical
  have hle (x : X) : f (label t x) ≤ c := hM _ (subset_convexHull ℝ _ ⟨x,rfl⟩)
  have hgap : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ T, δ ≤ c - f (label t x) := by
    rcases T.eq_empty_or_nonempty with rfl | hnon
    · exact ⟨1,zero_lt_one,by simp⟩
    · have hc : Continuous (fun x => c - f (label t x)) := continuous_const.sub
        (f.continuous.comp (continuous_pi (fun i => channel_continuous (ht i))))
      obtain ⟨z,hz,hmin⟩ := hT.isCompact.exists_isMinOn hnon hc.continuousOn
      exact ⟨_,sub_pos.mpr (lt_of_le_of_ne (hle z) (havoids z hz)),fun _ hx => hmin hx⟩
  obtain ⟨δ,hd,hgap⟩ := hgap
  let b (i : Fin n) := -(f (Pi.single i 1))/δ
  let d := c/δ
  have hid (y : Reading n) : d + ∑ i, b i*y i = (c - f y)/δ := by
    rw [linear_form_coordinates f y,sub_div]
    simp only [b,d,← neg_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
    congr 1
    rw [Finset.sum_div,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hdom : dominates T t d b := by
    intro x
    change T.indicator (fun _ => (1:ℝ)) x ≤ d + ∑ i, b i * label t x i
    rw [hid]
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx]
      exact (one_le_div hd).mpr (hgap x hx)
    · rw [Set.indicator_of_not_mem hx]
      exact div_nonneg (sub_nonneg.mpr (hle x)) hd.le
  have hc := bound_le_of_box (b := b) (fun i => (hf.2 i).1.trans (hf.2 i).2) d 0 (fun y hy => by
    rw [hid]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hB y hy)) hd.le)
  have hm := weak_duality ht hT.measurableSet μ hf hdom
  have hn : 0 ≤ reward T μ := ENNReal.toReal_nonneg
  exact ⟨d,b,hdom,le_antisymm hc (hn.trans hm),le_antisymm (hm.trans hc) hn⟩

/-- If the contact law is supported by the target, the constant unit channel bound is exact. -/
theorem dual_one {n : ℕ} (t L U : Reading n) {T : Set X}
    {μ : Law} (hf : feasible t L U μ) (hfull : ∀ᵐ x ∂μ, x ∈ T) :
    dominates T t 1 0 ∧ reward T μ = bound 1 0 L U := by
  letI := hf.1
  constructor
  · intro x
    by_cases h : x ∈ T <;> simp [h,pay]
  · have hh : μ T = 1 := by
      have h := congrArg (fun ρ : Law => ρ univ) (Measure.restrict_eq_self_of_ae_mem hfull)
      simpa using h
    simp [reward,Measure.real_def,hh,bound]

/-- Rolle nodes between adjacent observations. If two Rolle nodes coincide, both
end intervals have collapsed, recovering the longer original multiplicity block. -/
theorem repeated_rolle {n : ℕ} (z : Fin (n+1) → ℝ) (hz : Monotone z)
    (g d : ℝ → ℝ) (hd : ∀ y, HasDerivAt g (d y) y) (hv : ∀ i, g (z i) = 0)
    (hrep : ∀ i : Fin n, z i.castSucc = z i.succ → d (z i.castSucc) = 0) :
    ∃ s : Fin n → ℝ, Monotone s ∧ (∀ i, d (s i)=0) ∧
      ∀ i j, i<j → s i = s j → z i.castSucc = s i ∧ z j.succ = s i := by
  have hc := continuous_iff_continuousAt.mpr (fun y => (hd y).continuousAt)
  have ex (i : Fin n) : ∃ y, z i.castSucc ≤ y ∧ y ≤ z i.succ ∧ d y=0 ∧
      (y = z i.castSucc → z i.castSucc = z i.succ) ∧
      (y = z i.succ → z i.castSucc = z i.succ) := by
    rcases (hz i.castSucc_lt_succ.le).lt_or_eq with h | h
    · obtain ⟨y,hy,hd'⟩ := exists_hasDerivAt_eq_zero h hc.continuousOn
        ((hv _).trans (hv _).symm) (fun y _ => hd y)
      exact ⟨y,hy.1.le,hy.2.le,hd',fun he => (hy.1.ne' he).elim,fun he => (hy.2.ne he).elim⟩
    · exact ⟨_,le_rfl,h.le,hrep i h,fun _ => h,fun _ => h⟩
  choose s hl hu hs hleft hright using ex
  have ord {i j : Fin n} (hij : i < j) := hz (show i.succ ≤ j.castSucc from hij)
  refine ⟨s,fun i j hij => ?_,hs,?_⟩
  · rcases hij.lt_or_eq with h | rfl
    · exact (hu i).trans ((ord h).trans (hl j))
    · rfl
  · intro i j hij he
    have hi : s i = z i.succ := (hu i).antisymm ((ord hij).trans ((hl j).trans_eq he.symm))
    have hj : s j = z j.castSucc := (he.symm.trans_le ((hu i).trans (ord hij))).antisymm (hl j)
    exact ⟨(hright i hi).trans hi.symm,(hleft j hj).symm.trans (hj.symm.trans he.symm)⟩

/-- Applying a polynomial in the derivative to a finite exponential sum. -/
noncomputable def expJet {n : ℕ} (t w : Fin n → ℝ) (z : ℝ) (p : Polynomial ℝ) : ℝ :=
  ∑ i, w i * p.eval (t i) * Real.exp (t i*z)

theorem exp_confluent_unisolvence (n : ℕ) {t z : Fin n → ℝ} (ht : StrictMono t) (hz : Monotone z)
    (w : Fin n → ℝ)
    (h : ∀ i j, i ≤ j → z i=z j → ∀ p : Polynomial ℝ, p.natDegree ≤ j.val-i.val → expJet t w (z i) p = 0) :
    ∀ i, w i = 0 := by
  classical
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let a (i : Fin (n+1)) := t i-t 0
    let t' (i : Fin n) := t i.succ
    let w' (i : Fin n) := w i.succ * a i.succ
    let g (y : ℝ) := ∑ i, w i * Real.exp (a i*y)
    let d (y : ℝ) := ∑ i : Fin n, w' i * Real.exp (a i.succ*y)
    have shed (i j : Fin (n+1)) (hij : i ≤ j) (he : z i=z j) (p : Polynomial ℝ)
        (hdeg : p.natDegree+1 ≤ j.val-i.val) : expJet t' w' (z i) p = 0 := by
      let q := (Polynomial.X-Polynomial.C (t 0))*p
      have hq : q.natDegree ≤ j.val-i.val := (Polynomial.natDegree_mul_le_of_le
        (Polynomial.natDegree_X_sub_C_le _) le_rfl).trans (by omega)
      have hh := h i j hij he q hq
      unfold expJet at hh ⊢
      rw [Fin.sum_univ_succ] at hh
      simpa [q,t',w',a,mul_assoc] using hh
    have hn (v : Fin n → ℝ) (y : ℝ) : ∑ i, v i*Real.exp (a i.succ*y) =
        (∑ i, v i*Real.exp (t' i*y))*Real.exp (-(t 0*y)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,← Real.exp_add]
      congr 2
      dsimp [a,t']; ring
    have hg (i) : g (z i) = 0 := by
      have hh := h i i le_rfl rfl (1 : Polynomial ℝ) (by simp)
      have hfactor : g (z i) = expJet t w (z i) 1 * Real.exp (-(t 0*z i)) := by
        simp only [expJet,Polynomial.eval_one,mul_one,Finset.sum_mul,g]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc,← Real.exp_add]
        congr 2
        dsimp [a]; ring
      rw [hfactor,hh,zero_mul]
    have hd (y) : HasDerivAt g (d y) y := by
      have hs (i : Fin (n+1)) : HasDerivAt (fun u => w i * Real.exp (a i*u))
          (w i*a i*Real.exp (a i*y)) y := by
        convert (((hasDerivAt_id y).const_mul (a i)).exp.const_mul (w i)) using 1
        simp [id_eq,mul_comm,mul_left_comm,mul_assoc]
      have H := HasDerivAt.sum (u := Finset.univ) (fun i _ => hs i)
      convert H using 1
      change d y = ∑ i, w i*a i*Real.exp (a i*y)
      rw [Fin.sum_univ_succ]
      simp [d,w',a]
    have hdJet (y) : d y = expJet t' w' y 1 * Real.exp (-(t 0*y)) := by
      simpa [expJet,d] using hn w' y
    have hrep (i : Fin n) (hi : z i.castSucc = z i.succ) : d (z i.castSucc) = 0 := by
      rw [hdJet,shed i.castSucc i.succ i.castSucc_lt_succ.le hi 1 (by simp),zero_mul]
    obtain ⟨s,hs,hz',hr⟩ := repeated_rolle z hz _ _ hd hg hrep
    have hnew (i j : Fin n) (hij : i≤j) (he : s i=s j) (p : Polynomial ℝ)
        (hp : p.natDegree ≤ j.val-i.val) : expJet t' w' (s i) p=0 := by
      rcases hij.lt_or_eq with lt | rfl
      · obtain ⟨h1,h2⟩ := hr _ _ lt he
        rw [← h1]
        exact shed _ _ (Fin.castSucc_lt_succ_iff.mpr lt.le).le (h1.trans h2.symm) _ (by
          change p.natDegree+1 ≤ (j.val+1)-i.val; omega)
      · have hz0 : expJet t' w' (s i) 1 = 0 :=
          (mul_eq_zero.mp ((hdJet (s i)).symm.trans (hz' i))).resolve_right (Real.exp_ne_zero _)
        have hconst := Polynomial.eq_C_of_natDegree_le_zero (p := p) (by simpa using hp)
        rw [hconst]
        simp only [expJet,Polynomial.eval_C]
        simp only [expJet,Polynomial.eval_one,mul_one] at hz0
        calc
          _ = (∑ k, w' k * Real.exp (t' k * s i))*p.coeff 0 := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro k _
            ring
          _ = 0 := by rw [hz0,zero_mul]
    have ht' : StrictMono t' := fun _ _ he => ht (Fin.succ_lt_succ_iff.mpr he)
    have htail := ih ht' hs w' hnew
    have hw (i : Fin n) : w i.succ=0 := (mul_eq_zero.mp (htail i)).resolve_right
      (sub_ne_zero.mpr (ht (show (0 : Fin (n+1)) < i.succ from Nat.succ_pos _)).ne')
    intro i
    refine Fin.cases ?_ hw i
    have h0 := hg 0
    dsimp only [g] at h0
    rw [Fin.sum_univ_succ] at h0
    simpa [hw,Real.exp_ne_zero] using h0

noncomputable def firstEqual {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : Fin n := by
  classical
  exact (Finset.univ.filter (fun j => z j = z i)).min' ⟨i,by simp⟩

theorem firstEqual_mem {n : ℕ} (z : Fin n → ℝ) (i : Fin n) :
    z (firstEqual z i) = z i := by
  classical
  exact (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun j : Fin n => z j = z i)) ⟨i,by simp⟩)).2

theorem firstEqual_le {n : ℕ} (z : Fin n → ℝ) (i : Fin n) : firstEqual z i ≤ i := by
  classical
  exact Finset.min'_le _ _ (by simp)

theorem firstEqual_congr {n : ℕ} {z : Fin n → ℝ} {i j : Fin n} (h : z i=z j) :
    firstEqual z i = firstEqual z j := by
  classical
  simp only [firstEqual,h]

noncomputable def localOrder {n : ℕ} (z : Fin n → ℝ) (i : Fin n) := i.val - (firstEqual z i).val

theorem localOrder_index {n : ℕ} {z : Fin n → ℝ} (hz : Monotone z) {i j : Fin n}
    (he : z i = z j) {l : ℕ} (hl : l ≤ j.val-i.val) (hij : i≤j) :
    ∃ k, z k=z i ∧ localOrder z k=l := by
  let a := firstEqual z i
  have hai : a.val ≤ i.val := firstEqual_le z i
  have hkj : a.val+l ≤ j.val := by omega
  let k : Fin n := ⟨a.val+l,lt_of_le_of_lt hkj j.isLt⟩
  have hlow := hz (show a ≤ k from Nat.le_add_right _ _)
  have hupp := hz (show k≤j from hkj)
  have hak : z k = z i := (hupp.trans_eq he.symm).antisymm ((firstEqual_mem z i).symm.trans_le hlow)
  refine ⟨k,hak,?_⟩
  change a.val + l - (firstEqual z k).val = l
  rw [firstEqual_congr hak]
  exact Nat.add_sub_cancel_left _ _

noncomputable def hermiteRows {n : ℕ} (t z : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun w j := ∑ i, w i * (t i)^(localOrder z j) * Real.exp (t i*z j)
  map_add' x y := by ext j; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c x := by ext j; simp [Finset.mul_sum,mul_assoc]

theorem hermiteRows_bijective {n : ℕ} {t z : Fin n → ℝ} (ht : StrictMono t) (hz : Monotone z) :
    Function.Bijective (hermiteRows t z) := by
  have hzero (w : Fin n → ℝ) (hw : hermiteRows t z w = 0) : w = 0 := by
    ext i
    apply exp_confluent_unisolvence n ht hz w _ i
    intro j k hjk he p hp
    have row (l : ℕ) (hl : l ≤ p.natDegree) : ∑ a, w a*(t a)^l*Real.exp (t a*z j) = 0 := by
      obtain ⟨u,hu,ho⟩ := localOrder_index hz he (hl.trans hp) hjk
      have hr := congrFun hw u
      change ∑ a, w a*(t a)^(localOrder z u)*Real.exp (t a*z u) = 0 at hr
      rwa [hu,ho] at hr
    unfold expJet
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro l hl
    have h := congrArg (fun x : ℝ => x * p.coeff l) (row l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
    dsimp only at h
    rw [Finset.sum_mul,zero_mul] at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hi : Function.Injective (hermiteRows t z) := by
    intro x y h
    apply sub_eq_zero.mp
    apply hzero
    rw [map_sub,h,sub_self]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩



noncomputable def jetConditions (S : Finset ℝ) (r : ℝ → ℕ) : Finset (ℝ ×ₗ ℕ) := by
  classical
  exact S.biUnion (fun y => (Finset.range (r y)).image (fun j => toLex (y,j)))

theorem mem_jetConditions (S : Finset ℝ) (r : ℝ → ℕ) (q : ℝ ×ₗ ℕ) :
    q ∈ jetConditions S r ↔ (ofLex q).1 ∈ S ∧ (ofLex q).2 < r (ofLex q).1 := by
  classical
  obtain ⟨⟨z,k⟩,rfl⟩ := toLex.surjective q
  simp [jetConditions]

theorem expJet_vanish_of_monomials {n : ℕ} {t w : Fin n → ℝ} {y : ℝ} {p : Polynomial ℝ}
    (h : ∀ j ≤ p.natDegree, ∑ i, w i*(t i)^j*Real.exp (t i*y) = 0) : expJet t w y p = 0 := by
  unfold expJet
  simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro l hl
  have hh := congrArg (fun x : ℝ => x * p.coeff l) (h l (Nat.le_of_lt_succ (Finset.mem_range.mp hl)))
  dsimp only at hh
  rw [Finset.sum_mul,zero_mul] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bundled_jet_injective {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (w : Fin n → ℝ)
    (E : Fin n → ℝ ×ₗ ℕ) (he : StrictMono E) (r : ℝ → ℕ)
    (hr : ∀ i, (ofLex (E i)).2 < r (ofLex (E i)).1)
    (hz : ∀ i j, j < r (ofLex (E i)).1 → ∑ k, w k*(t k)^j*Real.exp (t k*(ofLex (E i)).1)=0) :
    ∀ i, w i=0 := by
  classical
  let z (i : Fin n) := (ofLex (E i)).1
  let ord (i : Fin n) := (ofLex (E i)).2
  have hm : Monotone z := Prod.Lex.monotone_fst_ofLex.comp he.monotone
  apply exp_confluent_unisolvence n ht hm w
  intro i j hij hijEq p hp
  have hs (q : Fin n) (hq : q ∈ Finset.Icc i j) : z q=z i := by
    obtain ⟨u,v⟩ := Finset.mem_Icc.mp hq
    exact ((hm v).trans_eq hijEq.symm).antisymm (hm u)
  have hcount := Finset.card_le_card_of_injOn ord (s := Finset.Icc i j) (t := Finset.range (r (z i)))
    (fun q hq => Finset.mem_range.mpr (show ord q < r (z i) from hs q hq ▸ hr q)) (by
      intro a ha b hb hab
      apply he.injective
      apply ofLex.injective
      exact Prod.ext ((hs a ha).trans (hs b hb).symm) hab)
  rw [Fin.card_Icc,Finset.card_range] at hcount
  apply expJet_vanish_of_monomials
  intro k hk
  apply hz i k
  change k < r (z i)
  have hval : i.val ≤ j.val := hij
  omega

theorem total_jet_count {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (w : Fin n → ℝ)
    (hw : ∃ i, w i ≠ 0) (S : Finset ℝ) (r : ℝ → ℕ)
    (hz : ∀ y ∈ S, ∀ j < r y, ∑ k, w k*(t k)^j*Real.exp (t k*y)=0) :
    (jetConditions S r).card < n := by
  classical
  by_contra! hc
  let J := jetConditions S r
  let e (i : Fin n) := J.orderEmbOfFin rfl (Fin.castLE hc i)
  have he : StrictMono e := fun _ _ h => (J.orderEmbOfFin rfl).strictMono h
  have hmem (i : Fin n) := (mem_jetConditions S r (e i)).mp (J.orderEmbOfFin_mem rfl _)
  obtain ⟨i,hi⟩ := hw
  exact hi (bundled_jet_injective ht w e he r (fun j => (hmem j).2)
    (fun j => hz _ (hmem j).1) i)

theorem prescribed_jet_interpolation {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    (S : Finset ℝ) (r : ℝ → ℕ) (hc : (jetConditions S r).card ≤ n)
    (value : ℝ → ℕ → ℝ) :
    let m := (jetConditions S r).card
    ∃ w : Fin m → ℝ, ∀ y ∈ S, ∀ j < r y,
      ∑ i, w i * (t (Fin.castLE hc i)) ^ j * Real.exp (t (Fin.castLE hc i)*y) = value y j := by
  classical
  let J := jetConditions S r
  let m := J.card
  let E := J.orderIsoOfFin rfl
  let z (i : Fin m) := (ofLex (E i).val).1
  let d (i : Fin m) := (ofLex (E i).val).2
  let τ (i : Fin m) := t (Fin.castLE hc i)
  let A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w i => ∑ k, w k*(τ k)^(d i)*Real.exp (τ k*z i)
      map_add' := fun x y => by ext j; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [Finset.mul_sum,mul_assoc] }
  have hin : Function.Injective A := by
    intro a b hab
    apply sub_eq_zero.mp
    have hzero : A (a-b) = 0 := by rw [map_sub,hab,sub_self]
    ext i
    apply bundled_jet_injective (t:=τ) (fun _ _ h => ht h) (a-b) (fun j => (E j).val) E.strictMono r
      (fun j => ((mem_jetConditions S r _).mp (E j).2).2) _ i
    intro j k hk
    have hj := (mem_jetConditions S r _).mp (E j).2
    let v : J := ⟨toLex (z j,k), (mem_jetConditions S r _).mpr ⟨hj.1,hk⟩⟩
    have hh := congrFun hzero (E.symm v)
    change ∑ l, (a-b) l*(τ l)^(d (E.symm v))*Real.exp (τ l*z (E.symm v))=0 at hh
    simpa [d,z,v] using hh
  obtain ⟨w,hw⟩ := LinearMap.injective_iff_surjective.mp hin (fun i => value (z i) (d i))
  refine ⟨w,?_⟩
  intro y hy j hj
  let v : J := ⟨toLex (y,j), (mem_jetConditions S r _).mpr ⟨hy,hj⟩⟩
  have h := congrFun hw (E.symm v)
  change ∑ l, w l*(τ l)^(d (E.symm v))*Real.exp (τ l*z (E.symm v))=value (z (E.symm v)) (d (E.symm v)) at h
  simpa [d,z,v,τ] using h

open Asymptotics Filter
open scoped Topology

theorem first_jet_taylor (f : ℝ → ℝ) (z : ℝ) (k : ℕ) (hf : ContDiff ℝ k f)
    (hz : ∀ j < k, iteratedDeriv j f z=0) :
    (fun x => f x - (((k.factorial:ℝ)⁻¹ * iteratedDeriv k f z)*(x-z)^k))
      =o[𝓝 z] (fun x => (x-z)^k) := by
  have h := taylor_isLittleO (s := Set.univ) (n := k) convex_univ (Set.mem_univ z) hf.contDiffOn
  rw [nhdsWithin_univ] at h
  have H (x : ℝ) : taylorWithinEval f k Set.univ z x = ((k.factorial:ℝ)⁻¹ * iteratedDeriv k f z)*(x-z)^k := by
    rw [taylor_within_apply,Finset.sum_range_succ]
    simp only [iteratedDerivWithin_univ,smul_eq_mul]
    rw [Finset.sum_eq_zero (fun j hj => by rw [hz j (Finset.mem_range.mp hj),mul_zero]),zero_add]
    ring
  simpa only [H] using h

theorem jet_order_compare (f g : ℝ → ℝ) (z : ℝ) (k : ℕ) (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g)
    (hfv : ∀ j < k, iteratedDeriv j f z=0) (hgv : ∀ j < k, iteratedDeriv j g z=0)
    (hgn : iteratedDeriv k g z ≠ 0) : f =O[𝓝 z] g := by
  let p (x : ℝ) := (x-z)^k
  let A := (k.factorial:ℝ)⁻¹ * iteratedDeriv k f z
  let B := (k.factorial:ℝ)⁻¹ * iteratedDeriv k g z
  have hB : B ≠ 0 := mul_ne_zero (inv_ne_zero (by positivity)) hgn
  have hF : (fun x => f x-A*p x) =o[𝓝 z] p := first_jet_taylor _ _ _ hf hfv
  have hG : (fun x => g x-B*p x) =o[𝓝 z] p := first_jet_taylor _ _ _ hg hgv
  have fp : f =O[𝓝 z] p := by
    have h := hF.isBigO.add (isBigO_const_mul_self A p (𝓝 z))
    exact h.congr_left (fun x => sub_add_cancel _ _)
  have hEq : g ~[𝓝 z] (fun x => B*p x) :=
    hG.trans_isBigO (isBigO_self_const_mul hB p (𝓝 z))
  exact fp.trans ((isBigO_self_const_mul hB p (𝓝 z)).trans hEq.symm.isBigO)

noncomputable def expCombination {n : ℕ} (t w : Fin n → ℝ) (x : ℝ) :=
  ∑ i, w i*Real.exp (t i*x)

theorem expCombination_smooth {n : ℕ} (t w : Fin n → ℝ) (k : ℕ) :
    ContDiff ℝ k (expCombination t w) :=
  ContDiff.sum (fun _ _ => contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))

theorem expCombination_derivatives {n : ℕ} (t w : Fin n → ℝ) (k : ℕ) :
    iteratedDeriv k (expCombination t w) =
      fun y => ∑ i, w i * (t i)^k * Real.exp (t i*y) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext y
    have hterm (i : Fin n) : HasDerivAt (fun x => w i * (t i)^k * Real.exp (t i*x))
        (w i*(t i)^(k+1)*Real.exp (t i*y)) y := by
      convert (((hasDerivAt_id y).const_mul (t i)).exp.const_mul (w i*t i^k)) using 1
      simp [id_eq,pow_succ,mul_comm,mul_left_comm,mul_assoc]
    exact (HasDerivAt.sum (u:=Finset.univ) (fun i _ => hterm i)).deriv

theorem exists_nonzero_jet {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (w : Fin n → ℝ)
    (hw : ∃ i, w i ≠ 0) (y : ℝ) : ∃ j : ℕ, iteratedDeriv j (expCombination t w) y ≠ 0 := by
  by_contra! hz
  obtain ⟨i,hi⟩ := hw
  apply hi
  apply exp_confluent_unisolvence n ht (z:= fun _ => y) monotone_const w _ i
  intro j k hjk he p hp
  apply expJet_vanish_of_monomials
  intro l _
  simpa [expCombination_derivatives] using hz l

/-- A single exponential interpolant has the requested values at all supplied zeros and its
deviation from the local constant is bounded by the exposing polynomial at every one of them. -/
theorem local_exponential_fit {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (w : Fin n → ℝ)
    (hw : ∃ i, w i ≠ 0) (S : Finset ℝ) (value : ℝ → ℝ)
    (hzero : ∀ y ∈ S, expCombination t w y=0) :
    ∃ (m : ℕ) (hm : m ≤ n) (v : Fin m → ℝ),
      let V := expCombination (fun i => t (Fin.castLE hm i)) v
      ∀ y ∈ S, V y=value y ∧ (fun x => V x - value y) =O[𝓝 y] expCombination t w := by
  classical
  let r (y : ℝ) := Nat.find (exists_nonzero_jet ht w hw y)
  have hr (y) : iteratedDeriv (r y) (expCombination t w) y ≠ 0 := Nat.find_spec (exists_nonzero_jet ht w hw y)
  have hv (y) {j} (hj : j < r y) : iteratedDeriv j (expCombination t w) y = 0 :=
    not_ne_iff.mp (Nat.find_min (exists_nonzero_jet ht w hw y) hj)
  have hpos (y) (hy : y ∈ S) : 0 < r y := by
    by_contra! h
    have hh := hr y
    rw [Nat.eq_zero_of_le_zero h,iteratedDeriv_zero,hzero y hy] at hh
    exact hh rfl
  have hc := total_jet_count ht w hw S r (fun y _ j hj => by
    simpa [expCombination_derivatives] using hv y hj)
  let m := (jetConditions S r).card
  let τ (i : Fin m) := t (Fin.castLE hc.le i)
  obtain ⟨v,hv'⟩ := prescribed_jet_interpolation ht S r hc.le (fun y j => if j=0 then value y else 0)
  let V := expCombination τ v
  have hjet (y) (hy : y ∈ S) (j) (hj : j < r y) :
      iteratedDeriv j V y = if j=0 then value y else 0 := by
    rw [show V=expCombination τ v from rfl,expCombination_derivatives]
    exact hv' _ hy _ hj
  refine ⟨m,hc.le,v,?_⟩
  dsimp only
  intro y hy
  have h0 : V y = value y := by simpa using hjet y hy 0 (hpos y hy)
  refine ⟨h0,?_⟩
  have hj (j) (hl : j<r y) : iteratedDeriv j (fun x => V x-value y) y = 0 := by
    rcases j with _ | j
    · simpa using sub_eq_zero.mpr h0
    · have h : deriv (fun x => V x-value y) = deriv V := funext (fun _ => deriv_sub_const _)
      rw [iteratedDeriv_succ',h,← iteratedDeriv_succ']
      simpa using hjet y hy (j+1) hl
  exact jet_order_compare _ _ y (r y) ((expCombination_smooth τ v _).sub contDiff_const)
    (expCombination_smooth t w _) hj (fun _ => hv y) (hr y)

open Asymptotics Filter MeasureTheory
open scoped Topology BigOperators

noncomputable def powerCombination {n : ℕ} (t w : Fin n → ℝ) (x : X) : ℝ := ∑ i, w i * (x:ℝ)^(t i)

theorem powerCombination_cont {n : ℕ} (t w : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) :
    Continuous (powerCombination t w) := continuous_finset_sum _ (fun i _ => continuous_const.mul
      ((Real.continuous_rpow_const (ht i)).comp continuous_subtype_val))

theorem power_at_log {n : ℕ} (t w : Fin n → ℝ) {x : X} (hx : 0 < (x:ℝ)) :
    powerCombination t w x = expCombination t w (Real.log (x:ℝ)) := by
  simp only [powerCombination,expCombination,Real.rpow_def_of_pos hx,mul_comm (Real.log _) _]

theorem power_at_origin {n : ℕ} (t w : Fin n → ℝ) (ht : ∀ i, 0 < t i) :
    powerCombination t w infinityNode = 0 := by simp [powerCombination,infinityNode,fun i => Real.zero_rpow (ht i).ne']

theorem extend_exp_coeff {m n : ℕ} (hm : m ≤ n) (t : Fin n → ℝ) (v : Fin m → ℝ) :
    ∃ p : Fin n → ℝ, expCombination t p = expCombination (fun i => t (Fin.castLE hm i)) v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨Fin.addCases v (fun _ : Fin k => 0),?_⟩
  ext y
  simp [expCombination,Fin.sum_univ_add]
  rfl

noncomputable def fromLog (y : ℝ) : X := ⟨min 1 (Real.exp y),le_min zero_le_one (Real.exp_pos _).le,min_le_left _ _⟩
theorem fromLog_log {x : X} (hx : 0 < (x:ℝ)) : fromLog (Real.log (x:ℝ)) = x := by
  ext
  simp [fromLog,Real.exp_log hx,min_eq_right x.2.2]

/-- All strictly positive survival-coordinate contacts, including the finite-rate endpoint at one. -/
theorem positive_power_fit {n : ℕ} (t w : Fin n → ℝ) (ht : StrictMono t) (hw : ∃ i,w i ≠ 0)
    (S : Finset X) (value : X → ℝ) (hs : ∀ x ∈ S, powerCombination t w x = 0) :
    ∃ p : Fin n → ℝ, ∀ y ∈ S, 0 < (y:ℝ) →
      powerCombination t p y = value y ∧
      (fun x => powerCombination t p x-value y) =O[𝓝 y] powerCombination t w := by
  classical
  let s := (S.filter (fun x : X => 0 < (x:ℝ))).image (fun x : X => Real.log (x:ℝ))
  have hzero (y) (hy : y ∈ s) : expCombination t w y=0 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rcases Finset.mem_filter.mp hx with ⟨hx,hp⟩
    rw [← power_at_log t w hp,hs x hx]
  obtain ⟨k,hk,v,hfit⟩ := local_exponential_fit ht w hw s (fun y => value (fromLog y)) hzero
  obtain ⟨p,hp⟩ := extend_exp_coeff hk t v
  refine ⟨p,?_⟩
  intro y hy hpos
  have hym : Real.log (y:ℝ) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hy,hpos⟩)
  have hh := hfit (Real.log (y:ℝ)) hym
  rw [← hp,fromLog_log hpos] at hh
  refine ⟨(power_at_log _ _ hpos).trans hh.1,?_⟩
  have hc := hh.2.comp_tendsto ((Real.continuousAt_log hpos.ne').comp continuous_subtype_val.continuousAt)
  have he : ∀ᶠ x : X in 𝓝 y, 0 < (x:ℝ) := continuous_subtype_val.continuousAt (lt_mem_nhds hpos)
  apply hc.congr'
  · filter_upwards [he] with x hx
    exact congrArg (fun q => q-value y) (power_at_log t p hx).symm
  · filter_upwards [he] with x hx
    exact (power_at_log t w hx).symm

/-- At the singular compactifying endpoint the least active exponent factors from both sums.
The remaining denominator tends to its nonzero leading coefficient. -/
theorem origin_power_comparison {m : ℕ} (t w p : Fin (m+1) → ℝ) (ht : StrictMono t)
    (hpos : 0 < t 0) (hw : w 0 ≠ 0) :
    powerCombination t p =O[𝓝 infinityNode] powerCombination t w := by
  let u (i : Fin (m+1)) := t i - t 0
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (ht.monotone (Fin.zero_le i))
  have hfac (v : Fin (m+1) → ℝ) (x : X) : powerCombination t v x =
      (x:ℝ)^(t 0) * powerCombination u v x := by
    unfold powerCombination
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h := Real.rpow_add_of_nonneg x.2.1 hpos.le (hu i)
    rw [show t 0+u i=t i by dsimp [u];ring] at h
    rw [h]
    ring
  have hden : powerCombination u w infinityNode = w 0 := by
    rw [powerCombination,Fin.sum_univ_succ]
    have hz (i : Fin m) : u i.succ ≠ 0 := sub_ne_zero.mpr (ht (show (0:Fin (m+1)) < i.succ from Nat.succ_pos _)).ne'
    simp [infinityNode,fun i => Real.zero_rpow (hz i),u]
  have hc := ((powerCombination_cont u p hu).continuousAt.div (powerCombination_cont u w hu).continuousAt
    (hden.trans_ne hw)).abs
  let C := |powerCombination u p infinityNode / powerCombination u w infinityNode|+1
  have he : ∀ᶠ x in 𝓝 infinityNode, |powerCombination u p x / powerCombination u w x| < C :=
    hc (gt_mem_nhds (by dsimp [C]; linarith))
  have hne : ∀ᶠ x in 𝓝 infinityNode, powerCombination u w x ≠ 0 :=
    (powerCombination_cont u w hu).continuousAt.eventually_ne (hden.trans_ne hw)
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [he,hne] with x hx hn
  rw [abs_div] at hx
  have hb := (div_lt_iff₀ (abs_pos.mpr hn)).mp hx
  rw [hfac p,hfac w,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
  nlinarith [mul_le_mul_of_nonneg_left hb.le (abs_nonneg ((x:ℝ)^(t 0)))]

theorem power_cons_zero {m : ℕ} (t w : Fin m → ℝ) (c : ℝ) (x : X) :
    powerCombination (Fin.cons 0 t) (Fin.cons c w) x = c + powerCombination t w x := by
  simp [powerCombination,Fin.sum_univ_succ]

theorem compact_contact_fit {m : ℕ} (t w : Fin m → ℝ) (ht : StrictMono t) (hp : ∀ i,0<t i)
    (hw : ∀ i,w i ≠ 0) (hne : ∃ i,w i ≠ 0) (c : ℝ) (value : X → ℝ) :
    ∃ (d : ℝ) (p : Fin m → ℝ), ∀ y : X, c+powerCombination t w y=0 →
      d+powerCombination t p y=value y ∧
      (fun x => d+powerCombination t p x-value y) =O[𝓝 y] (fun x => c+powerCombination t w x) := by
  classical
  obtain ⟨k,hk⟩ := hne
  obtain ⟨S,_,hS⟩ := power_contact_finset (Fin.cons 0 t) (strict_cons_zero t hp ht) rfl
    (Fin.cons c w) ⟨k.succ,hw k⟩
  have hset (x : X) : x ∈ S ↔ c+powerCombination t w x = 0 := by
    rw [hS, ← power_cons_zero]
    rfl
  by_cases hc : c=0
  · subst c
    obtain ⟨p,hfit⟩ := positive_power_fit t w ht ⟨k,hk⟩ S (fun x => value x - value infinityNode)
      (fun x hx => by simpa using (hset x).mp hx)
    refine ⟨value infinityNode,p,?_⟩
    intro y hy
    by_cases hy0 : (y:ℝ)=0
    · have he : y=infinityNode := Subtype.ext hy0
      subst y
      refine ⟨by simp [power_at_origin _ _ hp],?_⟩
      cases m with
      | zero => exact Fin.elim0 k
      | succ m =>
        simpa only [add_sub_cancel_left, zero_add] using origin_power_comparison t w p ht (hp 0) (hw 0)
    · obtain ⟨h1,h2⟩ := hfit y ((hset y).mpr hy) (lt_of_le_of_ne y.2.1 (Ne.symm hy0))
      refine ⟨by linarith,?_⟩
      simp only [zero_add]
      exact h2.congr_left (fun x => by ring)
  · let τ : Fin (m+1) → ℝ := Fin.cons 0 t
    let a : Fin (m+1) → ℝ := Fin.cons c w
    obtain ⟨v,hv⟩ := positive_power_fit τ a (strict_cons_zero t hp ht) ⟨0,hc⟩ S value
      (fun x hx => (hS x).mp hx)
    let p (i : Fin m) := v i.succ
    have he (x : X) : powerCombination τ v x = v 0+powerCombination t p x := by
      simp [powerCombination,Fin.sum_univ_succ,τ,p]
    refine ⟨v 0,p,?_⟩
    intro y hy
    have hn : 0 < (y:ℝ) := by
      rcases y.2.1.lt_or_eq with h | h
      · exact h
      · have he : y=infinityNode := Subtype.ext h.symm
        rw [he,power_at_origin _ _ hp,add_zero] at hy
        exact (hc hy).elim
    have hh := hv y ((hset y).mpr hy) hn
    have hden : powerCombination τ a = fun x => c+powerCombination t w x := funext (power_cons_zero t w c)
    simpa only [he,hden] using hh

open Asymptotics Filter
open scoped Topology

/-- A local indicator majorant near every zero of a nonnegative contrast becomes a single
global majorant on a compact experimental domain. -/
theorem compact_barrier {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (T : Set Y) (hT : IsClosed T)
    (H V : Y → ℝ) (hH : Continuous H) (hV : Continuous V) (hn : ∀ y, 0 ≤ H y)
    (hg : ∀ y, H y=0 → (fun x => V x - T.indicator (fun _ => (1:ℝ)) y) =O[𝓝 y] H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, T.indicator (fun _ => (1:ℝ)) x ≤ V x + C*H x := by
  classical
  let r := T.indicator (fun _ => (1:ℝ))
  have hr (x) : r x ≤ 1 := by by_cases h : x ∈ T <;> simp [r,h]
  have loc (y : Y) : ∃ C : ℝ, ∀ᶠ x in 𝓝 y, r x ≤ V x + C*H x := by
    by_cases h : H y=0
    · obtain ⟨C,hC⟩ := (hg y h).bound
      have hloc : ∀ᶠ x in 𝓝 y, r x ≤ r y := by
        by_cases hy : y ∈ T
        · simpa [r,hy] using Filter.Eventually.of_forall hr
        · filter_upwards [hT.isOpen_compl.mem_nhds hy] with x hx
          simp [r,hy,show x ∉ T from hx]
      refine ⟨C,?_⟩
      filter_upwards [hC,hloc] with x hc hx
      change ‖V x-r y‖ ≤ C*‖H x‖ at hc
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hn x)] at hc
      linarith [neg_abs_le (V x-r y)]
    · have hy : 0 < H y := lt_of_le_of_ne (hn y) (Ne.symm h)
      let C := (|V y|+2)/H y
      have hgt : 1 < V y+C*H y := by
        simp only [C,div_mul_cancel₀ _ h]
        linarith [neg_abs_le (V y)]
      have hev : ∀ᶠ x in 𝓝 y, 1 < V x+C*H x := (hV.add (continuous_const.mul hH)).continuousAt (lt_mem_nhds hgt)
      exact ⟨C,hev.mono (fun x hx => (hr x).trans hx.le)⟩
  choose c hc using loc
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover (fun y => {x | r x ≤ V x+c y*H x}) (fun y _ => hc y)
  let C := ∑ y ∈ s, |c y|
  refine ⟨C,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro x
  obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
  obtain ⟨hys,hx⟩ := Set.mem_iUnion.mp hy
  have hle : c y ≤ C := (le_abs_self _).trans (Finset.single_le_sum (fun z _ => abs_nonneg (c z)) hys)
  exact hx.trans (add_le_add_left (mul_le_mul_of_nonneg_right hle (hn x)) _)

theorem lift_active_coeff {m n : ℕ} (e : Fin m → Fin n)
    (p : Fin m → ℝ) :
    ∃ b : Reading n, (∀ j, j ∉ Set.range e → b j=0) ∧
      ∀ y : Reading n, ∑ j, b j*y j = ∑ i, p i*y (e i) := by
  classical
  let b (j : Fin n) := ∑ i : Fin m, if e i=j then p i else 0
  refine ⟨b,?_,?_⟩
  · intro j hj
    have hn (i : Fin m) : e i ≠ j := fun h => hj ⟨i,h⟩
    simp [b,hn]
  · intro y
    simp only [b,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [ite_mul]

/-- Boundary certificate data are constructed from the actual feasible set. Positive-node
jets and the limiting zero node are both controlled in a uniform global majorant. -/
theorem boundary_local_data {n : ℕ} {t L U : Reading n} (ht : ∀ i,0<t i) (hmono : StrictMono t)
    {T : Set X} (hT : IsClosed T) {μ : Law} (hf : feasible t L U μ)
    (hn : ¬ (interior (body t) ∩ box L U).Nonempty) :
    ∃ (f : Reading n →L[ℝ] ℝ) (c : ℝ),
      (∀ y ∈ body t, f y ≤ c) ∧ (∀ y ∈ box L U, c ≤ f y) ∧
      ∃ (d : ℝ) (p : Reading n) (C : ℝ),
        (∀ i, f (Pi.single i 1)=0 → p i=0) ∧
        (pay d p t =ᵐ[μ] T.indicator (fun _=> (1:ℝ))) ∧
        ∀ x, T.indicator (fun _ => (1:ℝ)) x ≤ pay d p t x+C*(c-f (label t x)) := by
  classical
  letI := hf.1
  have hb : (body t ∩ box L U).Nonempty := ⟨_,moments_mem_body _ ht μ,hf.2⟩
  obtain ⟨f,c,hnf,hM,hB,hF⟩ := boundary_exposing_contrast ht hmono hb hn
  obtain ⟨m,e,he,⟨j,hj⟩,ha,hrep⟩ := active_form f hnf
  let τ := t ∘ e
  let a (i : Fin m) := -f (Pi.single (e i) 1)
  let g := T.indicator (fun _ => (1:ℝ))
  obtain ⟨d,q,hfit⟩ := compact_contact_fit τ a (hmono.comp he) (fun i => ht _)
    (fun i => neg_ne_zero.mpr (ha i)) ⟨j,neg_ne_zero.mpr hj⟩ c g
  obtain ⟨p,hzero,hp⟩ := lift_active_coeff e q
  have hcontrast (x) : c+powerCombination τ a x = c-f (label t x) := by
    rw [hrep (label t x)]
    simp [powerCombination,τ,a,label,channel,Finset.sum_neg_distrib,sub_eq_add_neg]
  have hpay (x) : d+powerCombination τ q x = pay d p t x := by
    exact congrArg (d+·) (hp (label t x)).symm
  have hlocal (x) (hx : c-f (label t x)=0) := hfit x ((hcontrast x).trans hx)
  have hs (y) (hy : c-f (label t y)=0) :
      (fun x => pay d p t x-g y) =O[𝓝 y] (fun x => c-f (label t x)) := by
    simpa only [hpay,hcontrast] using (hlocal y hy).2
  have hc : Continuous (label t) := continuous_pi (fun i => channel_continuous (ht i))
  have hp' : Continuous (pay d p t) := by
    exact continuous_const.add (continuous_finset_sum _ (fun i _ => continuous_const.mul (channel_continuous (ht i))))
  obtain ⟨C,_,hdom⟩ := compact_barrier T hT _ _ (continuous_const.sub (f.continuous.comp hc)) hp'
    (fun y => sub_nonneg.mpr (hM _ (subset_convexHull ℝ _ ⟨y,rfl⟩))) hs
  refine ⟨f,c,hM,hB,d,p,C,?_,?_,hdom⟩
  · intro i hi
    apply hzero _ 
    rintro ⟨k,rfl⟩
    exact ha k hi
  · filter_upwards [hF μ hf] with x hx
    exact (hpay x).symm.trans (hlocal x (sub_eq_zero.mpr hx.symm)).1

#print axioms T1.physical_dense
#print axioms T1.interior_mem_of_mem_interior_closure
#print axioms T1.lowerPhysical_closure
#print axioms T1.lowerPhysical_realized
#print axioms T1.interior_physical_approximation
#print axioms T1.box_convex
#print axioms T1.split_linear_form
#print axioms T1.interior_support_functional
#print axioms T1.cost_of_separating_form
#print axioms T1.interior_dual_attained
#print axioms T1.atoms_pad
#print axioms T1.interior_finite_error_resolution
#print axioms T1.exponential_unisolvence
#print axioms T1.positive_power_unisolvence
#print axioms T1.positive_power_weights
#print axioms T1.compact_power_weights
#print axioms T1.compact_power_unisolvence
#print axioms T1.body_has_interior
#print axioms T1.boundary_exposing_contrast
#print axioms T1.power_contact_finset
#print axioms T1.linear_form_coordinates
#print axioms T1.active_form
#print axioms T1.active_coordinate_equal
#print axioms T1.finite_contact_integral
#print axioms T1.strict_cons_zero
#print axioms T1.boundary_common_nodes
#print axioms T1.boundary_unique
#print axioms T1.boundary_physical_criterion
#print axioms T1.marked_upper_of_global_upper
#print axioms T1.approximate_support_functional
#print axioms T1.approximate_dual
#print axioms T1.compact_primal_eq_dual_infimum
#print axioms T1.bound_le_of_box
#print axioms T1.boundary_dual_zero
#print axioms T1.dual_one
#print axioms T1.repeated_rolle
#print axioms T1.exp_confluent_unisolvence
#print axioms T1.firstEqual_mem
#print axioms T1.firstEqual_le
#print axioms T1.firstEqual_congr
#print axioms T1.localOrder_index
#print axioms T1.hermiteRows_bijective
#print axioms T1.mem_jetConditions
#print axioms T1.expJet_vanish_of_monomials
#print axioms T1.bundled_jet_injective
#print axioms T1.total_jet_count
#print axioms T1.prescribed_jet_interpolation
#print axioms T1.first_jet_taylor
#print axioms T1.jet_order_compare
#print axioms T1.expCombination_smooth
#print axioms T1.expCombination_derivatives
#print axioms T1.exists_nonzero_jet
#print axioms T1.local_exponential_fit
#print axioms T1.powerCombination_cont
#print axioms T1.power_at_log
#print axioms T1.power_at_origin
#print axioms T1.extend_exp_coeff
#print axioms T1.fromLog_log
#print axioms T1.positive_power_fit
#print axioms T1.origin_power_comparison
#print axioms T1.power_cons_zero
#print axioms T1.compact_contact_fit
#print axioms T1.compact_barrier
#print axioms T1.lift_active_coeff
#print axioms T1.boundary_local_data
end T1
