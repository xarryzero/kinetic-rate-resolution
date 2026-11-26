import T3
import Mathlib.MeasureTheory.Integral.Bochner.Set

open T3 MeasureTheory Finset
open scoped BigOperators ENNReal
noncomputable section
namespace PhysicalLaw

/-- Every physical conclusion in Theorem 3 other than its uniform expansion. -/
def ExactVertex {r : ℕ} (c : Config r) : Prop :=
  ∃ (nodes : Fin (r+1) → UnitRate) (p : Fin (r+1) → ℝ) (ν : Measure UnitRate),
    nodes 0 = c.z ∧ Function.Injective nodes ∧
    (∀ i, (nodes i : ℝ) ∈ Set.Ioo 0 1) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
    ν = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (nodes i) ∧
    feasible c ν ∧ (∀ j, j ≤ 2*r → moment ν j = vertex c j) ∧
    (gram c).det ≠ 0 ∧ ν.real {c.z} = christoffel c ∧
    (∀ μ, feasible c μ → μ.real {c.z} ≤ ν.real {c.z}) ∧
    (∀ μ, feasible c μ → μ.real {c.z} = ν.real {c.z} → μ = ν)

/-- Real nodes and quadrature identities produce the physical law, uniqueness
over every Borel competitor and the exact raw inverse-Hankel value. -/
theorem fromQuadrature {r : ℕ} (c : Config r) (v w : Fin (r+1) → ℝ)
    (a : Fin (r+1)) (hi : Function.Injective v) (hz : v a=(c.z:ℝ))
    (hI : ∀ i, v i ∈ Set.Ioo (0:ℝ) 1) (hw : ∀ i, 0<w i) (hw1 : ∑ i, w i=1)
    (hm : ∀ j ≤ 2*r, vertex c j = ∑ i, w i * v i ^ j)
    (hwidth : ∀ j, 1≤j → j≤2*r → 0 ≤ c.η * c.width j) : ExactVertex c := by
  classical
  let e := Equiv.swap (0 : Fin (r+1)) a
  let x (i : Fin (r+1)) : UnitRate := ⟨v (e i), (hI _).1.le, (hI _).2.le⟩
  let p := fun i => w (e i)
  let ν := ∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)
  have hx : Function.Injective x := fun i j hh => e.injective (hi (congrArg Subtype.val hh))
  have hx0 : x 0=c.z := by apply Subtype.ext; simpa [x,e] using hz
  have hp (i) : 0<p i := hw _
  have hp1 : ∑ i, p i=1 := (Equiv.sum_comp e w).trans hw1
  have hm' (j : ℕ) (dj : j≤2*r) : vertex c j=∑ i, p i*(x i : ℝ)^j :=
    (hm j dj).trans (Equiv.sum_comp e (fun i => w i*v i^j)).symm
  have prob : IsProbabilityMeasure ν := by
    constructor
    change (∑ i, ENNReal.ofReal (p i) • Measure.dirac (x i)) Set.univ=1
    simp only [Measure.finset_sum_apply, MeasurableSet.univ, Measure.smul_apply,
      measure_univ,smul_eq_mul,mul_one]
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => (hp i).le),hp1,ENNReal.ofReal_one]
  letI := prob
  have integ (f : UnitRate → ℝ) : (∫ t, f t ∂ν)=∑ i, p i*f (x i) := by
    dsimp [ν]
    rw [integral_finset_sum_measure (fun i _ => integrable_dirac.smul_measure (c:=ENNReal.ofReal (p i)) (by simp))]
    simp [integral_smul_measure, ENNReal.toReal_ofReal (hp _).le]
  have mom (j) (dj : j≤2*r) : moment ν j=vertex c j := (integ _).trans (hm' j dj).symm
  have fit : feasible c ν := by
    refine ⟨prob,?_⟩
    intro j hj dj
    rw [mom j dj]
    have hs : 0≤c.η*c.width j := hwidth j hj dj
    simp only [vertex,if_neg (by omega : j≠0),add_sub_cancel_left,signAt]
    split <;> simp [mul_assoc,abs_of_nonneg hs]
  have maq : ν.real {c.z}=p 0 := by
    let f := ({c.z}:Set UnitRate).indicator (fun _ => (1:ℝ))
    have hh := integ f
    rw [show (∫ t, f t ∂ν) = ν.real {c.z} by simp [f,measureReal_def, integral_indicator (measurableSet_singleton _ )]] at hh
    rw [hh,sum_eq_single (0:Fin (r+1))]
    · simp [f,hx0]
    · intro i _ h
      have hn : x i ≠ c.z := by rw [←hx0]; exact hx.ne h
      simp [f,hn]
    · simp
  let xs := List.ofFn (fun i : Fin r => x i.succ)
  have inxs (i : Fin (r+1)) : x i = c.z ∨ x i ∈ xs := by
    refine Fin.cases (Or.inl hx0) (fun k => Or.inr (List.mem_ofFn.mpr ⟨k,rfl⟩)) i
  have nz : c.z ∉ xs := by
    intro h
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp h
    exact Fin.succ_ne_zero k (hx (hk.trans hx0.symm))
  have xpos : ∀ t ∈ xs, 0<(t:ℝ) := by
    intro t ht
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ht
    exact (hI _).1
  have supp (s : Finset (Fin (r+1))) :
      ∀ᵐ t ∂(∑ i ∈ s, ENNReal.ofReal (p i) • Measure.dirac (x i)), t=c.z ∨ t∈xs := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hn ih =>
      rw [sum_insert hn,ae_add_measure_iff]
      refine ⟨?_,ih⟩
      apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _)
      simpa [ae_dirac_eq] using inxs i
  have cert := uniqueOptimizerFromVertex c xs (by simp [xs]) xpos nz ν mom (supp univ)
  have hg := christoffelFromQuadrature c (fun i => (x i:ℝ)) p
    (Subtype.val_injective.comp hx) (congrArg Subtype.val hx0) hp hm'
  exact ⟨x,p,ν,hx0,hx,fun i => hI _,hp,hp1,rfl,fit,mom,hg.1,maq.trans hg.2.symm,
    fun μ hf => (cert μ hf).1, fun μ hf => (cert μ hf).2⟩

end PhysicalLaw
#print axioms PhysicalLaw.fromQuadrature
