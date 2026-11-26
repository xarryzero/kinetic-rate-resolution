import T1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory T1 Finset Set
open scoped BigOperators
noncomputable section
namespace BoundarySigns

theorem coordinateMinimum {n : ℕ} {L U : Reading n} (f : Reading n →L[ℝ] ℝ)
    {y : Reading n} (hy : y∈box L U) (hm : ∀ v∈box L U, f y≤f v)
    (v : Reading n) (hv : v∈box L U) (i : Fin n) :
    0 ≤ f (Pi.single i 1)*(v i-y i) := by
  classical
  let s := v i-y i
  have hi : y+Pi.single i s∈box L U := by
    intro j
    by_cases h : i=j
    · subst j; simpa [Pi.single_apply,s] using hv i
    · simpa [Pi.single_apply,h] using hy j
  have e : Pi.single i s=s • (Pi.single i 1 : Reading n) := by
    ext j; by_cases h : i=j <;> simp [Pi.single_apply,h]
  have h := hm _ hi
  rw [map_add,e,map_smul,smul_eq_mul] at h
  change 0 ≤ _ * s
  linarith only [h]

/-- A touching majorant corrected along the exposing functional is an attained
box-dual certificate. The correction dominates every active coefficient ratio. -/
theorem complete {n : ℕ} {t L U : Reading n} (ht : ∀ j,0<t j)
    {T : Set X} (hT : MeasurableSet T) {μ : Law} (hf : feasible t L U μ)
    (f : Reading n →L[ℝ] ℝ) (c : ℝ) (hM : ∀v∈body t, f v≤c)
    (hB : ∀v∈box L U, c≤f v)
    (d : ℝ) (p : Reading n) (C : ℝ)
    (hactive : ∀ i, f (Pi.single i 1)=0 → p i=0)
    (htouch : pay d p t =ᵐ[μ] T.indicator (fun _ => (1:ℝ)))
    (hdom : ∀ x, T.indicator (fun _ => (1:ℝ)) x ≤ pay d p t x + C*(c-f (label t x))) :
    ∃ d' b, dominates T t d' b ∧ reward T μ=bound d' b L U := by
  classical
  letI := hf.1
  let y := moments t μ
  have hy : y∈box L U := hf.2
  have hyc : f y=c := le_antisymm (hM _ (moments_mem_body t ht μ)) (hB _ hy)
  let a (i : Fin n) := f (Pi.single i 1)
  let B := max C 0 + ∑ i, |p i/a i|
  have bC : C≤B := (le_max_left C 0).trans (le_add_of_nonneg_right (sum_nonneg (fun _ _ => abs_nonneg _)))
  have bp (i) : p i/a i ≤ B := by
    have h := single_le_sum (f:=fun j => |p j/a j|) (fun j _ => abs_nonneg _) (mem_univ i)
    exact (le_abs_self _).trans (h.trans (le_add_of_nonneg_left (le_max_right _ _)))
  let b (i : Fin n) := p i-B*a i
  let d' := d+B*c
  have repr (v : Reading n) : d'+∑ i, b i*v i=(d+∑ i, p i*v i)+B*(c-f v) := by
    rw [linear_form_coordinates f v]; dsimp [b,d',a]
    simp only [sub_mul,sum_sub_distrib,mul_assoc,←mul_sum]
    ring
  have dom : dominates T t d' b := by
    intro x
    have hnn := sub_nonneg.mpr (hM _ (subset_convexHull ℝ _ ⟨x,rfl⟩))
    change _≤d'+∑ i, b i*label t x i
    rw [repr]
    exact (hdom x).trans (add_le_add_left (mul_le_mul_of_nonneg_right bC hnn) _)
  have rewardVal : reward T μ = d+∑ i, p i*y i := by
    have integ (i) := (channel_integrable (ht i) μ).const_mul (p i)
    calc
      reward T μ = ∫ x, T.indicator (fun _ => (1:ℝ)) x ∂μ := by simp [reward,integral_indicator hT]
      _ = ∫ x, pay d p t x ∂μ := (integral_congr_ae htouch).symm
      _ = _ := by
        unfold pay
        rw [integral_add (integrable_const d) (integrable_finset_sum _ (fun i _ => integ i)),
          integral_finset_sum _ (fun i _ => integ i)]
        simp [y,moments,integral_const_mul]
  refine ⟨d',b,dom,le_antisymm (weak_duality ht hT μ hf dom) ?_⟩
  apply bound_le_of_box (fun i => (hy i).1.trans (hy i).2)
  intro v hv
  have row (i) : b i*v i ≤ b i*y i := by
    have h := coordinateMinimum f hy (by rw [hyc];exact hB) v hv i
    change 0 ≤ a i*(v i-y i) at h
    by_cases ha : a i=0
    · simp [b,ha,hactive i ha]
    · have e : b i*(v i-y i)=(p i/a i-B)*(a i*(v i-y i)) := by dsimp [b];field_simp;ring
      have hle : b i*(v i-y i)≤0 := e.trans_le (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (bp i)) h)
      linarith only [hle]
  have h := add_le_add_left (sum_le_sum (fun i (_:i∈Finset.univ) => row i)) d'
  rw [repr y,hyc,sub_self,mul_zero,add_zero,←rewardVal] at h
  exact h

end BoundarySigns
#print axioms BoundarySigns.coordinateMinimum
#print axioms BoundarySigns.complete
