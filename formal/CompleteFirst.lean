import BoundarySigns

open T1 MeasureTheory Set
open scoped BigOperators NNReal
noncomputable section
namespace CompleteFirst

theorem normalizedWeights {m : ℕ} (w : Fin m → ℝ≥0) (x : Fin m → X)
    [IsProbabilityMeasure (atoms m w x)] : ∑ i, (w i:ℝ)=1 := by
  simpa using (atoms_integral m w x (fun _ => (1:ℝ))).symm

theorem atomicReward {m : ℕ} (w : Fin m → ℝ≥0) (x : Fin m → X)
    {T : Set X} (hT : MeasurableSet T) :
    reward T (atoms m w x) = ∑ i, (w i:ℝ)*T.indicator (fun _ => (1:ℝ)) (x i) := by
  rw [←atoms_integral]
  simp [reward, integral_indicator hT]

/-- Manuscript Theorem 1, including the attained signed-channel dual when a
box only meets the moment body's boundary. -/
theorem paperTheorem1 : T1.Main := by
  intro n t L U ht hm _ T hT
  constructor
  · intro hbox
    by_cases hi : (interior (body t) ∩ box L U).Nonempty
    · obtain ⟨μ,w,x,c,b,hμ,hf,hdom,hmat,pr,du,approx,phys⟩ :=
        interior_finite_error_resolution ht hT hi
      exact ⟨μ,w,x,c,b,hμ,hf,hdom,hmat,pr,du,fun _ => ⟨approx,phys⟩⟩
    · obtain ⟨w,x,hf,hmax,_⟩ := compact_primal_eq_dual_infimum ht hT.1 hbox
      let μ := atoms (n+1) w x
      obtain ⟨f,c,hM,hB,d,p,C,hactive,htouch,hdom⟩ :=
        boundary_local_data ht hm hT.1 hf hi
      obtain ⟨d',b,dom,eq⟩ := BoundarySigns.complete ht hT.1.measurableSet hf
        f c hM hB d p C hactive htouch hdom
      obtain ⟨pr,du⟩ := matching_certifies ht hT.1.measurableSet hf dom eq
      exact ⟨μ,w,x,d',b,rfl,hf,dom,eq,pr,du,fun h => False.elim (hi h)⟩
  · exact ⟨fun hbox hi => boundary_unique ht hm hbox hi,fun he => infeasibility ht he⟩

end CompleteFirst
#print axioms CompleteFirst.paperTheorem1
#print axioms CompleteFirst.normalizedWeights
#print axioms CompleteFirst.atomicReward
