import T2

open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace T2Nonvacuity

/-- For every positive target resolution ratio and every positive radius, a distinct
finite physical reference cluster exists at that ratio. The reference law meets all
readings with zero error. This checks the quantified premise of manuscript Theorem 2. -/
theorem realized {r n : ℕ} (hr : 0<r) (k : ℝ) (hk : 0<k) (t σ : Fin n → ℝ)
    (hσ : ∀ j,0<σ j) (dpos : 0<T2.design r t σ k) (H ξ : ℝ) (hH : 0<H) (hξ : 0<ξ) :
    ∃ (x w : Fin r → ℝ) (z η : ℝ) (μ : Measure ℝ),
       Function.Injective x ∧ (∀ i,z≠x i) ∧ (∀ i,0<w i) ∧ (∑ i,w i)=1 ∧
       |z| ≤ H ∧ (∀ i, |x i| ≤ H) ∧ 0 ≤ k+z ∧ (∀ i,0 ≤ k+x i) ∧ 0<η ∧
       η*T2.design r t σ k/T2.gapScale x w z = ξ ∧
       T2.fits t σ k 0 x w μ ∧ T2.fits t σ k η x w μ ∧ T2.physical μ := by
  let d := H/((r:ℝ)+1)
  have dp : 0<d := div_pos hH (by positivity)
  let x (i : Fin r) := d*((i:ℝ)+1)
  let w (_ : Fin r) := (r:ℝ)⁻¹
  have rp : (0:ℝ)<r := by exact_mod_cast hr
  have xp (i) : 0<x i := mul_pos dp (by positivity)
  have wp (i) : 0<w i := inv_pos.mpr rp
  have ws : ∑ i,w i=1 := by simp [w,rp.ne']
  have xi : Function.Injective x := by
    intro i j eq
    have hh := mul_left_cancel₀ dp.ne' eq
    exact Fin.ext (by exact_mod_cast add_right_cancel hh)
  have xz (i) : (0:ℝ) ≠ x i := (xp i).ne
  have xH (i) : |x i|≤H := by
    rw [abs_of_pos (xp i)]
    have le : (i:ℝ)+1 ≤ (r:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right i.isLt.le 1
    calc
      _ ≤ d*((r:ℝ)+1) := mul_le_mul_of_nonneg_left le dp.le
      _ = H := div_mul_cancel₀ _ (by positivity)
  let η := ξ*T2.gapScale x w 0 / T2.design r t σ k
  have hg := T2.harmonic_positive hr xi xz wp
  have ηp : 0<η := div_pos (mul_pos hξ hg) dpos
  let i₀ : Fin r := ⟨0,hr⟩
  have pos (i) : 0≤k+x i := add_nonneg hk.le (xp _).le
  obtain ⟨μ,_,exactFit,physical,_⟩ := T2.physical_atomic_recovery t σ k 0 (x i₀) x w x w i₀ xi rfl pos wp ws
    (fun _ => by simp)
  refine ⟨x,w,0,η,μ,xi,xz,wp,ws,by simpa using hH.le,xH,by simpa using hk.le,pos,ηp,?_,exactFit,?_,physical⟩
  · dsimp only [η]
    rw [div_mul_cancel₀ _ dpos.ne',mul_div_cancel_right₀ _ hg.ne']
  · refine ⟨exactFit.1,exactFit.2.1,?_⟩
    intro j
    exact (exactFit.2.2 j).trans (by simpa using mul_nonneg ηp.le (hσ j).le)

end T2Nonvacuity
end
#print axioms T2Nonvacuity.realized
