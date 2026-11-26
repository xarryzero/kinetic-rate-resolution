import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Finset
open scoped BigOperators

namespace CollisionProfiles
noncomputable section

/-- The diagonal Gram form in the Lagrange plus monic-annihilator basis. -/
theorem diagonal_remainder {ι : Type*} [Fintype ι] (w l q : ι → ℝ)
    (hw : ∀ i, 0 < w i) (rho : ℝ) :
    ∑ i, w i*(q i-rho*l i/w i)^2 =
      (∑ i, w i*(q i)^2)-2*rho*(∑ i, l i*q i)+rho^2*(∑ i, (l i)^2/w i) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  field_simp [(hw i).ne']
  ring

theorem extremal_lower {ι : Type*} [Fintype ι] (w l q : ι → ℝ)
    (hw : ∀ i, 0 < w i) (K : ℝ) (hK : 0 < K) (hGram : ∑ i, (l i)^2/w i = K)
    (hnorm : ∑ i, l i*q i = 1) : 1/K ≤ ∑ i, w i*(q i)^2 := by
  have h := diagonal_remainder w l q hw (1/K)
  rw [hGram, hnorm] at h
  have hn : 0 ≤ ∑ i, w i*(q i-(1/K)*l i/w i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)
  have hk : (1/K)^2*K=1/K := by field_simp; ring
  rw [hk] at h
  linarith

theorem extremal_attains {ι : Type*} [Fintype ι] (w l : ι → ℝ)
    (hw : ∀ i, 0 < w i) (K : ℝ) (hK : 0 < K) (hGram : ∑ i, (l i)^2/w i = K) :
    (∑ i, l i*(l i/(w i*K))) = 1 ∧
    (∑ i, w i*(l i/(w i*K))^2) = 1/K := by
  constructor
  · calc
      _ = (∑ i, (l i)^2/w i)/K := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hGram, div_self hK.ne']
  · calc
      _ = (∑ i, (l i)^2/w i)/K^2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [(hw i).ne', hK.ne']
        ring
      _ = _ := by rw [hGram]; field_simp; ring

/-- Limiting moment problem for equally weighted rates on the two sides
of the anchor. The moments are in units of the cluster half-width. -/
theorem midpoint_upper (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (v : ℝ) (hv : 0 < v)
    (h2 : Integrable (fun x : ℝ => x^2) μ)
    (h4 : Integrable (fun x : ℝ => x^4) μ)
    (m2 : (∫ x : ℝ, x^2 ∂μ) = 1) (m4 : (∫ x : ℝ, x^4 ∂μ) ≤ 1+v) :
    μ.real {0} ≤ v/(1+v) := by
  classical
  let b := 1+v
  have hb : 0 < b := by dsimp [b]; linarith
  have hlin : Integrable (fun x : ℝ => (2*b)*x^2) μ := h2.const_mul _
  have hdiff : Integrable (fun x : ℝ => x^4-(2*b)*x^2) μ := h4.sub hlin
  have hc : Integrable (({0} : Set ℝ).indicator (fun _ : ℝ => b^2)) μ :=
    (integrable_const _).indicator (measurableSet_singleton (0 : ℝ))
  have h := integral_mono hc (hdiff.add (integrable_const (b^2))) (fun x => by
    by_cases hx : x = 0
    · subst x
      simp
    · simp only [Set.indicator_of_not_mem (show x ∉ ({0}:Set ℝ) from hx),
                 Pi.add_apply]
      nlinarith [sq_nonneg (x^2-b)])
  rw [integral_indicator_const _ (measurableSet_singleton (0:ℝ))] at h
  change μ.real {0} * b^2 ≤ ∫ x : ℝ, (x^4-(2*b)*x^2)+b^2 ∂μ at h
  rw [integral_add hdiff (integrable_const _), integral_sub h4 hlin,
      integral_const_mul, m2] at h
  simp at h
  apply (le_div_iff₀ hb).2
  by_contra! hfail
  have hstrict := mul_lt_mul_of_pos_right hfail hb
  dsimp [b] at h hstrict
  nlinarith

/-- Atomic equality witness in squared-distance coordinates: mass v/(1+v)
at zero, remaining mass at squared distance 1+v (split symmetrically). -/
theorem midpoint_attains (v : ℝ) (hv : 0 < v) :
    0 < v/(1+v) ∧ v/(1+v) < 1 ∧
    (1-v/(1+v))*(1+v)=1 ∧ (1-v/(1+v))*(1+v)^2=1+v := by
  have hb : 0 < 1+v := by linarith
  refine ⟨div_pos hv hb, (div_lt_one hb).2 (by linarith), ?_, ?_⟩
  · field_simp
  · field_simp
    ring

/-- Finite-moment interval certificate, formulated in squared scaled rate. -/
theorem gap_interval_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (s b v : ℝ) (hb : s^2 < b)
    (h2 : Integrable (fun x : ℝ => x^2) μ)
    (h4 : Integrable (fun x : ℝ => x^4) μ)
    (m2 : (∫ x : ℝ, x^2 ∂μ) = 1) (m4 : (∫ x : ℝ, x^4 ∂μ) ≤ 1+v) :
    μ.real {x : ℝ | x^2 ≤ s^2} ≤ (1+v-2*b+b^2)/(b-s^2)^2 := by
  classical
  let S := {x : ℝ | x^2 ≤ s^2}
  have hS : MeasurableSet S := measurableSet_le (measurable_id.pow_const _) measurable_const
  have hc : Integrable (S.indicator (fun _ : ℝ => (b-s^2)^2)) μ :=
    (integrable_const _).indicator hS
  have hlin : Integrable (fun x : ℝ => (2*b)*x^2) μ := h2.const_mul _
  have hdiff : Integrable (fun x : ℝ => x^4-(2*b)*x^2) μ := h4.sub hlin
  have h := integral_mono hc (hdiff.add (integrable_const (b^2))) (fun x => by
    by_cases hx : x ∈ S
    · simp only [Set.indicator_of_mem hx, Pi.add_apply]
      have hxs : x^2 ≤ s^2 := hx
      nlinarith [mul_nonneg (sub_nonneg.mpr hxs) (show 0 ≤ 2*b-x^2-s^2 by linarith)]
    · simp only [Set.indicator_of_not_mem hx, Pi.add_apply]
      nlinarith [sq_nonneg (x^2-b)])
  rw [integral_indicator_const _ hS] at h
  change μ.real S * (b-s^2)^2 ≤ ∫ x : ℝ, (x^4-(2*b)*x^2)+b^2 ∂μ at h
  rw [integral_add hdiff (integrable_const _), integral_sub h4 hlin,
      integral_const_mul, m2] at h
  simp at h
  apply (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hb))).2
  change μ.real S * (b-s^2)^2 ≤ _
  linarith

theorem gap_profile (s v : ℝ) (hs : s^2 < 1) (hv : 0 < v) :
    let b := 1+v/(1-s^2)
    (1+v-2*b+b^2)/(b-s^2)^2 = v/(v+(1-s^2)^2) := by
  dsimp
  have hd : 0 < 1-s^2 := sub_pos.mpr hs
  have he : 0 < v+(1-s^2)^2 := by positivity
  have hf : 0 < 1+v/(1-s^2)-s^2 := by linarith [div_pos hv hd]
  apply (div_eq_div_iff (pow_ne_zero 2 hf.ne') he.ne').2
  field_simp [hd.ne']
  ring

end
end CollisionProfiles

#print axioms CollisionProfiles.diagonal_remainder
#print axioms CollisionProfiles.extremal_lower
#print axioms CollisionProfiles.extremal_attains
#print axioms CollisionProfiles.midpoint_upper
#print axioms CollisionProfiles.midpoint_attains
#print axioms CollisionProfiles.gap_interval_bound
#print axioms CollisionProfiles.gap_profile
