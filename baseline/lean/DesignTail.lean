import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DesignTail
open Set MeasureTheory
noncomputable section

def gap (r b x : ℝ) := x^r - (r*b^(r-1))*x + ((r*b^(r-1))*b-b^r)

theorem gap_derivative {r : ℝ} (hr : 1 < r) (b x : ℝ) :
    HasDerivAt (gap r b) (r*(x^(r-1)-b^(r-1))) x := by
  have h := (((Real.hasDerivAt_rpow_const (x:=x) (Or.inr hr.le)).sub
    ((hasDerivAt_id x).const_mul (r*b^(r-1)))).add_const ((r*b^(r-1))*b-b^r))
  convert h using 1
  simp [gap,id]
  ring

theorem gap_left {r b : ℝ} (hr : 1 < r) : StrictAntiOn (gap r b) (Icc 0 b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun x _ => (gap_derivative hr b x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(gap_derivative hr b x).deriv]
    exact mul_neg_of_pos_of_neg (by linarith) (sub_neg.mpr
      (Real.rpow_lt_rpow hx.1.le hx.2 (by linarith)))

theorem gap_right {r b : ℝ} (hr : 1 < r) (hb : 0 ≤ b) :
    StrictMonoOn (gap r b) (Ici b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun x _ => (gap_derivative hr b x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(gap_derivative hr b x).deriv]
    exact mul_pos (by linarith) (sub_pos.mpr (Real.rpow_lt_rpow hb hx (by linarith)))

theorem majorant {r b c x : ℝ} (hr : 1 < r) (hc : 0 ≤ c) (hcb : c < b) (hx : 0 ≤ x) :
    (if x ≤ c then gap r b c else 0) ≤ gap r b x := by
  have hb := hc.trans hcb.le
  have hzero : gap r b b = 0 := by unfold gap; ring
  split_ifs with h
  · exact (gap_left hr).antitoneOn ⟨hx,h.trans hcb.le⟩ ⟨hc,hcb.le⟩ h
  · rw [← hzero]
    rcases le_total x b with hxb|hbx
    · exact (gap_left hr).antitoneOn ⟨hx,hxb⟩ ⟨hb,le_rfl⟩ hxb
    · exact (gap_right hr hb).monotoneOn (Set.mem_Ici.mpr (le_refl b)) hbx hbx

/-- One certificate for any real ratio of late to early observation times. -/
theorem probability_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r b c L U : ℝ} (hr : 1 < r) (hc : 0 ≤ c) (hcb : c < b)
    (hs : ∀ᵐ x ∂μ, 0 ≤ x) (h1 : Integrable (fun x : ℝ => x) μ)
    (hp : Integrable (fun x : ℝ => x^r) μ)
    (hL : L ≤ ∫ x, x ∂μ) (hU : (∫ x, x^r ∂μ) ≤ U) :
    μ.real (Iic c)*gap r b c ≤ U-(r*b^(r-1))*L+((r*b^(r-1))*b-b^r) := by
  let v := r*b^(r-1)
  have hv : 0 < v := mul_pos (by linarith) (Real.rpow_pos_of_pos (lt_of_le_of_lt hc hcb) _)
  have hlin := h1.const_mul v
  have hdiff : Integrable (fun x : ℝ => x^r-v*x) μ := hp.sub hlin
  have hind : Integrable ((Iic c).indicator (fun _ : ℝ => gap r b c)) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hcomp : (∫ x, (Iic c).indicator (fun _ : ℝ => gap r b c) x ∂μ) ≤
      ∫ x, (x^r-v*x)+(v*b-b^r) ∂μ := by
    apply integral_mono_ae hind (hdiff.add (integrable_const _))
    filter_upwards [hs] with x hx
    by_cases hh : x ≤ c
    · simpa [Set.indicator, hh, gap,v] using majorant hr hc hcb hx
    · simpa [Set.indicator, hh, gap,v] using majorant hr hc hcb hx
  rw [integral_indicator_const _ measurableSet_Iic, integral_add hdiff (integrable_const _),
      integral_sub hp hlin, integral_const_mul] at hcomp
  simp only [integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul] at hcomp
  change _ ≤ U-v*L+(v*b-b^r)
  linarith [mul_le_mul_of_nonneg_left hL hv.le]

/-- Substituting the late-moment matching slow atom gives the early-row inequality. -/
theorem pair_necessity {r b c p L U : ℝ} (hr : 1 < r) (hb : 0 < b)
    (h : p*gap r b c ≤ U-(r*b^(r-1))*L+((r*b^(r-1))*b-b^r))
    (eqU : U = p*c^r+(1-p)*b^r) :
    L ≤ p*c+(1-p)*b := by
  have hv : 0 < r*b^(r-1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hb _)
  apply le_of_mul_le_mul_left (a:=r*b^(r-1)) _ hv
  rw [eqU] at h
  unfold gap at h
  linarith only [h]

/-- Pairwise compatibility of the clipped slow-rate intervals. -/
theorem common_interval {ι : Type*} (F : Finset ι) (hne : F.Nonempty)
    (l u : ι → ℝ) {k : ℝ} (hk : 0 ≤ k)
    (h0 : ∀ i ∈ F, 0 ≤ u i) (h1 : ∀ i ∈ F, l i ≤ k)
    (hpair : ∀ i ∈ F, ∀ j ∈ F, l i ≤ u j) :
    ∃ q ∈ Icc 0 k, ∀ i ∈ F, q ∈ Icc (l i) (u i) := by
  obtain ⟨m,hm,hmax⟩ := F.exists_max_image l hne
  refine ⟨max 0 (l m), ⟨le_max_left _ _, max_le hk (h1 m hm)⟩, ?_⟩
  intro i hi
  exact ⟨(hmax i hi).trans (le_max_right _ _), max_le (h0 i hi) (hpair m hm i hi)⟩

def two (p a z t : ℝ) : ℝ := p*a^t+(1-p)*z^t

theorem reverse_comparison {s t p a z u : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (hp : p ∈ Icc (0:ℝ) 1) (ha : 0 ≤ a) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (hfit : u^s ≤ two p a z s) : u^t ≤ two p a z t := by
  let r := t/s
  have hr : 1 ≤ r := (one_le_div hs).mpr hst
  have hsr : s*r=t := by dsimp [r]; field_simp
  have H := (convexOn_rpow hr).2 (Real.rpow_nonneg ha s) (Real.rpow_nonneg hz s)
    hp.1 (sub_nonneg.mpr hp.2) (show p+(1-p)=1 by ring)
  simp only [smul_eq_mul] at H
  have h := (Real.rpow_le_rpow (Real.rpow_nonneg hu s) hfit (by linarith : 0 ≤ r)).trans H
  unfold two
  simpa only [← Real.rpow_mul hu, ← Real.rpow_mul ha, ← Real.rpow_mul hz,hsr] using h

/-- Construct a single common slow atom from the upper-row matching roots.
    Rows are indexed by arbitrary positive times, with no spacing hypothesis. -/
theorem all_bands_sufficient {ι : Type*} (F : Finset ι) (hne : F.Nonempty)
    (t L U z : ι → ℝ) {p a u : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hu : u ∈ Icc (0:ℝ) 1) (ht : ∀ i ∈ F, 0 < t i)
    (hbase : ∀ i ∈ F, u^(t i) ∈ Icc (L i) (U i))
    (hz : ∀ j ∈ F, u ≤ z j ∧ two p a (z j) (t j) = U j)
    (hphys : ∀ i ∈ F, L i ≤ two p a 1 (t i))
    (hpairs : ∀ i ∈ F, ∀ j ∈ F, t i < t j → L i ≤ two p a (z j) (t i)) :
    ∃ x ∈ Icc u 1, ∀ i ∈ F, two p a x (t i) ∈ Icc (L i) (U i) := by
  obtain ⟨m,hm,hmin⟩ := F.exists_min_image z hne
  let x := min 1 (z m)
  have hux : u ≤ x := le_min hu.2 (hz m hm).1
  refine ⟨x, ⟨hux,min_le_left _ _⟩, ?_⟩
  intro i hi
  refine ⟨?_,?_⟩
  · rcases le_total 1 (z m) with h | h
    · simpa [x,min_eq_left h] using hphys i hi
    · dsimp [x]; rw [min_eq_right h]
      rcases lt_or_ge (t i) (t m) with htime|htime
      · exact hpairs i hi m hm htime
      · apply (hbase i hi).1.trans
        apply reverse_comparison (ht m hm) htime hp ha (hu.1.trans (hz m hm).1) hu.1
        rw [(hz m hm).2]
        exact (hbase m hm).2
  · rw [← (hz i hi).2]
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp.2)
    exact Real.rpow_le_rpow (hu.1.trans hux) ((min_le_right 1 (z m)).trans (hmin i hi)) (ht i hi).le

 end
end DesignTail
namespace DesignTail
open Set MeasureTheory
noncomputable section

theorem power_pair (μ : Measure ℝ) [IsProbabilityMeasure μ] {s t a z L U : ℝ}
    (hs : 0<s) (hst : s<t) (ha : 0≤a) (haz : a<z)
    (hμ : ∀ᵐ x ∂μ, 0≤x)
    (his : Integrable (fun x : ℝ => x^s) μ) (hit : Integrable (fun x : ℝ => x^t) μ)
    (hL : L ≤ ∫ x, x^s ∂μ) (hU : (∫ x, x^t ∂μ) ≤ U)
    (hm : two (μ.real (Iic a)) a z t = U) :
    L ≤ two (μ.real (Iic a)) a z s := by
  let r := t/s
  have hr : 1<r := (one_lt_div hs).mpr hst
  have hsr : s*r=t := by dsimp [r]; field_simp
  let b := z^s
  let c := a^s
  have hc : 0≤c := Real.rpow_nonneg ha _
  have hcb : c<b := Real.rpow_lt_rpow ha haz hs
  let v := r*b^(r-1)
  have hv : 0<v := mul_pos (by linarith) (Real.rpow_pos_of_pos (hc.trans_lt hcb) _)
  have hlin := his.const_mul v
  have hdiff : Integrable (fun x : ℝ => x^t-v*x^s) μ := hit.sub hlin
  have hind : Integrable ((Iic a).indicator (fun _ : ℝ => gap r b c)) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have hcomp : (∫ x, (Iic a).indicator (fun _ : ℝ => gap r b c) x ∂μ) ≤
      ∫ x, (x^t-v*x^s)+(v*b-b^r) ∂μ := by
    apply integral_mono_ae hind (hdiff.add (integrable_const _))
    filter_upwards [hμ] with x hx
    have hh := majorant hr hc hcb (Real.rpow_nonneg hx s)
    simp only [show x^s≤c ↔ x≤a from Real.rpow_le_rpow_iff hx ha hs,
      gap, ← Real.rpow_mul hx, hsr] at hh
    by_cases h : x≤a <;> simpa [Set.indicator,h,v,gap] using hh
  rw [integral_indicator_const _ measurableSet_Iic, integral_add hdiff (integrable_const _),
      integral_sub hit hlin, integral_const_mul] at hcomp
  simp only [integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul] at hcomp
  apply pair_necessity hr (hc.trans_lt hcb)
  · change _ ≤ U-v*L+(v*b-b^r)
    linarith [mul_le_mul_of_nonneg_left hL hv.le]
  · simpa [two,b,c,← Real.rpow_mul ha,← Real.rpow_mul (ha.trans haz.le),hsr] using hm.symm

theorem power_physical (μ : Measure ℝ) [IsProbabilityMeasure μ] {s a : ℝ}
    (hs : 0<s) (hμ : ∀ᵐ x ∂μ, x∈Icc (0:ℝ) 1)
    (his : Integrable (fun x : ℝ => x^s) μ) :
    (∫ x, x^s ∂μ) ≤ two (μ.real (Iic a)) a 1 s := by
  have hind : Integrable ((Iic a).indicator (fun _ : ℝ => a^s-1)) μ :=
    (integrable_const _).indicator measurableSet_Iic
  have H : (∫ x, x^s ∂μ) ≤ ∫ x, ((Iic a).indicator (fun _ : ℝ => a^s-1) x)+1 ∂μ := by
    apply integral_mono_ae his (hind.add (integrable_const _))
    filter_upwards [hμ] with x hx
    by_cases h : x≤a
    · simpa [Set.indicator,h] using Real.rpow_le_rpow hx.1 h hs.le
    · simpa [Set.indicator,h] using Real.rpow_le_rpow hx.1 hx.2 hs.le
  rw [integral_add hind (integrable_const _),integral_indicator_const _ measurableSet_Iic] at H
  simp only [integral_const,measureReal_univ_eq_one,one_smul,smul_eq_mul] at H
  simp only [two,Real.one_rpow,mul_one]
  linarith only [H]

/-- The complete arbitrary-law reduction in survival coordinates, including mass one.
    The interval hypothesis covers an arbitrary finite collection of observation bands. -/
theorem arbitrary_law_replacement (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ι : Type*} (F : Finset ι) (hne : F.Nonempty) (t L U : ι → ℝ)
    {a u : ℝ} (ha : 0≤a) (hau : a<u) (hu1 : u≤1)
    (ht : ∀ i∈F,0<t i) (hμ : ∀ᵐ x ∂μ, x∈Icc (0:ℝ) 1)
    (hi : ∀ i∈F, Integrable (fun x : ℝ => x^(t i)) μ)
    (hb : ∀ i∈F,u^(t i) ∈ Icc (L i) (U i))
    (hm : ∀ i∈F,(∫ x, x^(t i) ∂μ) ∈ Icc (L i) (U i)) :
    ∃ z∈Icc u 1, ∀ i∈F, two (μ.real (Iic a)) a z (t i) ∈ Icc (L i) (U i) := by
  let p := μ.real (Iic a)
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hu : u ∈ Icc (0:ℝ) 1 := ⟨ha.trans hau.le,hu1⟩
  have hphys i (h : i∈F) : L i ≤ two p a 1 (t i) :=
    (hm i h).1.trans (power_physical μ (ht i h) hμ (hi i h))
  rcases hp.2.lt_or_eq with hlt|heq
  · let raw (j : ι) := (U j-p*a^(t j))/(1-p)
    let z (j : ι) := (raw j)^((t j)⁻¹)
    have hroot j (hj : j∈F) : u≤z j ∧ two p a (z j) (t j)=U j := by
      have he : 0<1-p := by linarith
      have htj := ht j hj
      have h1 := Real.rpow_le_rpow ha hau.le htj.le
      have h2 := mul_le_mul_of_nonneg_left h1 hp.1
      have hraw : u^(t j)≤raw j := by
        apply (le_div_iff₀ he).mpr
        linarith [ (hb j hj).2 ]
      have hn := (Real.rpow_nonneg hu.1 (t j)).trans hraw
      have hz : z j^(t j)=raw j := Real.rpow_inv_rpow hn htj.ne'
      have huu : u^(t j)≤z j^(t j) := hraw.trans_eq hz.symm
      refine ⟨(Real.rpow_le_rpow_iff hu.1 (Real.rpow_nonneg hn _) htj).mp huu,?_⟩
      unfold two
      rw [hz]
      dsimp [raw]
      field_simp
    apply all_bands_sufficient F hne t L U z hp ha hu ht hb hroot hphys
    intro i hiF j hj hltij
    apply power_pair μ (ht i hiF) hltij ha (hau.trans_le (hroot j hj).1)
    · filter_upwards [hμ] with x hx using hx.1
    · exact hi i hiF
    · exact hi j hj
    · exact (hm i hiF).1
    · exact (hm j hj).2
    · exact (hroot j hj).2
  · refine ⟨u,⟨le_rfl,hu1⟩,?_⟩
    intro i hiF
    have h := hphys i hiF
    change two p a u (t i) ∈ _
    simp only [two,heq,one_mul,sub_self,zero_mul,add_zero] at h ⊢
    exact ⟨h,(Real.rpow_le_rpow ha hau.le (ht i hiF).le).trans (hb i hiF).2⟩
end
end DesignTail
#print axioms DesignTail.gap_derivative
#print axioms DesignTail.gap_left
#print axioms DesignTail.gap_right
#print axioms DesignTail.majorant
#print axioms DesignTail.probability_bound
#print axioms DesignTail.pair_necessity
#print axioms DesignTail.common_interval
#print axioms DesignTail.reverse_comparison
#print axioms DesignTail.all_bands_sufficient
#print axioms DesignTail.power_pair
#print axioms DesignTail.power_physical
#print axioms DesignTail.arbitrary_law_replacement
