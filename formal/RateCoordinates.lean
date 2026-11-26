import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace RateCoordinates

def encode (τ k : ℝ) := Real.exp (-(τ*k))
def decode (τ y : ℝ) := -Real.log y / τ

theorem decodeEncode {τ : ℝ} (hτ : 0<τ) (k : ℝ) : decode τ (encode τ k)=k := by
  simp [decode,encode,hτ.ne']

theorem encodeDecode {τ y : ℝ} (hτ : 0<τ) (hy : 0<y) : encode τ (decode τ y)=y := by
  unfold encode decode
  rw [show -(τ*(-Real.log y/τ))=Real.log y by field_simp]
  exact Real.exp_log hy

theorem measurableEncode (τ : ℝ) : Measurable (encode τ) :=
  (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable

theorem measurableDecode (τ : ℝ) : Measurable (decode τ) :=
  Real.measurable_log.neg.div_const _

theorem imagePhysical {τ k : ℝ} (hτ : 0<τ) (hk : 0≤k) : encode τ k ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ.le hk))⟩

theorem inversePhysical {τ y : ℝ} (hτ : 0<τ) (hy : y ∈ Ioc (0:ℝ) 1) : 0≤decode τ y :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos hy.1.le hy.2)) hτ.le

/-- The inverse at zero is never used by the physical measure. No finite
nonnegative rate is dropped, including rate zero, mapped to survival one. -/
def physicalEquiv (τ : ℝ) (hτ : 0<τ) : Ici (0:ℝ) ≃ᵐ Ioc (0:ℝ) 1 where
  toFun k := ⟨encode τ k,imagePhysical hτ k.2⟩
  invFun y := ⟨decode τ y,inversePhysical hτ y.2⟩
  left_inv k := Subtype.ext (decodeEncode hτ (k:ℝ))
  right_inv y := Subtype.ext (encodeDecode hτ y.2.1)
  measurable_toFun := ((measurableEncode τ).comp measurable_subtype_coe).subtype_mk
  measurable_invFun := ((measurableDecode τ).comp measurable_subtype_coe).subtype_mk

/-- Time change for arbitrary real sampling times, including consecutive
multiples of τ and the τ=1 convention for irregular times. -/
theorem readingKernel {τ : ℝ} (hτ : 0<τ) (t k : ℝ) :
    (encode τ k)^(t/τ) = Real.exp (-t*k) := by
  unfold encode
  rw [←Real.exp_mul]
  congr 1
  field_simp; ring

theorem mapInversePhysical {τ : ℝ} (hτ : 0<τ) (μ : Measure ℝ)
    (hs : μ (Icc (0:ℝ) 1)ᶜ=0) (h0 : μ {0}=0) :
    (∀ᵐ y ∂μ, y ∈ Ioc (0:ℝ) 1) ∧
    ((μ.map (decode τ)).map (encode τ)) = μ ∧
    (μ.map (decode τ)) (Ici (0:ℝ))ᶜ=0 := by
  have hm : ∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 1 := (ae_iff.mpr hs)
  have hn : ∀ᵐ y ∂μ, y ≠ (0:ℝ) := by
    apply ae_iff.mpr
    simpa only [not_not] using h0
  have hp : ∀ᵐ y ∂μ, y ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [hm,hn] with y hy hne
    exact ⟨lt_of_le_of_ne hy.1 hne.symm,hy.2⟩
  refine ⟨hp,?_,?_⟩
  · rw [Measure.map_map (measurableEncode τ) (measurableDecode τ)]
    calc _ = μ.map id := by
           apply Measure.map_congr
           filter_upwards [hp] with y hy
           exact encodeDecode hτ hy.1
         _ = _ := Measure.map_id
  · rw [Measure.map_apply (measurableDecode τ) measurableSet_Ici.compl]
    exact ae_iff.mp (hp.mono fun _ hy => inversePhysical hτ hy)

theorem mapForwardPhysical {τ : ℝ} (hτ : 0<τ) (μ : Measure ℝ)
    (hs : μ (Ici (0:ℝ))ᶜ = 0) :
    (μ.map (encode τ)) (Icc (0:ℝ) 1)ᶜ=0 ∧
    (μ.map (encode τ)) {0}=0 ∧ (μ.map (encode τ)).map (decode τ)=μ := by
  have hphys : ∀ᵐ k ∂μ, k ∈ Ici (0:ℝ) := ae_iff.mpr hs
  constructor
  · rw [Measure.map_apply (measurableEncode τ) measurableSet_Icc.compl]
    exact ae_iff.mp (hphys.mono fun k hk => Ioc_subset_Icc_self (imagePhysical hτ hk))
  constructor
  · rw [Measure.map_apply (measurableEncode τ) (measurableSet_singleton _)]
    have hnone : (encode τ) ⁻¹' ({0}:Set ℝ) = ∅ := by
      ext x
      simp [encode]
    rw [hnone,measure_empty]
  · rw [Measure.map_map (measurableDecode τ) (measurableEncode τ)]
    simp [Function.comp_def,decodeEncode hτ]

theorem observedIntegral {τ : ℝ} (hτ : 0<τ) (μ : Measure ℝ) (t : ℝ) :
    (∫ y, y^(t/τ) ∂(μ.map (encode τ))) = ∫ k, Real.exp (-t*k) ∂μ := by
  have hmeas : Measurable (fun y : ℝ => y^(t/τ)) := measurable_id.pow_const _
  rw [integral_map (measurableEncode τ).aemeasurable hmeas.aestronglyMeasurable]
  simp only [readingKernel hτ]

theorem atomMass {τ : ℝ} (hτ : 0<τ) (μ : Measure ℝ) (z : ℝ) :
    (μ.map (encode τ)).real {encode τ z} = μ.real {z} := by
  have hinj : Function.Injective (encode τ) := (show Function.LeftInverse (decode τ) (encode τ) from decodeEncode hτ).injective
  have he : (encode τ) ⁻¹' ({encode τ z}:Set ℝ) = {z} := by
    ext x
    exact hinj.eq_iff
  simp [measureReal_def,Measure.map_apply (measurableEncode τ) (measurableSet_singleton _),he]

theorem consecutiveMoment {τ : ℝ} (hτ : 0<τ) (μ : Measure ℝ) (j : ℕ) :
    (∫ y : ℝ, y^j ∂(μ.map (encode τ))) = ∫ k, Real.exp (-((j:ℝ)*τ)*k) ∂μ := by
  simpa [hτ.ne'] using observedIntegral hτ μ ((j:ℝ)*τ)

end RateCoordinates
#print axioms RateCoordinates.decodeEncode
#print axioms RateCoordinates.encodeDecode
#print axioms RateCoordinates.measurableEncode
#print axioms RateCoordinates.measurableDecode
#print axioms RateCoordinates.imagePhysical
#print axioms RateCoordinates.inversePhysical
#print axioms RateCoordinates.readingKernel
#print axioms RateCoordinates.mapInversePhysical
#print axioms RateCoordinates.mapForwardPhysical
#print axioms RateCoordinates.observedIntegral
#print axioms RateCoordinates.atomMass
#print axioms RateCoordinates.physicalEquiv
#print axioms RateCoordinates.consecutiveMoment
