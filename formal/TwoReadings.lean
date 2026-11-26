import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TwoReadings
open MeasureTheory Set
noncomputable section

/-- Compactified survival laws. A constructed law with positive nodes is physical. -/
def Fits (μ : Measure ℝ) (x e₁ e₂ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1) ∧
  |(∫ t, t ∂μ)-x| ≤ e₁ ∧ |(∫ t, t^2 ∂μ)-x^2| ≤ e₂

def pairLaw (p z y : ℝ) : Measure ℝ :=
  (ENNReal.ofReal p) • Measure.dirac z + (ENNReal.ofReal (1-p)) • Measure.dirac y

theorem pairIntegral (p z y : ℝ) (f : ℝ → ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∫ t, f t ∂pairLaw p z y) = p * f z + (1-p) * f y := by
  have hz : Integrable f ((ENNReal.ofReal p) • Measure.dirac z) :=
    (integrable_dirac (f := f) (a := z)).smul_measure (by simp)
  have hy : Integrable f ((ENNReal.ofReal (1-p)) • Measure.dirac y) :=
    (integrable_dirac (f := f) (a := y)).smul_measure (by simp)
  rw [pairLaw, integral_add_measure hz hy]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal (sub_nonneg.mpr hp')]

theorem pairProbability (p z y : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsProbabilityMeasure (pairLaw p z y) := by
  constructor
  simp [pairLaw, ← ENNReal.ofReal_add hp (sub_nonneg.mpr hp')]

theorem pairAnchor (p z y : ℝ) (hp : 0 ≤ p) (hne : y ≠ z) :
    (pairLaw p z y).real {z} = p := by
  simp [measureReal_def, pairLaw, Measure.dirac_apply', measurableSet_singleton, hne,hp]

theorem pairSupport (p z y : ℝ) :
    ∀ᵐ t ∂pairLaw p z y, t = z ∨ t = y := by
  rw [pairLaw, ae_add_measure_iff]
  constructor <;> apply Filter.Eventually.filter_mono (Measure.ae_smul_measure_le _) <;> simp [ae_dirac_eq]

/-- A global certificate on every compatible probability, evaluated on the two
active raw bands. Neither a fitted atom count nor a quadrature is assumed. -/
theorem contactBound {μ : Measure ℝ} {x e₁ e₂ z y : ℝ}
    (hμ : Fits μ x e₁ e₂) (hy : 0 ≤ y) :
    μ.real {z} * (z-y)^2 ≤ x^2+e₂ - 2*y*(x-e₁)+y^2 := by
  obtain ⟨hprob, hs, h₁, h₂⟩ := hμ
  letI := hprob
  have hi : Integrable (fun t : ℝ => t) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable
    filter_upwards [hs] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  have hj : Integrable (fun t : ℝ => t^2) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow 2).aestronglyMeasurable
    filter_upwards [hs] with t ht
    change ‖t^2‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    exact pow_le_one₀ ht.1 ht.2
  have hlin := hi.const_mul (2*y)
  have up := integral_mono
    ((integrable_const ((z-y)^2)).indicator (measurableSet_singleton z))
    ((hj.sub hlin).add (integrable_const (y^2)))
    (fun t => by
      by_cases h : t=z
      · subst t; simp; ring_nf; rfl
      · simp [h,Set.indicator_of_not_mem]; nlinarith [sq_nonneg (t-y)])
  rw [integral_indicator_const _ (measurableSet_singleton z)] at up
  change μ.real {z} • (z-y)^2 ≤ ∫ t, (t^2-(2*y)*t)+y^2 ∂μ at up
  have hdiff : Integrable (fun t : ℝ => t^2-(2*y)*t) μ := hj.sub hlin
  rw [integral_add hdiff (integrable_const _),
      integral_sub hj hlin, integral_const_mul, integral_const] at up
  simp [smul_eq_mul, measureReal_def] at up
  rw [← measureReal_def] at up
  have hb := (abs_le.mp h₁).1
  have hc := (abs_le.mp h₂).2
  nlinarith only [up, hc, mul_nonneg (show 0≤2*y by linarith) (show 0≤(∫ t, t ∂μ)-(x-e₁) by linarith)]



/-- Equality in the quadratic bound pins a compatible law to the two
contact points, for infinite-support competitors as well. -/
theorem equalitySupport {μ : Measure ℝ} {x e₁ e₂ z y : ℝ}
    (hμ : Fits μ x e₁ e₂) (hy : 0 ≤ y)
    (he : μ.real {z}*(z-y)^2 = x^2+e₂-2*y*(x-e₁)+y^2) :
    ∀ᵐ t ∂μ, t=z ∨ t=y := by
  obtain ⟨hprob,hs,h₁,h₂⟩ := hμ
  letI := hprob
  let g (t : ℝ) := (t-y)^2
  let f := ({z} : Set ℝ).indicator (fun _ : ℝ => (z-y)^2)
  have hf : Integrable f μ := (integrable_const _).indicator (measurableSet_singleton z)
  have hi : Integrable (fun t : ℝ => t) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) continuous_id.aestronglyMeasurable
    filter_upwards [hs] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  have hj : Integrable (fun t : ℝ => t^2) μ := by
    apply Integrable.mono' (integrable_const (1 : ℝ)) (continuous_id.pow 2).aestronglyMeasurable
    filter_upwards [hs] with t ht
    change ‖t^2‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
    exact pow_le_one₀ ht.1 ht.2
  have hpoly : g = fun t => (t^2-(2*y)*t)+y^2 := by funext t; dsimp [g]; ring
  have hlin := hi.const_mul (2*y)
  have hd : Integrable (fun t : ℝ => t^2-(2*y)*t) μ := hj.sub hlin
  have hg : Integrable g μ := by rw [hpoly]; exact hd.add (integrable_const _)
  have hfg (t : ℝ) : f t ≤ g t := by
    by_cases ht : t=z
    · simp [f,g,ht]
    · simp [f,g,ht,sq_nonneg]
  have hiF : (∫ t, f t ∂μ) = μ.real {z}*(z-y)^2 := by
    simp [f, integral_indicator_const, smul_eq_mul]
  have eqi : (∫ t, g t ∂μ) = ∫ t, f t ∂μ := by
    apply le_antisymm _ (integral_mono hf hg hfg)
    rw [hpoly,integral_add hd (integrable_const _), integral_sub hj hlin, integral_const_mul,
      integral_const,hiF,he]
    simp only [measureReal_univ_eq_one,one_smul]
    have hb := (abs_le.mp h₁).1
    have hc := (abs_le.mp h₂).2
    nlinarith only [hc,mul_nonneg (show 0≤2*y by linarith) (show 0≤(∫ t, t ∂μ)-(x-e₁) by linarith)]
  have hz0 : ∫ t, (g t - f t) ∂μ = 0 := by rw [integral_sub hg hf,eqi,sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall (fun t => sub_nonneg.mpr (hfg t))) (hg.sub hf)).1 hz0
  filter_upwards [hz] with t ht
  by_cases htz : t=z
  · exact Or.inl htz
  · right
    have e : (t-y)^2=0 := by simpa [g,f,htz] using ht
    exact sub_eq_zero.mp (pow_eq_zero e)

/-- A probability law supported on a pair is fixed by one atomic mass. -/
theorem pairDetermination {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {y z : ℝ} (hm : ∀ᵐ t ∂μ, t=z ∨ t=y) (hn : ∀ᵐ t ∂ν, t=z ∨ t=y)
    (hp : μ.real {z} = ν.real {z}) : μ = ν := by
  classical
  have classify (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (h : ∀ᵐ t ∂ρ, t=z ∨ t=y) (A : Set ℝ) :
      ρ.real A = if z ∈ A then (if y ∈ A then 1 else ρ.real {z})
        else (if y ∈ A then 1-ρ.real {z} else 0) := by
    by_cases zA : z ∈ A <;> by_cases yA : y ∈ A
    · simp only [zA,yA,if_true]
      rw [← measureReal_univ_eq_one (μ:=ρ)]
      apply measureReal_congr
      filter_upwards [h] with t ht
      apply propext
      change (t ∈ A ↔ t ∈ (univ : Set ℝ))
      rcases ht with ht | ht <;> subst t <;> simp_all
    · have hyz : y ≠ z := by rintro rfl; exact yA zA
      simp only [zA,yA,if_true,if_false]
      apply measureReal_congr
      filter_upwards [h] with t ht
      apply propext
      change (t ∈ A ↔ t ∈ ({z} : Set ℝ))
      rcases ht with ht | ht <;> subst t <;> simp_all
    · have hyz : y ≠ z := by rintro rfl; exact zA yA
      simp only [zA,yA,if_true,if_false]
      rw [← measureReal_univ_eq_one (μ:=ρ), ←measureReal_compl (measurableSet_singleton z)]
      apply measureReal_congr
      filter_upwards [h] with t ht
      apply propext
      change (t ∈ A ↔ t ∈ ({z} : Set ℝ)ᶜ)
      rcases ht with ht | ht <;> subst t <;> simp_all
    · simp only [zA,yA,if_false]
      rw [←measureReal_empty (μ:=ρ)]
      apply measureReal_congr
      filter_upwards [h] with t ht
      apply propext
      change (t ∈ A ↔ t ∈ (∅ : Set ℝ))
      rcases ht with ht | ht <;> subst t <;> simp_all
  apply Measure.ext
  intro A _
  have eq : μ.real A = ν.real A := by rw [classify μ hm A, classify ν hn A,hp]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp eq

/-- Exact finite-error extremum when the mean lower bound and second-moment
upper bound are realized by a two-point law. The supremum ranges over all laws. -/
theorem attainedPair {x z y p e₁ e₂ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hz : z ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hne : y ≠ z)
    (h₁ : 0 ≤ e₁) (h₂ : 0 ≤ e₂)
    (hm : p*z+(1-p)*y=x-e₁) (hm₂ : p*z^2+(1-p)*y^2=x^2+e₂) :
    Fits (pairLaw p z y) x e₁ e₂ ∧
    IsGreatest {v : ℝ | ∃ μ : Measure ℝ, Fits μ x e₁ e₂ ∧ μ.real {z} = v} p := by
  have hfit : Fits (pairLaw p z y) x e₁ e₂ := by
    refine ⟨pairProbability _ _ _ hp hp', ?_, ?_, ?_⟩
    · filter_upwards [pairSupport p z y] with t ht
      rcases ht with rfl | rfl <;> assumption
    · rw [pairIntegral _ _ _ _ hp hp', hm, abs_le]; constructor <;> linarith
    · rw [pairIntegral _ _ _ _ hp hp', hm₂, abs_le]; constructor <;> linarith
  refine ⟨hfit, ⟨⟨_, hfit, pairAnchor _ _ _ hp hne⟩, ?_⟩⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have h := contactBound (z:=z) hμ hy.1
  have ident : x^2+e₂-2*y*(x-e₁)+y^2=p*(z-y)^2 := by rw [←hm,←hm₂]; ring
  rw [ident] at h
  exact le_of_mul_le_mul_right h (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne)))

/-- A closed raw-band calculation, with a physical witness. Here s=z-x,
b=e₁/s and a=(e₂+2*x*e₁)/s². The two feasibility tests use only inputs. -/
theorem exactOneRate {x s a b : ℝ} (hs : s ≠ 0)
    (hb : |b| ≤ 1/4) (ha : b^2 < a)
    (he₁ : 0 ≤ b*s) (he₂ : 0 ≤ a*s^2-2*x*(b*s))
    (hz : x+s ∈ Ioc (0:ℝ) 1)
    (hy : x-s*(a+b)/(1+b) ∈ Ioc (0:ℝ) 1) :
    let p := (a-b^2)/(1+a+2*b)
    let y := x-s*(a+b)/(1+b)
    Fits (pairLaw p (x+s) y) x (b*s) (a*s^2-2*x*(b*s)) ∧
    (∀ᵐ t ∂pairLaw p (x+s) y, 0 < t) ∧
    IsGreatest {v : ℝ | ∃ μ : Measure ℝ, Fits μ x (b*s) (a*s^2-2*x*(b*s)) ∧
      μ.real {x+s} = v} p ∧
    (∀ μ : Measure ℝ, Fits μ x (b*s) (a*s^2-2*x*(b*s)) → μ.real {x+s} = p →
      μ = pairLaw p (x+s) y) ∧
    p - (a/(1+a)-2*a*b/(1+a)^2) =
      -(b^2*(a-1)^2)/((1+a)^2*(1+a+2*b)) ∧
    |p - (a/(1+a)-2*a*b/(1+a)^2)| ≤ 2*b^2 := by
  dsimp only
  let p := (a-b^2)/(1+a+2*b)
  let y := x-s*(a+b)/(1+b)
  have hb' := (abs_le.mp hb).1
  have hbp : 0 < 1+b := by linarith
  have hap : 0 < 1+a := by nlinarith [sq_nonneg b]
  have hden : 0 < 1+a+2*b := by nlinarith [sq_nonneg b]
  have hp : 0 ≤ p := (div_pos (sub_pos.mpr ha) hden).le
  have hp' : p ≤ 1 := by apply (div_le_iff₀ hden).2; nlinarith [sq_nonneg (1+b)]
  have hne : y ≠ x+s := by
    intro h
    have hh : (x+s-y)*(1+b) = s*(1+a+2*b) := by dsimp [y]; field_simp; ring
    rw [h,sub_self,zero_mul] at hh
    exact (mul_ne_zero hs hden.ne') hh.symm
  have hm : p*(x+s)+(1-p)*y = x-b*s := by
    dsimp [p,y]; field_simp [hden.ne',hbp.ne']; ring
  have hm₂ : p*(x+s)^2+(1-p)*y^2 = x^2+(a*s^2-2*x*(b*s)) := by
    dsimp [p,y]; field_simp [hden.ne',hbp.ne']; ring
  have hmain := attainedPair hp hp' ⟨hz.1.le,hz.2⟩ ⟨hy.1.le,hy.2⟩ hne he₁ he₂ hm hm₂
  have hrem : p-(a/(1+a)-2*a*b/(1+a)^2) =
      -(b^2*(a-1)^2)/((1+a)^2*(1+a+2*b)) := by
    dsimp [p]; field_simp [hden.ne',hap.ne']; ring
  refine ⟨hmain.1, ?_, hmain.2, ?_, hrem, ?_⟩
  · filter_upwards [pairSupport p (x+s) y] with t ht
    rcases ht with rfl | rfl
    · exact hz.1
    · exact hy.1
  · intro μ hf he
    letI := hf.1
    letI := hmain.1.1
    have hc : μ.real {x+s}*((x+s)-y)^2 = x^2+(a*s^2-2*x*(b*s))-2*y*(x-b*s)+y^2 := by
      rw [he,←hm₂,←hm]; ring
    exact pairDetermination (equalitySupport hf hy.1.le hc) (pairSupport p (x+s) y)
      (he.trans (pairAnchor _ _ _ hp hne).symm)
  · change |p-_| ≤ _
    rw [hrem,abs_div,abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      abs_of_pos (mul_pos (sq_pos_of_pos hap) hden),div_le_iff₀ (mul_pos (sq_pos_of_pos hap) hden)]
    have hsq : (a-1)^2 ≤ (1+a)^2 := by nlinarith [sq_nonneg b]
    have hd : 1 ≤ 2*(1+a+2*b) := by nlinarith [sq_nonneg b]
    have hchain := le_trans hsq (le_mul_of_one_le_right (sq_nonneg (1+a)) hd)
    nlinarith only [mul_le_mul_of_nonneg_left hchain (sq_nonneg b)]

/-- Simultaneous cutoff for every interior single-center design in the indicated
compact parameter ranges. The error bound is in the physical separation scale. -/
theorem uniformOneRate {m lo hi K : ℝ} (hm : 0 < m) (hlo : 0 < lo)
    (hlo' : lo ≤ 1) (hhi : 1 ≤ hi) (hK : 1 ≤ K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x s a b : ℝ, x ∈ Icc m (1-m) →
      0 < |s| → |s| < δ → a ∈ Icc lo hi → |b| ≤ K*|s| →
      0 ≤ b*s → 0 ≤ a*s^2-2*x*(b*s) →
      let p := (a-b^2)/(1+a+2*b)
      let y := x-s*(a+b)/(1+b)
      Fits (pairLaw p (x+s) y) x (b*s) (a*s^2-2*x*(b*s)) ∧
      (∀ᵐ t ∂pairLaw p (x+s) y, 0 < t) ∧
      IsGreatest {v : ℝ | ∃ μ : Measure ℝ, Fits μ x (b*s) (a*s^2-2*x*(b*s)) ∧
        μ.real {x+s} = v} p ∧
      (∀ μ : Measure ℝ, Fits μ x (b*s) (a*s^2-2*x*(b*s)) → μ.real {x+s} = p →
      μ = pairLaw p (x+s) y) ∧
    p - (a/(1+a)-2*a*b/(1+a)^2) =
        -(b^2*(a-1)^2)/((1+a)^2*(1+a+2*b)) ∧
      |p-(a/(1+a)-2*a*b/(1+a)^2)| ≤ 2*K^2*s^2 := by
  have hKp : 0 < K := by linarith
  have hh : 0 < hi+1 := by linarith
  refine ⟨min (lo/(4*K)) (m/(4*(hi+1))), lt_min (by positivity) (by positivity), ?_⟩
  intro x s a b hx hs hsmall ha hbs he₁ he₂
  have h₁ := (lt_min_iff.mp hsmall).1
  have h₂ := (lt_min_iff.mp hsmall).2
  rw [lt_div_iff₀ (show 0 < 4*K by positivity)] at h₁
  rw [lt_div_iff₀ (show 0 < 4*(hi+1) by positivity)] at h₂
  have hab : |b| ≤ 1/4 := by linarith
  have hbq : b^2 < a := by
    have h := mul_le_of_le_one_right (abs_nonneg b) (show |b| ≤ 1 by linarith)
    rw [←sq, sq_abs] at h
    linarith [ha.1]
  have hsp : |s| < m := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hhi)]
  have hden : 1/2 ≤ 1+b := by linarith [(abs_le.mp hab).1]
  have hsum : |a+b| ≤ hi+1 := calc
    |a+b| ≤ |a| + |b| := abs_add_le _ _
    _ ≤ hi+1 := by rw [abs_of_pos (lt_of_lt_of_le hlo ha.1)]; linarith [ha.2]
  have hoff : |s*(a+b)/(1+b)| < m := by
    rw [abs_div,abs_mul,abs_of_pos (show 0 < 1+b by linarith),div_lt_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hsum hs.le,h₂,
      mul_le_mul_of_nonneg_left hden hm.le,hm]
  have hz : x+s ∈ Ioc (0:ℝ) 1 := by
    have hv := abs_lt.mp hsp
    exact ⟨by linarith [hx.1,hv.1],by linarith [hx.2,hv.2]⟩
  have hy : x-s*(a+b)/(1+b) ∈ Ioc (0:ℝ) 1 := by
    have hv := abs_lt.mp hoff
    exact ⟨by linarith [hx.1,hv.2],by linarith [hx.2,hv.1]⟩
  obtain ⟨hf,hphy,hmax,huniq,hid,he⟩ := exactOneRate (abs_pos.mp hs) hab hbq he₁ he₂ hz hy
  refine ⟨hf,hphy,hmax,huniq,hid,le_trans he ?_⟩
  have hpow := pow_le_pow_left₀ (abs_nonneg b) hbs 2
  rw [sq_abs,mul_pow,sq_abs] at hpow
  linarith

/-- A uniform, attained resolution theorem with the experimental widths as
inputs. Both constants are selected before the center, gap and error widths. -/
theorem rawUniformOneRate {m lo hi M c : ℝ} (hm : 0<m) (hl : 0<lo)
    (hc : 0<c) :
    ∃ δ B : ℝ, 0<δ ∧ 0≤B ∧ ∀ x s η σ₁ σ₂ : ℝ, x ∈ Icc m (1-m) →
      0 < |s| → |s| < δ → 0≤η → σ₁ ∈ Icc 0 M → σ₂ ∈ Icc c M →
      let a := η*(σ₂+2*x*σ₁)/s^2
      let b := η*σ₁/s
      a ∈ Icc lo hi →
      let p := (a-b^2)/(1+a+2*b)
      let y := x-s*(a+b)/(1+b)
      Fits (pairLaw p (x+s) y) x (η*σ₁) (η*σ₂) ∧
      (∀ᵐ t ∂pairLaw p (x+s) y, 0<t) ∧
      IsGreatest {v : ℝ | ∃ μ : Measure ℝ, Fits μ x (η*σ₁) (η*σ₂) ∧ μ.real {x+s}=v} p ∧
      (∀ μ : Measure ℝ, Fits μ x (η*σ₁) (η*σ₂) → μ.real {x+s}=p → μ=pairLaw p (x+s) y) ∧
      p-(a/(1+a)-2*a*b/(1+a)^2) = -(b^2*(a-1)^2)/((1+a)^2*(1+a+2*b)) ∧
      |p-(a/(1+a)-2*a*b/(1+a)^2)| ≤ B*s^2 := by
  let K := max 1 (max hi 1 * M / c)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨δ,hδ,h⟩ := uniformOneRate hm (lt_min hl zero_lt_one) (min_le_right lo 1)
    (le_max_right hi 1) hK
  refine ⟨δ,2*K^2,hδ,by positivity,?_⟩
  intro x s η σ₁ σ₂ hx hs hcut hη h₁ h₂ a b ha
  have hsn := abs_pos.mp hs
  have hC : c ≤ σ₂+2*x*σ₁ := by
    nlinarith only [h₂.1, mul_nonneg (le_trans hm.le hx.1) h₁.1]
  have hCp : 0 < σ₂+2*x*σ₁ := hc.trans_le hC
  have hab : b=s*(a*σ₁/(σ₂+2*x*σ₁)) := by dsimp [a,b]; field_simp [hsn,hCp.ne']; ring
  have hA : 0 ≤ a := hl.le.trans ha.1
  have hratio : a*σ₁/(σ₂+2*x*σ₁) ≤ K := by
    have hk : (max hi 1 * M)/c ≤ K := le_max_right _ _
    rw [div_le_iff₀ hCp]
    have hbase : a*σ₁ ≤ (max hi 1)*M :=
      mul_le_mul (ha.2.trans (le_max_left _ _)) h₁.2 h₁.1 (le_trans zero_le_one (le_max_right _ _))
    have hkc : (max hi 1)*M ≤ K*c := (div_le_iff₀ hc).1 hk
    exact hbase.trans (hkc.trans (mul_le_mul_of_nonneg_left hC (zero_le_one.trans hK)))
  have hb : |b| ≤ K*|s| := by
    rw [hab,abs_mul,abs_of_nonneg (div_nonneg (mul_nonneg hA h₁.1) hCp.le),mul_comm K]
    exact mul_le_mul_of_nonneg_left hratio (abs_nonneg s)
  have e₁ : b*s=η*σ₁ := by dsimp [b]; field_simp
  have e₂ : a*s^2-2*x*(b*s)=η*σ₂ := by rw [e₁]; dsimp [a]; field_simp; ring
  have hp := h x s a b hx hs hcut ⟨(min_le_left _ _).trans ha.1,ha.2.trans (le_max_left _ _)⟩ hb
    (by rw [e₁]; exact mul_nonneg hη h₁.1) (by rw [e₂]; exact mul_nonneg hη (hc.le.trans h₂.1))
  rw [e₁] at e₂
  simpa only [e₁,e₂] using hp

/-- Evaluation of the inverse of the actual two-reading Hankel matrix. -/
theorem oneRateHankel {x s a b : ℝ} (hs : s≠0) (hb : |b| ≤ 1/4) (ha : b^2<a) :
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      !![1,x-b*s;x-b*s,x^2+a*s^2-2*x*(b*s)]
    let v : Fin 2 → ℝ := ![1,x+s]
    H.det ≠ 0 ∧ (dotProduct v (H⁻¹.mulVec v))⁻¹ = (a-b^2)/(1+a+2*b) := by
  dsimp only
  have hdet : (1:ℝ)*(x^2+a*s^2-2*x*(b*s))-(x-b*s)*(x-b*s)=s^2*(a-b^2) := by ring
  have hpos : 0 < s^2*(a-b^2) := mul_pos (sq_pos_of_ne_zero hs) (sub_pos.mpr ha)
  have den : 0 < 1+a+2*b := by nlinarith [sq_nonneg b,(abs_le.mp hb).1]
  constructor
  · rw [Matrix.det_fin_two_of,hdet]; exact hpos.ne'
  · apply inv_injective
    rw [inv_inv,inv_div,Matrix.inv_def, Matrix.det_fin_two_of,Matrix.adjugate_fin_two_of, hdet]
    simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two, Ring.inverse_eq_inv]
    field_simp [hs,(sub_pos.mpr ha).ne',den.ne']
    ring

end
end TwoReadings
#print axioms TwoReadings.oneRateHankel
#print axioms TwoReadings.rawUniformOneRate
#print axioms TwoReadings.equalitySupport
#print axioms TwoReadings.pairDetermination
#print axioms TwoReadings.uniformOneRate
#print axioms TwoReadings.attainedPair
#print axioms TwoReadings.exactOneRate
#print axioms TwoReadings.pairIntegral
#print axioms TwoReadings.pairProbability
#print axioms TwoReadings.pairAnchor
#print axioms TwoReadings.pairSupport
#print axioms TwoReadings.contactBound
