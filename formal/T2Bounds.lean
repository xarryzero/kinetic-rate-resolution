import T2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Finset Set T2
open scoped BigOperators
noncomputable section
namespace T2Bounds

def pay {n : ℕ} (t b : Fin n → ℝ) (d k u : ℝ) :=
  d + ∑ j, b j * Real.exp (-(k+u)*t j)

def survival {n : ℕ} (t b : Fin n → ℝ) (d x : ℝ) := d + ∑ j, b j*x^(t j)

theorem coordinateChange {n : ℕ} (t b : Fin n → ℝ) (d k u : ℝ) :
    survival t b d (Real.exp (-(k+u))) = pay t b d k u := by
  unfold survival pay
  simp [Real.rpow_def_of_pos (Real.exp_pos _)]

/-- Positivity propagates from all finite offsets to the actual compact endpoint. -/
theorem compactSign {n : ℕ} (t b : Fin n → ℝ) (d k : ℝ)
    (ht : ∀ j, 0<t j) (hg : ∀ u, 0≤pay t b d k u) :
    ∀ x : ℝ, 0≤x → 0≤survival t b d x := by
  let Z := {x : ℝ | 0≤survival t b d x}
  have hc : Continuous (survival t b d) := continuous_const.add (continuous_finset_sum _ (fun i _ =>
    continuous_const.mul (Real.continuous_rpow_const (ht i).le)))
  have closed : IsClosed Z := isClosed_le continuous_const hc
  have incl : Ioi (0:ℝ) ⊆ Z := by
    intro x hx
    have h := hg (-Real.log x - k)
    rw [←coordinateChange, show -(k+(-Real.log x-k)) = Real.log x by ring,
      Real.exp_log hx] at h
    exact h
  have hall := closure_minimal incl closed
  rw [closure_Ioi] at hall
  exact fun x hx => hall hx

/-- Measure-level upper inequality for the original observations. Every Borel
competitor on the compactified axis is allowed. -/
theorem physicalUpper {r n : ℕ} (t σ b : Fin n → ℝ) (d k η z : ℝ)
    (x w : Fin r → ℝ) (μ : Measure ℝ) (hf : fits t σ k η x w μ)
    (ht : ∀ j, 0<t j) (hw : (∑ i,w i)=1) (hg : ∀ u, 0≤pay t b d k u) :
    μ.real {Real.exp (-(k+z))}*pay t b d k z ≤
      (∑ i, w i*pay t b d k (x i)) + η*(∑ j, σ j*|b j|) := by
  classical
  obtain ⟨hprob,hs,hbands⟩ := hf
  letI := hprob
  have hs' : ∀ᵐ y ∂μ, y∈Icc (0:ℝ) 1 := ae_iff.mpr hs
  have hi (j) : Integrable (fun y : ℝ => y^(t j)) μ := by
    apply Integrable.mono' (integrable_const (1:ℝ)) (Real.continuous_rpow_const (ht j).le).aestronglyMeasurable
    filter_upwards [hs'] with y hy
    change ‖y^(t j)‖ ≤ (1:ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact Real.rpow_le_one hy.1 hy.2 (ht j).le
  let q := Real.exp (-(k+z))
  let f := ({q}:Set ℝ).indicator (fun _ : ℝ => pay t b d k z)
  have hf : Integrable f μ := (integrable_const _).indicator (measurableSet_singleton _)
  have hi' (j) : Integrable (fun y : ℝ => b j*y^(t j)) μ := (hi j).const_mul _
  have hsum := integrable_finset_sum univ (fun j _ => hi' j)
  have hint : Integrable (survival t b d) μ := (integrable_const d).add hsum
  have hle : f ≤ᵐ[μ] survival t b d := by
    filter_upwards [hs'] with y hy
    by_cases h : y=q
    · subst y
      rw [show f q=pay t b d k z by simp [f]]
      exact (coordinateChange t b d k z).ge
    · simpa [f,h] using compactSign t b d k ht hg y hy.1
  have h := integral_mono_ae hf hint hle
  have eqf : (∫ y, f y ∂μ)=μ.real {q} * pay t b d k z := by simp [f,integral_indicator_const,smul_eq_mul]
  have eqg : (∫ y, survival t b d y ∂μ) = d+∑ j, b j*(∫ y : ℝ, y^(t j) ∂μ) := by
    unfold survival
    rw [integral_add (integrable_const _) hsum,integral_finset_sum _ (fun j _ => hi' j)]
    simp [integral_const_mul]
  rw [eqf,eqg] at h
  refine h.trans ?_
  have row (j) : b j*(∫ y : ℝ, y^(t j) ∂μ) ≤
      b j*(∑ i, w i*Real.exp (-(k+x i)*t j))+η*(σ j*|b j|) := by
    have hrow := hbands j
    have hpaid := mul_le_mul_of_nonneg_left hrow (abs_nonneg (b j))
    rw [←abs_mul] at hpaid
    nlinarith only [le_trans (le_abs_self _) hpaid]
  have total := sum_le_sum (fun j (_ : j∈Finset.univ) => row j)
  rw [sum_add_distrib,←mul_sum] at total
  have hrw : (∑ i, w i*pay t b d k (x i)) =
      d+∑ j, b j*(∑ i, w i*Real.exp (-(k+x i)*t j)) := by
    simp only [pay,mul_add,mul_sum,sum_add_distrib,←sum_mul,hw,one_mul]
    congr 1
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [hrw]
  linarith only [total]

/-- Uniform cost of dividing the continuous majorant by its value at the query.
The tiny square D is retained throughout, so no lower bound on the smallest
separation or the mass scale is used. -/
theorem sharpQuotient {A E U η C price gain D ω ρ h M : ℝ}
    (hA : 0≤A) (hη : 0≤η) (hD : 0<D) (hω : 0≤ω) (hM : 0≤M)
    (hh : 0≤h) (hhalf : h≤1/2) (hbase : ρ*D=U+η*gain)
    (hupper : A*E≤(1+h)*U+η*price) (hlow : (1-h)*D≤E)
    (hc : price≤C+h) (hg : C-h≤gain)
    (hu : U≤M*ω*D) (heta : η≤M*ω*D) (hr : ρ≤M*ω) :
    A≤ρ+8*M*ω*h := by
  have hprice : η*price ≤ η*gain+2*η*h := by
    nlinarith only [mul_le_mul_of_nonneg_left (show price≤gain+2*h by linarith) hη]
  have small : (A-ρ)*(1-h)*D ≤ 4*(M*ω*D)*h := by
    nlinarith only [mul_le_mul_of_nonneg_left hlow hA,hupper,hprice,hbase,
      mul_le_mul_of_nonneg_right hu hh,mul_le_mul_of_nonneg_right heta hh,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hD.le) hh]
  have pos : 0 < (1-h)*D := mul_pos (by linarith) hD
  have hscale : 4*(M*ω*D)*h ≤ (8*M*ω*h)*((1-h)*D) := by
    have k := mul_nonneg (mul_nonneg (mul_nonneg hM hω) hD.le) hh
    nlinarith only [mul_nonneg k (show 0≤1-2*h by linarith)]
  have he := le_of_mul_le_mul_right (show (A-ρ)*((1-h)*D) ≤ (8*M*ω*h)*((1-h)*D) by
    rw [← mul_assoc]; exact small.trans hscale) pos
  linarith

def subsetPrice {n : ℕ} (r : ℕ) (t σ : Fin n → ℝ) (k : ℝ) (I : Finset (Fin n)) :=
  ((2*r).factorial : ℝ)*∑ j ∈ I, σ j/(Real.exp (-k*t j)*|t j*∏ i ∈ I.erase j,(t j-t i)|)

theorem designRealized {n r : ℕ} (hn : 2*r ≤ n) (t σ : Fin n → ℝ) (k : ℝ) :
    ∃ I : Finset (Fin n), I.card=2*r ∧ design r t σ k=subsetPrice r t σ k I := by
  classical
  let S := {v : ℝ | ∃ I : Finset (Fin n), I.card=2*r ∧ v=subsetPrice r t σ k I}
  obtain ⟨I,_,hi⟩ := exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (show 2*r≤Finset.univ.card by simpa using hn)
  have sn : S.Nonempty := ⟨_,I,hi,rfl⟩
  have finite : S.Finite := (Set.finite_range (subsetPrice r t σ k)).subset (by rintro v ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  exact sn.csInf_mem finite

def exponents {m : ℕ} (t : Fin m → ℝ) : Fin (m+1) → ℝ := Fin.cons 0 (fun j => -t j)
def priceWeights {m : ℕ} (t σ : Fin m → ℝ) (k : ℝ) : Fin (m+1)→ℝ :=
  Fin.cons 0 (fun j => σ j / Real.exp (-k*t j))

theorem synthesizedPay {m : ℕ} (t : Fin m → ℝ) (c : Fin (m+1)→ℝ) (k u : ℝ) :
    pay t (fun j => c j.succ/Real.exp (-k*t j)) (c 0) k u = expJet (exponents t) c 0 u := by
  simp only [pay,expJet,Fin.sum_univ_succ,pow_zero,one_mul,exponents,Fin.cons_zero,Fin.cons_succ,
    zero_mul,Real.exp_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [show -(k+u)*t j=(-k*t j)+(-t j*u) by ring,Real.exp_add]
  field_simp
  ring

theorem selectedUpper {r n m : ℕ} (t σ : Fin n → ℝ) (g : Fin m → Fin n)
    (c : Fin (m+1) → ℝ) (k η z : ℝ) (x w : Fin r → ℝ) (μ : Measure ℝ)
    (hf : fits t σ k η x w μ) (ht : ∀ j, 0<t j) (hw : (∑ i,w i)=1)
    (hg : ∀ u, 0≤expJet (exponents (t ∘ g)) c 0 u) :
    μ.real {Real.exp (-(k+z))}*expJet (exponents (t ∘ g)) c 0 z ≤
      (∑ i, w i*expJet (exponents (t ∘ g)) c 0 (x i)) +
      η*(∑ i, priceWeights (t ∘ g) (σ ∘ g) k i*|c i|) := by
  have hf' : fits (t ∘ g) (σ ∘ g) k η x w μ := ⟨hf.1,hf.2.1,fun j => hf.2.2 (g j)⟩
  let ts := t ∘ g
  let ss := σ ∘ g
  have bd := physicalUpper ts ss (fun j => c j.succ/Real.exp (-k*ts j)) (c 0) k η z x w μ
    hf' (fun j => ht _) hw (by intro u; rw [synthesizedPay]; exact hg u)
  simp only [synthesizedPay] at bd
  have cost : (∑ j, ss j*|c j.succ/Real.exp (-k*ts j)|)=∑ j, priceWeights ts ss k j*|c j| := by
    rw [Fin.sum_univ_succ]
    simp only [priceWeights,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add,abs_div,abs_of_pos (Real.exp_pos _)]
    exact sum_congr rfl (fun i _ => by ring)
  simpa only [cost] using bd

/-- Removing a node may be written as a full product with one neutral factor.
This representation also handles singleton sampling sets. -/
theorem omitOne {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i∈s) (f : ι→ℝ) :
    (∏ j ∈ s.erase i, f j) = ∏ j ∈ s, if j=i then 1 else f j := by
  rw [←s.prod_erase_mul (fun j => if j=i then 1 else f j) hi]
  simp only [if_true,mul_one]
  exact prod_congr rfl (fun j hj => (if_neg (ne_of_mem_erase hj)).symm)

/-- Exact divided-difference cost of an ordered, selected design. The constant
channel has zero experimental price. -/
theorem jetPrice {r n : ℕ} (t σ : Fin n → ℝ) (k : ℝ) (I : Finset (Fin n))
    (e : Fin (2*r) ≃ I) :
    let g := fun j => ((e j : I) : Fin n)
    (∑ j, priceWeights (t ∘ g) (σ ∘ g) k j * |baseCoeff (exponents (t ∘ g)) j|) =
      subsetPrice r t σ k I := by
  classical
  intro g
  let ts := t ∘ g
  let A := exponents ts
  have gi : Function.Injective g := Subtype.val_injective.comp e.injective
  have transfer (f : Fin n→ℝ) : (∏ l, f (g l))=∏ i ∈ I, f i :=
    (Equiv.prod_comp e (fun i : I => f i)).trans (Finset.prod_coe_sort I f)
  have drow (j : Fin (2*r)) :
      |∏ v ∈ Finset.univ.erase j.succ, (A j.succ-A v)| =
      |t (g j)*∏ i ∈ I.erase (g j), (t (g j)-t i)| := by
    rw [Finset.abs_prod,omitOne Finset.univ j.succ (mem_univ _),Fin.prod_univ_succ]
    simp only [(Fin.succ_ne_zero j).symm, if_false, A, exponents, Fin.cons_succ,Fin.cons_zero,sub_zero,abs_neg,Fin.succ_inj]
    rw [abs_mul,Finset.abs_prod,omitOne I (g j) (e j).property]
    congr 1
    rw [←transfer]
    apply prod_congr rfl
    intro u _
    simp only [gi.eq_iff]
    split_ifs
    · rfl
    · change |-t (g j) - -t (g u)|=|t (g j)-t (g u)|
      rw [show -t (g j) - -t (g u)= -(t (g j)-t (g u)) by ring,abs_neg]
  rw [Fin.sum_univ_succ]
  simp only [priceWeights,Fin.cons_zero,Fin.cons_succ,zero_mul,zero_add]
  unfold subsetPrice
  rw [Finset.mul_sum]
  have transf (f : Fin n→ℝ) : (∑ l, f (g l))=∑ i ∈ I, f i :=
    (Equiv.sum_comp e (fun i : I => f i)).trans (Finset.sum_coe_sort I f)
  rw [←transf]
  apply sum_congr rfl
  intro i _
  change (σ (g i)/Real.exp (-k*t (g i)))*|baseCoeff A i.succ|=_
  rw [baseCoeff,Lagrange.nodalWeight_eq_eval_nodal_erase_inv,Lagrange.eval_nodal,abs_mul,abs_inv,drow]
  rw [abs_of_nonneg (show 0 ≤ ((2*r).factorial:ℝ) by positivity)]
  ring

/-- Uniform upper certificate on the actual measurement box. For each query
cluster the function is constructed from a design-minimizing set of channels.
The same function bounds every fully general compactified Borel law. -/
theorem uniformMeasuredCertificate {r n : ℕ} (hr : 0<r) (hn : 2*r≤n) (k : ℝ)
    (t σ : Fin n→ℝ) (ht : StrictMono t) (hp : ∀ j, 0<t j) :
    ∃ K δ : ℝ, 0<K ∧ 0<δ ∧ ∀ H : ℝ, 0<H → H≤δ →
      ∀ V : Finset ℝ, V.card=r → (∀ y∈V, |y|≤H) →
      ∃ Ψ : ℝ→ℝ, (∀ z, 0≤Ψ z) ∧ (∀ z, |z|≤H → z∉V → 0<Ψ z) ∧
      (∀ z, |z|≤H → let Q := (Lagrange.nodal V id).eval z
        |Ψ z-Q^2| ≤ Q^2*(K*H)) ∧
      ∀ x w : Fin r→ℝ, (∑ i,w i)=1 → ∀ z η : ℝ, 0≤η → ∀ μ : Measure ℝ,
      fits t σ k η x w μ → μ.real {Real.exp (-(k+z))}*Ψ z ≤
        (∑ i,w i*Ψ (x i))+η*(design r t σ k + K*H) := by
  classical
  obtain ⟨I,hi,price⟩ := designRealized hn t σ k
  let e : Fin (2*r) ≃ I := (Fintype.equivFinOfCardEq (by simpa using hi)).symm
  let g := fun j => ((e j : I) : Fin n)
  let A := exponents (t ∘ g)
  let b := priceWeights (t ∘ g) (σ ∘ g) k
  have gi : Function.Injective g := Subtype.val_injective.comp e.injective
  have ai : Function.Injective A := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro _; rfl
    · intro h; change (0:ℝ) = -t (g _) at h; exfalso; linarith [hp (g j)]
    · intro h; change -t (g _) = (0:ℝ) at h; exfalso; linarith [hp (g i)]
    · intro h
      change -t (g i) = -t (g j) at h
      exact congrArg Fin.succ (gi (ht.injective (neg_injective h)))
  obtain ⟨C,δ,hC,hδ,cert⟩ := uniform_global_dual (r:=r) hr A ai
  let B := ∑ i, |b i|
  let K := C*(1+B)
  have Bp : 0≤B := sum_nonneg (fun _ _ => abs_nonneg _)
  have hK : C≤K := by dsimp [K]; nlinarith [mul_nonneg hC.le Bp]
  refine ⟨K,δ,hC.trans_le hK,hδ,?_⟩
  intro H hH hd V vc vh
  obtain ⟨c,_,_,_,_,global,positive,close,cost⟩ := cert H hH hd V vc vh
  refine ⟨expJet A c 0,global,positive,?_,?_⟩
  · intro z zh
    refine (close z zh).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hH.le) (sq_nonneg _)
  · intro x w hw z η hη μ hf
    have bound := selectedUpper t σ g c k η z x w μ hf hp hw global
    have cp := (abs_le.mp (cost b)).2
    have exactcost : (∑ j, b j*|baseCoeff A j|)=design r t σ k := (jetPrice t σ k I e).trans price.symm
    rw [exactcost] at cp
    have bro : (∑ j, b j*|c j|) ≤ design r t σ k+K*H := by
      change (∑ j,b j*|c j|) - design r t σ k ≤ B*(C*H) at cp
      dsimp [K]
      nlinarith only [cp,mul_nonneg hC.le hH.le]
    exact bound.trans (add_le_add_left (mul_le_mul_of_nonneg_left bro hη) _)

/-- From a physical nodal polynomial and its moment valuation to a sharp
upper bound for all admissible measures. All constants precede the roots,
weights, separations and measurement widths. -/
theorem relativeUpperOnNodes {r n : ℕ} (hr : 0<r) (hn : 2*r≤n) (k : ℝ)
    (t σ : Fin n→ℝ) (ht : StrictMono t) (hp : ∀ j, 0<t j)
    (R M : ℝ) (hR : 1≤R) (hM : 1≤M) (hdesign : 0≤design r t σ k) :
    ∃ K δ : ℝ, 0<K ∧ 0<δ ∧ ∀ H : ℝ, 0<H → H≤δ →
      ∀ (V : Finset ℝ) (x w : Fin r → ℝ) (η z ω ρ gain : ℝ),
      V.card=r → (∀ v∈V, |v|≤R*H) → (∀ i, |x i|≤R*H) → |z|≤R*H →
      (∀ i, 0≤w i) → (∑ i,w i)=1 → 0≤η → 0≤ω →
      let P := Lagrange.nodal V id
      let D := (P.eval z)^2
      let U := ∑ i, w i*(P.eval (x i))^2
      0<D → ρ*D=U+η*gain → |gain-design r t σ k|≤M*H →
      η≤M*ω*D → ρ≤M*ω →
      ∀ μ, fits t σ k η x w μ → μ.real {Real.exp (-(k+z))} ≤ ρ+K*ω*H := by
  classical
  obtain ⟨C,d,hC,hd,cert⟩ := uniformMeasuredCertificate hr hn k t σ ht hp
  let B := max (C*R) M
  let W := 2*M
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hMp : 0<M := zero_lt_one.trans_le hM
  have hBp : 0<B := hMp.trans_le (le_max_right ..)
  have hWp : 0<W := by dsimp [W]; positivity
  refine ⟨8*W*B,min (d/R) ((1/2)/B),by positivity,lt_min (div_pos hd hRp) (div_pos (by norm_num) hBp),?_⟩
  intro H hH hcut V x w η z ω ρ gain vc vh xh zh hw hw1 hη hω P D U hD hbase herr heta hρ μ hf
  have rad : R*H≤d := by
    have h := (le_div_iff₀ hRp).mp (hcut.trans (min_le_left ..))
    linarith
  have half : B*H≤1/2 := by
    have h := (le_div_iff₀ hBp).mp (hcut.trans (min_le_right ..))
    linarith
  obtain ⟨Ψ,_,_,loc,allμ⟩ := cert (R*H) (mul_pos hRp hH) rad V vc vh
  have grow : C*(R*H)≤B*H := by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left ..) hH.le
  have below (y : ℝ) (hy : |y|≤R*H) := (abs_le.mp (loc y hy)).1
  have low : (1-B*H)*D≤Ψ z := by
    have h := below z zh
    change -((P.eval z)^2*(C*(R*H))) ≤ Ψ z-(P.eval z)^2 at h
    change (1-B*H)*(P.eval z)^2≤_
    nlinarith only [h,mul_le_mul_of_nonneg_left grow (sq_nonneg (P.eval z))]
  have refs : (∑ i,w i*Ψ (x i))≤(1+B*H)*U := by
    change _ ≤ (1+B*H)*(∑ i, w i*(P.eval (x i))^2)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have h := (abs_le.mp (loc (x i) (xh i))).2
    change Ψ (x i)-(P.eval (x i))^2 ≤ (P.eval (x i))^2*(C*(R*H)) at h
    have e : Ψ (x i)≤(1+B*H)*(P.eval (x i))^2 := by
      nlinarith only [h,mul_le_mul_of_nonneg_left grow (sq_nonneg (P.eval (x i)))]
    nlinarith only [mul_le_mul_of_nonneg_left e (hw i)]
  have up := allμ x w hw1 z η hη μ hf
  have hupp := up.trans (add_le_add_right refs _)
  have gainlo : design r t σ k-B*H≤gain := by
    have h := (abs_le.mp herr).1
    linarith only [h,mul_le_mul_of_nonneg_right (show M≤B from le_max_right ..) hH.le]
  have gain1 : -1≤gain := by linarith
  have hW : M≤W := by dsimp [W]; linarith
  have Wη : η≤W*ω*D := heta.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hω) hD.le)
  have Wρ : ρ≤W*ω := hρ.trans (mul_le_mul_of_nonneg_right hW hω)
  have WU : U≤W*ω*D := by
    dsimp only [W]
    nlinarith only [hbase,heta,mul_le_mul_of_nonneg_right hρ hD.le,
        mul_le_mul_of_nonneg_left gain1 hη]
  have out := sharpQuotient (A:=μ.real {Real.exp (-(k+z))}) (E:=Ψ z) (C:=design r t σ k)
    (measureReal_nonneg) hη hD hω hWp.le (mul_nonneg hBp.le hH.le) half hbase hupp low
    (add_le_add_left grow _) gainlo WU Wη Wρ
  nlinarith only [out]

theorem designPositive {r n : ℕ} (hr : 0<r) (hn : 2*r≤n) (k : ℝ)
    (t σ : Fin n→ℝ) (ht : StrictMono t) (hp : ∀ j, 0<t j) (hs : ∀ j,0<σ j) :
    0<design r t σ k := by
  obtain ⟨I,hi,price⟩ := designRealized hn t σ k
  rw [price,subsetPrice]
  apply mul_pos (by positivity)
  apply sum_pos
  · intro i _
    apply div_pos (hs i) (mul_pos (Real.exp_pos _) (abs_pos.mpr (mul_ne_zero (hp i).ne' ?_)))
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr (fun h => (ne_of_mem_erase hj) (ht.injective h).symm)
  · exact card_pos.mp (by omega)

end T2Bounds
#print axioms T2Bounds.designPositive
#print axioms T2Bounds.relativeUpperOnNodes
#print axioms T2Bounds.uniformMeasuredCertificate
#print axioms T2Bounds.omitOne
#print axioms T2Bounds.jetPrice
#print axioms T2Bounds.designRealized
#print axioms T2Bounds.synthesizedPay
#print axioms T2Bounds.selectedUpper
#print axioms T2Bounds.sharpQuotient
#print axioms T2Bounds.coordinateChange
#print axioms T2Bounds.compactSign
#print axioms T2Bounds.physicalUpper
