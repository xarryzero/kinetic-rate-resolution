import T2
import T3

open Finset Polynomial
open scoped BigOperators
noncomputable section
namespace T2Gram

def factors {r} (x : Fin r → ℝ) (s : Finset (Fin r)) : ℝ[X] :=
  ∏ i ∈ s, (X-C (x i) : ℝ[X])
def P {r} (x : Fin r → ℝ) := factors x univ
def R {r} (x : Fin r → ℝ) (i : Fin r) := factors x (univ.erase i)
def perturb {r : ℕ} (u : Fin (2*r+1) → ℝ) (p : ℝ[X]) :=
  ∑ j, u j * p.coeff j.val

/-- With centered physical roots in [-H,H], every strictly subleading
coefficient is O(H), uniformly even at collisions. -/
theorem lowerRootCoeff (ts : List ℝ) {H : ℝ} (hH : 0≤H) (h1 : H≤1)
    (hh : ∀ t ∈ ts, |t| ≤ H) (j : ℕ) (hj : j < ts.length) :
    |(T3.rootPoly ts).coeff j| ≤ (2:ℝ)^ts.length * H := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons t ts ih =>
    have ht := hh _ (List.mem_cons_self ..)
    have ht' (w : ℝ) (hw : w∈ts) := hh w (List.mem_cons_of_mem _ hw)
    have full (k : ℕ) := T3.rootCoeffBound ts (fun w hw => (ht' w hw).trans h1) k
    have hprod (k : ℕ) : |(T3.rootPoly ts).coeff k*t| ≤ (2:ℝ)^ts.length*H := by
      rw [abs_mul]
      exact mul_le_mul (full _) ht (abs_nonneg _) (by positivity)
    cases j with
    | zero =>
      simp only [T3.rootPoly,mul_sub,coeff_sub,coeff_mul_C,coeff_mul_X_zero,sub_zero,List.length_cons,pow_succ]
      nlinarith [hprod 0,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) ts.length) hH]
    | succ j =>
      have hj' : j < ts.length := Nat.lt_of_succ_lt_succ hj
      simp only [T3.rootPoly,mul_sub,coeff_sub,coeff_mul_C,coeff_mul_X,List.length_cons,pow_succ]
      exact (abs_sub _ _).trans (by nlinarith only [hprod (j+1),ih ht' j hj'])

theorem pairCoeff {r} (x : Fin r → ℝ) (s t : Finset (Fin r)) {H : ℝ}
    (hH : 0≤H) (h1 : H≤1) (hx : ∀ i, |x i| ≤ H) (j : ℕ) :
    |(factors x s * factors x t).coeff j| ≤ (2:ℝ)^(2*r) ∧
    (j<s.card+t.card → |(factors x s * factors x t).coeff j| ≤ (2:ℝ)^(2*r)*H) := by
  classical
  let L (q : Finset (Fin r)) := q.toList.map x
  have he : factors x s * factors x t = C ((-1:ℝ)^(s.card+t.card)) *
      T3.rootPoly (L s++L t) := by
    unfold factors
    rw [T3.monicFactorList s,T3.monicFactorList t,T3.rootPolyAppend,pow_add,map_mul,map_pow,map_pow]
    simp only [map_neg,map_one]
    ring
  have hL (q : Finset (Fin r)) : ∀ t ∈ L q, |t|≤H := by
    intro t h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact hx i
  have hts : ∀ t' ∈ L s++L t, |t'|≤H := fun t' h => (List.mem_append.mp h).elim (hL s _) (hL t _)
  have dl : (L s++L t).length = s.card+t.card := by simp [L]
  have hn : (L s++L t).length ≤ 2*r := by
    rw [dl]
    have hs := s.card_le_univ
    have ht := t.card_le_univ
    simp at hs ht
    omega
  rw [he,coeff_C_mul,abs_mul,abs_pow]
  simp only [abs_neg,abs_one,one_pow,one_mul]
  have hh : (2:ℝ)^(L s++L t).length ≤ 2^(2*r) := pow_le_pow_right₀ (by norm_num) hn
  exact ⟨(T3.rootCoeffBound _ (fun t' h => (hts t' h).trans h1) _).trans hh,
    fun hd => (lowerRootCoeff _ hH h1 hts _ (hd.trans_eq dl.symm)).trans (mul_le_mul_of_nonneg_right hh hH)⟩

theorem pairPerturb {r} (x : Fin r → ℝ) (s t : Finset (Fin r)) (u : Fin (2*r+1) → ℝ)
    {H B : ℝ} (hH : 0≤H) (h1 : H≤1) (hx : ∀ i, |x i| ≤ H) (hu : ∀ j, |u j| ≤ B) :
    |perturb u (factors x s*factors x t)| ≤ ((2*r+1:ℕ):ℝ)*(B*2^(2*r)) := by
  apply T3.rowSumBound
  intro j
  rw [abs_mul]
  exact mul_le_mul (hu j) (pairCoeff x s t hH h1 hx j.val).1 (abs_nonneg _) ((abs_nonneg _).trans (hu j))

theorem topPerturb {r} (x : Fin r → ℝ) (u : Fin (2*r+1) → ℝ) {H B : ℝ}
    (hH : 0≤H) (h1 : H≤1) (hx : ∀ i, |x i| ≤ H) (hu : ∀ j, |u j| ≤ B) :
    |perturb u (P x ^2)-u (Fin.last (2*r))| ≤ (2*r:ℕ)*(B*2^(2*r))*H := by
  have hm : (P x).Monic := by
    unfold P factors
    exact monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd : (P x).natDegree = r := by simp [P, factors]
  have ht := (hm.pow 2).coeff_natDegree
  simp only [natDegree_pow,hd] at ht
  unfold perturb
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last,ht,mul_one,add_sub_cancel_right]
  apply LE.le.trans_eq _ (by ring : ((2*r:ℕ):ℝ)*(B*((2:ℝ)^(2*r)*H)) =
      ((2*r:ℕ):ℝ)*(B*2^(2*r))*H)
  apply T3.rowSumBound
  intro j
  rw [abs_mul]
  apply mul_le_mul (hu _) _ (abs_nonneg _) ((abs_nonneg _).trans (hu j.castSucc))
  rw [pow_two]
  exact (pairCoeff x univ univ hH h1 hx j.val).2 (by simp; have := j.isLt; omega)

def signedD {r} (x w : Fin r → ℝ) (z : ℝ) := T2.annihilator x z * Real.sqrt (T2.massScale x w z)
def scale {r} (x w : Fin r → ℝ) (z : ℝ) (i : Fin r) :=
  signedD x w z/(Real.sqrt (w i)*T2.slope x i)

theorem scaleBound {r} (hr : 0<r) (x w : Fin r → ℝ) (z H : ℝ) (hx : Function.Injective x)
    (hz : ∀ i, z ≠ x i) (hw : ∀ i, 0<w i) (hX : ∀ i, |x i|≤H) (hZ : |z|≤H) :
    (signedD x w z)^2=T2.gapScale x w z ∧ ∀ i, |scale x w z i|≤2*H := by
  have hm : 0 ≤ T2.massScale x w z := by
    unfold T2.massScale
    exact inv_nonneg.mpr (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le)
  have hg : (signedD x w z)^2=T2.gapScale x w z := by simp [signedD,T2.gapScale,mul_pow,Real.sq_sqrt hm]
  refine ⟨hg,?_⟩
  intro i
  have hc := T2.coupling_square_le hr hx hz hw i
  have hsq : (scale x w z i)^2 ≤ (z-x i)^2 := by
    simpa [scale,div_pow,mul_pow,Real.sq_sqrt (hw i).le,hg] using hc
  have hab : |scale x w z i|≤|z-x i| := (sq_le_sq).mp hsq
  exact hab.trans ((abs_sub ..).trans (by linarith only [hZ,hX i]))

/-- B and k are the normalized upper and cross block perturbations. Direct raw
coefficient estimates with arbitrary Taylor moments u are uniform in every
reference gap and in all weights. -/
theorem normalizedBlockEstimates {r} (hr : 0<r) (x w : Fin r → ℝ) (z H γ : ℝ)
    (u : Fin (2*r+1)→ℝ) {B : ℝ} (hH : 0≤H) (h1 : H≤1) (hu : ∀ j, |u j|≤B)
    (hx : Function.Injective x) (hz : ∀ i, z≠x i) (hw : ∀ i, 0<w i)
    (hX : ∀ i, |x i|≤H) (hZ : |z|≤H) :
    let N := ((2*r+1:ℕ):ℝ)*(B*2^(2*r))
    (∀ i j, |γ * scale x w z i * scale x w z j * perturb u (R x i * R x j)| ≤ |γ| * 4*N*H^2) ∧
    (∀ i, |γ * scale x w z i * perturb u (R x i * P x)| ≤ |γ| * 2*N*H) ∧
    |γ * perturb u (P x ^2) - γ * u (Fin.last (2*r))| ≤ |γ| * (((2*r:ℕ):ℝ)*(B*2^(2*r)))*H := by
  dsimp only
  obtain ⟨_,hcap⟩ := scaleBound hr x w z H hx hz hw hX hZ
  let N := ((2*r+1:ℕ):ℝ)*(B*2^(2*r))
  have hb (s t : Finset (Fin r)) : |perturb u (factors x s*factors x t)|≤N := pairPerturb x s t u hH h1 hX hu
  have hNN : 0≤N := (abs_nonneg _).trans (hb univ univ)
  constructor
  · intro i j
    simp only [abs_mul]
    have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hcap i) (abs_nonneg γ)) (hcap j)
      (abs_nonneg _) (by positivity)) (hb (univ.erase i) (univ.erase j)) (abs_nonneg _) (by positivity)
    convert h using 1
    ring
  constructor
  · intro i
    simp only [abs_mul]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (hcap i) (abs_nonneg γ)) (hb (univ.erase i) univ)
      (abs_nonneg _) (by positivity)
    convert h using 1
    ring
  · rw [←mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left (topPerturb x u hH h1 hX hu) (abs_nonneg γ)).trans_eq (by ring)

theorem perturbationRootLocation {r : ℕ} (x : Fin r → ℝ) (hr : 0 < r)
    (a : Fin r → ℝ) (y : ℝ)
    (hroot : (P x).eval y + ∑ i, a i * (R x i).eval y = 0) :
    ∃ i, |y - x i| ≤ ∑ j, |a j| := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  obtain ⟨i, _, hmin⟩ := exists_min_image univ (fun j : Fin r => |y - x j|)
    ⟨i₀, mem_univ _⟩
  refine ⟨i, ?_⟩
  by_cases hit : ∃ j, y = x j
  · obtain ⟨j, hj⟩ := hit
    have hm := hmin j (mem_univ _)
    rw [← hj, sub_self, abs_zero] at hm
    exact hm.trans (sum_nonneg fun j _ => abs_nonneg (a j))
  have off (j : Fin r) : y - x j ≠ 0 :=
    sub_ne_zero.mpr (fun h => hit ⟨j,h⟩)
  have hp : (P x).eval y ≠ 0 := by
    simpa [P,factors,Polynomial.eval_prod] using prod_ne_zero_iff.mpr (fun j _ => off j)
  have hid (j : Fin r) : (y-x j) * (R x j).eval y = (P x).eval y := by
    simpa [P,R,factors,Polynomial.eval_prod] using
      univ.mul_prod_erase (fun j : Fin r => y-x j) (mem_univ j)
  have hb (j : Fin r) : |y-x i| * |(R x j).eval y| ≤ |(P x).eval y| := by
    rw [← hid j, abs_mul]
    exact mul_le_mul_of_nonneg_right (hmin j (mem_univ _)) (abs_nonneg _)
  have ha : |(P x).eval y| ≤ ∑ j, |a j * (R x j).eval y| := by
    have he : (P x).eval y = -(∑ j, a j * (R x j).eval y) := by linarith
    rw [he, abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hbound : |y-x i| * |(P x).eval y| ≤ (∑ j, |a j|) * |(P x).eval y| := by
    calc _ ≤ |y-x i| * (∑ j, |a j * (R x j).eval y|) :=
           mul_le_mul_of_nonneg_left ha (abs_nonneg _)
         _ ≤ _ := by
           rw [mul_sum, sum_mul]
           apply sum_le_sum
           intro j _
           rw [abs_mul, mul_left_comm]
           exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
  exact le_of_mul_le_mul_right hbound (abs_pos.mpr hp)

/-- A monic normalized minimizer with O(H) lower-coordinate perturbations has
all real roots in a single O(H) physical interval, including arbitrarily close
nodes and independent reference weights. -/
theorem physicalRootRadius {r} (x : Fin r → ℝ) (hr : 0<r) (a : Fin r → ℝ)
    (H A : ℝ) (hx : ∀ i, |x i|≤H) (ha : ∀ i, |a i|≤A*H) (y : ℝ)
    (hy : (P x).eval y + ∑ i, a i*(R x i).eval y = 0) :
    |y| ≤ (1+(r:ℝ)*A)*H := by
  obtain ⟨i,hi⟩ := perturbationRootLocation x hr a y hy
  have hs : (∑ i, |a i|) ≤ (r:ℝ)*(A*H) := by simpa using sum_le_sum (s:=univ) (fun j _ => ha j)
  have hd : |y| ≤ |y-x i|+|x i| := by
    simpa only [sub_add_cancel] using abs_add_le (y-x i) (x i)
  nlinarith only [hi,hs,hd,hx i]

/-- Linear functional whose polynomial moments are the perturbed Taylor
moments. Its degree-zero perturbation is normalized to zero. -/
def functional {r} (x w : Fin r → ℝ) (u : Fin (2*r+1) → ℝ) (η : ℝ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∑ i, w i*p.eval (x i) + η*perturb u p
  map_add' p q := by
    simp only [perturb,eval_add,coeff_add,mul_add,sum_add_distrib]
    ring
  map_smul' a p := by
    simp only [perturb,smul_eq_C_mul,eval_mul,eval_C,coeff_C_mul,RingHom.id_apply,smul_eq_mul]
    simp only [mul_add,mul_sum]
    simp only [mul_comm,mul_assoc,mul_left_comm]

theorem rawMoments {r} (x w : Fin r → ℝ) (u : Fin (2*r+1) → ℝ) (η : ℝ)
    (j : Fin (2*r+1)) : functional x w u η (X^j.val) = ∑ i, w i*x i^j.val + η*u j := by
  change (∑ i, w i*(X^j.val : ℝ[X]).eval (x i)) + η*(∑ k : Fin (2*r+1), u k * (X^j.val : ℝ[X]).coeff k.val) = _
  simp only [eval_pow,eval_X,coeff_X_pow,Fin.val_inj, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]

def basisLower {r} (x w : Fin r → ℝ) (i : Fin r) :=
  C (1/(Real.sqrt (w i)*T2.slope x i)) * R x i
def basisLast {r} (x w : Fin r → ℝ) (z : ℝ) := C (signedD x w z)⁻¹ * P x

theorem factorSeparation {r} (x : Fin r → ℝ) (i : Fin r) (y : ℝ) :
    (y-x i)*(R x i).eval y = (P x).eval y := by
  simpa [P,R,factors,Polynomial.eval_prod] using
    univ.mul_prod_erase (fun j : Fin r => y-x j) (mem_univ i)

theorem referenceBasis {r} (x w : Fin r → ℝ) (z : ℝ) (hx : Function.Injective x)
    (_hw : ∀ i, 0<w i) (i j : Fin r) :
    (basisLower x w i).eval (x j) = (if i=j then 1/Real.sqrt (w i) else 0) ∧
    (basisLast x w z).eval (x j)=0 := by
  classical
  have hp0 : (P x).eval (x j)=0 := by rw [←factorSeparation x j]; simp
  constructor
  · by_cases h : i=j
    · subst j
      have hs : (R x i).eval (x i)=T2.slope x i := by simp [R,factors,T2.slope,Polynomial.eval_prod]
      simp [basisLower,hs,T2.slope_ne_zero hx i,mul_comm,mul_left_comm,mul_assoc]
    · have hh : (R x i).eval (x j)=0 := by
        simp only [R,factors,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
        exact prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩) (sub_self _)
      simp [basisLower,h,hh]
  · simp [basisLast,hp0]

theorem perturbScale {r} (u : Fin (2*r+1)→ℝ) (a : ℝ) (p : ℝ[X]) :
    perturb u (C a*p) = a*perturb u p := by
  unfold perturb
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul]; ring

theorem perturbTwoScales {r} (u : Fin (2*r+1)→ℝ) (a b : ℝ) (p q : ℝ[X]) :
    perturb u ((C a*p)*(C b*q)) = a*b*perturb u (p*q) := by
  rw [←perturbScale, map_mul]
  congr 1
  ring

def v {r} (x w : Fin r → ℝ) (z : ℝ) (i : Fin r) :=
  T2.cardinalAt x z i*Real.sqrt (T2.massScale x w z)/Real.sqrt (w i)

theorem evalBasis {r} (hr : 0<r) (x w : Fin r → ℝ) (z : ℝ)
    (hx : Function.Injective x) (hz : ∀ i, z≠x i) (hw : ∀ i, 0<w i) :
    let g := Real.sqrt (T2.massScale x w z)
    0<g ∧ (∀ i, g*(basisLower x w i).eval z=v x w z i) ∧
    g*(basisLast x w z).eval z=1 ∧ (∑ i, (v x w z i)^2)=1 := by
  have hgap := T2.harmonic_positive hr hx hz hw
  have hm : 0 < T2.massScale x w z := by
    by_contra! h
    exact (not_le_of_gt hgap) (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h)
  have hD := T2.annihilator_ne_zero hz
  have he : (P x).eval z=T2.annihilator x z := by simp [P,factors,Polynomial.eval_prod,T2.annihilator]
  refine ⟨Real.sqrt_pos.mpr hm,?_,?_,?_⟩
  · intro i
    have hi : z-x i ≠ 0 := sub_ne_zero.mpr (hz i)
    unfold v T2.cardinalAt basisLower
    rw [←he,←factorSeparation x i]
    simp only [eval_mul,eval_C]
    field_simp [hi,T2.slope_ne_zero hx i,(Real.sqrt_pos.mpr (hw i)).ne']
    ring
  · simp [basisLast,he,signedD,(Real.sqrt_pos.mpr hm).ne',hD,mul_assoc,mul_left_comm,mul_comm]
  · have hS : (∑ i, (T2.cardinalAt x z i)^2 / w i) ≠ 0 := by
      intro h
      simp [T2.massScale,h] at hm
    simp only [v,div_pow,mul_pow,Real.sq_sqrt hm.le,Real.sq_sqrt (hw _).le]
    calc _ = (∑ i, (T2.cardinalAt x z i)^2 / w i)*T2.massScale x w z := by
               rw [sum_mul]
               exact sum_congr rfl (fun i _ => by ring)
         _ = 1 := by simp [T2.massScale,hS]

theorem normGramEntries {r} (hr : 0<r) (x w : Fin r → ℝ) (u : Fin (2*r+1)→ℝ) (z η : ℝ)
    (hx : Function.Injective x) (hz : ∀ i, z≠x i) (hw : ∀ i, 0<w i) :
    let L := functional x w u η
    let γ := η/T2.gapScale x w z
    (∀ i j, L (basisLower x w i * basisLower x w j) =
      (if i=j then 1 else 0) + γ*scale x w z i*scale x w z j*perturb u (R x i*R x j)) ∧
    (∀ i, L (basisLower x w i*basisLast x w z) = γ*scale x w z i*perturb u (R x i*P x)) ∧
    L (basisLast x w z ^ 2) = γ*perturb u (P x^2) := by
  classical
  dsimp only
  have hm := (evalBasis hr x w z hx hz hw).1
  have hD : signedD x w z ≠ 0 := mul_ne_zero (T2.annihilator_ne_zero hz) hm.ne'
  have hd2 : (signedD x w z)^2=T2.gapScale x w z := by
    have hh : 0≤T2.massScale x w z := (Real.sqrt_pos.mp hm).le
    simp [signedD,T2.gapScale,mul_pow,Real.sq_sqrt hh]
  have happ (p : ℝ[X]) : functional x w u η p = (∑ k, w k*p.eval (x k)) + η*perturb u p := rfl
  have hzero (j) := (referenceBasis x w z hx hw j j).2
  have hlow (i j) := (referenceBasis x w z hx hw i j).1
  constructor
  · intro i j
    rw [happ]
    simp only [eval_mul,hlow]
    have hδ : (∑ k, w k*((if i=k then 1/√(w i) else 0)*(if j=k then 1/√(w j) else 0))) =
        if i=j then 1 else 0 := by
      rw [sum_eq_single i]
      · by_cases h : i=j
        · subst j
          simp only [if_true]
          field_simp [(Real.sqrt_pos.mpr (hw i)).ne']
          nlinarith only [Real.sq_sqrt (hw i).le]
        · simp [h,Ne.symm h]
      · intro k _ h
        simp [Ne.symm h]
      · simp
    rw [hδ]
    congr 1
    unfold basisLower scale
    rw [perturbTwoScales,←hd2]
    field_simp [hD,(Real.sqrt_pos.mpr (hw i)).ne',(Real.sqrt_pos.mpr (hw j)).ne',T2.slope_ne_zero hx i,T2.slope_ne_zero hx j]
    ring
  constructor
  · intro i
    rw [happ]
    simp only [eval_mul,hzero,mul_zero,sum_const_zero,zero_add]
    unfold basisLower basisLast scale
    rw [perturbTwoScales,←hd2]
    field_simp [hD,(Real.sqrt_pos.mpr (hw i)).ne',T2.slope_ne_zero hx i]
    ring
  · rw [happ]
    simp only [eval_pow,hzero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sum_const_zero,zero_add]
    unfold basisLast
    rw [pow_two (C _ * _),perturbTwoScales,←pow_two (P x),←hd2]
    ring

def diagWeight {r : ℕ} (α : ℝ) : Fin (r+1) → ℝ := Fin.cases α (fun _ => 1)
def evalVector {r : ℕ} (v : Fin r → ℝ) : Fin (r+1) → ℝ := Fin.cases 1 v
def baseVector {r : ℕ} (α : ℝ) (v : Fin r → ℝ) : Fin (r+1) → ℝ := Fin.cases α⁻¹ v

theorem solveDiagonal {r : ℕ} (A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ)
    (v : Fin r → ℝ) {α lo hi E : ℝ} (hl : 0<lo) (hα : lo≤α) (_hhi : α≤hi)
    (hv : ∑ i, v i^2=1) (hE : 0≤E)
    (hmat : ∀ i j, |Matrix.diagonal (diagWeight (r:=r) α) i j-A i j|≤E)
    (hsmall : (max 1 lo⁻¹)*((r+1:ℕ):ℝ)*E ≤ 1/2) :
    ∃ b : Fin (r+1) → ℝ, A.mulVec b = evalVector v ∧
      ‖b-baseVector α v‖ ≤ (2*(max 1 lo⁻¹)^2*((r+1:ℕ):ℝ))*E := by
  classical
  let D : Matrix (Fin (r+1)) (Fin (r+1)) ℝ := Matrix.diagonal (diagWeight α)
  let L := max (1:ℝ) lo⁻¹
  have hL : 0≤L := zero_le_one.trans (le_max_left ..)
  have hL1 : 1 ≤ L := le_max_left .. 
  have ha := hl.trans_le hα
  have invα : α⁻¹ ≤ L := (inv_anti₀ hl hα).trans (le_max_right ..)
  have val (i : Fin r) : |v i|≤1 := by
    have hsq : (v i)^2 ≤ ∑ j, (v j)^2 := single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)
    rw [hv] at hsq
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have base (x : Fin (r+1) → ℝ) : ‖x‖ ≤ L*‖D.mulVec x‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hL (norm_nonneg _))).mpr
    intro i
    rw [Real.norm_eq_abs]
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : |α*x 0| ≤ ‖D.mulVec x‖ := by
        simpa [diagWeight] using (show |diagWeight (r:=r) α 0*x 0| ≤ ‖D.mulVec x‖ from
          by simpa [D,Matrix.mulVec_diagonal,Real.norm_eq_abs,abs_mul] using norm_le_pi_norm (D.mulVec x) 0)
      rw [abs_mul,abs_of_pos ha] at h0
      calc _ = α⁻¹*(α*|x 0|) := by field_simp
           _ ≤ _ := mul_le_mul invα h0 (mul_nonneg ha.le (abs_nonneg _)) hL
    · have hh : |x j.succ| ≤ ‖D.mulVec x‖ := by
        simpa [D,Matrix.mulVec_diagonal,diagWeight,Real.norm_eq_abs] using norm_le_pi_norm (D.mulVec x) j.succ
      exact hh.trans (le_mul_of_one_le_left (norm_nonneg _) hL1)
  have norm0 : ‖baseVector α v‖ ≤ L := by
    apply (pi_norm_le_iff_of_nonneg hL).mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [baseVector,Real.norm_eq_abs,abs_of_pos ha] using invα
    · simpa [baseVector,Real.norm_eq_abs] using (val j).trans hL1
  have hv0 : D.mulVec (baseVector α v) = evalVector v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [D,Matrix.mulVec_diagonal,diagWeight,baseVector,evalVector,ha.ne']
    · simp [D,Matrix.mulVec_diagonal,diagWeight,baseVector,evalVector]
  obtain ⟨b,hb,hh,_⟩ := T2.solve_nearby D.mulVecLin A.mulVecLin
    hL (by simpa [L,mul_assoc] using hsmall) base
    (fun x => T2.matrix_perturb D A hE hmat x) (baseVector α v)
  refine ⟨b,hb.trans hv0,hh.trans ?_⟩
  calc _ ≤ 2*L*(((r+1:ℕ):ℝ)*E)*L := mul_le_mul_of_nonneg_left norm0 (by positivity)
       _ = _ := by dsimp [L]; ring

def basis {r} (x w : Fin r → ℝ) (z : ℝ) : Fin (r+1) → ℝ[X] := Fin.cases (basisLast x w z) (basisLower x w)
def G {r} (x w : Fin r → ℝ) (z : ℝ) (u : Fin (2*r+1)→ℝ) (η : ℝ) :
    Matrix (Fin (r+1)) (Fin (r+1)) ℝ := fun i j => functional x w u η (basis x w z i*basis x w z j)

theorem measuredEntries {r} (hr : 0<r) (x w : Fin r → ℝ) (u : Fin (2*r+1)→ℝ) (z η H : ℝ)
    {B Γ : ℝ} (hH : 0≤H) (h1 : H≤1) (hu : ∀ j, |u j|≤B)
    (hx : Function.Injective x) (hz : ∀ i, z≠x i) (hw : ∀ i, 0<w i)
    (hX : ∀ i, |x i|≤H) (hZ : |z|≤H)
    (hγ : |η/T2.gapScale x w z|≤Γ) :
    let α := η/T2.gapScale x w z*u (Fin.last (2*r))
    let C := 4*Γ*((2*r+1:ℕ):ℝ)*(B*2^(2*r))
    ∀ i j, |Matrix.diagonal (diagWeight (r:=r) α) i j - G x w z u η i j| ≤ C*H := by
  classical
  dsimp only
  let γ := η/T2.gapScale x w z
  let N : ℝ := ((2*r+1:ℕ):ℝ)*(B*2^(2*r))
  have hB : 0≤B := (abs_nonneg _).trans (hu 0)
  have hN : 0≤N := by dsimp [N]; positivity
  have hΓ : 0≤Γ := (abs_nonneg _).trans hγ
  obtain ⟨eB,ek,et⟩ := normalizedBlockEstimates hr x w z H γ u hH h1 hu hx hz hw hX hZ
  obtain ⟨B0,k0,t0⟩ := normGramEntries hr x w u z η hx hz hw
  change |γ|≤Γ at hγ
  have hb (i j : Fin r) : |γ*scale x w z i*scale x w z j*perturb u (R x i*R x j)| ≤ 4*Γ*N*H := by
    apply (eB i j).trans
    change |γ| * 4*N*H^2 ≤ _
    have hw1 := mul_le_mul hγ (show H^2≤H by nlinarith) (sq_nonneg _) hΓ
    have hw2 := mul_le_mul_of_nonneg_left hw1 (by positivity : 0≤4*N)
    nlinarith only [hw2]
  have hk (i : Fin r) : |γ*scale x w z i*perturb u (R x i*P x)| ≤ 4*Γ*N*H := by
    apply (ek i).trans
    change |γ| * 2*N*H ≤ _
    have hh := mul_le_mul_of_nonneg_right hγ (by positivity : 0≤2*N*H)
    nlinarith only [hh,mul_nonneg (mul_nonneg hΓ hN) hH]
  have htop : |γ*perturb u (P x^2)-γ*u (Fin.last (2*r))| ≤ 4*Γ*N*H := by
    apply et.trans
    have hN' : ((2*r:ℕ):ℝ)*(B*2^(2*r)) ≤ N := by dsimp [N]; push_cast; nlinarith [mul_nonneg hB (pow_nonneg (by norm_num : (0:ℝ)≤2) (2*r))]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul hγ hN' (by positivity) hΓ) hH
    nlinarith only [hh,mul_nonneg (mul_nonneg hΓ hN) hH]
  have cs : 4*Γ*N = 4*Γ*((2*r+1:ℕ):ℝ)*(B*2^(2*r)) := by dsimp [N]; ring
  intro i j
  rw [←cs]
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [G,basis,diagWeight,←pow_two,t0,γ,abs_sub_comm] using htop
    · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _).symm]
      simpa [G,basis,abs_neg,mul_comm (basisLast x w z),k0,γ] using hk j
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero _)]
      simpa [G,basis,k0,γ] using hk i
    · change |Matrix.diagonal _ i.succ j.succ-functional x w u η (basisLower x w i*basisLower x w j)| ≤ _
      rw [B0,Matrix.diagonal_apply]
      simp [diagWeight,γ] at *
      exact hb i j

theorem diagonalCoercivity {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) {e l : ℝ}
    (_hl : 0 < l) (hd : ∀ i, l≤d i) (he : 0≤e) (herr : ∀ i j, |Matrix.diagonal d i j-A i j|≤e)
    (hsmall : (m:ℝ)^2*e < l) (x : Fin m → ℝ) (hx : x ≠ 0) :
    0 < dotProduct x (A.mulVec x) := by
  classical
  let R := T3.blockSize x 0
  obtain ⟨hsq,_,hbound⟩ := T3.blockSizeBounds x 0
  have hR : 0<R := by
    have hh : 0≤R := Real.sqrt_nonneg _
    by_contra! hn
    have he0 := le_antisymm hn hh
    exact hx (funext (fun i => abs_nonpos_iff.mp ((hbound i).trans_eq he0)))
  have hdiag : l*R^2 ≤ dotProduct x ((Matrix.diagonal d).mulVec x) := by
    change l*(T3.blockSize x 0)^2 ≤ _
    rw [hsq]
    simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero,dotProduct,Matrix.mulVec_diagonal,mul_sum]
    apply sum_le_sum
    intro i _
    calc _ ≤ d i*(x i)^2 := mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)
         _ = _ := by ring
  have hdiff :
      dotProduct x ((Matrix.diagonal d).mulVec x) - dotProduct x (A.mulVec x) =
        ∑ i, ∑ j, x i*((Matrix.diagonal d i j-A i j)*x j) := by
    simp only [dotProduct,Matrix.mulVec,sub_mul,mul_sub,sum_sub_distrib,mul_sum]
  have hquad : |dotProduct x ((Matrix.diagonal d).mulVec x) - dotProduct x (A.mulVec x)| ≤ m^2*e*R^2 := by
    rw [hdiff]
    apply LE.le.trans_eq _ (by ring : (m:ℝ)*(m*(R*(e*R))) = m^2*e*R^2)
    apply T3.rowSumBound
    intro i
    apply T3.rowSumBound
    intro j
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hbound i) (mul_le_mul (herr i j) (hbound j) (abs_nonneg _) he)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hR.le
  have hstrict := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hR)
  linarith only [hdiag,(abs_le.mp hquad).2,hstrict]

theorem profileOfSolution {r} (v : Fin r → ℝ) (b : Fin (r+1)→ℝ) {lo hi α D H : ℝ}
    (hl : 0<lo) (hal : lo≤α) (hau : α≤hi) (hv : ∑ i, v i^2=1)
    (h : ‖b-baseVector α v‖≤D*H) (hD1 : D*H≤1) (hDa : D*H≤1/(2*hi))
    (hDz : ((r+1:ℕ):ℝ)*(D*H)≤1/2) :
    1/(2*hi)≤b 0 ∧ (∀ i, |b i|≤max 1 lo⁻¹+1) ∧
    1/2≤dotProduct (evalVector v) b ∧
    |(dotProduct (evalVector v) b)⁻¹ - T2.profile α| ≤ 2*((r+1:ℕ):ℝ)*D*H := by
  have ha := hl.trans_le hal
  have hi' := ha.trans_le hau
  have kval (i : Fin (r+1)) : |b i-baseVector α v i|≤D*H :=
    (show |b i-baseVector α v i| ≤ ‖b-baseVector α v‖ from by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (b-baseVector α v) i).trans h
  have vsmall (j : Fin r) : |v j|≤1 := by
    have hsq : (v j)^2 ≤ ∑ i, (v i)^2 := single_le_sum (fun i _ => sq_nonneg (v i)) (mem_univ j)
    rw [hv] at hsq
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have eBound (i : Fin (r+1)) : |evalVector v i|≤1 :=
    Fin.cases (by simp [evalVector]) (fun j => by simpa [evalVector] using vsmall j) i
  have baseBound (i : Fin (r+1)) : |baseVector α v i|≤max 1 lo⁻¹ := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [baseVector,abs_of_pos ha,abs_of_pos (inv_pos.mpr ha)] using (inv_anti₀ hl hal).trans (le_max_right (1:ℝ) lo⁻¹)
    · simpa [baseVector] using (vsmall j).trans (le_max_left (1:ℝ) lo⁻¹)
  let t := 1+α⁻¹
  let z := dotProduct (evalVector v) b
  have ht : 1≤t := le_add_of_nonneg_right (inv_nonneg.mpr ha.le)
  have he : dotProduct (evalVector v) (baseVector α v)=t := by
    rw [dotProduct,Fin.sum_univ_succ]
    simpa [evalVector,baseVector,pow_two,t,add_comm] using congrArg (fun a : ℝ => α⁻¹+a) hv
  have hdiff : |z-t| ≤ ((r+1:ℕ):ℝ)*(D*H) := by
    rw [←he]
    change |dotProduct (evalVector v) b - dotProduct (evalVector v) (baseVector α v)|≤_
    rw [←dotProduct_sub]
    apply T3.rowSumBound
    intro i
    rw [abs_mul]
    simpa using mul_le_mul (eBound i) (kval i) (abs_nonneg _) zero_le_one
  have hhalf : -(1/2:ℝ)≤z-t := (abs_le.mp (hdiff.trans hDz)).1
  have hz : 1/2≤z := by
    calc (1/2:ℝ) = -(1/2:ℝ)+1 := by norm_num
         _ ≤ -(1/2:ℝ)+t := add_le_add_left ht _
         _ ≤ z := (le_sub_iff_add_le).mp hhalf
  refine ⟨?_,?_,hz,?_⟩
  · have h0 := (abs_le.mp ((kval 0).trans hDa)).1
    have hinv := inv_anti₀ ha hau
    simp only [baseVector,Fin.cases_zero] at h0
    have her : 1/(2*hi)=hi⁻¹/2 := by ring
    rw [her] at h0 ⊢
    linarith
  · intro i
    have hh := (abs_add_le (b i-baseVector α v i) (baseVector α v i)).trans
      (add_le_add ((kval i).trans hD1) (baseBound i))
    simpa only [sub_add_cancel,add_comm (1:ℝ)] using hh
  · change |z⁻¹ - T2.profile α| ≤ _
    have pt : T2.profile α = t⁻¹ := by
      dsimp [T2.profile,t]
      field_simp [ha.ne']
      ring
    have hzp : 0<z := by linarith
    have htp : 0<t := by linarith
    have iden : z⁻¹-t⁻¹ = (t-z)/(z*t) := by field_simp
    rw [pt,iden,abs_div,abs_of_pos (mul_pos hzp htp),div_le_iff₀ (mul_pos hzp htp),abs_sub_comm]
    have hcoef : 0≤((r+1:ℕ):ℝ)*(D*H) := (abs_nonneg _).trans hdiff
    have hprod : 1/2 ≤ z*t := by simpa using mul_le_mul hz ht (by norm_num : (0:ℝ)≤1) hzp.le
    apply hdiff.trans
    calc _ = (2*((r+1:ℕ):ℝ)*D*H)*(1/2:ℝ) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hprod (by nlinarith only [hcoef] : 0≤2*((r+1:ℕ):ℝ)*D*H)

theorem radiusFor {C t : ℝ} (hC : 0≤C) (ht : 0<t) :
    ∃ h : ℝ, 0<h ∧ ∀ H, 0≤H → H≤h → C*H≤t := by
  have hp : 0<C+1 := by linarith
  refine ⟨t/(C+1),div_pos ht hp,?_⟩
  intro H hH hh
  have h := (le_div_iff₀ hp).mp hh
  linarith

/-- Uniform solution, strictly positive Gram form, nonvanishing leading
coefficient and the first-order error for the physical cluster Taylor matrix.
All constants precede the collapsing configuration and the Taylor vector. -/
theorem uniformMeasuredSolution (r : ℕ) (hr : 0<r) (B Γ lo hi : ℝ)
    (hB : 0≤B) (hg : 0≤Γ) (hl : 0<lo) (hhi : lo≤hi) :
    ∃ K H₀ : ℝ, 0<K ∧ 0<H₀ ∧ ∀ (x w : Fin r → ℝ) (z η H : ℝ)
      (u : Fin (2*r+1)→ℝ), 0≤H → H≤H₀ → (∀ i, |x i|≤H) → |z|≤H →
      Function.Injective x → (∀ i, z≠x i) → (∀ i, 0<w i) → (∀ j, |u j|≤B) →
      let γ := η/T2.gapScale x w z
      let α := γ * u (Fin.last (2*r))
      |γ|≤Γ → lo≤α → α≤hi →
      let e := evalVector (v x w z)
      ∃ b : Fin (r+1)→ℝ, (G x w z u η).mulVec b=e ∧
        1/(2*hi)≤b 0 ∧ (∀ i, |b i|≤K) ∧ 1/2≤dotProduct e b ∧
        |(dotProduct e b)⁻¹-T2.profile α|≤K*H ∧
        (∀ q : Fin (r+1)→ℝ, q≠0 → 0<dotProduct q ((G x w z u η).mulVec q)) := by
  let m : ℝ := (r+1:ℕ)
  let L := max (1:ℝ) lo⁻¹
  let C := 4*Γ*((2*r+1:ℕ):ℝ)*(B*2^(2*r))
  let D := 2*L^2*m*C
  let f := min (1:ℝ) lo
  have hm : 0<m := by dsimp [m]; positivity
  have hL : 0≤L := zero_le_one.trans (le_max_left ..)
  have hC : 0≤C := by dsimp [C]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hf : 0<f := lt_min zero_lt_one hl
  have hi' := hl.trans_le hhi
  obtain ⟨a,ha,ha'⟩ := radiusFor (C:=L*m*C) (by positivity) (by norm_num : (0:ℝ)<1/2)
  obtain ⟨b,hb,hb'⟩ := radiusFor (C:=D) hD (by positivity : (0:ℝ)<min 1 (1/(2*hi)))
  obtain ⟨d,hd,hd'⟩ := radiusFor (C:=m*D) (by positivity) (by norm_num : (0:ℝ)<1/2)
  obtain ⟨s,hs,hs'⟩ := radiusFor (C:=m^2*C) (by positivity) (by positivity : (0:ℝ)<f/2)
  let H₀ := min 1 (min a (min b (min d s)))
  let K := max (L+1) (2*m*D)
  have hK : 0<K := lt_of_lt_of_le (by linarith : 0<L+1) (le_max_left ..)
  refine ⟨K,H₀,hK,lt_min zero_lt_one (lt_min ha (lt_min hb (lt_min hd hs))),?_⟩
  intro x w z η H u hH hrad hX hZ hx hz hw hu γ α hγ hα hαu e
  have h1 : H≤1 := hrad.trans (min_le_left ..)
  have hba : H≤min a (min b (min d s)) := hrad.trans (min_le_right ..)
  have hbb := hba.trans (min_le_right ..)
  have hbd := hbb.trans (min_le_right ..)
  have hs1 := ha' H hH (hba.trans (min_le_left ..))
  have hs2 := hb' H hH (hbb.trans (min_le_left ..))
  have hs3 := hd' H hH (hbd.trans (min_le_left ..))
  have hs4 := hs' H hH (hbd.trans (min_le_right ..))
  have herr := measuredEntries hr x w u z η H hH h1 hu hx hz hw hX hZ hγ
  have hv := (evalBasis hr x w z hx hz hw).2.2.2
  have hE := mul_nonneg hC hH
  obtain ⟨p,hp,hpnear⟩ := solveDiagonal (G x w z u η) (v x w z) hl hα hαu hv hE herr
    (by simpa only [mul_assoc] using hs1)
  have hdist : ‖p-baseVector α (v x w z)‖≤D*H := by
    simpa only [D,mul_assoc] using hpnear
  obtain ⟨hp0,hpB,hden,her⟩ := profileOfSolution (v x w z) p hl hα hαu hv hdist
    (hs2.trans (min_le_left ..)) (hs2.trans (min_le_right ..)) (by simpa only [mul_assoc] using hs3)
  refine ⟨p,hp,hp0,fun i => (hpB i).trans (le_max_left ..),hden,?_,?_⟩
  · exact her.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hH)
  · intro q hq
    apply diagonalCoercivity _ (diagWeight α) hf _ hE herr _ q hq
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (min_le_right ..).trans hα
      · exact min_le_left .. 
    · change m^2*(C*H)<f
      rw [←mul_assoc]
      linarith only [hs4,hf]

end T2Gram
#print axioms T2Gram.lowerRootCoeff
#print axioms T2Gram.pairCoeff
#print axioms T2Gram.pairPerturb
#print axioms T2Gram.topPerturb
#print axioms T2Gram.scaleBound
#print axioms T2Gram.normalizedBlockEstimates
#print axioms T2Gram.perturbationRootLocation
#print axioms T2Gram.physicalRootRadius
#print axioms T2Gram.rawMoments
#print axioms T2Gram.factorSeparation
#print axioms T2Gram.referenceBasis
#print axioms T2Gram.perturbScale
#print axioms T2Gram.perturbTwoScales
#print axioms T2Gram.evalBasis
#print axioms T2Gram.normGramEntries
#print axioms T2Gram.solveDiagonal
#print axioms T2Gram.measuredEntries
#print axioms T2Gram.diagonalCoercivity
#print axioms T2Gram.profileOfSolution
#print axioms T2Gram.radiusFor
#print axioms T2Gram.uniformMeasuredSolution
