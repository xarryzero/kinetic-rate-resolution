import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open MeasureTheory Polynomial Finset
open scoped BigOperators ENNReal
noncomputable section
namespace T3

abbrev UnitRate := Set.Icc (0 : ℝ) 1

/-- Parametrization in the survival coordinate X=exp(-τK). -/
structure Config (r : ℕ) where
  x : Fin r → UnitRate
  z : UnitRate
  w : Fin r → ℝ
  width : ℕ → ℝ
  η : ℝ

def moment (μ : Measure UnitRate) (j : ℕ) : ℝ := ∫ x, (x : ℝ)^j ∂μ
def raw {r} (c : Config r) (j : ℕ) := ∑ i, c.w i * (c.x i : ℝ)^j
def signAt (j : ℕ) : ℝ := if Even j then 1 else -1
def vertex {r} (c : Config r) (j : ℕ) :=
  if j = 0 then (1 : ℝ) else raw c j + signAt j * c.η * c.width j
def feasible {r} (c : Config r) (μ : Measure UnitRate) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ j, 1 ≤ j → j ≤ 2*r → |moment μ j - raw c j| ≤ c.η * c.width j
def poly {r} (c : Config r) : ℝ[X] := ∏ i, (X - C (c.x i : ℝ))
def removeFactor {r} (c : Config r) (i : Fin r) : ℝ[X] := ∏ j ∈ univ.erase i, (X - C (c.x j : ℝ))
def lag {r} (c : Config r) (i : Fin r) := (removeFactor c i).eval (c.z : ℝ) / (removeFactor c i).eval (c.x i : ℝ)
def S {r} (c : Config r) := ∑ i, (lag c i)^2 / c.w i
def d2 {r} (c : Config r) := ((poly c).eval (c.z : ℝ))^2 / S c
def price {r} (c : Config r) (p : ℝ[X]) :=
  ∑ j : Fin (2*r), c.width (j.val+1) * |p.coeff (j.val+1)|
def cost {r} (c : Config r) := price c (poly c ^ 2)
def leverage {r} (c : Config r) (i : Fin r) :=
  d2 c / (c.w i * ((c.z : ℝ) - (c.x i : ℝ))^2 * ((removeFactor c i).eval (c.x i : ℝ))^2)
def coupling {r} (c : Config r) :=
  sSup (Set.range (fun i => |(c.z : ℝ) - (c.x i : ℝ)| * Real.sqrt (leverage c i)))
def ξ {r} (c : Config r) := c.η * cost c / d2 c
def profile (x : ℝ) := x/(1+x)
def corrected {r} (c : Config r) :=
  profile (ξ c) - 2 * profile (ξ c)^2 *
    ∑ i, leverage c i * ((c.z : ℝ) - (c.x i : ℝ)) * price c (removeFactor c i * poly c) / cost c
def gram {r} (c : Config r) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  fun i j => vertex c (i.val+j.val)
def christoffel {r} (c : Config r) :=
  let v : Fin (r+1) → ℝ := fun i => (c.z : ℝ)^i.val
  (dotProduct v ((gram c)⁻¹.mulVec v))⁻¹

/-- Full quantitative version, including the unique physical extremizer and uniform
signed error bound. A proposition for coverage accounting; separate theorem names
below document the parts checked against the kernel. -/
def FullStatement : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (a b M lower l u : ℝ),
  0 < a → a < b → b < 1 → 0 < lower → lower ≤ M → 0 < l → l ≤ u →
  ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ c : Config r,
    Function.Injective c.x → (∀ i, c.z ≠ c.x i) →
    (c.z : ℝ) ∈ Set.Icc a b → (∀ i, (c.x i : ℝ) ∈ Set.Icc a b) →
    (∀ i, 0 < c.w i) → (∑ i, c.w i) = 1 → 0 < c.η →
    (∀ j, 1 ≤ j → j ≤ 2*r → c.width j ∈ Set.Icc 0 M) →
    lower ≤ c.width (2*r) → ξ c ∈ Set.Icc l u → coupling c < δ →
    ∃ (nodes : Fin (r+1) → UnitRate) (p : Fin (r+1) → ℝ) (ν : Measure UnitRate),
    nodes 0 = c.z ∧ Function.Injective nodes ∧
    (∀ i, (nodes i : ℝ) ∈ Set.Ioo 0 1) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧
    ν = ∑ i, ENNReal.ofReal (p i) • Measure.dirac (nodes i) ∧
    feasible c ν ∧ (∀ j, j ≤ 2*r → moment ν j = vertex c j) ∧
    (gram c).det ≠ 0 ∧ ν.real {c.z} = christoffel c ∧
    (∀ μ, feasible c μ → μ.real {c.z} ≤ ν.real {c.z}) ∧
    (∀ μ, feasible c μ → μ.real {c.z} = ν.real {c.z} → μ = ν) ∧
    |S c * ν.real {c.z} - corrected c| ≤ K * coupling c ^ 2

/-- A signed coefficient pays its largest allowed cost at its designated endpoint. -/
theorem signedRow {q y m h : ℝ} (j : ℕ) (hband : |y-m| ≤ h)
    (hs : 0 ≤ signAt j * q) : q*y ≤ q*(m + signAt j*h) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hband
  unfold signAt at *
  split at hs <;> rename_i hp
  · simp [hp] at hs ⊢
    exact mul_le_mul_of_nonneg_left (by linarith) hs
  · simp [hp] at hs ⊢
    exact mul_le_mul_of_nonpos_left (by linarith) hs

/-- In a sum attaining its signed upper bound every row with a strictly signed
coefficient is pinned to the corner, even if some bands have zero width. -/
theorem vertexRows {n : ℕ} (q y m h : Fin n → ℝ)
    (hb : ∀ j, |y j - m j| ≤ h j) (hs : ∀ j, 0 < signAt (j.val+1) * q j)
    (he : (∑ j, q j * y j) = ∑ j, q j * (m j + signAt (j.val+1) * h j)) :
    ∀ j, y j = m j + signAt (j.val+1) * h j := by
  have hdiff : (∑ j, (q j * (m j + signAt (j.val+1) * h j) - q j*y j)) = 0 := by
    rw [sum_sub_distrib, he, sub_self]
  have hall := (sum_eq_zero_iff_of_nonneg (fun j _ =>
    sub_nonneg.mpr (signedRow (j.val+1) (hb j) (hs j).le))).mp hdiff
  intro j
  have hq : q j ≠ 0 := by
    intro hz
    have := hs j
    rw [hz, mul_zero] at this
    exact (lt_irrefl 0) this
  exact (mul_left_cancel₀ hq (sub_eq_zero.mp (hall j (mem_univ j)))).symm


/-- Polynomial observations reduce to finitely many true moments on the compact coordinate. -/
theorem integratedPolynomial (μ : Measure UnitRate) [IsFiniteMeasure μ] (p : ℝ[X]) {N : ℕ}
    (hd : p.natDegree < N) :
    (∫ x : UnitRate, p.eval (x:ℝ) ∂μ) = ∑ j ∈ range N, p.coeff j * moment μ j := by
  simp_rw [Polynomial.eval_eq_sum_range' hd]
  rw [integral_finset_sum]
  · simp only [integral_const_mul, moment]
  · intro i _
    exact ((continuous_const.mul (continuous_subtype_val.pow i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- Every distribution in the raw box is bounded by the signed vertex integral,
including distributions with infinitely many support points. -/
theorem vertexPolynomialBound {r} (c : Config r) {μ : Measure UnitRate} (hf : feasible c μ)
    (p : ℝ[X]) (hd : p.natDegree ≤ 2*r)
    (hs : ∀ j, 1 ≤ j → j ≤ 2*r → 0 ≤ signAt j * p.coeff j) :
    (∫ x : UnitRate, p.eval (x:ℝ) ∂μ) ≤ ∑ j ∈ range (2*r+1), p.coeff j * vertex c j := by
  letI : IsProbabilityMeasure μ := hf.1
  rw [integratedPolynomial μ p (Nat.lt_succ_of_le hd)]
  apply sum_le_sum
  intro j hj
  obtain rfl | h := Nat.eq_zero_or_pos j
  · simp [moment, vertex]
  · have hj' : j ≤ 2*r := Nat.lt_succ_iff.mp (mem_range.mp hj)
    simpa [vertex, Nat.ne_of_gt h, mul_assoc] using
      signedRow j (hf.2 j h hj') (hs j h hj')

/-- For any integrable majorant, matching a target mass forces contact almost
everywhere in the *original measure*, without discretizing its support. -/
theorem majorantContact (μ : Measure UnitRate) [IsFiniteMeasure μ]
    (z : UnitRate) (g : UnitRate → ℝ) (hg : Integrable g μ)
    (hm : ∀ x, ({z} : Set UnitRate).indicator (1 : UnitRate → ℝ) x ≤ g x) :
    μ.real {z} ≤ ∫ x, g x ∂μ ∧
      (μ.real {z} = ∫ x, g x ∂μ ↔
        g =ᵐ[μ] ({z} : Set UnitRate).indicator (1 : UnitRate → ℝ)) := by
  let f := ({z} : Set UnitRate).indicator (1 : UnitRate → ℝ)
  have hi : Integrable f μ := (integrable_const (1 : ℝ)).indicator (measurableSet_singleton z)
  have hmass : ∫ x, f x ∂μ = μ.real {z} := integral_indicator_one (measurableSet_singleton z)
  rw [← hmass]
  refine ⟨integral_mono hi hg hm, ?_⟩
  constructor
  · intro he
    have hz : ∫ x, (g-f) x ∂μ = 0 := by
      simp only [Pi.sub_apply, integral_sub hg hi, he, sub_self]
    have hn : 0 ≤ᵐ[μ] g-f := Filter.Eventually.of_forall (fun x => sub_nonneg.mpr (hm x))
    exact ((integral_eq_zero_iff_of_nonneg_ae hn (hg.sub hi)).mp hz).mono
      (fun x hx => sub_eq_zero.mp hx)
  · intro he
    exact (integral_congr_ae he).symm

/-- An attained square majorant pins every optimizer to its anchor and its real roots. -/
theorem squareContacts (μ : Measure UnitRate) [IsFiniteMeasure μ] (z : UnitRate)
    (q : UnitRate → ℝ) (hz : q z = 1) (hint : Integrable (fun x => (q x)^2) μ)
    (he : μ.real {z} = ∫ x, (q x)^2 ∂μ) :
    ∀ᵐ x ∂μ, x=z ∨ q x=0 := by
  classical
  have hm (x : UnitRate) : ({z} : Set UnitRate).indicator (1 : UnitRate → ℝ) x ≤ (q x)^2 := by
    by_cases hx : x=z
    · simp [hx, hz]
    · simp [hx, sq_nonneg]
  filter_upwards [((majorantContact μ z _ hint hm).2.mp he)] with x hx
  by_cases h : x=z
  · exact Or.inl h
  · have he' : (q x)^2 = 0 := by simpa [h] using hx
    exact Or.inr (pow_eq_zero he')


/-- Recurrence with alternating column sign. -/
theorem signAtSucc (j : ℕ) : signAt (j+1) = -signAt j := by
  simp only [signAt, Nat.even_add_one]
  split_ifs <;> simp_all

def rootPoly : List ℝ → ℝ[X]
  | [] => 1
  | t::ts => rootPoly ts * (C t - X)

/-- The sign test in the finite-error optimality certificate follows from positive
root positions alone, including all intermediate coefficients. -/
theorem rootProductSigned (ts : List ℝ) (ht : ∀ t ∈ ts, 0 < t) (j : ℕ) :
    0 ≤ signAt j * (rootPoly ts).coeff j ∧
      (j ≤ ts.length → 0 < signAt j * (rootPoly ts).coeff j) := by
  induction ts generalizing j with
  | nil =>
    cases j <;> simp [rootPoly, signAt, Polynomial.coeff_one]
  | cons t ts ih =>
    have tpos : 0 < t := ht _ (List.mem_cons_self ..)
    have each u (hu : u ∈ ts) : 0 < u := ht _ (List.mem_cons_of_mem _ hu)
    cases j with
    | zero =>
      have hh := (ih each 0).2 (Nat.zero_le _)
      simpa [rootPoly, mul_sub, signAt] using
        (show 0 ≤ (rootPoly ts).coeff 0 * t ∧
            (0 ≤ (t::ts).length → 0 < (rootPoly ts).coeff 0 * t) from
          ⟨(mul_pos (by simpa [signAt] using hh) tpos).le,
            fun _ => mul_pos (by simpa [signAt] using hh) tpos⟩)
    | succ j =>
      have ha := ih each j
      have hb := ih each (j+1)
      have hid : signAt (j+1) * (rootPoly (t::ts)).coeff (j+1) =
          (signAt (j+1) * (rootPoly ts).coeff (j+1)) * t +
          signAt j * (rootPoly ts).coeff j := by
        simp [rootPoly, mul_sub, signAtSucc]
        ring
      rw [hid]
      exact ⟨add_nonneg (mul_nonneg hb.1 tpos.le) ha.1, fun hj =>
        add_pos_of_nonneg_of_pos (mul_nonneg hb.1 tpos.le) (ha.2 (Nat.le_of_succ_le_succ hj))⟩

theorem rootPolyAppend (us vs : List ℝ) :
    rootPoly (us++vs) = rootPoly us * rootPoly vs := by
  induction us with
  | nil => simp [rootPoly]
  | cons t ts ih => simp [rootPoly, ih, mul_right_comm]

theorem rootPolyDegree (ts : List ℝ) : (rootPoly ts).natDegree ≤ ts.length := by
  induction ts with
  | nil => simp [rootPoly]
  | cons t ts ih =>
    have hh : (C t - X : ℝ[X]).natDegree ≤ 1 := by
      apply le_trans (Polynomial.natDegree_sub_le ..)
      simp
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih hh)



/-- Agreement on low moments determines measures supported on one finite contact
set. Interpolates every measurable event on that set by an actual polynomial. -/
theorem finiteContactDetermination (μ ν : Measure UnitRate) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (s : Finset UnitRate) (hs : s.Nonempty)
    (hμ : ∀ᵐ x ∂μ, x ∈ s) (hν : ∀ᵐ x ∂ν, x ∈ s)
    (hm : ∀ j < s.card, moment μ j = moment ν j) : μ = ν := by
  classical
  apply Measure.ext
  intro E hE
  let f := E.indicator (1 : UnitRate → ℝ)
  let p := Lagrange.interpolate s (fun x : UnitRate => (x:ℝ)) f
  have hv : Set.InjOn (fun x : UnitRate => (x:ℝ)) (s : Set UnitRate) :=
    Subtype.val_injective.injOn
  have hd : p.natDegree < s.card := by
    by_cases hp : p = 0
    · simpa [hp] using hs.card_pos
    · exact (Polynomial.natDegree_lt_iff_degree_lt hp).2 (Lagrange.degree_interpolate_lt f hv)
  have hInt (ρ : Measure UnitRate) [IsFiniteMeasure ρ] (hρ : ∀ᵐ x ∂ρ, x ∈ s) :
      ρ.real E = ∑ j ∈ range s.card, p.coeff j * moment ρ j := by
    rw [← integratedPolynomial ρ p hd, ← integral_indicator_one hE]
    exact integral_congr_ae (hρ.mono (fun x hx =>
      (Lagrange.eval_interpolate_at_node f hv hx).symm))
  have H : μ.real E = ν.real E := by
    rw [hInt μ hμ, hInt ν hν]
    exact sum_congr rfl (fun j hj => by rw [hm j (mem_range.mp hj)])
  exact (ENNReal.toReal_eq_toReal (measure_ne_top μ E) (measure_ne_top ν E)).mp H

theorem rootPolyZero (ts : List ℝ) (x : ℝ) :
    (rootPoly ts).eval x = 0 ↔ x ∈ ts := by
  induction ts with
  | nil => simp [rootPoly]
  | cons t ts ih =>
    simp [rootPoly, mul_eq_zero, ih, sub_eq_zero, eq_comm, or_comm]

def squarePoly (ts : List ℝ) (z : ℝ) : ℝ[X] :=
  C (((rootPoly ts).eval z)^2)⁻¹ * rootPoly (ts++ts)

theorem squarePolyEval (ts : List ℝ) (x z : ℝ) :
    (squarePoly ts z).eval x = ((rootPoly ts).eval x / (rootPoly ts).eval z)^2 := by
  simp [squarePoly, rootPolyAppend]
  ring

theorem squarePolyDegree (ts : List ℝ) (z : ℝ) :
    (squarePoly ts z).natDegree ≤ 2 * ts.length := by
  have h := (Polynomial.natDegree_mul_le (p := C (((rootPoly ts).eval z)^2)⁻¹)
      (q := rootPoly (ts++ts))).trans (Nat.add_le_add_left (rootPolyDegree (ts++ts)) _)
  simpa [squarePoly, two_mul] using h

theorem squarePolyStrict (ts : List ℝ) (hpos : ∀ t ∈ ts, 0 < t) {z : ℝ} (hz : z ∉ ts)
    (j : ℕ) (hj : j ≤ 2*ts.length) : 0 < signAt j * (squarePoly ts z).coeff j := by
  have hn := mt (rootPolyZero ts z).1 hz
  have hh := (rootProductSigned (ts++ts) (by simpa using hpos) j).2 (by simpa [two_mul] using hj)
  simpa [squarePoly, mul_left_comm, mul_comm, mul_assoc] using
    mul_pos (inv_pos.mpr (sq_pos_of_ne_zero hn)) hh

theorem polyIntegrable (μ : Measure UnitRate) [IsFiniteMeasure μ] (p : ℝ[X]) :
    Integrable (fun x : UnitRate => p.eval (x:ℝ)) μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  apply integrable_finset_sum
  intro i _
  exact ((continuous_const.mul (continuous_subtype_val.pow i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))



/-- Global optimality and uniqueness from the recovered physical quadrature at
the alternating raw vertex. No assumption of sparsity on competing laws, no
assumed majorant, and no assumed Vandermonde uniqueness certificate. -/
theorem uniqueOptimizerFromVertex {r : ℕ} (c : Config r)
    (nodes : List UnitRate) (hlen : nodes.length = r)
    (hpos : ∀ x ∈ nodes, 0 < (x : ℝ)) (hz : c.z ∉ nodes)
    (ν : Measure UnitRate) [IsProbabilityMeasure ν]
    (hvertex : ∀ j ≤ 2*r, moment ν j = vertex c j)
    (hν : ∀ᵐ x ∂ν, x = c.z ∨ x ∈ nodes)
    (μ : Measure UnitRate) (hf : feasible c μ) :
    μ.real {c.z} ≤ ν.real {c.z} ∧ (μ.real {c.z} = ν.real {c.z} → μ = ν) := by
  classical
  letI : IsProbabilityMeasure μ := hf.1
  let ts := nodes.map (fun x : UnitRate => (x:ℝ))
  have hmem (x : UnitRate) : (x:ℝ) ∈ ts ↔ x ∈ nodes := by
    simp [ts, Subtype.val_injective.eq_iff]
  have ht : ts.length = r := by simp [ts, hlen]
  have htz : (c.z:ℝ) ∉ ts := mt (hmem c.z).1 hz
  have htpos : ∀ t ∈ ts, 0 < t := by simpa [ts] using hpos
  let p := squarePoly ts c.z
  have hd : p.natDegree ≤ 2*r := ht ▸ squarePolyDegree ts c.z
  have strict (j : ℕ) (hj : j ≤ 2*r) : 0 < signAt j * p.coeff j :=
    squarePolyStrict ts htpos htz j (by simpa [ht] using hj)
  let g := fun x : UnitRate => p.eval (x:ℝ)
  let f := ({c.z} : Set UnitRate).indicator (1 : UnitRate → ℝ)
  have hn : (rootPoly ts).eval (c.z:ℝ) ≠ 0 := mt (rootPolyZero ..).1 htz
  have exactOn (x : UnitRate) (hx : x=c.z ∨ x ∈ nodes) : g x = f x := by
    rcases hx with rfl | hx
    · simp [g,p,f,squarePolyEval,hn]
    · have hnz : x ≠ c.z := by rintro rfl; exact hz hx
      have he := (rootPolyZero ts (x:ℝ)).2 ((hmem x).2 hx)
      simp [g,p,f,squarePolyEval,he,hnz]
  have major (x : UnitRate) : f x ≤ g x := by
    by_cases hz' : x=c.z
    · exact (exactOn x (Or.inl hz')).ge
    · simp [f,g,p,squarePolyEval,hz',sq_nonneg]
  have massν : (∫ x, g x ∂ν) = ν.real {c.z} :=
    (integral_congr_ae (hν.mono exactOn)).trans (integral_indicator_one (measurableSet_singleton c.z))
  have ub := vertexPolynomialBound c hf p hd (fun j _ hj => (strict j hj).le)
  have ev : (∫ x, g x ∂ν) = ∑ j ∈ range (2*r+1), p.coeff j * vertex c j := by
    rw [show (∫ x, g x ∂ν) = _ from integratedPolynomial ν p (Nat.lt_succ_of_le hd)]
    exact sum_congr rfl fun j hj => by rw [hvertex j (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  have cap : (∫ x, g x ∂μ) ≤ ν.real {c.z} := ub.trans_eq (ev.symm.trans massν)
  have contact := majorantContact μ c.z g (polyIntegrable μ p) major
  refine ⟨contact.1.trans cap, ?_⟩
  intro he
  have eqμ : μ.real {c.z} = ∫ x, g x ∂μ := le_antisymm contact.1 (cap.trans_eq he.symm)
  have hpinned : ∀ j ≤ 2*r, moment μ j = moment ν j := by
    have sumEq : ∑ j ∈ range (2*r+1), p.coeff j * moment μ j =
        ∑ j ∈ range (2*r+1), p.coeff j * vertex c j :=
      (integratedPolynomial μ p (Nat.lt_succ_of_le hd)).symm.trans
        (eqμ.symm.trans (he.trans (massν.symm.trans ev)))
    have nonneg (j : ℕ) (hj : j ∈ range (2*r+1)) :
        0 ≤ p.coeff j * vertex c j - p.coeff j * moment μ j := by
      have hb := Nat.lt_succ_iff.mp (mem_range.mp hj)
      obtain rfl | h := Nat.eq_zero_or_pos j
      · simp [moment,vertex]
      · apply sub_nonneg.mpr
        simpa [vertex, Nat.ne_of_gt h,mul_assoc] using signedRow j (hf.2 j h hb) (strict j hb).le
    have hh : ∑ j ∈ range (2*r+1), (p.coeff j * vertex c j - p.coeff j * moment μ j) = 0 := by
      rw [sum_sub_distrib, sumEq,sub_self]
    intro j hj
    have eqrow := (sum_eq_zero_iff_of_nonneg nonneg).mp hh j (mem_range.mpr (Nat.lt_succ_of_le hj))
    have hq : p.coeff j ≠ 0 := by intro h; simpa [h] using strict j hj
    rw [hvertex j hj]
    exact (mul_left_cancel₀ hq (sub_eq_zero.mp eqrow)).symm
  let s := insert c.z nodes.toFinset
  have hν' : ∀ᵐ x ∂ν, x ∈ s := hν.mono fun x hx => by simpa [s] using hx
  have hμ' : ∀ᵐ x ∂μ, x ∈ s := by
    filter_upwards [contact.2.mp eqμ] with x hx
    by_cases ha : x=c.z
    · simp [s,ha]
    · have he0 : ((rootPoly ts).eval (x:ℝ) / (rootPoly ts).eval (c.z:ℝ))^2 = 0 := by
        simpa [g,p,squarePolyEval,ha] using hx
      have heroot := (div_eq_zero_iff.1 (pow_eq_zero he0)).resolve_right hn
      have hnmem := (hmem x).1 ((rootPolyZero ts (x:ℝ)).1 heroot)
      simp [s,hnmem]
  have hcard : s.card ≤ r+1 := (card_insert_le ..).trans (Nat.add_le_add_right
    (nodes.toFinset_card_le.trans_eq hlen) 1)
  exact finiteContactDetermination μ ν s (by simp [s]) hμ' hν'
    (fun j hj => hpinned j (by omega))


/-- A positive raw-vertex quadrature on distinct nodes has nonsingular Hankel
matrix. Its prescribed-node weight is exactly the reciprocal quadratic form in
the statement, at every order and without an asymptotic assumption. -/
theorem christoffelFromQuadrature {r : ℕ} (c : Config r) (x w : Fin (r+1) → ℝ)
    (hx : Function.Injective x) (hz : x 0 = (c.z : ℝ)) (hw : ∀ i, 0 < w i)
    (hm : ∀ j ≤ 2*r, vertex c j = ∑ i, w i * x i ^ j) :
    (gram c).det ≠ 0 ∧ christoffel c = w 0 := by
  classical
  let W := Matrix.vandermonde x
  let D := Matrix.diagonal w
  have hW : W.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hD : D.det ≠ 0 := by
    rw [show D = _ from rfl, Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr (fun i _ => (hw i).ne')
  have factor : gram c = W.transpose * D * W := by
    ext i j
    change vertex c (i.val + j.val) = _
    rw [hm _ (by have := i.isLt; have := j.isLt; omega), Matrix.mul_apply]
    apply sum_congr rfl
    intro k _
    rw [show (W.transpose * D) i k = W.transpose i k * w k from
      Matrix.mul_diagonal w W.transpose i k]
    simp [W,Matrix.vandermonde_apply,pow_add,mul_comm,mul_left_comm,mul_assoc]
  have hG : (gram c).det ≠ 0 := by simp [factor,Matrix.det_mul,hW,hD]
  have h : (W * (gram c)⁻¹ * W.transpose * D) * W = 1 * W := by
    calc _ = W * ((gram c)⁻¹ * (W.transpose * D * W)) := by simp only [Matrix.mul_assoc]
         _ = _ := by rw [← factor, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hG)]; simp
  have iden : W * (gram c)⁻¹ * W.transpose * D = 1 := by
    calc _ = (W * (gram c)⁻¹ * W.transpose * D) * W * W⁻¹ :=
      (Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hW)).symm
         _ = 1 := by rw [h, Matrix.one_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hW)]
  let v : Fin (r+1) → ℝ := fun i => (c.z : ℝ)^i.val
  have hk : (W * (gram c)⁻¹ * W.transpose) 0 0 = dotProduct v ((gram c)⁻¹.mulVec v) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,W,v,
      Matrix.vandermonde_apply,hz]
  have hk1 := congrArg (fun A : Matrix (Fin (r+1)) (Fin (r+1)) ℝ => A 0 0) iden
  change (W * (gram c)⁻¹ * W.transpose * Matrix.diagonal w) 0 0 = (1 : ℝ) at hk1
  rw [Matrix.mul_diagonal,hk] at hk1
  exact ⟨hG, (inv_eq_iff_eq_inv).mpr ((eq_div_iff (hw 0).ne').mpr hk1 |>.trans (one_div _))⟩

/-- Every real root of a monic perturbation P + Σ aᵢ Rᵢ lies within
Σ |aᵢ| of a reference node. The estimate is uniform in all pairwise gaps;
the proof selects a nearest reference node and cancels the full product. -/
theorem perturbationRootLocation {r : ℕ} (c : Config r) (hr : 0 < r)
    (a : Fin r → ℝ) (y : ℝ)
    (hroot : (poly c).eval y + ∑ i, a i * (removeFactor c i).eval y = 0) :
    ∃ i, |y - (c.x i : ℝ)| ≤ ∑ j, |a j| := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  obtain ⟨i, _, hmin⟩ := exists_min_image univ (fun j : Fin r => |y - (c.x j : ℝ)|)
    ⟨i₀, mem_univ _⟩
  refine ⟨i, ?_⟩
  by_cases hit : ∃ j, y = (c.x j : ℝ)
  · obtain ⟨j, hj⟩ := hit
    have hm := hmin j (mem_univ _)
    rw [← hj, sub_self, abs_zero] at hm
    exact hm.trans (sum_nonneg fun j _ => abs_nonneg (a j))
  have off (j : Fin r) : y - (c.x j : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hit ⟨j,h⟩)
  have hp : (poly c).eval y ≠ 0 := by
    simpa [poly, Polynomial.eval_prod] using prod_ne_zero_iff.mpr (fun j _ => off j)
  have hid (j : Fin r) : (y-(c.x j : ℝ)) * (removeFactor c j).eval y = (poly c).eval y := by
    simpa [poly, removeFactor, Polynomial.eval_prod] using
      univ.mul_prod_erase (fun j : Fin r => y-(c.x j : ℝ)) (mem_univ j)
  have hb (j : Fin r) : |y-(c.x i : ℝ)| * |(removeFactor c j).eval y| ≤ |(poly c).eval y| := by
    rw [← hid j, abs_mul]
    exact mul_le_mul_of_nonneg_right (hmin j (mem_univ _)) (abs_nonneg _)
  have ha : |(poly c).eval y| ≤ ∑ j, |a j * (removeFactor c j).eval y| := by
    have he : (poly c).eval y = -(∑ j, a j * (removeFactor c j).eval y) := by linarith
    rw [he, abs_neg]
    exact abs_sum_le_sum_abs _ _
  have hbound : |y-(c.x i : ℝ)| * |(poly c).eval y| ≤ (∑ j, |a j|) * |(poly c).eval y| := by
    calc _ ≤ |y-(c.x i : ℝ)| * (∑ j, |a j * (removeFactor c j).eval y|) :=
           mul_le_mul_of_nonneg_left ha (abs_nonneg _)
         _ ≤ _ := by
           rw [mul_sum, sum_mul]
           apply sum_le_sum
           intro j _
           rw [abs_mul, mul_left_comm]
           exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
  exact le_of_mul_le_mul_right hbound (abs_pos.mpr hp)

/-- Compact physical locations follow at the same threshold for all reference
configurations in the given interior interval. -/
theorem perturbationRootInterior {r : ℕ} (c : Config r) (hr : 0 < r)
    (lo hi : ℝ) (hgrid : ∀ i, (c.x i : ℝ) ∈ Set.Icc lo hi)
    (a : Fin r → ℝ) (y : ℝ) (hlo : (∑ j, |a j|) < lo)
    (hhi : (∑ j, |a j|) < 1-hi)
    (hroot : (poly c).eval y + ∑ i, a i * (removeFactor c i).eval y = 0) :
    y ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨i,hi'⟩ := perturbationRootLocation c hr a y hroot
  obtain ⟨h1,h2⟩ := abs_le.mp hi'
  obtain ⟨h3,h4⟩ := hgrid i
  constructor <;> linarith

/-- Uniform coefficient bound for the alternating factors. It depends only on
degree on the compact survival interval, including repeated factors. -/
theorem rootCoeffBound (ts : List ℝ) (hh : ∀ t ∈ ts, |t| ≤ 1) (j : ℕ) :
    |(rootPoly ts).coeff j| ≤ (2 : ℝ)^ts.length := by
  induction ts generalizing j with
  | nil => cases j <;> simp [rootPoly,Polynomial.coeff_one]
  | cons t ts ih =>
    have ht := hh _ (List.mem_cons_self ..)
    have ht' (u : ℝ) (hu : u ∈ ts) := hh u (List.mem_cons_of_mem _ hu)
    have h1 (j : ℕ) : |(rootPoly ts).coeff j * t| ≤ (2:ℝ)^ts.length := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans (by simpa using ih ht' j)
    cases j with
    | zero =>
      simp only [rootPoly,mul_sub, coeff_sub, coeff_mul_C,coeff_mul_X_zero,sub_zero,
        List.length_cons,pow_succ]
      nlinarith [h1 0, (pow_pos (by norm_num : (0:ℝ)<2) ts.length)]
    | succ j =>
      simp only [rootPoly,mul_sub,coeff_sub,coeff_mul_C, coeff_mul_X, List.length_cons,pow_succ]
      exact (abs_sub _ _).trans (by linarith only [h1 (j+1), ih ht' j])

theorem rootProdFactors (ts : List ℝ) :
    rootPoly ts = (ts.map (fun t => (C t-X : ℝ[X]))).prod := by
  induction ts with
  | nil => simp [rootPoly]
  | cons t ts ih => simp [rootPoly,ih,mul_comm]

/-- This identity transfers all coefficient bounds and signs from ordered root
lists to the polynomial products in the physical configuration. -/
theorem monicFactorList {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∏ i ∈ s, (X-C (x i) : ℝ[X])) =
      (-1:ℝ[X])^s.card * rootPoly (s.toList.map x) := by
  classical
  simp only [rootProdFactors, List.map_map, Function.comp_def, Finset.prod_map_toList]
  calc _ = ∏ i ∈ s, ((-1:ℝ[X]) * (C (x i)-X)) := by
             apply prod_congr rfl
             intro i _
             ring
       _ = _ := by rw [prod_mul_distrib]; simp

def signedPerturbation {r} (c : Config r) (p : ℝ[X]) :=
  ∑ j : Fin (2*r), c.width (j.val+1) * (signAt (j.val+1) * p.coeff (j.val+1))

theorem signedRootProduct {r} (c : Config r) (ts : List ℝ) (hp : ∀ t ∈ ts, 0 < t) :
    signedPerturbation c (rootPoly ts) = price c (rootPoly ts) := by
  apply sum_congr rfl
  intro i _
  congr 1
  have h := (rootProductSigned ts hp (i.val+1)).1
  unfold signAt at *
  split at h <;> rename_i hi
  · simp [hi] at *
    exact (abs_of_nonneg h).symm
  · simp [hi] at *
    exact (abs_of_nonpos (by linarith : (rootPoly ts).coeff (i.val+1) ≤ 0)).symm

theorem signedPerturbationNeg {r} (c : Config r) (p : ℝ[X]) :
    signedPerturbation c (-p) = -signedPerturbation c p := by simp [signedPerturbation]

theorem priceNeg {r} (c : Config r) (p : ℝ[X]) : price c (-p) = price c p := by simp [price]

theorem physicalSignedBlocks {r} (c : Config r) (hx : ∀ i, 0 < (c.x i:ℝ)) (i : Fin r) :
    signedPerturbation c (poly c ^ 2) = cost c ∧
    signedPerturbation c (removeFactor c i * poly c) = -price c (removeFactor c i * poly c) := by
  classical
  let n := univ.toList.map (fun j : Fin r => (c.x j:ℝ))
  let m := (univ.erase i).toList.map (fun j : Fin r => (c.x j:ℝ))
  have hn : ∀ t ∈ n, 0 < t := by simpa [n] using hx
  have hm : ∀ t ∈ m, 0 < t := by
    intro t ht
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact hx j
  have hP : poly c = (-1:ℝ[X])^r * rootPoly n := by
    simpa [poly,n] using monicFactorList univ (fun j : Fin r => (c.x j:ℝ))
  have hR : removeFactor c i = (-1:ℝ[X])^(r-1) * rootPoly m := by
    simpa [removeFactor,m,card_erase_of_mem (mem_univ i)] using
      monicFactorList (univ.erase i) (fun j : Fin r => (c.x j:ℝ))
  have hs : poly c ^ 2 = rootPoly (n++n) := by
    rw [hP,mul_pow,← pow_mul,rootPolyAppend, pow_two (rootPoly n)]
    rw [Nat.mul_comm, pow_mul]
    simp
  have ho : removeFactor c i * poly c = -rootPoly (m++n) := by
    have he : r-1+r = 2*(r-1)+1 := by have := i.isLt; omega
    rw [hR,hP,rootPolyAppend]
    calc _ = (-1:ℝ[X])^(r-1+r) * (rootPoly m * rootPoly n) := by rw [pow_add]; ring
         _ = _ := by rw [he,pow_succ,pow_mul]; simp
  constructor
  · unfold cost
    rw [hs]
    exact signedRootProduct c _ (by simpa using hn)
  · rw [ho,signedPerturbationNeg,priceNeg]
    exact congrArg Neg.neg (signedRootProduct c _ (fun t ht => (List.mem_append.mp ht).elim (hm t) (hn t)))

/-- Signed normalization of the anchor polynomial. Its square is exactly d². -/
def signedScale {r} (c : Config r) := (poly c).eval (c.z:ℝ) / Real.sqrt (S c)
def normalizedAnchor {r} (c : Config r) (i : Fin r) := lag c i / (Real.sqrt (c.w i)*Real.sqrt (S c))
def scaledCardinal {r} (c : Config r) (i : Fin r) :=
  signedScale c / (Real.sqrt (c.w i)*(removeFactor c i).eval (c.x i:ℝ))

theorem factorSeparation {r} (c : Config r) (i : Fin r) (y : ℝ) :
    (y-(c.x i:ℝ)) * (removeFactor c i).eval y = (poly c).eval y := by
  simpa [poly,removeFactor,Polynomial.eval_prod] using
    univ.mul_prod_erase (fun j : Fin r => y-(c.x j:ℝ)) (mem_univ i)

theorem normalizationPositive {r} (c : Config r) (hr : 0<r)
    (hx : Function.Injective c.x) (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) :
    0 < S c ∧ (∀ i, (removeFactor c i).eval (c.x i:ℝ) ≠ 0) ∧
    (poly c).eval (c.z:ℝ) ≠ 0 := by
  classical
  have hR (i : Fin r) : (removeFactor c i).eval (c.x i:ℝ) ≠ 0 := by
    simp only [removeFactor,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
    apply prod_ne_zero_iff.mpr
    intro j hj
    exact sub_ne_zero.mpr fun e => (ne_of_mem_erase hj) ((hx (Subtype.ext e)).symm)
  have hP : (poly c).eval (c.z:ℝ) ≠ 0 := by
    simp only [poly,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr fun e => hz j (Subtype.ext e)
  refine ⟨?_,hR,hP⟩
  unfold S
  haveI : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  apply sum_pos
  · intro i _
    have hs : (removeFactor c i).eval (c.z:ℝ) ≠ 0 := by
      intro hh
      exact hP (by rw [← factorSeparation c i, hh, mul_zero])
    exact div_pos (sq_pos_of_ne_zero (div_ne_zero hs (hR i))) (hw i)
  · exact univ_nonempty

/-- Exact normalization identities show why shrinking weights do not enlarge
the upper Gram block: each scaled cardinal is at most the paper's coupling. -/
theorem normalizedGeometry {r} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) :
    (signedScale c)^2 = d2 c ∧ (∀ i, (normalizedAnchor c i)^2 = leverage c i) ∧
    (∑ i, (normalizedAnchor c i)^2) = 1 ∧
    (∀ i, scaledCardinal c i = ((c.z:ℝ)-(c.x i:ℝ))*normalizedAnchor c i) ∧
    (∀ i, |scaledCardinal c i| ≤ coupling c) := by
  classical
  obtain ⟨hS,hR,hP⟩ := normalizationPositive c hr hx hz hw
  have sh := Real.sq_sqrt hS.le
  have sw i := Real.sq_sqrt (hw i).le
  have hc (i : Fin r) : scaledCardinal c i = ((c.z:ℝ)-(c.x i:ℝ))*normalizedAnchor c i := by
    unfold scaledCardinal signedScale normalizedAnchor lag
    rw [← factorSeparation c i]
    ring
  have sqA (i : Fin r) : (normalizedAnchor c i)^2 = (lag c i)^2/c.w i/S c := by
    unfold normalizedAnchor
    rw [div_pow, mul_pow, sw, sh]
    ring
  have hv (i : Fin r) : (normalizedAnchor c i)^2 = leverage c i := by
    rw [sqA]
    unfold leverage lag d2
    have hi : (c.z:ℝ)-(c.x i:ℝ) ≠ 0 := sub_ne_zero.mpr fun h => hz i (Subtype.ext h)
    rw [← factorSeparation c i]
    field_simp [hi, hR i, (hw i).ne', hS.ne']
    ring
  refine ⟨?_,hv,?_,hc,?_⟩
  · simp [signedScale,d2,div_pow,sh]
  · simp only [sqA, ← sum_div]
    exact div_self hS.ne'
  · intro i
    rw [hc,abs_mul, ← Real.sqrt_sq_eq_abs (normalizedAnchor c i), hv]
    unfold coupling
    exact le_csSup ((Set.finite_range _).bddAbove) ⟨i,rfl⟩

def subsetPoly {r} (c : Config r) (s : Finset (Fin r)) := ∏ i ∈ s, (X-C (c.x i:ℝ) : ℝ[X])

/-- The signed raw perturbation on any pair of reference products is bounded
uniformly in gaps, positions and weights. -/
theorem rawBlockBound {r} (c : Config r) (s t : Finset (Fin r)) (M : ℝ)
    (hM : ∀ j, 1 ≤ j → j ≤ 2*r → c.width j ∈ Set.Icc 0 M) :
    |signedPerturbation c (subsetPoly c s * subsetPoly c t)| ≤ (2*r:ℕ)* (M*2^(2*r)) := by
  classical
  let L (u : Finset (Fin r)) := u.toList.map (fun i => (c.x i : ℝ))
  have hp (u : Finset (Fin r)) : subsetPoly c u = (-1:ℝ[X])^u.card * rootPoly (L u) :=
    monicFactorList u _
  have hj : subsetPoly c s * subsetPoly c t =
      C ((-1:ℝ)^(s.card + t.card)) * rootPoly (L s ++ L t) := by
    rw [hp,hp,rootPolyAppend,pow_add,map_mul,map_pow,map_pow]
    simp only [map_neg,map_one]
    ring
  have hlo (u : Finset (Fin r)) : ∀ x ∈ L u, |x| ≤ 1 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    rw [abs_of_nonneg (c.x j).2.1]
    exact (c.x j).2.2
  have hsize : (L s ++ L t).length ≤ 2*r := by
    simp [L]
    have hs := s.card_le_univ
    have ht := t.card_le_univ
    simp at hs ht
    omega
  have hc (j : ℕ) : |(subsetPoly c s * subsetPoly c t).coeff j| ≤ 2^(2*r) := by
    rw [hj,coeff_C_mul,abs_mul,abs_pow]
    simp only [abs_neg,abs_one,one_pow,one_mul]
    exact (rootCoeffBound _ (fun x hx => (List.mem_append.mp hx).elim (hlo s x) (hlo t x)) _).trans
      (pow_le_pow_right₀ (by norm_num) hsize)
  unfold signedPerturbation
  apply (abs_sum_le_sum_abs _ _).trans
  calc _ ≤ ∑ _j : Fin (2*r), M*2^(2*r) := by
          apply sum_le_sum
          intro j _
          have hw := hM (j.val+1) (by omega) (by omega)
          rw [abs_mul,abs_mul,abs_of_nonneg hw.1]
          have hs : |signAt (j.val+1)|=1 := by unfold signAt; split <;> norm_num
          rw [hs,one_mul]
          exact mul_le_mul hw.2 (hc _) (abs_nonneg _) (hw.1.trans hw.2)
       _ = _ := by simp

def γ {r} (c : Config r) := c.η / d2 c
def column {r} (c : Config r) (i : Fin r) :=
  γ c * scaledCardinal c i * signedPerturbation c (removeFactor c i * poly c)
def upperBlock {r} (c : Config r) (i j : Fin r) :=
  γ c * scaledCardinal c i * scaledCardinal c j * signedPerturbation c (removeFactor c i * removeFactor c j)

/-- Explicit normalized block bounds and the exact signed contraction in the
paper's first correction. The constants are independent of all gaps and weights. -/
theorem weightedBlockEstimates {r} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (hpos : ∀ i, 0<(c.x i:ℝ))
    (M : ℝ) (hM : ∀ j, 1 ≤ j → j ≤ 2*r → c.width j ∈ Set.Icc 0 M) :
    let A := |γ c| * ((2*r:ℕ)*(M*2^(2*r)))
    (∀ i, |column c i| ≤ A*coupling c) ∧
    (∀ i j, |upperBlock c i j| ≤ A*(coupling c)^2) ∧
    (∑ i, normalizedAnchor c i * column c i) =
      -(γ c)*(∑ i, leverage c i * ((c.z:ℝ)-(c.x i:ℝ)) * price c (removeFactor c i * poly c)) := by
  classical
  dsimp only
  obtain ⟨_,hlev,_,hscale,hcap⟩ := normalizedGeometry c hr hx hz hw
  let N : ℝ := (2*r:ℕ)*(M*2^(2*r))
  have hb (s t : Finset (Fin r)) :
      |signedPerturbation c (subsetPoly c s * subsetPoly c t)| ≤ N := rawBlockBound c s t M hM
  have hn : 0 ≤ N := (abs_nonneg _).trans (hb univ univ)
  have hε : 0 ≤ coupling c := (abs_nonneg _).trans (hcap ⟨0,hr⟩)
  constructor
  · intro i
    unfold column
    rw [abs_mul,abs_mul]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (hcap i) (abs_nonneg (γ c)))
      (hb (univ.erase i) univ) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hε)
    convert h using 1
    ring
  constructor
  · intro i j
    unfold upperBlock
    simp only [abs_mul]
    have h := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hcap i) (abs_nonneg (γ c)))
      (hcap j) (abs_nonneg _) (mul_nonneg (abs_nonneg _) hε))
      (hb (univ.erase i) (univ.erase j)) (abs_nonneg _) (by positivity)
    convert h using 1
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold column
    rw [(physicalSignedBlocks c hpos i).2,hscale i, ← hlev i]
    ring

/-- The top observed monomial gives a physical, uniform lower price even as
reference gaps and reference weights vanish. -/
theorem topPrice {r} (c : Config r) (hr : 0 < r)
    (hw : ∀ j, 1 ≤ j → j ≤ 2*r → 0 ≤ c.width j) : c.width (2*r) ≤ cost c := by
  classical
  have hmon : (poly c).Monic :=
    monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)
  have hd : (poly c).natDegree = r := by simp [poly]
  have htop : (poly c^2).coeff (2*r) = 1 := by
    have h := (hmon.pow 2).coeff_natDegree
    simpa [natDegree_pow,hd,mul_comm] using h
  let j : Fin (2*r) := ⟨2*r-1, by omega⟩
  have hj : j.val+1 = 2*r := by dsimp [j]; omega
  have h := single_le_sum
    (f:=fun i : Fin (2*r) => c.width (i.val+1) * |(poly c^2).coeff (i.val+1)|)
    (fun i _ => mul_nonneg (hw _ (by omega) (by have := i.isLt; omega)) (abs_nonneg _)) (mem_univ j)
  simpa [cost,price,hj,htop] using h

theorem uniformGammaBound {r} (c : Config r) (hr : 0 < r)
    (hw : ∀ j, 1 ≤ j → j ≤ 2*r → 0 ≤ c.width j)
    {l u : ℝ} (hl : 0 < l) (ht : l ≤ c.width (2*r)) (hξ : ξ c ≤ u)
    (hη : 0 ≤ c.η) (hd : 0 < d2 c) : |γ c| ≤ u/l := by
  have hp := ht.trans (topPrice c hr hw)
  have hn : 0 ≤ γ c := div_nonneg hη hd.le
  have he : γ c * cost c = ξ c := by unfold γ ξ; ring
  rw [abs_of_nonneg hn, le_div_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left hp hn).trans (he.le.trans hξ)

/-- The signed corner as a polynomial functional in the original experimental
coordinates. The constant basis function is exactly normalized. -/
def Lstar {r} (c : Config r) (p : ℝ[X]) :=
  ∑ i, c.w i * p.eval (c.x i:ℝ) + c.η * signedPerturbation c p

theorem signedPerturbationScale {r} (c : Config r) (a : ℝ) (p : ℝ[X]) :
    signedPerturbation c (C a*p) = a*signedPerturbation c p := by
  unfold signedPerturbation
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [coeff_C_mul]
  ring

theorem LstarMoment {r} (c : Config r) (hw : (∑ i, c.w i) = 1)
    (j : ℕ) (hj : j ≤ 2*r) : Lstar c (X^j) = vertex c j := by
  classical
  unfold Lstar signedPerturbation
  simp only [eval_pow,eval_X,coeff_X_pow]
  cases j with
  | zero => simp [vertex,hw]
  | succ j =>
    let k : Fin (2*r) := ⟨j,by omega⟩
    have hterm : (∑ i : Fin (2*r), c.width (i.val+1) *
        (signAt (i.val+1) * (if i.val+1 = j+1 then 1 else 0))) =
        c.width (j+1)*signAt (j+1) := by
      rw [sum_eq_single k]
      · simp [k]
      · intro b _ hb
        have hne : b.val+1 ≠ j+1 := fun he => hb (Fin.ext (Nat.succ.inj he))
        rw [if_neg hne]; simp
      · simp
    rw [hterm]
    simp [vertex,raw,mul_comm,mul_left_comm,mul_assoc]

theorem LstarScale {r} (c : Config r) (a : ℝ) (p : ℝ[X]) :
    Lstar c (C a*p) = a*Lstar c p := by
  unfold Lstar
  rw [signedPerturbationScale,mul_add,mul_sum]
  simp only [eval_mul,eval_C,mul_left_comm (c.η) a,mul_left_comm _ a]

def basisLower {r} (c : Config r) (i : Fin r) :=
  C (scaledCardinal c i / signedScale c) * removeFactor c i
def basisLast {r} (c : Config r) := C (signedScale c)⁻¹ * poly c

theorem referenceProducts {r} (c : Config r) (i j : Fin r) :
    (poly c).eval (c.x i:ℝ) = 0 ∧
    (i ≠ j → (removeFactor c i).eval (c.x j:ℝ) = 0) := by
  constructor
  · rw [←factorSeparation c i]; simp
  · intro h
    simp only [removeFactor,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_erase.mpr ⟨h.symm,mem_univ _⟩) (sub_self _)

/-- In the normalized cardinal basis Lstar has upper block I+B, cross column k,
and bottom entry ξ, with the same B and k as in weightedBlockEstimates. -/
theorem normalizedGram {r} (c : Config r) (hr : 0<r) (hx : Function.Injective c.x)
    (hz : ∀ i, c.z ≠ c.x i) (hw : ∀ i, 0<c.w i) (hpos : ∀ i, 0<(c.x i:ℝ)) :
    (∀ i j, Lstar c (basisLower c i * basisLower c j) =
      (if i = j then 1 else 0) + upperBlock c i j) ∧
    (∀ i, Lstar c (basisLower c i * basisLast c) = column c i) ∧
    Lstar c (basisLast c ^ 2) = ξ c := by
  classical
  obtain ⟨hS,hR,hP⟩ := normalizationPositive c hr hx hz hw
  have hs : signedScale c ≠ 0 := div_ne_zero hP (Real.sqrt_pos.mpr hS).ne'
  obtain ⟨hs2,_,_,_,_⟩ := normalizedGeometry c hr hx hz hw
  have hδ (i j : Fin r) : (∑ n, c.w n*((removeFactor c i).eval (c.x n:ℝ) *
      (removeFactor c j).eval (c.x n:ℝ))) =
      if i=j then c.w i*((removeFactor c i).eval (c.x i:ℝ))^2 else 0 := by
    rw [sum_eq_single i]
    · by_cases hij : i=j
      · simp [hij,pow_two]
      · simp [hij,(referenceProducts c j i).2 (Ne.symm hij)]
    · intro b _ hbi
      simp [(referenceProducts c i b).2 hbi.symm]
    · simp
  have hsum (i j : Fin r) : scaledCardinal c i / signedScale c *
      (scaledCardinal c j / signedScale c) * (if i=j then c.w i *
      ((removeFactor c i).eval (c.x i:ℝ))^2 else 0) = if i=j then 1 else 0 := by
    by_cases hij : i=j
    · subst j
      simp only [if_true,scaledCardinal]
      have hsq := Real.sq_sqrt (hw i).le
      field_simp [hs,hR i,(Real.sqrt_pos.mpr (hw i)).ne']
      nlinarith only [congrArg (fun z : ℝ => (signedScale c)^2 * ((removeFactor c i).eval (c.x i:ℝ))^2 * z) hsq]
    · simp [hij]
  have hA (a b : ℝ) (p q : ℝ[X]) :
      Lstar c ((C a * p) * (C b * q)) = (a*b) * Lstar c (p*q) := by
    rw [← LstarScale,map_mul]
    congr 1
    ring
  have hzero (i : Fin r) : (poly c).eval (c.x i:ℝ) = 0 := (referenceProducts c i i).1
  constructor
  · intro i j
    rw [basisLower,basisLower,hA]
    unfold Lstar
    simp only [eval_mul]
    rw [hδ,mul_add,hsum]
    unfold upperBlock γ
    rw [←hs2]
    ring
  constructor
  · intro i
    rw [basisLower,basisLast,hA]
    unfold Lstar
    simp only [eval_mul,hzero,mul_zero,sum_const_zero,zero_add]
    unfold column γ
    rw [←hs2]
    ring
  · let i : Fin r := ⟨0,hr⟩
    rw [pow_two,basisLast,hA]
    unfold Lstar
    simp only [eval_mul,hzero,mul_zero,sum_const_zero,zero_add]
    rw [←pow_two (poly c),(physicalSignedBlocks c hpos i).1]
    unfold ξ
    rw [←hs2]
    ring

/-- Homogeneous Euclidean radius of a perturbation in the normalized basis. -/
def blockSize {r : ℕ} (x : Fin r → ℝ) (s : ℝ) := Real.sqrt ((∑ i, (x i)^2) + s^2)

theorem blockSizeBounds {r : ℕ} (x : Fin r → ℝ) (s : ℝ) :
    (blockSize x s)^2 = (∑ i, (x i)^2)+s^2 ∧ |s| ≤ blockSize x s ∧
    ∀ i, |x i| ≤ blockSize x s := by
  have hn : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hs : 0 ≤ blockSize x s := Real.sqrt_nonneg _
  have he : (blockSize x s)^2 = (∑ i, (x i)^2)+s^2 := Real.sq_sqrt (add_nonneg hn (sq_nonneg _))
  refine ⟨he,?_,?_⟩
  · exact (sq_le_sq₀ (abs_nonneg _) hs).mp (by rw [sq_abs,he]; linarith)
  · intro i
    have hi : (x i)^2 ≤ ∑ j, (x j)^2 := single_le_sum (f:=fun j => (x j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
    exact (sq_le_sq₀ (abs_nonneg _) hs).mp (by rw [sq_abs,he]; linarith [sq_nonneg s])

/-- Extends a rowwise absolute bound to a homogeneous, finite-dimensional
bilinear estimate. -/
theorem rowSumBound {r : ℕ} (f : Fin r → ℝ) (D : ℝ) (h : ∀ i, |f i| ≤ D) :
    |∑ i, f i| ≤ r*D := by
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using (sum_le_sum (s:=univ) (f:=fun i => |f i|) (g:=fun _ => D) (fun i _ => h i))

def blockForm {r} (c : Config r) (x : Fin r → ℝ) (s : ℝ) (y : Fin r → ℝ) (t : ℝ) :=
  (∑ i, ∑ j, x i * upperBlock c i j * y j) +
    s*(∑ i, column c i * y i)+t*(∑ i, column c i * x i)

theorem blockFormBound {r} (c : Config r) (x y : Fin r → ℝ) (s t A E : ℝ)
    (hA : 0 ≤ A) (hE : 0 ≤ E) (h1 : E ≤ 1)
    (hB : ∀ i j, |upperBlock c i j| ≤ A*E^2) (hk : ∀ i, |column c i| ≤ A*E) :
    |blockForm c x s y t| ≤ ((r:ℝ)^2+2*r)*A*E*blockSize x s*blockSize y t := by
  let X := blockSize x s
  let Y := blockSize y t
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  obtain ⟨_,hs,hx⟩ := blockSizeBounds x s
  obtain ⟨_,ht,hy⟩ := blockSizeBounds y t
  have upper : |∑ i, ∑ j, x i * upperBlock c i j * y j| ≤ r*(r*(X*(A*E)*Y)) := by
    apply rowSumBound
    intro i
    apply rowSumBound
    intro j
    rw [abs_mul,abs_mul]
    have hb := (hB i j).trans (mul_le_mul_of_nonneg_left (by nlinarith : E^2 ≤ E) hA)
    exact mul_le_mul (mul_le_mul (hx i) hb (abs_nonneg _) hX) (hy j) (abs_nonneg _) (by positivity)
  have bound (v : Fin r → ℝ) (R : ℝ) (hv : ∀ i, |v i| ≤ R) :
      |∑ i, column c i * v i| ≤ r*(A*E*R) := by
    apply rowSumBound
    intro i
    rw [abs_mul]
    exact mul_le_mul (hk i) (hv i) (abs_nonneg _) (mul_nonneg hA hE)
  have left : |s*(∑ i, column c i * y i)| ≤ X*(r*(A*E*Y)) := by
    rw [abs_mul]
    exact mul_le_mul hs (bound y Y hy) (abs_nonneg _) hX
  have right : |t*(∑ i, column c i * x i)| ≤ Y*(r*(A*E*X)) := by
    rw [abs_mul]
    exact mul_le_mul ht (bound x X hx) (abs_nonneg _) hY
  unfold blockForm
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add upper left)) right).trans_eq
    (by dsimp [X,Y]; ring))

/-- Applying the entry estimates to the actual normalized measured form gives
a coercivity radius independent of gaps and weights. -/
theorem normalizedCoercivity {r} (c : Config r) {floor T : ℝ} (_hfloor : 0 < floor)
    (hlo : floor ≤ 1) (hα : floor ≤ ξ c)
    (hs : ∀ (x y : Fin r → ℝ) (s t : ℝ),
      |blockForm c x s y t| ≤ T*blockSize x s*blockSize y t) (hT : T ≤ floor/2)
    (x : Fin r → ℝ) (s : ℝ) :
    (floor/2)*(blockSize x s)^2 ≤ (∑ i, (x i)^2)+(ξ c)*s^2+blockForm c x s x s := by
  have hb := (abs_le.mp (hs x x s s)).1
  have he := (blockSizeBounds x s).1
  have hp : 0 ≤ ∑ i, (x i)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hq := mul_le_mul_of_nonneg_right hlo hp
  have hσ := mul_le_mul_of_nonneg_right hα (sq_nonneg s)
  have hτ := mul_le_mul_of_nonneg_right hT (sq_nonneg (blockSize x s))
  nlinarith only [congrArg (fun z : ℝ => floor*z) he,hq,hσ,hτ,hb]

def normEnergy {r} (c : Config r) (x : Fin r → ℝ) (s : ℝ) :=
  dotProduct x x + ξ c * s^2 + blockForm c x s x s

def minEnergy {r} (c : Config r) :=
  sInf {e : ℝ | ∃ (x : Fin r → ℝ) (s : ℝ),
    dotProduct (normalizedAnchor c) x + s = 1 ∧ e = normEnergy c x s}

theorem blockFormAddLeft {r} (c : Config r) (x h y : Fin r → ℝ) (s t u : ℝ) :
    blockForm c (x+h) (s+t) y u = blockForm c x s y u + blockForm c h t y u := by
  simp only [blockForm,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

theorem blockFormAddRight {r} (c : Config r) (x y h : Fin r → ℝ) (s t u : ℝ) :
    blockForm c x s (y+h) (t+u) = blockForm c x s y t + blockForm c x s h u := by
  simp only [blockForm,Pi.add_apply,add_mul,mul_add,sum_add_distrib]
  ring

theorem trialIdentity {r} (c : Config r) (v : Fin r → ℝ) (hv : dotProduct v v = 1)
    {f p : ℝ} (hf : f = ξ c * p) (h1 : f+p=1) (x : Fin r → ℝ) (s : ℝ)
    (hfeas : dotProduct v x + s = 1) :
    let x₀ := f • v
    let h := x-x₀
    let t := s-p
    normEnergy c x s = normEnergy c x₀ p + normEnergy c h t +
      blockForm c x₀ p h t + blockForm c h t x₀ p := by
  dsimp only
  let x₀ := f • v
  let h := x-x₀
  let t := s-p
  have hs : s = p+t := by dsimp [t]; ring
  have hx : x = x₀+h := by dsimp [h]; abel
  have hvv : dotProduct v x₀ = f := by simp [x₀,dotProduct_smul,hv]
  have he : dotProduct v h + t = 0 := by
    rw [hx,hs,dotProduct_add,hvv] at hfeas
    linarith
  change normEnergy c x s = normEnergy c x₀ p + normEnergy c h t + blockForm c x₀ p h t +
    blockForm c h t x₀ p
  conv_lhs => rw [hx,hs]
  simp only [normEnergy,add_dotProduct,dotProduct_add,blockFormAddLeft,blockFormAddRight]
  have hd1 : dotProduct x₀ h = f*dotProduct v h := smul_dotProduct f v h
  rw [dotProduct_comm h x₀,hd1]
  rw [hf]
  nlinarith only [congrArg (fun z : ℝ => ξ c * p * z) he]

theorem trialRadius {r} (v : Fin r → ℝ) (hv : dotProduct v v = 1)
    {f p : ℝ} (hf : 0 ≤ f) (hp : 0 ≤ p) (h1 : f+p = 1) :
    blockSize (f • v) p ≤ 1 := by
  have he := (blockSizeBounds (f • v) p).1
  have hsum : ∑ i, ((f • v) i)^2 = f^2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow,←mul_sum]
    have hv' : ∑ i, v i^2 = 1 := by simpa [dotProduct,pow_two] using hv
    rw [hv',mul_one]
  rw [hsum] at he
  nlinarith [mul_nonneg hf hp, sq_nonneg (f+p), congrArg (fun z : ℝ => z^2) h1]

theorem trialCorrection {r} (c : Config r) {f p B : ℝ} (hf : 0 ≤ f) (hp : 0 ≤ p)
    (h1 : f+p=1) (hα : ξ c * p = f)
    (hv : dotProduct (normalizedAnchor c) (normalizedAnchor c) = 1)
    (hB : ∀ i j, |upperBlock c i j| ≤ B)
    (hcost : cost c ≠ 0)
    (hf' : f = profile (ξ c))
    (hk : (∑ i, normalizedAnchor c i * column c i) =
      -(γ c)*(∑ i, leverage c i * ((c.z:ℝ)-(c.x i:ℝ)) * price c (removeFactor c i * poly c))) :
    |normEnergy c (f • normalizedAnchor c) p - corrected c| ≤ (r:ℝ)^2*B := by
  let v := normalizedAnchor c
  let x := f • v
  have hrad := trialRadius v hv hf hp h1
  have hsmall (i : Fin r) : |x i| ≤ 1 := ((blockSizeBounds x p).2.2 i).trans hrad
  have hup : |∑ i, ∑ j, x i*upperBlock c i j*x j| ≤ (r:ℝ)^2*B := by
    have h0 : 0 ≤ B := by
      by_cases hr : 0<r
      · exact (abs_nonneg _).trans (hB ⟨0,hr⟩ ⟨0,hr⟩)
      · have : r=0 := by omega
        subst r
        simp at hv
    have h : |∑ i, ∑ j, x i*upperBlock c i j*x j| ≤ (r:ℝ)*(r*B) := by
      apply rowSumBound
      intro i
      apply rowSumBound
      intro j
      rw [abs_mul,abs_mul]
      simpa using mul_le_mul (mul_le_mul (hsmall i) (hB i j) (abs_nonneg _) zero_le_one)
        (hsmall j) (abs_nonneg _) (by simpa using h0 : 0 ≤ 1*B)
    exact h.trans_eq (by ring)
  have hxx : dotProduct x x = f^2 := by simp [x,smul_dotProduct,dotProduct_smul,hv,v,pow_two]
  have hcx : (∑ i, column c i * x i) = f*∑ i, normalizedAnchor c i*column c i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp [x,v,mul_comm,mul_assoc,mul_left_comm]
  have hid : γ c * cost c = ξ c := by unfold γ ξ; ring
  have hgf : p * γ c = f / cost c := (eq_div_iff hcost).2 (by rw [mul_assoc,hid,mul_comm,hα])
  have hbase : f^2 + ξ c*p^2 = f := by
    nlinarith only [congrArg (fun z : ℝ => f*z) h1, congrArg (fun z : ℝ => z*p) hα]
  change |normEnergy c x p - corrected c| ≤ _
  unfold normEnergy blockForm corrected
  rw [hxx,hbase,hcx,hk,←hf']
  convert hup using 1
  congr 1
  have ham : ∀ q : ℝ, p * (f*(-γ c*q)) = -(f^2*q/cost c) := by
    intro q
    calc _ = -(f*(p*γ c)*q) := by ring
         _ = _ := by rw [hgf]; ring
  simp only [ham]
  rw [←sum_div]
  ring

/-- For the actual finite measured Gram, a second-order interval enclosing the
normalized variational mass. The radius and error constants are explicit. -/
theorem minEnergyRemainder {r} (c : Config r) {floor T E b f p : ℝ}
    (hfloor : 0<floor) (hfloor1 : floor ≤ 1) (hαlo : floor ≤ ξ c)
    (hT : 0 ≤ T) (hE : 0 ≤ E) (hsmall : T*E ≤ floor/2)
    (hv : dotProduct (normalizedAnchor c) (normalizedAnchor c) = 1)
    (hf : 0 ≤ f) (hp : 0 ≤ p) (h1 : f+p=1) (ha : f=ξ c*p)
    (hbound : ∀ (x y : Fin r → ℝ) (s t : ℝ),
      |blockForm c x s y t| ≤ (T*E)*blockSize x s*blockSize y t)
    (htrial : |normEnergy c (f • normalizedAnchor c) p - corrected c| ≤ b*E^2) :
    |minEnergy c - corrected c| ≤ (b+2*T^2/floor)*E^2 := by
  let v := normalizedAnchor c
  let x₀ := f • v
  let e₀ := normEnergy c x₀ p
  let W := {e : ℝ | ∃ (x : Fin r → ℝ) (s : ℝ),
    dotProduct v x + s = 1 ∧ e = normEnergy c x s}
  have hw : e₀ ∈ W := by
    refine ⟨x₀,p,?_,rfl⟩
    simpa [x₀,v,dotProduct_smul,hv] using h1
  have hrad : blockSize x₀ p ≤ 1 := trialRadius v hv hf hp h1
  have hn : 0 ≤ T*E := mul_nonneg hT hE
  have lo : ∀ q ∈ W, e₀ - 2*T^2*E^2/floor ≤ q := by
    rintro q ⟨x,s,hq,rfl⟩
    let h := x-x₀
    let t := s-p
    let H := blockSize h t
    have hH : 0 ≤ H := Real.sqrt_nonneg _
    have HL : -(T*E*H) ≤ blockForm c x₀ p h t := by
      have hbr := (abs_le.mp (hbound x₀ h p t)).1
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad hn) hH
      linarith only [hh,hbr]
    have HR : -(T*E*H) ≤ blockForm c h t x₀ p := by
      have hbr := (abs_le.mp (hbound h x₀ t p)).1
      have hh := mul_le_mul_of_nonneg_left hrad (mul_nonneg hn hH)
      linarith only [hh,hbr]
    have HD : (floor/2)*H^2 ≤ normEnergy c h t := by
      simpa only [normEnergy,dotProduct,pow_two,H] using
        normalizedCoercivity c hfloor hfloor1 hαlo hbound hsmall h t
    have split : normEnergy c x s = e₀ + normEnergy c h t +
        blockForm c x₀ p h t + blockForm c h t x₀ p :=
      trialIdentity c v hv ha h1 x s hq
    have sq : 0 ≤ floor/2 * H^2 - 2*(T*E*H) + 2*T^2*E^2/floor := by
      have hid : floor/2 * H^2 - 2*(T*E*H) + 2*T^2*E^2/floor =
          (floor*H-2*T*E)^2/(2*floor) := by field_simp; ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) (by positivity)
    linarith only [split,HD,HL,HR,sq]
  have lb : e₀-2*T^2*E^2/floor ≤ sInf W := le_csInf ⟨_,hw⟩ lo
  have ub : sInf W ≤ e₀ := csInf_le ⟨_,lo⟩ hw
  change |sInf W - corrected c| ≤ _
  obtain ⟨hl,hu⟩ := abs_le.mp htrial
  change -(b*E^2) ≤ e₀-corrected c at hl
  change e₀-corrected c ≤ b*E^2 at hu
  have hnterm : 0 ≤ 2*T^2*E^2/floor := by positivity
  rw [show (b+2*T^2/floor)*E^2 = b*E^2 + 2*T^2*E^2/floor by ring,abs_le]
  constructor <;> linarith only [lb,ub,hl,hu,hnterm]

/-- Uniform second-order expansion for the normalized measured Gram minimum,
with constants quantified before the nodes, weights and widths. -/
theorem uniformVariationalResolution (r : ℕ) (hr : 0 < r) (M low l u : ℝ)
    (hc : 0 < low) (hM : low ≤ M) (hl : 0 < l) (hu : l ≤ u) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧ ∀ c : Config r,
    Function.Injective c.x → (∀ i, c.z ≠ c.x i) → (∀ i, 0 < (c.x i:ℝ)) →
    (∀ i, 0 < c.w i) → 0 < c.η →
    (∀ j, 1 ≤ j → j ≤ 2*r → c.width j ∈ Set.Icc 0 M) →
    low ≤ c.width (2*r) → ξ c ∈ Set.Icc l u → coupling c < δ →
    |minEnergy c - corrected c| ≤ K*(coupling c)^2 := by
  let m := min (1:ℝ) l
  let N : ℝ := (2*r:ℕ)*(M*2^(2*r))
  let A := (u/low)*N
  let T := ((r:ℝ)^2+2*r)*A
  have hm : 0<m := lt_min zero_lt_one hl
  have hN : 0 ≤ N := by dsimp [N]; have := hc.le.trans hM; positivity
  have hA : 0 ≤ A := mul_nonneg (div_nonneg (hl.le.trans hu) hc.le) hN
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let δ := min (1:ℝ) (m/(2*(T+1)))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  let K := (r:ℝ)^2*A+2*T^2/m
  refine ⟨δ,K,hδ,(by dsimp [K]; positivity),?_⟩
  intro c hx hz hpos hw hη hwidth htop hξ hsmall
  obtain ⟨hS,_,hP⟩ := normalizationPositive c hr hx hz hw
  have hd : 0 < d2 c := div_pos (sq_pos_of_ne_zero hP) hS
  have hprice := htop.trans (topPrice c hr (fun j hj h => (hwidth j hj h).1))
  have hg := uniformGammaBound c hr (fun j hj h => (hwidth j hj h).1) hc htop hξ.2 hη.le hd
  have hAc : |γ c| * N ≤ A := mul_le_mul_of_nonneg_right hg hN
  obtain ⟨hc1,hc2,hk⟩ := weightedBlockEstimates c hr hx hz hw hpos M hwidth
  obtain ⟨_,_,hsum,_,hcap⟩ := normalizedGeometry c hr hx hz hw
  have hE : 0 ≤ coupling c := (abs_nonneg _).trans (hcap ⟨0,hr⟩)
  have hfirst : coupling c ≤ 1 := hsmall.le.trans (min_le_left ..)
  have hsecond : coupling c ≤ m/(2*(T+1)) := hsmall.le.trans (min_le_right ..)
  have hsmall' : T*coupling c ≤ m/2 := by
    have hh := (le_div_iff₀ (by positivity : 0<2*(T+1))).mp hsecond
    nlinarith
  have hcol (i : Fin r) : |column c i| ≤ A*coupling c :=
    (hc1 i).trans (mul_le_mul_of_nonneg_right hAc hE)
  have hblk (i j : Fin r) : |upperBlock c i j| ≤ A*(coupling c)^2 :=
    (hc2 i j).trans (mul_le_mul_of_nonneg_right hAc (sq_nonneg _))
  have hv : dotProduct (normalizedAnchor c) (normalizedAnchor c) = 1 := by
    simpa [dotProduct,pow_two] using hsum
  let f := profile (ξ c)
  let p := 1/(1+ξ c)
  have ha : 0 < ξ c := hl.trans_le hξ.1
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hf : 0 ≤ f := by dsimp [f,profile]; positivity
  have h1 : f+p=1 := by dsimp [f,profile,p]; field_simp; ring
  have hcpl : f = ξ c*p := by dsimp [f,profile,p]; ring
  have hb := trialCorrection c hf hp h1 hcpl.symm hv hblk (hc.trans_le hprice).ne' rfl hk
  have htrial : |normEnergy c (f • normalizedAnchor c) p - corrected c| ≤
      ((r:ℝ)^2*A)*(coupling c)^2 := by simpa only [mul_assoc] using hb
  apply minEnergyRemainder c hm (min_le_left ..) ((min_le_right ..).trans hξ.1)
    hT hE hsmall' hv hf hp h1 hcpl _ htrial
  intro x y s t
  exact blockFormBound c x y s t A (coupling c) hA hE hfirst hblk hcol

/-- If a point improves on the explicit feasible trial, its Euclidean
displacement is linear in the perturbation size. This includes the normalized
minimizer and gives a uniform lower bound on its last coefficient. -/
theorem improvingPointDistance {r} (c : Config r) {floor T E f p : ℝ}
    (hfloor : 0<floor) (hfloor1 : floor ≤ 1) (hαlo : floor ≤ ξ c)
    (hT : 0 ≤ T) (hE : 0 ≤ E) (hsmall : T*E ≤ floor/2)
    (hv : dotProduct (normalizedAnchor c) (normalizedAnchor c) = 1)
    (hf : 0 ≤ f) (hp : 0 ≤ p) (h1 : f+p=1) (ha : f=ξ c*p)
    (hbound : ∀ (x y : Fin r → ℝ) (s t : ℝ),
      |blockForm c x s y t| ≤ (T*E)*blockSize x s*blockSize y t)
    (x : Fin r → ℝ) (s : ℝ) (hnorm : dotProduct (normalizedAnchor c) x+s=1)
    (hgood : normEnergy c x s ≤ normEnergy c (f • normalizedAnchor c) p) :
    blockSize (x-f • normalizedAnchor c) (s-p) ≤ 4*T*E/floor := by
  let v := normalizedAnchor c
  let x₀ := f • v
  let h := x-x₀
  let t := s-p
  let H := blockSize h t
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hrad : blockSize x₀ p ≤ 1 := trialRadius v hv hf hp h1
  have hn := mul_nonneg hT hE
  have hl : -(T*E*H) ≤ blockForm c x₀ p h t := by
    have hbr := (abs_le.mp (hbound x₀ h p t)).1
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrad hn) hH
    linarith only [hh,hbr]
  have hr' : -(T*E*H) ≤ blockForm c h t x₀ p := by
    have hbr := (abs_le.mp (hbound h x₀ t p)).1
    have hh := mul_le_mul_of_nonneg_left hrad (mul_nonneg hn hH)
    linarith only [hh,hbr]
  have HD : (floor/2)*H^2 ≤ normEnergy c h t := by
    simpa only [normEnergy,dotProduct,pow_two,H] using normalizedCoercivity c hfloor hfloor1 hαlo hbound hsmall h t
  have split : normEnergy c x s = normEnergy c x₀ p + normEnergy c h t +
      blockForm c x₀ p h t + blockForm c h t x₀ p :=
    trialIdentity c v hv ha h1 x s hnorm
  change normEnergy c x s ≤ normEnergy c x₀ p at hgood
  change H ≤ _
  rw [le_div_iff₀ hfloor]
  by_cases h0 : H=0
  · rw [h0,zero_mul]; positivity
  · have hgt := lt_of_le_of_ne hH (Ne.symm h0)
    apply le_of_mul_le_mul_right _ hgt
    nlinarith only [HD,hl,hr',split,hgood]

/-- From the displacement alone we obtain a positive leading coefficient and
a gap-independent bound on the l¹ norm of the coefficients of the monic
polynomial P + Σ (xᵢ scaledCardinalᵢ/s) Rᵢ. -/
theorem monicRecoveryBounds {r} (c : Config r) (v x : Fin r → ℝ) {f p s D E : ℝ}
    (hD : blockSize (x-f • v) (s-p) ≤ D)
    (hsmall : D ≤ p/2) (hD1 : D ≤ 1) (hp : 0 < p)
    (hradius : blockSize (f • v) p ≤ 1)
    (hcap : ∀ i, |scaledCardinal c i| ≤ E) (hE : 0 ≤ E) :
    p/2 ≤ s ∧ 0<s ∧ (∑ i, |x i * scaledCardinal c i / s|) ≤ r*(4*E/p) := by
  have hs := (abs_le.mp ((blockSizeBounds (x-f • v) (s-p)).2.1.trans hD)).1
  have hsp : p/2 ≤ s := by linarith
  have hpos : 0<s := lt_of_lt_of_le (by linarith) hsp
  refine ⟨hsp,hpos,?_⟩
  have hrow (i : Fin r) : |x i| ≤ 2 := by
    have h₀ := ((blockSizeBounds (f • v) p).2.2 i).trans hradius
    have hh := ((blockSizeBounds (x-f • v) (s-p)).2.2 i).trans (hD.trans hD1)
    change |x i-(f • v) i| ≤ 1 at hh
    have he : x i = (x i-(f • v) i)+(f • v) i := by ring
    calc _ = |(x i-(f • v) i)+(f • v) i| := congrArg abs he
         _ ≤ _ := (abs_add_le ..).trans (by linarith only [h₀,hh])
  calc _ ≤ ∑ _i : Fin r, 4*E/p := by
         apply sum_le_sum
         intro i _
         rw [abs_div,abs_mul,abs_of_pos hpos,div_le_iff₀ hpos]
         have hnum := mul_le_mul (hrow i) (hcap i) (abs_nonneg _) (by norm_num)
         have hscale := mul_le_mul_of_nonneg_left hsp (by positivity : 0 ≤ 4*E/p)
         have he : 4*E/p*(p/2) = 2*E := by field_simp; ring
         exact hnum.trans (he.symm.le.trans hscale)
       _ = _ := by simp

def basisCombination {r} (c : Config r) (x : Fin r → ℝ) (s : ℝ) : ℝ[X] :=
  (∑ i, C (x i)*basisLower c i) + C s * basisLast c

theorem monicRecoveryIdentity {r} (c : Config r) (x : Fin r → ℝ) (s : ℝ)
    (hs : s ≠ 0) (hd : signedScale c ≠ 0) :
    C (signedScale c/s) * basisCombination c x s =
      poly c + ∑ i, C (x i * scaledCardinal c i / s) * removeFactor c i := by
  unfold basisCombination basisLower basisLast
  rw [mul_add,mul_sum,add_comm]
  congr 1
  · rw [←mul_assoc,←mul_assoc,←map_mul,←map_mul]
    simp [hs,hd]
  · apply sum_congr rfl
    intro i _
    rw [←mul_assoc,←mul_assoc,←map_mul,←map_mul]
    congr 2
    field_simp
    ring


/-- A single data-independent coupling radius controls both coercivity and
physical recovery of every normalized point whose energy improves on the trial. -/
theorem uniformRecoveryWindow (r : ℕ) (hr : 0 < r) (a b M low l u : ℝ)
    (ha0 : 0<a) (hb1 : b<1) (hc : 0 < low) (hM : low ≤ M) (hl : 0 < l) (hu : l ≤ u) :
    ∃ δ : ℝ, 0<δ ∧ ∀ c : Config r,
    Function.Injective c.x → (∀ i, c.z ≠ c.x i) →
    (∀ i, (c.x i:ℝ) ∈ Set.Icc a b) → (∀ i, 0 < c.w i) → 0 < c.η →
    (∀ j, 1 ≤ j → j ≤ 2*r → c.width j ∈ Set.Icc 0 M) →
    low ≤ c.width (2*r) → ξ c ∈ Set.Icc l u → coupling c < δ →
    (∀ (x : Fin r → ℝ) (s : ℝ), (min 1 l / 2)*(blockSize x s)^2 ≤ normEnergy c x s) ∧
    ∀ (x : Fin r → ℝ) (s : ℝ), dotProduct (normalizedAnchor c) x+s=1 →
      normEnergy c x s ≤ normEnergy c ((profile (ξ c)) • normalizedAnchor c) (1/(1+ξ c)) →
      0<s ∧ (∑ i, |x i * scaledCardinal c i / s|) < min a (1-b) := by
  let m := min (1:ℝ) l
  let N : ℝ := (2*r:ℕ)*(M*2^(2*r))
  let A := (u/low)*N
  let T := ((r:ℝ)^2+2*r)*A
  let d := min a (1-b)
  have hd : 0<d := lt_min ha0 (by linarith)
  have hm : 0<m := lt_min zero_lt_one hl
  have hN : 0 ≤ N := by dsimp [N]; have := hc.le.trans hM; positivity
  have hA : 0 ≤ A := mul_nonneg (div_nonneg (hl.le.trans hu) hc.le) hN
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hU : 0<u := hl.trans_le hu
  have hL : 0<1+u := by positivity
  let δ := min (1:ℝ) (min (m/(8*(T+1)*(1+u))) (d/(4*((r:ℝ)+1)*(1+u))))
  have hδ : 0<δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ,hδ,?_⟩
  intro c hx hz hloc hw hη hwidth htop hξ heps
  have hpos (i : Fin r) := ha0.trans_le (hloc i).1
  obtain ⟨hS,_,hP⟩ := normalizationPositive c hr hx hz hw
  have hd2 : 0 < d2 c := div_pos (sq_pos_of_ne_zero hP) hS
  have hg := uniformGammaBound c hr (fun j hj h => (hwidth j hj h).1) hc htop hξ.2 hη.le hd2
  have hAc : |γ c| * N ≤ A := mul_le_mul_of_nonneg_right hg hN
  obtain ⟨hc1,hc2,_⟩ := weightedBlockEstimates c hr hx hz hw hpos M hwidth
  obtain ⟨_,_,hsum,_,hcap⟩ := normalizedGeometry c hr hx hz hw
  let E := coupling c
  have hE : 0 ≤ E := (abs_nonneg _).trans (hcap ⟨0,hr⟩)
  have hE1 : E ≤ 1 := heps.le.trans (min_le_left ..)
  have hE2 : E < m/(8*(T+1)*(1+u)) := heps.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hE3 : E < d/(4*((r:ℝ)+1)*(1+u)) := heps.trans_le ((min_le_right ..).trans (min_le_right ..))
  have e2 := (lt_div_iff₀ (by positivity : 0<8*(T+1)*(1+u))).mp hE2
  have e3 := (lt_div_iff₀ (by positivity : 0<4*((r:ℝ)+1)*(1+u))).mp hE3
  have hsmall : T*E ≤ m/2 := by nlinarith [mul_nonneg (mul_nonneg hE hT) hU.le,mul_nonneg hE hU.le]
  have hcol (i : Fin r) : |column c i| ≤ A*E := (hc1 i).trans (mul_le_mul_of_nonneg_right hAc hE)
  have hblk (i j : Fin r) : |upperBlock c i j| ≤ A*E^2 := (hc2 i j).trans (mul_le_mul_of_nonneg_right hAc (sq_nonneg _))
  have hbound (x y : Fin r → ℝ) (s t : ℝ) : |blockForm c x s y t| ≤ (T*E)*blockSize x s*blockSize y t :=
    blockFormBound c x y s t A E hA hE hE1 hblk hcol
  have hv : dotProduct (normalizedAnchor c) (normalizedAnchor c) = 1 := by simpa [dotProduct,pow_two] using hsum
  have ha : 0 < ξ c := hl.trans_le hξ.1
  let f := profile (ξ c)
  let p := 1/(1+ξ c)
  have hp : 0 < p := by dsimp [p]; positivity
  have hf : 0 ≤ f := by dsimp [f,profile]; positivity
  have h1 : f+p=1 := by dsimp [f,profile,p]; field_simp; ring
  have hcpl : f = ξ c*p := by dsimp [f,profile,p]; ring
  have hD : 4*T*E/m ≤ p/2 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    change _ ≤ 1/(1+ξ c)
    apply (le_div_iff₀ (by positivity : 0<1+ξ c)).mpr
    have hd' : (4*T*E*2)*(1+ξ c) ≤ m := by
      have huu := mul_le_mul_of_nonneg_left hξ.2 (mul_nonneg (by positivity : 0 ≤ 8*T) hE)
      nlinarith only [huu,e2,mul_nonneg hE hU.le,hE]
    calc _ = ((4*T*E*2)*(1+ξ c))/m := by ring
         _ ≤ 1 := (div_le_one hm).mpr hd'
  constructor
  · intro x s
    simpa only [normEnergy,dotProduct,pow_two] using
      normalizedCoercivity c hm (min_le_left ..) ((min_le_right ..).trans hξ.1) hbound hsmall x s
  · intro x s hnorm hgood
    have dist := improvingPointDistance c hm (min_le_left ..) ((min_le_right ..).trans hξ.1)
      hT hE hsmall hv hf hp.le h1 hcpl hbound x s hnorm hgood
    obtain ⟨_,hs,hsum'⟩ := monicRecoveryBounds c (normalizedAnchor c) x dist hD
      (hD.trans (by linarith : p/2≤1)) hp (trialRadius _ hv hf hp.le h1) hcap hE
    refine ⟨hs,hsum'.trans_lt ?_⟩
    have hv' : 4*E/p = 4*E*(1+ξ c) := by simp [p]
    rw [hv']
    have huu := mul_le_mul_of_nonneg_left hξ.2 (by positivity : 0≤(r:ℝ)*4*E)
    nlinarith only [huu,e3,mul_nonneg hE hU.le,hE]

abbrev Coordinates (r : ℕ) := (Fin r → ℝ) × ℝ

def coordinateEval {r} (c : Config r) : Coordinates r →ₗ[ℝ] ℝ where
  toFun x := dotProduct (normalizedAnchor c) x.1 + x.2
  map_add' x y := by simp [dotProduct_add]; ring
  map_smul' k x := by simp [dotProduct_smul,mul_add]

theorem blockSclLeft {r} (c : Config r) (a : ℝ) (x y : Fin r → ℝ) (s t : ℝ) :
    blockForm c (a • x) (a*s) y t = a * blockForm c x s y t := by
  simp only [blockForm,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem blockSclRight {r} (c : Config r) (a : ℝ) (x y : Fin r → ℝ) (s t : ℝ) :
    blockForm c x s (a • y) (a*t) = a * blockForm c x s y t := by
  simp only [blockForm,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum]
  simp only [mul_assoc,mul_left_comm,mul_comm]

theorem blockSymmetric {r} (c : Config r) (x y : Fin r → ℝ) (s t : ℝ) :
    blockForm c x s y t = blockForm c y t x s := by
  have hb (i j : Fin r) : upperBlock c i j = upperBlock c j i := by
    unfold upperBlock
    rw [mul_comm (removeFactor c i) (removeFactor c j)]
    ring
  have hswap : (∑ i, ∑ j, x i*upperBlock c i j*y j) =
      ∑ j, ∑ i, y j*upperBlock c j i*x i := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    rw [hb]
    ring
  unfold blockForm
  rw [hswap]
  ring

def coordinateGramValue {r} (c : Config r) (x y : Coordinates r) :=
  dotProduct x.1 y.1 + ξ c*x.2*y.2 + blockForm c x.1 x.2 y.1 y.2

def coordinateGram {r} (c : Config r) : Coordinates r →ₗ[ℝ] Coordinates r →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (coordinateGramValue c)
    (by intro x y z; simp [coordinateGramValue,add_dotProduct,blockFormAddLeft]; ring)
    (by intro a x y; simp [coordinateGramValue,smul_dotProduct,blockSclLeft]; ring)
    (by intro x y z; simp [coordinateGramValue,dotProduct_add,blockFormAddRight]; ring)
    (by intro a x y; simp [coordinateGramValue,dotProduct_smul,blockSclRight]; ring)

theorem coordinateGramSym {r} (c : Config r) (x y : Coordinates r) :
    coordinateGram c x y = coordinateGram c y x := by
  change coordinateGramValue c x y = coordinateGramValue c y x
  unfold coordinateGramValue
  rw [dotProduct_comm x.1 y.1,blockSymmetric]
  ring

theorem coordinateGramDiagonal {r} (c : Config r) (x : Coordinates r) :
    coordinateGram c x x = normEnergy c x.1 x.2 := by
  change coordinateGramValue c x x = normEnergy c x.1 x.2
  simp [coordinateGramValue,normEnergy,pow_two,mul_assoc]

theorem sizeZero {r} (x : Coordinates r) (h : blockSize x.1 x.2 = 0) : x = 0 := by
  obtain ⟨_,ht,hx⟩ := blockSizeBounds x.1 x.2
  apply Prod.ext
  · funext i
    exact abs_nonpos_iff.mp ((hx i).trans_eq h)
  · exact abs_nonpos_iff.mp (ht.trans_eq h)

/-- Coercivity constructs the unique normalized minimizing coordinate by actual
finite-dimensional duality. The positive minimum is attained and the coordinate
reproduces evaluation on every polynomial represented in the basis. -/
theorem attainedReproducer {r} (c : Config r) {m : ℝ} (hm : 0<m)
    (hcoer : ∀ (x : Fin r → ℝ) (s : ℝ), m*(blockSize x s)^2 ≤ normEnergy c x s) :
    ∃ X : Coordinates r, coordinateEval c X = 1 ∧ 0 < minEnergy c ∧
      normEnergy c X.1 X.2 = minEnergy c ∧
      (∀ Y : Coordinates r, coordinateGram c X Y = minEnergy c * coordinateEval c Y) ∧
      (∀ Y : Coordinates r, coordinateEval c Y = 1 → minEnergy c ≤ normEnergy c Y.1 Y.2) := by
  classical
  let G := coordinateGram c
  let F := coordinateEval c
  have pos (x : Coordinates r) (hx : x ≠ 0) : 0 < G x x := by
    have hn := mt (sizeZero x) hx
    exact (mul_pos hm (sq_pos_of_ne_zero hn)).trans_le
      ((hcoer x.1 x.2).trans_eq (coordinateGramDiagonal c x).symm)
  have hinj : Function.Injective G := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x h
    by_contra hn
    exact (pos x hn).ne' (by rw [h]; rfl)
  have hsurj : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj
  obtain ⟨K,hK⟩ := hsurj F
  have hFne : F ≠ 0 := by
    intro h
    have h1 := congrArg (fun L : Coordinates r →ₗ[ℝ] ℝ => L (0,1)) h
    simp [F,coordinateEval] at h1
  have hKne : K ≠ 0 := by rintro rfl; exact hFne (by simpa using hK.symm)
  let t := F K
  have ht : 0<t := by simpa [hK,t] using pos K hKne
  let X := t⁻¹ • K
  let q := t⁻¹
  have hX : F X = 1 := by simp [X,t,ht.ne',show F K ≠ 0 from ht.ne']
  have repr (Y : Coordinates r) : G X Y = q * F Y := by
    simp [G,X,q,show coordinateGram c K = F from hK]
  have eqX : normEnergy c X.1 X.2 = q :=
    (coordinateGramDiagonal c X).symm.trans ((repr X).trans (by rw [hX,mul_one]))
  have optimal (Y : Coordinates r) (hY : F Y = 1) : q ≤ normEnergy c Y.1 Y.2 := by
    let Z := Y-X
    have hZ : F Z=0 := by simp [Z,hY,hX]
    have hXZ : G X Z = 0 := by rw [repr,hZ,mul_zero]
    have hZX : G Z X = 0 := (coordinateGramSym c Z X).trans hXZ
    have hnn : 0 ≤ G Z Z := by
      rw [show G Z Z = _ from coordinateGramDiagonal c Z]
      exact (mul_nonneg hm.le (sq_nonneg _)).trans (hcoer Z.1 Z.2)
    have hsplit : G Y Y = q + G Z Z := by
      conv_lhs => rw [show Y=X+Z by dsimp [Z]; abel]
      simp [map_add,hXZ,hZX,show G X X=q from (coordinateGramDiagonal c X).trans eqX]
    rw [←coordinateGramDiagonal c Y]
    change q ≤ G Y Y
    rw [hsplit]; linarith
  have hmin : minEnergy c = q := by
    apply le_antisymm
    · apply csInf_le
      · exact ⟨q, fun e ⟨x,s,hh,he⟩ => he ▸ optimal (x,s) hh⟩
      · exact ⟨X.1,X.2,hX,eqX.symm⟩
    · apply le_csInf
      · exact ⟨q,X.1,X.2,hX,eqX.symm⟩
      · rintro e ⟨x,s,hh,rfl⟩
        exact optimal (x,s) hh
  rw [hmin]
  exact ⟨X,hX,inv_pos.mpr ht,eqX,repr,optimal⟩

end T3
#print axioms T3.signedRow
#print axioms T3.vertexRows
#print axioms T3.integratedPolynomial
#print axioms T3.vertexPolynomialBound
#print axioms T3.majorantContact
#print axioms T3.squareContacts
#print axioms T3.signAtSucc
#print axioms T3.rootProductSigned
#print axioms T3.rootPolyAppend
#print axioms T3.rootPolyDegree
#print axioms T3.finiteContactDetermination
#print axioms T3.rootPolyZero
#print axioms T3.squarePolyEval
#print axioms T3.squarePolyDegree
#print axioms T3.squarePolyStrict
#print axioms T3.polyIntegrable
#print axioms T3.uniqueOptimizerFromVertex
#print axioms T3.christoffelFromQuadrature
#print axioms T3.perturbationRootLocation
#print axioms T3.perturbationRootInterior
#print axioms T3.rootCoeffBound
#print axioms T3.rootProdFactors
#print axioms T3.monicFactorList
#print axioms T3.signedRootProduct
#print axioms T3.signedPerturbationNeg
#print axioms T3.priceNeg
#print axioms T3.physicalSignedBlocks
#print axioms T3.factorSeparation
#print axioms T3.normalizationPositive
#print axioms T3.normalizedGeometry
#print axioms T3.rawBlockBound
#print axioms T3.weightedBlockEstimates
#print axioms T3.topPrice
#print axioms T3.uniformGammaBound
#print axioms T3.signedPerturbationScale
#print axioms T3.LstarMoment
#print axioms T3.LstarScale
#print axioms T3.referenceProducts
#print axioms T3.normalizedGram
#print axioms T3.blockSizeBounds
#print axioms T3.rowSumBound
#print axioms T3.blockFormBound
#print axioms T3.normalizedCoercivity
#print axioms T3.blockFormAddLeft
#print axioms T3.blockFormAddRight
#print axioms T3.trialIdentity
#print axioms T3.trialRadius
#print axioms T3.trialCorrection
#print axioms T3.minEnergyRemainder
#print axioms T3.uniformVariationalResolution
#print axioms T3.improvingPointDistance
#print axioms T3.monicRecoveryBounds
#print axioms T3.monicRecoveryIdentity
#print axioms T3.uniformRecoveryWindow
#print axioms T3.blockSclLeft
#print axioms T3.blockSclRight
#print axioms T3.blockSymmetric
#print axioms T3.coordinateGramSym
#print axioms T3.coordinateGramDiagonal
#print axioms T3.sizeZero
#print axioms T3.attainedReproducer
