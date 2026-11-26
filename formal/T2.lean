import Mathlib.Analysis.Convex.Radon
import ExponentialZeros
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-data normalization and the full quantitative target of manuscript Theorem 2.
Survival coordinate y=exp(-K) bijects the physical half-line onto (0,1].
The closure [0,1] allows an infinitely fast atom only at 0. -/
namespace T2
open Set MeasureTheory
open scoped BigOperators
noncomputable section

def annihilator {r : ℕ} (x : Fin r → ℝ) (z : ℝ) := ∏ i, (z - x i)

def slope {r : ℕ} (x : Fin r → ℝ) (i : Fin r) :=
  ∏ j ∈ Finset.univ.erase i, (x i - x j)

def cardinalAt {r : ℕ} (x : Fin r → ℝ) (z : ℝ) (i : Fin r) :=
  annihilator x z / ((z - x i) * slope x i)

def massScale {r : ℕ} (x w : Fin r → ℝ) (z : ℝ) :=
  (∑ i, (cardinalAt x z i)^2 / w i)⁻¹

def gapScale {r : ℕ} (x w : Fin r → ℝ) (z : ℝ) :=
  (annihilator x z)^2 * massScale x w z

def design {n : ℕ} (r : ℕ) (t σ : Fin n → ℝ) (k : ℝ) :=
  sInf {a : ℝ | ∃ I : Finset (Fin n), I.card = 2*r ∧
    a = ((2*r).factorial : ℝ) * ∑ j ∈ I,
      σ j / (Real.exp (-k*t j) * |t j * ∏ i ∈ I.erase j, (t j - t i)|)}

def fits {r n : ℕ} (t σ : Fin n → ℝ) (k η : ℝ) (x w : Fin r → ℝ)
    (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Icc (0:ℝ) 1)ᶜ = 0 ∧
    ∀ j, |(∫ y : ℝ, y ^ (t j) ∂μ) -
      ∑ i, w i * Real.exp (-(k+x i) * t j)| ≤ η * σ j

def physical (μ : Measure ℝ) : Prop := μ ({0} : Set ℝ) = 0

def profile (ξ : ℝ) := ξ / (1+ξ)

def massValues {r n : ℕ} (t σ : Fin n → ℝ) (k η : ℝ) (x w : Fin r → ℝ) (z : ℝ) :=
  {p : ℝ | ∃ μ : Measure ℝ, fits t σ k η x w μ ∧ physical μ ∧
    p = μ.real {Real.exp (-(k+z))}}

/-- Complete uniform theorem target. All quantified constants precede moving configurations.
The atomic witness has positive anchor mass and finite physical support of size at most r+1.
The compact upper bound includes every probability law, not just atomic competitors. -/
def Theorem2Statement : Prop :=
  ∀ (r n : ℕ) (_ : 0 < r) (_ : 2*r ≤ n) (k : ℝ) (_ : 0 < k)
    (t σ : Fin n → ℝ) (_ : StrictMono t) (_ : ∀ j, 0 < t j) (_ : ∀ j, 0 < σ j)
    (lo hi : ℝ) (_ : 0 < lo) (_ : lo ≤ hi),
  ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧
    ∀ (x w : Fin r → ℝ) (z η H : ℝ),
    Function.Injective x → (∀ i, z ≠ x i) → (∀ i, 0 < w i) → (∑ i, w i) = 1 →
    0 < H → H ≤ H₀ → |z| ≤ H → (∀ i, |x i| ≤ H) →
    0 ≤ k+z → (∀ i, 0 ≤ k+x i) → 0 < η →
    let ξ := η * design r t σ k / gapScale x w z
    let ω := massScale x w z
    let q := Real.exp (-(k+z))
    lo ≤ ξ → ξ ≤ hi →
    |sSup (massValues t σ k η x w z) - ω * profile ξ| ≤ C*ω*H ∧
    (∀ μ : Measure ℝ, fits t σ k η x w μ → μ.real {q} ≤ ω * profile ξ + C*ω*H) ∧
    ∃ (μ : Measure ℝ) (support : Finset ℝ), fits t σ k η x w μ ∧ physical μ ∧
      ↑support ⊆ Ioc (0:ℝ) 1 ∧ μ (support : Set ℝ)ᶜ = 0 ∧ support.card ≤ r+1 ∧
      q ∈ support ∧ 0 < μ.real {q} ∧ ω * profile ξ - C*ω*H ≤ μ.real {q}

theorem slope_ne_zero {r : ℕ} {x : Fin r → ℝ} (hx : Function.Injective x)
    (i : Fin r) : slope x i ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj) (hx h).symm)

theorem annihilator_ne_zero {r : ℕ} {x : Fin r → ℝ} {z : ℝ}
    (hz : ∀ i, z ≠ x i) : annihilator x z ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hz i))

/-- Exact inverse harmonic gap product in the manuscript, valid with arbitrarily small weights. -/
theorem gapScale_eq_harmonic {r : ℕ} {x w : Fin r → ℝ} {z : ℝ}
    (hz : ∀ i, z ≠ x i) :
    gapScale x w z = (∑ i, 1/(w i * (z-x i)^2 * (slope x i)^2))⁻¹ := by
  have hD := annihilator_ne_zero hz
  have heq : (∑ i, (cardinalAt x z i)^2 / w i) =
      (annihilator x z)^2 * ∑ i, 1/(w i*(z-x i)^2*(slope x i)^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [cardinalAt, div_pow, mul_pow, div_eq_mul_inv, mul_inv_rev, one_mul, ← inv_pow]
    ring
  simp [gapScale, massScale, heq, hD, mul_comm, mul_left_comm, mul_assoc]

theorem harmonic_positive {r : ℕ} (hr : 0 < r) {x w : Fin r → ℝ} {z : ℝ}
    (hx : Function.Injective x) (hz : ∀ i, z ≠ x i) (hw : ∀ i, 0 < w i) :
    0 < gapScale x w z := by
  rw [gapScale_eq_harmonic hz]
  apply inv_pos.mpr
  have h (i : Fin r) : 0 < 1/(w i*(z-x i)^2*(slope x i)^2) :=
    one_div_pos.mpr (mul_pos (mul_pos (hw i) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hz i))))
      (sq_pos_of_ne_zero (slope_ne_zero hx i)))
  exact Finset.sum_pos' (fun i _ => (h i).le) ⟨⟨0, hr⟩, Finset.mem_univ _, h _⟩

/-- Each squared off-diagonal normalization is bounded by its own squared query distance.
No lower bound on any individual weight or inter-node spacing enters. -/
theorem coupling_square_le {r : ℕ} (hr : 0 < r) {x w : Fin r → ℝ} {z : ℝ}
    (hx : Function.Injective x) (hz : ∀ i, z ≠ x i) (hw : ∀ i, 0 < w i)
    (i : Fin r) : gapScale x w z / (w i * (slope x i)^2) ≤ (z-x i)^2 := by
  let a := fun j => 1/(w j*(z-x j)^2*(slope x j)^2)
  have ha (j : Fin r) : 0 < a j :=
    one_div_pos.mpr (mul_pos (mul_pos (hw j) (sq_pos_of_ne_zero (sub_ne_zero.mpr (hz j))))
      (sq_pos_of_ne_zero (slope_ne_zero hx j)))
  have hsum : 0 < ∑ j, a j := Finset.sum_pos' (fun j _ => (ha j).le)
    ⟨⟨0, hr⟩, Finset.mem_univ _, ha _⟩
  have hi : a i ≤ ∑ j, a j := Finset.single_le_sum (fun j _ => (ha j).le) (Finset.mem_univ i)
  have hinv := one_div_le_one_div_of_le (ha i) hi
  have hden := mul_pos (hw i) (sq_pos_of_ne_zero (slope_ne_zero hx i))
  rw [div_le_iff₀ hden, gapScale_eq_harmonic hz]
  change (∑ j, a j)⁻¹ ≤ _
  calc
    _ ≤ 1 / a i := by simpa only [one_div] using hinv
    _ = _ := by simp only [a, one_div, inv_inv]; ring

/-- Turns compact upper certificates and finite physical witnesses into the claimed
supremum error without presuming compactified and physical maxima coincide. -/
theorem recover_supremum {r n : ℕ} {t σ : Fin n → ℝ} {k η z : ℝ}
    {x w : Fin r → ℝ} {v e : ℝ}
    (hu : ∀ μ, fits t σ k η x w μ → μ.real {Real.exp (-(k+z))} ≤ v+e)
    {ν : Measure ℝ} (hf : fits t σ k η x w ν) (hp : physical ν)
    (hl : v-e ≤ ν.real {Real.exp (-(k+z))}) :
    |sSup (massValues t σ k η x w z) - v| ≤ e := by
  have hm : ν.real {Real.exp (-(k+z))} ∈ massValues t σ k η x w z := ⟨ν,hf,hp,rfl⟩
  have hB : ∀ y ∈ massValues t σ k η x w z, y ≤ v+e := by
    rintro _ ⟨μ,hμ,_,rfl⟩
    exact hu μ hμ
  have hlo := le_csSup (show BddAbove (massValues t σ k η x w z) from ⟨_,hB⟩) hm
  have hhi := csSup_le ⟨_,hm⟩ hB
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- Localized Rolle step retaining double contacts. The interlacing spacing may be
arbitrarily small; no estimate depends on a minimum node separation. -/
theorem local_rolle_step {k : ℕ} (f g : ℝ → ℝ) (der : ∀ x, HasDerivAt f (g x) x)
    (v d : Finset ℝ) (vc : v.card = k+1) (hd : d ⊆ v) {l u : ℝ}
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hz : ∀ y ∈ v, f y = 0) (hdz : ∀ y ∈ d, g y = 0) :
    ∃ w : Finset ℝ, w.card = k+d.card ∧
      (∀ y ∈ w, y ∈ Icc l u) ∧ ∀ y ∈ w, g y = 0 := by
  classical
  let t := v.orderEmbOfFin vc
  have ht := t.strictMono
  have htmem (i) : t i ∈ v := v.orderEmbOfFin_mem vc i
  obtain ⟨s,hs,hds,hbetween⟩ := ExponentialZeros.rolle_nodes f g der t ht (fun i => hz _ (htmem i))
  let A := Finset.univ.image s
  have hdis : Disjoint A d := by
    apply Finset.disjoint_left.mpr
    intro y hA hD
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hA
    have hV := hd hD
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (show s i ∈ Finset.univ.image t from by
      rwa [show Finset.univ.image t = v from Finset.image_orderEmbOfFin_univ v vc])
    by_cases h : j ≤ i.castSucc
    · exact (lt_of_le_of_lt (ht.monotone h) (hbetween i).1).ne hj
    · exact (lt_of_lt_of_le (hbetween i).2 (ht.monotone (show i.succ ≤ j from lt_of_not_ge h))).ne hj.symm
  refine ⟨A ∪ d, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hs.injective]
    simp
  · intro y hy
    rcases Finset.mem_union.mp hy with ha | hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨(hv _ (htmem i.castSucc)).1.trans (hbetween i).1.le,
        (hbetween i).2.le.trans (hv _ (htmem i.succ)).2⟩
    · exact hv _ (hd hb)
  · intro y hy
    rcases Finset.mem_union.mp hy with ha | hb
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact hds i
    · exact hdz _ hb

/-- Repeated Rolle on a bounded set of simple contacts. -/
theorem local_iterated_rolle (n : ℕ) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < n, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = n+1) {l u : ℝ} (hv : ∀ y ∈ v, y ∈ Icc l u)
    (hz : ∀ y ∈ v, f 0 y = 0) :
    ∃ y ∈ Icc l u, f n y = 0 := by
  induction n generalizing f v with
  | zero =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < v.card by omega)
    exact ⟨y,hv _ hy,hz _ hy⟩
  | succ n ih =>
    obtain ⟨w,hc,hw,hg⟩ := local_rolle_step (f 0) (f 1) (der 0 (by omega)) v ∅ vc
      (Finset.empty_subset _) hv hz (by simp)
    exact ih (fun j => f (j+1)) (fun j hj => der (j+1) (by omega)) w (by simpa using hc) hw hg

/-- Localization of the top derivative for the Hermite remainder: double zeros
at r reference nodes and a simple zero at the query force a zero of derivative 2r. -/
theorem local_double_rolle {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {z l u : ℝ} (hzm : z ∉ v)
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hzi : z ∈ Icc l u)
    (hz : ∀ y ∈ v, f 0 y = 0) (hd : ∀ y ∈ v, f 1 y = 0) (hzz : f 0 z = 0) :
    ∃ y ∈ Icc l u, f (2*r) y = 0 := by
  classical
  obtain ⟨w,hc,hw,hg⟩ := local_rolle_step (k:=r) (f 0) (f 1) (der 0 (by omega)) (insert z v) v
    (by simp [hzm,vc]) (Finset.subset_insert _ _)
    (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | h; exact hzi; exact hv _ h)
    (by intro y hy; rcases Finset.mem_insert.mp hy with rfl | h; exact hzz; exact hz _ h) hd
  obtain ⟨y,hy,hy'⟩ := local_iterated_rolle (2*r-1) (fun j => f (j+1))
    (fun j hj => der (j+1) (by omega)) w (by omega) hw hg
  change f ((2*r-1)+1) y = 0 at hy'
  have he : (2*r-1)+1 = 2*r := by omega
  rw [he] at hy'
  exact ⟨y,hy,hy'⟩

/-- The real derivative of a polynomial in evaluation form. -/
theorem poly_hasDerivAt (p : Polynomial ℝ) (y : ℝ) :
    HasDerivAt (fun u => p.eval u) (p.derivative.eval y) y := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa using hp.add hq
  | monomial n a =>
    simpa [Polynomial.derivative_monomial, mul_assoc, mul_left_comm, mul_comm] using
      (hasDerivAt_pow n y).const_mul a

/-- Monic normalization of the leading Hermite remainder. -/
theorem top_derivative_monic {n : ℕ} {p : Polynomial ℝ} (hm : p.Monic) (hn : p.natDegree = n) :
    Polynomial.derivative^[n] p = Polynomial.C (n.factorial : ℝ) := by
  have h := Polynomial.natDegree_iterate_derivative p n
  rw [hn, Nat.sub_self] at h
  calc
    _ = Polynomial.C ((Polynomial.derivative^[n] p).coeff 0) := Polynomial.eq_C_of_natDegree_le_zero h
    _ = _ := by rw [Polynomial.coeff_iterate_derivative, Nat.zero_add, Nat.descFactorial_self,
      ← hn, Polynomial.coeff_natDegree, show p.leadingCoeff = 1 from hm]; simp

/-- Polynomial Hermite remainder on arbitrary distinct nodes in a common interval.
The factorial is exact and does not depend on a minimum spacing. -/
theorem hermite_remainder {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {z l u : ℝ} (hzm : z ∉ v)
    (hv : ∀ y ∈ v, y ∈ Icc l u) (hzi : z ∈ Icc l u)
    (q : Polynomial ℝ) (hq : q.natDegree < 2*r)
    (hval : ∀ y ∈ v, f 0 y = q.eval y) (hder : ∀ y ∈ v, f 1 y = q.derivative.eval y) :
    ∃ y ∈ Icc l u, f 0 z - q.eval z =
      ((Lagrange.nodal v id).eval z)^2 * f (2*r) y / (2*r).factorial := by
  classical
  let N := Lagrange.nodal v id
  let W := N^2
  have hm : N.Monic := Lagrange.nodal_monic
  have hW : W.Monic := hm.pow 2
  have dg : W.natDegree = 2*r := by
    change (N^2).natDegree = _
    rw [hm.natDegree_pow]
    simp [N,Lagrange.natDegree_nodal,vc]
  have Nzero (y : ℝ) (hy : y ∈ v) : N.eval y = 0 :=
    Lagrange.eval_nodal_at_node (v:=id) hy
  have hNZ : N.eval z ≠ 0 := Lagrange.eval_nodal_not_at_node (fun i hi he => hzm (he ▸ hi))
  have hWZ : W.eval z ≠ 0 := by simpa [W] using pow_ne_zero 2 hNZ
  let A := (f 0 z - q.eval z) / W.eval z
  let F (j : ℕ) (x : ℝ) := f j x - (Polynomial.derivative^[j] q).eval x -
    A * (Polynomial.derivative^[j] W).eval x
  have DF (j : ℕ) (hj : j < 2*r) (x : ℝ) : HasDerivAt (F j) (F (j+1) x) x := by
    simpa [F,Function.iterate_succ_apply'] using
      ((der j hj x).sub (poly_hasDerivAt (Polynomial.derivative^[j] q) x)).sub
        ((poly_hasDerivAt (Polynomial.derivative^[j] W) x).const_mul A)
  have WF (x : ℝ) (hx : x ∈ v) : F 0 x = 0 := by
    simp [F,W,Nzero _ hx,hval _ hx]
  have WF' (x : ℝ) (hx : x ∈ v) : F 1 x = 0 := by
    simp [F,W,pow_two,Polynomial.derivative_mul,Nzero _ hx,hder _ hx]
  have wz : F 0 z = 0 := by simp [F,A,div_mul_cancel₀ _ hWZ]
  obtain ⟨y,hy,fy⟩ := local_double_rolle hr F DF v vc hzm hv hzi WF WF' wz
  have htop : f (2*r) y = A * ((2*r).factorial : ℝ) := by
    simpa [F,Polynomial.iterate_derivative_eq_zero hq,top_derivative_monic hW dg, sub_eq_zero] using fy
  have hn : ((2*r).factorial : ℝ) ≠ 0 := by positivity
  refine ⟨y,hy,?_⟩
  change f 0 z - q.eval z = N.eval z ^ 2 * f (2*r) y / _
  rw [htop]
  unfold A
  rw [show W.eval z = N.eval z ^ 2 by simp [W]]
  field_simp


/-- One summand of the confluent Lagrange interpolant. -/
def hermiteTerm (v : Finset ℝ) (a b : ℝ → ℝ) (i : ℝ) : Polynomial ℝ :=
  let L := Lagrange.basis v id i
  (Polynomial.C (a i) + Polynomial.C (b i - 2 * a i * L.derivative.eval i) *
    (Polynomial.X - Polynomial.C i)) * L^2

theorem hermiteTerm_value {v : Finset ℝ} (a b : ℝ → ℝ) {i y : ℝ} (hi : i ∈ v) (hy : y ∈ v) :
    (hermiteTerm v a b i).eval y = if i = y then a y else 0 := by
  classical
  by_cases he : i = y
  · subst i
    have hl : (Lagrange.basis v id y).eval y = 1 := Lagrange.eval_basis_self Function.injective_id.injOn hi
    simp [hermiteTerm, hl]
  · have hl : (Lagrange.basis v id i).eval y = 0 := Lagrange.eval_basis_of_ne (v:=id) he hy
    simp [hermiteTerm, hl, he]

theorem hermiteTerm_slope {v : Finset ℝ} (a b : ℝ → ℝ) {i y : ℝ} (hi : i ∈ v) (hy : y ∈ v) :
    (hermiteTerm v a b i).derivative.eval y = if i = y then b y else 0 := by
  classical
  by_cases he : i = y
  · subst i
    have hl : (Lagrange.basis v id y).eval y = 1 := Lagrange.eval_basis_self Function.injective_id.injOn hi
    simp [hermiteTerm, pow_two, Polynomial.derivative_mul, hl]
    ring
  · have hl : (Lagrange.basis v id i).eval y = 0 := Lagrange.eval_basis_of_ne (v:=id) he hy
    simp [hermiteTerm, pow_two, Polynomial.derivative_mul, hl, he]

/-- Existence of the full double-contact interpolant including its strict degree bound. -/
theorem exists_hermite_interpolant {r : ℕ} (hr : 0 < r) (v : Finset ℝ)
    (vc : v.card = r) (a b : ℝ → ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree < 2*r ∧ (∀ y ∈ v, q.eval y = a y) ∧
      ∀ y ∈ v, q.derivative.eval y = b y := by
  classical
  let q := ∑ i ∈ v, hermiteTerm v a b i
  have degree (i : ℝ) (hi : i ∈ v) : (hermiteTerm v a b i).natDegree ≤ 2*r-1 := by
    let L := Lagrange.basis v id i
    have hL : L.natDegree = r-1 := (Lagrange.natDegree_basis Function.injective_id.injOn hi).trans (by rw [vc])
    have hA (A B : ℝ) : (Polynomial.C A + Polynomial.C B * (Polynomial.X - Polynomial.C i)).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_add_le _ _).trans
      refine max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
      simp
    apply (Polynomial.natDegree_mul_le ..).trans
    exact (Nat.add_le_add (hA _ _) (Polynomial.natDegree_pow_le_of_le 2 hL.le)).trans (by omega)
  refine ⟨q, (Polynomial.natDegree_sum_le_of_forall_le _ _ degree).trans_lt (by omega), ?_, ?_⟩
  · intro y hy
    simp [q, Polynomial.eval_finset_sum, Finset.sum_congr rfl (fun i hi => hermiteTerm_value a b hi hy),hy]
  · intro y hy
    simp only [q, Polynomial.derivative_sum, Polynomial.eval_finset_sum]
    rw [Finset.sum_congr rfl (fun i hi => hermiteTerm_slope a b hi hy)]
    simp [hy]

/-- Uniform reading-error constant for an arbitrary cluster of r distinct offsets,
including arbitrarily close pairs and an arbitrary query in the same interval. -/
theorem exponential_hermite_uniform {r : ℕ} (hr : 0 < r) (v : Finset ℝ)
    (vc : v.card = r) (a t H : ℝ) (htH : |t| * H ≤ 1) (hv : ∀ y ∈ v, |y| ≤ H) :
    ∃ q : Polynomial ℝ, q.natDegree < 2*r ∧
      (∀ y ∈ v, q.eval y = a * Real.exp (-t*y)) ∧
      (∀ y ∈ v, q.derivative.eval y = (-t) * (a * Real.exp (-t*y))) ∧
      ∀ z, |z| ≤ H →
       let P := (Lagrange.nodal v id).eval z
       let c := (-t)^(2*r) * a / (2*r).factorial
       |a * Real.exp (-t*z) - q.eval z - P^2*c| ≤ P^2 * |c| * (2 * |t| * H) := by
  classical
  let f (j : ℕ) (x : ℝ) := (-t)^j * (a * Real.exp (-t*x))
  obtain ⟨q,hq,qa,qb⟩ := exists_hermite_interpolant hr v vc (f 0) (f 1)
  refine ⟨q,hq,by simpa [f] using qa,by simpa [f] using qb,?_⟩
  intro z hz P c
  by_cases hvz : z ∈ v
  · have hp : P = 0 := Lagrange.eval_nodal_at_node (v:=id) hvz
    simp [hp,qa z hvz,f]
  · have dj (j : ℕ) (_ : j < 2*r) (x : ℝ) : HasDerivAt (f j) (f (j+1) x) x := by
      convert (((((hasDerivAt_id x).const_mul (-t)).exp).const_mul a).const_mul ((-t)^j)) using 1
      simp [f,pow_succ, mul_comm, mul_left_comm, mul_assoc]
    obtain ⟨y,hy,he⟩ := hermite_remainder hr f dj v vc hvz (fun x hx => abs_le.mp (hv x hx))
      (abs_le.mp hz) q hq (fun x hx => (qa x hx).symm) (fun x hx => (qb x hx).symm)
    have ha : |-t*y| ≤ |t| * H := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)
    have herr := (Real.abs_exp_sub_one_le (ha.trans htH)).trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2))
    have he' : a * Real.exp (-t*z) - q.eval z = P^2*c*Real.exp (-t*y) := by
      simpa [f,P,c,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using he
    rw [he',show P^2*c*Real.exp (-t*y)-P^2*c = P^2*c*(Real.exp (-t*y)-1) by ring,abs_mul,abs_mul,
      abs_of_nonneg (sq_nonneg P),mul_assoc 2]
    exact mul_le_mul_of_nonneg_left herr (mul_nonneg (sq_nonneg _) (abs_nonneg _))


/-- Derivatives below order 2r each have a zero inside the node interval if
the function has r double contacts. -/
theorem lower_derivative_zero {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {l u : ℝ} (hv : ∀ y ∈ v, y ∈ Icc l u)
    (hz : ∀ y ∈ v, f 0 y = 0) (hd : ∀ y ∈ v, f 1 y = 0) (m : ℕ) (hm : m < 2*r) :
    ∃ y ∈ Icc l u, f m y = 0 := by
  cases m with
  | zero =>
    obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0 < v.card by omega)
    exact ⟨y,hv _ hy,hz _ hy⟩
  | succ m =>
    obtain ⟨w,hc,hw,hg⟩ := local_rolle_step (k:=r-1) (f 0) (f 1) (der 0 (by omega)) v v
      (by omega) (Finset.Subset.refl _) hv hz hd
    obtain ⟨s,hs,sc⟩ := Finset.exists_subset_card_eq (show m+1 ≤ w.card by omega)
    apply local_iterated_rolle m (fun j => f (j+1))
      (fun j hj => der (j+1) (by omega)) s sc (fun y h => hw y (hs h)) (fun y h => hg y (hs h))

/-- Repeated mean-value inequality from a zero at each derivative level. -/
theorem chain_bound (M : ℕ) (F : ℕ → ℝ → ℝ) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (der : ∀ j < M, ∀ y, HasDerivAt (F j) (F (j+1) y) y)
    (hz : ∀ j < M, ∃ y ∈ Icc (-H) H, F j y = 0)
    (top : ∀ x ∈ Icc (-H) H, |F M x| ≤ B)
    (m : ℕ) (hm : m ≤ M) (x : ℝ) (hx : x ∈ Icc (-H) H) :
    |F m x| ≤ (2*H)^(M-m)*B := by
  suffices aux : ∀ d j : ℕ, j+d = M → ∀ z ∈ Icc (-H) H, |F j z| ≤ (2*H)^d*B by
    exact aux (M-m) m (by omega) x hx
  intro d
  induction d with
  | zero =>
    intro j hj z hz'
    simpa [show j = M by omega] using top z hz'
  | succ d ih =>
    intro j hj z hz'
    obtain ⟨y,hy,hy0⟩ := hz j (by omega)
    have bound : ∀ s ∈ Icc (-H) H, ‖F (j+1) s‖ ≤ (2*H)^d*B := fun s hs =>
      by simpa only [Real.norm_eq_abs] using ih (j+1) (by omega) s hs
    have lip := (convex_Icc (-H) H).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ => (der j (by omega) s).hasDerivWithinAt) bound hy hz'
    rw [hy0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at lip
    have dist : |z-y| ≤ 2*H := abs_le.mpr ⟨by linarith [hz'.1,hy.2], by linarith [hz'.2,hy.1]⟩
    calc
      _ ≤ (2*H)^d*B * |z-y| := lip
      _ ≤ (2*H)^d*B*(2*H) := mul_le_mul_of_nonneg_left dist (by positivity)
      _ = _ := by rw [pow_succ]; ring

/-- Coefficients of any degree-(2r-1) Hermite interpolant follow the Taylor jet
at the cluster centre with the explicit power H^(2r-m). -/
theorem hermite_coeff_bound {r : ℕ} (hr : 0 < r) (f : ℕ → ℝ → ℝ)
    (der : ∀ j < 2*r, ∀ x, HasDerivAt (f j) (f (j+1) x) x)
    (v : Finset ℝ) (vc : v.card = r) {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hv : ∀ y ∈ v, |y| ≤ H) (top : ∀ y ∈ Icc (-H) H, |f (2*r) y| ≤ B)
    (q : Polynomial ℝ) (hq : q.natDegree < 2*r)
    (hval : ∀ y ∈ v, f 0 y = q.eval y) (hder : ∀ y ∈ v, f 1 y = q.derivative.eval y)
    (m : ℕ) (hm : m < 2*r) :
    |q.coeff m - f m 0 / m.factorial| ≤ (2*H)^(2*r-m)*B / m.factorial := by
  let F (j : ℕ) (x : ℝ) := f j x - (Polynomial.derivative^[j] q).eval x
  have DF (j : ℕ) (hj : j < 2*r) (x : ℝ) : HasDerivAt (F j) (F (j+1) x) x := by
    simpa [F,Function.iterate_succ_apply'] using (der j hj x).sub (poly_hasDerivAt (Polynomial.derivative^[j] q) x)
  have zz := lower_derivative_zero hr F DF v vc (fun x hx => abs_le.mp (hv x hx))
    (by intro x hx; simp [F,hval x hx]) (by intro x hx; simp [F,hder x hx])
  have bound := chain_bound (2*r) F hH hB DF zz
    (by simpa [F,Polynomial.iterate_derivative_eq_zero hq] using top)
    m hm.le 0 ⟨neg_nonpos.mpr hH,hH⟩
  simp only [F,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,Nat.zero_add,
    Nat.descFactorial_self,nsmul_eq_mul] at bound
  have hf : 0 < (m.factorial : ℝ) := by positivity
  have rem : q.coeff m - f m 0 / m.factorial = -(f m 0 - (m.factorial : ℝ) * q.coeff m) / m.factorial := by field_simp; ring
  rw [rem, abs_div, abs_of_pos hf, abs_neg]
  exact (div_le_div_iff_of_pos_right hf).mpr bound

/-- Top divided-difference row of an interpolation design. -/
theorem top_interpolate {n d : ℕ} (I : Finset (Fin n)) (t u : Fin n → ℝ)
    (hc : I.card = d+1) :
    (Lagrange.interpolate I t u).coeff d = ∑ i ∈ I, u i * Lagrange.nodalWeight I t i := by
  classical
  rw [Lagrange.interpolate_apply,Polynomial.finset_sum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.coeff_C_mul,Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi,
    ← Lagrange.nodal_erase_eq_nodal_div hi,Polynomial.coeff_C_mul]
  have hn : (Lagrange.nodal (I.erase i) t).natDegree = d := by
    rw [Lagrange.natDegree_nodal,Finset.card_erase_of_mem hi,hc]; omega
  rw [← hn,Polynomial.coeff_natDegree,show (Lagrange.nodal (I.erase i) t).leadingCoeff = 1 from Lagrange.nodal_monic]
  ring

def subsetCap {n : ℕ} (I : Finset (Fin n)) (t b : Fin n → ℝ) :=
  ∑ j ∈ I, b j * |Lagrange.nodalWeight I t j|

/-- Necessary bound on the leading coefficient from any d+1 channels. -/
theorem design_row_upper {n d : ℕ} (I : Finset (Fin n)) (t b : Fin n → ℝ)
    (ht : Function.Injective t) (hc : I.card = d+1) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ d) (obs : ∀ j ∈ I, |p.eval (t j)| ≤ b j) :
    |p.coeff d| ≤ subsetCap I t b := by
  have he := Lagrange.eq_interpolate (s:=I) ht.injOn (f:=p)
    (show p.degree < ↑I.card from (p.degree_le_natDegree).trans_lt (by exact_mod_cast (show p.natDegree < I.card by omega)))
  calc
    _ = |∑ j ∈ I, p.eval (t j) * Lagrange.nodalWeight I t j| := by
      conv_lhs => rw [he]
      rw [top_interpolate _ _ _ hc]
    _ ≤ _ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (obs _ hi) (abs_nonneg _)))

/-- Every admissible top coefficient is realized by an explicit polynomial on a chosen subset. -/
theorem design_row_construct {n d : ℕ} (I : Finset (Fin n)) (t b : Fin n → ℝ)
    (ht : Function.Injective t) (hb : ∀ j, 0 < b j) (hc : I.card = d+1)
    {h : ℝ} (hh : |h| ≤ subsetCap I t b) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ p.coeff d = h ∧ ∀ j ∈ I, |p.eval (t j)| ≤ b j := by
  let W := Lagrange.nodalWeight I t
  let signed (j : Fin n) := if W j < 0 then -(b j) else b j
  have hpos : 0 < subsetCap I t b := by
    apply Finset.sum_pos
    · intro j hj
      exact mul_pos (hb _) (abs_pos.mpr (Lagrange.nodalWeight_ne_zero ht.injOn hj))
    · exact Finset.card_pos.mp (by omega)
  let ratio := h / subsetCap I t b
  let u (j : Fin n) := ratio * signed j
  let p := Lagrange.interpolate I t u
  have hs (i : Fin n) : signed i * W i = b i * |W i| := by
    by_cases hneg : W i < 0
    · simp [signed,hneg,abs_of_neg hneg]
    · simp [signed,hneg,abs_of_nonneg (le_of_not_gt hneg)]
  refine ⟨p,Polynomial.natDegree_le_of_degree_le (by simpa [p,hc] using Lagrange.degree_interpolate_le (s:=I) u ht.injOn), ?_,?_⟩
  · change (Lagrange.interpolate I t u).coeff d = h
    rw [top_interpolate _ _ _ hc]
    calc
      _ = ratio * subsetCap I t b := by
        rw [subsetCap, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by change (ratio*signed i)*W i = ratio*(b i*|W i|); rw [mul_assoc,hs]
      _ = h := div_mul_cancel₀ h hpos.ne'
  · intro i hi
    change |(Lagrange.interpolate I t u).eval (t i)| ≤ _
    rw [Lagrange.eval_interpolate_at_node u ht.injOn hi]
    have hratio : |ratio| ≤ 1 := by simpa [ratio,abs_div,abs_of_pos hpos,div_le_iff₀ hpos] using hh
    have hsi : |signed i| = b i := by by_cases hi' : W i < 0 <;> simp [signed,hi',abs_of_pos (hb i)]
    change |ratio * signed i| ≤ b i
    rw [abs_mul,hsi]
    simpa using mul_le_mul_of_nonneg_right hratio (hb i).le

/-- A finite collection of kinetic bands admits a specified top Taylor coefficient
exactly when every minimal subset design permits it. Helly's theorem handles
all unused readings, including ties between minimizing subsets. -/
theorem design_all_channels {n d : ℕ} (t b : Fin n → ℝ)
    (ht : Function.Injective t) (hb : ∀ j, 0 < b j) (hn : d+1 ≤ n) (h : ℝ) :
    (∃ p : Polynomial ℝ, p.natDegree ≤ d ∧ p.coeff d = h ∧ ∀ j, |p.eval (t j)| ≤ b j) ↔
    ∀ I : Finset (Fin n), I.card = d+1 → |h| ≤ subsetCap I t b := by
  constructor
  · rintro ⟨p,hd,he,ho⟩ I hc
    rw [← he]
    exact design_row_upper I t b ht hc p hd (fun j _ => ho j)
  · intro hall
    let v (j : Fin n) (x : Fin d → ℝ) := (∑ k, x k * (t j)^(k : ℕ)) + h*(t j)^d
    let F (j : Fin n) : Set (Fin d → ℝ) := {x | |v j x| ≤ b j}
    have conv j : Convex ℝ (F j) := by
      intro x hx y hy a c ha hc hac
      change |v j x| ≤ _ at hx
      change |v j y| ≤ _ at hy
      change |v j (a • x + c • y)| ≤ _
      have aff : v j (a • x + c • y) = a*v j x + c*v j y := by
        simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
        linear_combination -(h * t j ^ d) * hac
      rw [aff]
      calc
        _ ≤ |a*v j x| + |c*v j y| := abs_add_le _ _
        _ ≤ a*b j+c*b j := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]
          exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
        _ = b j := by rw [← add_mul,hac,one_mul]
    have hsec (I : Finset (Fin n)) (_ : I ⊆ Finset.univ)
        (hc : I.card = Module.finrank ℝ (Fin d → ℝ)+1) : (⋂ j ∈ I, F j).Nonempty := by
      have ic : I.card = d+1 := by simpa using hc
      obtain ⟨p,hd,he,ho⟩ := design_row_construct I t b ht hb ic (hall I ic)
      refine ⟨fun k => p.coeff k, Set.mem_iInter₂.mpr (fun j hj => ?_)⟩
      have ev := Polynomial.eval_eq_sum_range' (show p.natDegree < d+1 by omega) (t j)
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range, he] at ev
      change |(∑ k : Fin d, p.coeff k * t j^(k : ℕ)) + h * t j^d| ≤ b j
      rw [← ev]
      exact ho j hj
    obtain ⟨x,hx⟩ := Convex.helly_theorem (𝕜:=ℝ) (s:=Finset.univ)
      (by simpa using hn) (fun j _ => conv j) hsec
    let p : Polynomial ℝ := Polynomial.monomial d h + ∑ k : Fin d, Polynomial.monomial k (x k)
    refine ⟨p, ?_, ?_, ?_⟩
    · apply (Polynomial.natDegree_add_le _ _).trans
      refine max_le (Polynomial.natDegree_monomial_le ..) (Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_))
      exact (Polynomial.natDegree_monomial_le ..).trans (Nat.le_of_lt i.isLt)
    · have ne (i : Fin d) : (i : ℕ) ≠ d := ne_of_lt i.isLt
      simp [p,Polynomial.finset_sum_coeff,Polynomial.coeff_monomial,ne]
    · intro j
      have hobs := Set.mem_iInter₂.mp hx j (Finset.mem_univ j)
      change |v j x| ≤ b j at hobs
      simpa [p,v,Polynomial.eval_finset_sum,add_comm] using hobs


/-- Exact design optimization for all kinetic channels, in polynomial coordinates.
Multiplying the residual by t removes the fixed constant term; multiplication of
the highest coefficient by (2r)! restores the measured Taylor-jet convention. -/
theorem design_isGreatest {n r : ℕ} (hr : 0 < r) (hn : 2*r ≤ n)
    (t σ : Fin n → ℝ) (ht : StrictMono t) (hp : ∀ j, 0 < t j) (hs : ∀ j, 0 < σ j) (k : ℝ) :
    IsGreatest {u : ℝ | ∃ p : Polynomial ℝ, p.natDegree ≤ 2*r-1 ∧
      u = ((2*r).factorial : ℝ) * p.coeff (2*r-1) ∧
      ∀ j, |Real.exp (-k*t j) * t j * p.eval (t j)| ≤ σ j} (design r t σ k) := by
  classical
  let b (j : Fin n) := σ j / (Real.exp (-k*t j) * t j)
  let fac : ℝ := (2*r).factorial
  let S : Set ℝ := {u | ∃ I : Finset (Fin n), I.card = 2*r ∧ u = fac * subsetCap I t b}
  have hb (j : Fin n) : 0 < b j := div_pos (hs j) (mul_pos (Real.exp_pos _) (hp j))
  have hf : 0 < fac := by dsimp [fac]; positivity
  have row (I : Finset (Fin n)) : subsetCap I t b = ∑ j ∈ I,
      σ j / (Real.exp (-k*t j) * |t j * ∏ i ∈ I.erase j, (t j - t i)|) := by
    apply Finset.sum_congr rfl
    intro j _
    simp only [b,Lagrange.nodalWeight_eq_eval_nodal_erase_inv,Lagrange.eval_nodal,abs_inv,abs_mul,
      abs_of_pos (hp j),div_eq_mul_inv,mul_inv_rev]
    ring
  have hdef : design r t σ k = sInf S := by
    unfold design
    congr 1
    ext u
    simp only [S, Set.mem_setOf_eq, row, fac]
  obtain ⟨I₀,_,hc₀⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin n)))
    (show 2*r ≤ Finset.univ.card by simpa using hn)
  have sne : S.Nonempty := ⟨_,I₀,hc₀,rfl⟩
  have sfin : S.Finite := (Set.finite_range (fun I : Finset (Fin n) => fac * subsetCap I t b)).subset
    (by rintro _ ⟨I,_,rfl⟩; exact ⟨I,rfl⟩)
  have s0 : 0 ≤ sInf S := le_csInf sne (by
    rintro _ ⟨I,_,rfl⟩
    exact mul_nonneg hf.le (Finset.sum_nonneg (fun i _ => mul_nonneg (hb i).le (abs_nonneg _))))
  have obs (p : Polynomial ℝ) (j : Fin n) :
      |Real.exp (-k*t j) * t j * p.eval (t j)| ≤ σ j ↔ |p.eval (t j)| ≤ b j := by
    have g := mul_pos (Real.exp_pos (-k*t j)) (hp j)
    rw [abs_mul, abs_of_pos g, mul_comm (Real.exp _ * t j), ← le_div_iff₀ g]
  rw [hdef]
  constructor
  · obtain ⟨p,hd,he,ho⟩ := (design_all_channels (d:=2*r-1) t b ht.injective hb (by omega)
      (sInf S / fac)).mpr (by
        intro I ic
        have hi := csInf_le sfin.bddBelow (show fac * subsetCap I t b ∈ S from ⟨I,by omega,rfl⟩)
        rw [abs_of_nonneg (div_nonneg s0 hf.le), div_le_iff₀ hf,mul_comm]
        exact hi)
    exact ⟨p,hd,by rw [he]; exact (mul_div_cancel₀ _ hf.ne').symm, fun j => (obs p j).mpr (ho j)⟩
  · rintro u ⟨p,hd,he,ho⟩
    apply le_csInf sne
    rintro _ ⟨I,ic,rfl⟩
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hf.le
    exact (le_abs_self _).trans (design_row_upper (d:=2*r-1) I t b ht.injective (by omega) p hd
      (fun j _ => (obs p j).mp (ho j)))


end
end T2

#print axioms T2.slope_ne_zero
#print axioms T2.annihilator_ne_zero
#print axioms T2.gapScale_eq_harmonic
#print axioms T2.harmonic_positive
#print axioms T2.coupling_square_le
#print axioms T2.recover_supremum

#print axioms T2.local_rolle_step
#print axioms T2.local_iterated_rolle
#print axioms T2.local_double_rolle
#print axioms T2.poly_hasDerivAt
#print axioms T2.top_derivative_monic
#print axioms T2.hermite_remainder
#print axioms T2.hermiteTerm_value
#print axioms T2.hermiteTerm_slope
#print axioms T2.exists_hermite_interpolant
#print axioms T2.exponential_hermite_uniform
#print axioms T2.lower_derivative_zero
#print axioms T2.chain_bound
#print axioms T2.hermite_coeff_bound
#print axioms T2.top_interpolate
#print axioms T2.design_row_upper
#print axioms T2.design_row_construct
#print axioms T2.design_all_channels
#print axioms T2.design_isGreatest

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace T2

def expJet {n : ℕ} (a c : Fin n → ℝ) (m : ℕ) (x : ℝ) :=
  ∑ i, (a i)^m * c i * Real.exp (a i*x)

theorem expJet_hasDerivAt {n : ℕ} (a c : Fin n → ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (expJet a c m) (expJet a c (m+1) x) x := by
  apply HasDerivAt.sum
  intro i _
  convert ((((hasDerivAt_id x).const_mul (a i)).exp).const_mul ((a i)^m*c i)) using 1
  simp [pow_succ,mul_comm,mul_left_comm,mul_assoc]

/-- Bound the moving-root exponential certificate by its monic polynomial square.
Only the coefficient envelope enters the explicit constant; no minimum spacing occurs. -/
theorem dual_pointwise_remainder {n r : ℕ} (hr : 0 < r) (a c : Fin n → ℝ)
    (v : Finset ℝ) (vc : v.card = r) {H : ℝ}
    (ha : ∀ i, |a i| * H ≤ 1) (hv : ∀ y ∈ v, |y| ≤ H)
    (hz : ∀ y ∈ v, expJet a c 0 y = 0) (hd : ∀ y ∈ v, expJet a c 1 y = 0)
    (hn : expJet a c (2*r) 0 = (2*r).factorial)
    (z : ℝ) (hzH : |z| ≤ H) :
    let P := (Lagrange.nodal v id).eval z
    let E := (∑ i, |a i^(2*r) * c i| * (2 * |a i|)) / (2*r).factorial
    |expJet a c 0 z - P^2| ≤ P^2 * E * H := by
  intro P E
  have hf : 0 < ((2*r).factorial : ℝ) := by positivity
  by_cases hm : z ∈ v
  · have hP : P = 0 := Lagrange.eval_nodal_at_node (v:=id) hm
    simp [hP,hz _ hm]
  · obtain ⟨y,hy,he⟩ := hermite_remainder hr (expJet a c)
      (fun m _ x => expJet_hasDerivAt a c m x) v vc hm (fun y h => abs_le.mp (hv y h)) (abs_le.mp hzH)
      0 (by simp; omega) (by simpa using hz) (by simpa using hd)
    have hdiff : |expJet a c (2*r) y - expJet a c (2*r) 0| ≤
        (∑ i, |a i^(2*r) * c i| * (2 * |a i|)) * H := by
      simp only [expJet,mul_zero,Real.exp_zero,mul_one, ← Finset.sum_sub_distrib, Finset.sum_mul]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro i _
      have hp : |a i*y| ≤ |a i| * H := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)
      have hρ := (Real.abs_exp_sub_one_le (hp.trans (ha i))).trans (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤2))
      rw [show a i^(2*r)*c i*Real.exp (a i*y) - a i^(2*r)*c i =
        (a i^(2*r)*c i)*(Real.exp (a i*y)-1) by ring, abs_mul, mul_assoc _ (2 * |a i|), mul_assoc 2]
      exact mul_le_mul_of_nonneg_left hρ (abs_nonneg _)
    simp only [Polynomial.eval_zero,sub_zero] at he
    change expJet a c 0 z = P^2 * expJet a c (2*r) y / _ at he
    rw [he, show P^2*expJet a c (2*r) y / (2*r).factorial - P^2 =
        P^2 * (expJet a c (2*r) y - (2*r).factorial) / (2*r).factorial by field_simp; ring,
        abs_div, abs_mul, abs_of_nonneg (sq_nonneg P), abs_of_pos hf, ← hn] 
    have hbound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (sq_nonneg P)) hf.le
    rw [hn] at hbound ⊢
    convert hbound using 1
    unfold E
    ring

/-- Strict positivity away from contacts and a global physical majorant follow from the
quantified local error and the strict extended-Chebyshev zero count. -/
theorem dual_global_certificate {r : ℕ} (hr : 0 < r) (a c : Fin (2*r-1+1+1) → ℝ)
    (hinj : Function.Injective a) (hcoeff : ∀ i, c i ≠ 0)
    (v : Finset ℝ) (vc : v.card = r) {H : ℝ} (hH : 0 < H)
    (ha : ∀ i, |a i| * H ≤ 1) (hv : ∀ y ∈ v, |y| < H)
    (hz : ∀ y ∈ v, expJet a c 0 y = 0) (hd : ∀ y ∈ v, expJet a c 1 y = 0)
    (hn : expJet a c (2*r) 0 = (2*r).factorial)
    (hsmall : ((∑ i, |a i^(2*r) * c i| * (2 * |a i|)) / (2*r).factorial) * H < 1) :
    (∀ x, 0 ≤ expJet a c 0 x) ∧
    ∀ z, |z| ≤ H → z ∉ v → 0 < expJet a c 0 z := by
  let E := (∑ i, |a i^(2*r) * c i| * (2 * |a i|)) / (2*r).factorial
  have localbound (z : ℝ) (h : |z| ≤ H) :
      ((Lagrange.nodal v id).eval z)^2 * (1 - E*H) ≤ expJet a c 0 z := by
    have hh := (abs_le.mp (dual_pointwise_remainder hr a c v vc ha (fun y hy => (hv y hy).le)
      hz hd hn z h)).1
    dsimp only [E]
    linarith
  have lower (x : ℝ) (hx : |x| ≤ H) (nx : x ∉ v) : 0 < expJet a c 0 x := by
    have ne : (Lagrange.nodal v id).eval x ≠ 0 := Lagrange.eval_nodal_not_at_node (fun y hy he => nx (he ▸ hy))
    exact (mul_pos (sq_pos_of_ne_zero ne) (sub_pos.mpr hsmall)).trans_le (localbound x hx)
  have eqv : expJet a c 0 = ExponentialZeros.curve a c := by funext x; simp [expJet,ExponentialZeros.curve]
  refine ⟨?_,lower⟩
  rw [eqv]
  have deriv0 (y : ℝ) (hy : y ∈ v) : HasDerivAt (ExponentialZeros.curve a c) 0 y := by
    have f := expJet_hasDerivAt a c 0 y
    change HasDerivAt (expJet a c 0) (expJet a c 1 y) y at f
    rwa [eqv,hd y hy] at f
  apply ExponentialZeros.global_majorant a c hinj hcoeff v (by omega)
    (fun y hy => eqv ▸ hz y hy) deriv0 (l:=-H) (r:=H)
    (fun y hy => abs_lt.mp (hv y hy))
  · rw [← eqv]
    exact lower (-H) (by simp [abs_of_pos hH]) (fun hy => by simpa [abs_of_pos hH] using hv (-H) hy)
  · rw [← eqv]
    exact lower H (by simp [abs_of_pos hH]) (fun hy => by simpa [abs_of_pos hH] using hv H hy)
  · intro x hx
    rw [← eqv]
    exact (mul_nonneg (sq_nonneg _) (sub_pos.mpr hsmall).le).trans (localbound _ (abs_le.mpr hx))


/-- Perturbative interpolation stays solvable with a quantitative inverse bound.
The bound and threshold are independent of the configuration that produced A. -/
theorem solve_nearby {m : ℕ} (A₀ A : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) {L e : ℝ}
    (hL : 0 ≤ L) (hs : L*e ≤ 1/2)
    (base : ∀ x, ‖x‖ ≤ L*‖A₀ x‖)
    (pert : ∀ x, ‖A₀ x - A x‖ ≤ e*‖x‖)
    (x₀ : Fin m → ℝ) :
    ∃ x, A x = A₀ x₀ ∧ ‖x-x₀‖ ≤ 2*L*e*‖x₀‖ ∧
      ∀ y, A y = A₀ x₀ → y = x := by
  have coerce (x : Fin m → ℝ) : ‖x‖ ≤ 2 * L * ‖A x‖ := by
    have tr : ‖A₀ x‖ ≤ ‖A₀ x - A x‖ + ‖A x‖ := by simpa using norm_add_le (A₀ x - A x) (A x)
    have q := (base x).trans (mul_le_mul_of_nonneg_left (tr.trans (add_le_add_right (pert x) _)) hL)
    nlinarith [mul_le_mul_of_nonneg_right hs (norm_nonneg x)]
  have inj : Function.Injective A := by
    intro x y hxy
    have h := coerce (x-y)
    rw [map_sub,hxy,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp inj (A₀ x₀)
  refine ⟨x,hx,?_,fun y hy => inj (hy.trans hx.symm)⟩
  have h := coerce (x-x₀)
  rw [map_sub,hx] at h
  calc
    _ ≤ 2*L*‖A₀ x₀-A x₀‖ := h
    _ ≤ 2*L*(e*‖x₀‖) := mul_le_mul_of_nonneg_left (pert x₀) (by positivity)
    _ = _ := by ring

/-- Entrywise errors control the operator on sup-normed tuples. -/
theorem matrix_perturb {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) {e : ℝ} (he : 0 ≤ e)
    (herr : ∀ i j, |A i j - B i j| ≤ e) (x : Fin m → ℝ) :
    ‖A.mulVec x - B.mulVec x‖ ≤ (m:ℝ)*e*‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Pi.sub_apply, Real.norm_eq_abs, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j : Fin m, e*‖x‖ := Finset.sum_le_sum (fun j _ => by
      rw [← sub_mul,abs_mul]
      exact mul_le_mul (herr i j) (by simpa using norm_le_pi_norm x j) (abs_nonneg _) he)
    _ = _ := by simp; ring


/-- The confluent matrix at a collapsed cluster consists of ordinary polynomial Taylor
coefficients in the exponents. Its inverse is given by the Lagrange cardinal basis. -/
def baseJet {M : ℕ} (a : Fin (M+1) → ℝ) : Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j => a j^(i:ℕ)/(i:ℕ).factorial

def inverseJet {M : ℕ} (a : Fin (M+1) → ℝ) : Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j => (Lagrange.basis Finset.univ a i).coeff j * (j:ℕ).factorial

theorem inverseJet_mul {M : ℕ} (a : Fin (M+1) → ℝ) (ha : Function.Injective a) :
    inverseJet a * baseJet a = 1 := by
  classical
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  let p := Lagrange.basis Finset.univ a i
  have deg : p.natDegree < M+1 := by
    change (Lagrange.basis Finset.univ a i).natDegree < M+1
    rw [Lagrange.natDegree_basis ha.injOn (Finset.mem_univ _)]
    simp
  calc
    _ = ∑ k : Fin (M+1), p.coeff k * a j ^ (k:ℕ) := by
      apply Finset.sum_congr rfl
      intro k _
      change (p.coeff k * (k:ℕ).factorial)*(a j^(k:ℕ)/(k:ℕ).factorial) = _
      field_simp; ring
    _ = p.eval (a j) := by rw [Polynomial.eval_eq_sum_range' deg, ← Fin.sum_univ_eq_sum_range]
    _ = _ := by
      by_cases h : i = j
      · subst i
        simpa using Lagrange.eval_basis_self (s:=Finset.univ) ha.injOn (Finset.mem_univ j)
      · rw [if_neg h]
        exact Lagrange.eval_basis_of_ne (s:=Finset.univ) (v:=a) h (Finset.mem_univ j)

theorem baseJet_stability {M : ℕ} (a : Fin (M+1) → ℝ) (ha : Function.Injective a) :
    ∃ L : ℝ, 0 < L ∧ ∀ x, ‖x‖ ≤ L*‖(baseJet a).mulVec x‖ := by
  let B := inverseJet a
  let K := 1 + ∑ i, ∑ j, |B i j|
  have hK : 0 < K := by dsimp [K]; positivity
  have hpos : 0 < ((M+1:ℕ):ℝ) := by positivity
  refine ⟨((M+1:ℕ):ℝ)*K, mul_pos hpos hK,?_⟩
  intro x
  have hentry (i j : Fin (M+1)) : |B i j - (0 : Matrix _ _ ℝ) i j| ≤ K := by
    change |B i j - 0| ≤ _
    rw [sub_zero]
    have rj := Finset.single_le_sum (s:=Finset.univ) (f:=fun j' => |B i j'|) (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
    have ri := Finset.single_le_sum (s:=Finset.univ) (f:=fun i' => ∑ j', |B i' j'|) (fun i' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
    dsimp only [K]
    linarith
  have h := matrix_perturb B 0 hK.le hentry ((baseJet a).mulVec x)
  simpa [B,Matrix.mulVec_mulVec,inverseJet_mul a ha] using h

/-- The last inverse column is the exact normalized divided-difference coefficient,
which is nonzero at each exponent. -/
def baseCoeff {M : ℕ} (a : Fin (M+1) → ℝ) (j : Fin (M+1)) :=
  (M.factorial : ℝ) * Lagrange.nodalWeight Finset.univ a j

theorem baseCoeff_ne_zero {M : ℕ} (a : Fin (M+1) → ℝ) (ha : Function.Injective a)
    (j : Fin (M+1)) : baseCoeff a j ≠ 0 :=
  mul_ne_zero (by positivity) (Lagrange.nodalWeight_ne_zero ha.injOn (Finset.mem_univ _))

theorem baseJet_baseCoeff {M : ℕ} (a : Fin (M+1) → ℝ) (ha : Function.Injective a)
    (i : Fin (M+1)) : (baseJet a).mulVec (baseCoeff a) i = if (i:ℕ) = M then 1 else 0 := by
  let p : Polynomial ℝ := Polynomial.X^(i:ℕ)
  have deg : p.degree < ↑(Finset.univ : Finset (Fin (M+1))).card := by
    simp only [p,Polynomial.degree_X_pow,Finset.card_univ,Fintype.card_fin]
    exact_mod_cast i.isLt
  have hi := congrArg (fun q : Polynomial ℝ => q.coeff M) (Lagrange.eq_interpolate (s:=Finset.univ) ha.injOn deg)
  change p.coeff M = (Lagrange.interpolate _ a (fun j => p.eval (a j))).coeff M at hi
  rw [top_interpolate _ _ _ (by simp)] at hi
  simp only [p,Polynomial.coeff_X_pow,Polynomial.eval_pow,Polynomial.eval_X] at hi
  calc
    _ = ((M.factorial : ℝ)/(i:ℕ).factorial) * ∑ j, (a j)^(i:ℕ) * Lagrange.nodalWeight Finset.univ a j := by
      rw [Finset.mul_sum]
      unfold Matrix.mulVec dotProduct
      apply Finset.sum_congr rfl
      intro j _
      dsimp [baseJet,baseCoeff]
      ring
    _ = _ := by
      rw [← hi]
      by_cases h : (i:ℕ)=M
      · simp [h, Nat.factorial_ne_zero]
      · simp [h,Ne.symm h]


/-- Uniform coefficient control of each column of the moving interpolation matrix.
Its Taylor rows differ from the confluent limit by at most K H with fixed K. -/
theorem exponential_columns {r : ℕ} (hr : 0 < r) (a : Fin (2*r+1) → ℝ) :
    ∃ H₀ K : ℝ, 0 < H₀ ∧ 0 < K ∧ ∀ H, 0 < H → H ≤ H₀ →
    ∀ v : Finset ℝ, v.card = r → (∀ y ∈ v, |y| ≤ H) →
    ∃ q : Fin (2*r+1) → Polynomial ℝ, (∀ j, (q j).natDegree < 2*r) ∧
      (∀ j y, y ∈ v → (q j).eval y = Real.exp (a j*y)) ∧
      (∀ j y, y ∈ v → (q j).derivative.eval y = a j*Real.exp (a j*y)) ∧
      ∀ j m, m < 2*r → |(q j).coeff m - a j^m / m.factorial| ≤ K*H := by
  let A := 1 + ∑ j, |a j|
  let B := 1 + ∑ j, |a j^(2*r)| * Real.exp 1
  have Apos : 0 < A := by dsimp [A]; positivity
  have Bpos : 0 < B := by dsimp [B]; positivity
  refine ⟨min (1/2) (1/A),2*B,lt_min (by norm_num) (one_div_pos.mpr Apos),by positivity,?_⟩
  intro H hH hsmall v vc hv
  have ha (j) : |a j| * H ≤ 1 := by
    have bound := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |a i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    have ma : |a j| ≤ A := by dsimp only [A]; linarith
    have sz := (le_div_iff₀ Apos).mp (hsmall.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right ma hH.le]
  let f (j : Fin (2*r+1)) (m : ℕ) (x : ℝ) := (a j)^m * Real.exp (a j*x)
  have der (j m) (_ : m < 2*r) (x) : HasDerivAt (f j m) (f j (m+1) x) x := by
    convert ((((hasDerivAt_id x).const_mul (a j)).exp).const_mul ((a j)^m)) using 1
    simp [f,pow_succ,mul_comm,mul_left_comm,mul_assoc]
  choose q hd qv qd using fun j => exists_hermite_interpolant hr v vc (f j 0) (f j 1)
  refine ⟨q,hd,by simpa [f] using qv,by simpa [f] using qd,?_⟩
  intro j m hm
  have top (y : ℝ) (hy : y ∈ Icc (-H) H) : |f j (2*r) y| ≤ B := by
    have ah : a j*y ≤ 1 := (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)).trans (ha j))
    have ba := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => |a i^(2*r)| * Real.exp 1)
      (fun i _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ j)
    dsimp [f]
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ |a j^(2*r)| * Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ah) (abs_nonneg _)
      _ ≤ B := ba.trans (le_add_of_nonneg_left zero_le_one)
  have coeff := hermite_coeff_bound hr (f j) (der j) v vc hH.le Bpos.le hv top (q j) (hd j)
    (fun x hx => (qv j x hx).symm) (fun x hx => (qd j x hx).symm) m hm
  simp only [f,mul_zero,Real.exp_zero,mul_one] at coeff
  apply coeff.trans
  have h2 : 2*H ≤ 1 := by linarith [hsmall.trans (min_le_left _ _)]
  have ph := pow_le_of_le_one (show 0 ≤ 2*H by positivity) h2 (show 2*r-m ≠ 0 by omega)
  have m1 : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc
    _ ≤ (2*H)^(2*r-m)*B := div_le_self (by positivity) m1
    _ ≤ (2*H)*B := mul_le_mul_of_nonneg_right ph Bpos.le
    _ = _ := by ring


def movingMatrix {M : ℕ} (a : Fin (M+1) → ℝ) (q : Fin (M+1) → Polynomial ℝ) :
    Matrix (Fin (M+1)) (Fin (M+1)) ℝ :=
  fun i j => if (i:ℕ) = M then baseJet a i j else (q j).coeff i

/-- Polynomial rows of the moving system enforce exact exponential value and derivative
contacts. The final unperturbed row fixes the 2r-th derivative at zero. -/
theorem moving_contacts {M : ℕ} (a c : Fin (M+1) → ℝ) (ha : Function.Injective a)
    (q : Fin (M+1) → Polynomial ℝ) (v : Finset ℝ)
    (hd : ∀ j, (q j).natDegree < M) (qv : ∀ j y, y ∈ v → (q j).eval y = Real.exp (a j*y))
    (qd : ∀ j y, y ∈ v → (q j).derivative.eval y = a j*Real.exp (a j*y))
    (eqn : (movingMatrix a q).mulVec c = (baseJet a).mulVec (baseCoeff a)) :
    (∀ y ∈ v, expJet a c 0 y = 0) ∧ (∀ y ∈ v, expJet a c 1 y = 0) ∧ expJet a c M 0 = M.factorial := by
  let Q := ∑ j, Polynomial.C (c j) * q j
  have row (i : Fin (M+1)) := (congrFun eqn i).trans (baseJet_baseCoeff a ha i)
  have hQ : Q = 0 := by
    apply Polynomial.ext
    intro m
    by_cases h : m < M
    · let i : Fin (M+1) := ⟨m,by omega⟩
      have hi : (i:ℕ) ≠ M := ne_of_lt h
      simpa [Q,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,Matrix.mulVec,dotProduct,movingMatrix,hi,i,h.ne,mul_comm]
        using row i
    · simp [Q,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul,
        fun j => Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hd j) (le_of_not_gt h))]
  refine ⟨?_,?_,?_⟩
  · intro y hy
    have he := congrArg (Polynomial.eval y) hQ
    simpa [Q,Polynomial.eval_finset_sum,expJet,fun j => qv j y hy] using he
  · intro y hy
    have he := congrArg (fun p : Polynomial ℝ => p.derivative.eval y) hQ
    simpa [Q,Polynomial.eval_finset_sum,Polynomial.derivative_sum,Polynomial.derivative_mul,expJet,
      fun j => qd j y hy,mul_comm,mul_assoc,mul_left_comm] using he
  · have last := row (Fin.last M)
    simp only [Matrix.mulVec, dotProduct, movingMatrix, Fin.val_last, if_true, baseJet, div_mul_eq_mul_div,
      ← Finset.sum_div] at last
    have hfac : (M.factorial:ℝ) ≠ 0 := by positivity
    simpa [expJet] using (div_eq_iff hfac).mp last

/-- Moving Hermite interpolant synthesis. Constants are selected before the moving
nodes. Coefficients are uniformly O(H) from the explicit nonzero last divided-
difference column, with exact double contacts and normalized top derivative. -/
theorem moving_dual_synthesis {r : ℕ} (hr : 0 < r) (a : Fin (2*r+1) → ℝ) (ha : Function.Injective a) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ v : Finset ℝ, v.card = r → (∀ y ∈ v, |y| ≤ H) →
      ∃ c : Fin (2*r+1) → ℝ, ‖c-baseCoeff a‖ ≤ C*H ∧ (∀ j, c j ≠ 0) ∧
        (∀ y ∈ v, expJet a c 0 y = 0) ∧ (∀ y ∈ v, expJet a c 1 y = 0) ∧
        expJet a c (2*r) 0 = (2*r).factorial := by
  obtain ⟨H₁,K,hH₁,hK,columns⟩ := exponential_columns hr a
  obtain ⟨L,hL,base⟩ := baseJet_stability a ha
  let N : ℝ := ((2*r+1:ℕ):ℝ)
  let C := 1 + 2*L*(N*K)*‖baseCoeff a‖
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨j₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (2*r+1)))
    (fun i => |baseCoeff a i|) Finset.univ_nonempty
  let δ := |baseCoeff a j₀|
  have hδ : 0 < δ := abs_pos.mpr (baseCoeff_ne_zero a ha j₀)
  have hDen : 0 < 2*L*(N*K) := by positivity
  refine ⟨C,min H₁ (min (1/(2*L*(N*K))) (δ/(2*C))),hC,
    lt_min hH₁ (lt_min (one_div_pos.mpr hDen) (div_pos hδ (by positivity))),?_⟩
  intro H hH hsmall v vc hv
  obtain ⟨q,hd,qv,qd,hcols⟩ := columns H hH (hsmall.trans (min_le_left _ _)) v vc hv
  have hentry (i j : Fin (2*r+1)) : |baseJet a i j - movingMatrix a q i j| ≤ K*H := by
    by_cases h : (i:ℕ) = 2*r
    · simp [movingMatrix,h,mul_nonneg hK.le hH.le]
    · rw [movingMatrix,if_neg h,abs_sub_comm]
      exact hcols j i (by have := i.isLt; omega)
  have h1 := (le_div_iff₀ hDen).mp ((hsmall.trans (min_le_right _ _)).trans (min_le_left _ _))
  have h2 := (le_div_iff₀ (by positivity : 0 < 2*C)).mp ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _))
  obtain ⟨c,hc,near,_⟩ := solve_nearby (baseJet a).mulVecLin (movingMatrix a q).mulVecLin
    (L:=L) (e:=N*(K*H)) hL.le (by linarith) base
    (fun x => matrix_perturb _ _ (mul_nonneg hK.le hH.le) hentry x) (baseCoeff a)
  have bound : ‖c-baseCoeff a‖ ≤ C*H := by
    apply near.trans
    dsimp only [C]
    linarith
  refine ⟨c,bound,?_,moving_contacts a c ha q v hd qv qd hc⟩
  intro j hj
  have hh := (norm_le_pi_norm (c - baseCoeff a) j).trans bound
  have hl : δ ≤ |baseCoeff a j| := least j (Finset.mem_univ _)
  simp only [Pi.sub_apply,hj,zero_sub,norm_neg,Real.norm_eq_abs] at hh
  linarith


theorem weighted_cost_stability {n : ℕ} (b c d : Fin n → ℝ) :
    |(∑ j, b j * |c j|) - (∑ j, b j * |d j|)| ≤ (∑ j, |b j|) * ‖c-d‖ := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [← mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (abs_abs_sub_abs_le _ _).trans (by simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (c-d) i)

/-- Global nonnegative certificate synthesized at moving contacts. The same fixed
constant controls its local relative error, coefficient error and weighted dual cost. -/
theorem uniform_global_dual {r : ℕ} (hr : 0 < r) (a : Fin (2*r+1) → ℝ) (ha : Function.Injective a) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ v : Finset ℝ, v.card = r → (∀ y ∈ v, |y| ≤ H) →
      ∃ c : Fin (2*r+1) → ℝ, ‖c-baseCoeff a‖ ≤ C*H ∧
        (∀ y ∈ v, expJet a c 0 y = 0) ∧ (∀ y ∈ v, expJet a c 1 y = 0) ∧
        expJet a c (2*r) 0 = (2*r).factorial ∧ (∀ x, 0 ≤ expJet a c 0 x) ∧
        (∀ z, |z| ≤ H → z ∉ v → 0 < expJet a c 0 z) ∧
        (∀ z, |z| ≤ H → let P := (Lagrange.nodal v id).eval z
          |expJet a c 0 z - P^2| ≤ P^2*(C*H)) ∧
        ∀ b : Fin (2*r+1) → ℝ,
          |(∑ j, b j * |c j|) - (∑ j, b j * |baseCoeff a j|)| ≤ (∑ j, |b j|)*(C*H) := by
  obtain ⟨D,h,Dp,hp,syn⟩ := moving_dual_synthesis hr a ha
  let A := 1 + ∑ j, |a j|
  let T := ‖baseCoeff a‖ + D
  let B := 1 + (∑ j, |a j^(2*r)| * T * (2 * |a j|)) / (2*r).factorial
  have Ap : 0 < A := by dsimp [A]; positivity
  have Tp : 0 < T := by dsimp [T]; positivity
  have Bp : 0 < B := by dsimp [B]; positivity
  let C := max D B
  refine ⟨C,min h (min 1 (min (1/(2*A)) (1/(4*B)))),lt_of_lt_of_le Dp (le_max_left _ _),
    lt_min hp (lt_min zero_lt_one (lt_min (one_div_pos.mpr (by positivity)) (one_div_pos.mpr (by positivity)))),?_⟩
  intro H hH hs v vc hv
  have bounds := le_min_iff.mp (le_min_iff.mp hs).2
  have HH := le_min_iff.mp bounds.2
  obtain ⟨c,near,nz,hz,hd,hn⟩ := syn H hH (le_min_iff.mp hs).1 v vc hv
  have cn : ‖c‖ ≤ T := by
    have tr : ‖c‖ ≤ ‖c-baseCoeff a‖+‖baseCoeff a‖ := by simpa using norm_add_le (c-baseCoeff a) (baseCoeff a)
    dsimp only [T]
    linarith [mul_le_mul_of_nonneg_left bounds.1 Dp.le]
  have aa (i) : |a i| * (2*H) ≤ 1 := by
    have lo (i) : |a i| ≤ A := (Finset.single_le_sum (s:=Finset.univ) (f:=fun j => |a j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
    have hh := (le_div_iff₀ (by positivity : 0 < 2*A)).mp HH.1
    nlinarith [mul_le_mul_of_nonneg_right (lo i) hH.le]
  let E := (∑ i, |a i^(2*r)*c i| * (2 * |a i|))/(2*r).factorial
  have eb : E ≤ B := by
    dsimp only [B,E]
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    have pi : |c i| ≤ T := (by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm c i).trans cn)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi (abs_nonneg _)) (by positivity)
  have small : E*(2*H) < 1 := by
    have h₄ := (le_div_iff₀ (by positivity : 0 < 4*B)).mp HH.2
    nlinarith [mul_le_mul_of_nonneg_right eb hH.le]
  have globalAux {n : ℕ} (hc : n = 2*r+1) (a' c' : Fin n → ℝ) (hi : Function.Injective a')
      (nn : ∀ i, c' i ≠ 0) (sz : ∀ i, |a' i| * (2*H) ≤ 1)
      (z0 : ∀ y ∈ v, expJet a' c' 0 y = 0) (d0 : ∀ y ∈ v, expJet a' c' 1 y = 0)
      (n0 : expJet a' c' (2*r) 0 = (2*r).factorial)
      (sm : ((∑ i, |a' i^(2*r) * c' i| * (2 * |a' i|)) / (2*r).factorial) * (2*H) < 1) :
      (∀ x, 0 ≤ expJet a' c' 0 x) ∧ ∀ z, |z| ≤ 2*H → z ∉ v → 0 < expJet a' c' 0 z := by
    have he : n = 2*r-1+1+1 := by omega
    clear hc
    subst n
    exact dual_global_certificate hr a' c' hi nn v vc (H:=2*H) (by positivity) sz (fun y hy => by linarith [hv y hy]) z0 d0 n0 sm
  obtain ⟨glob,pos⟩ := globalAux rfl a c ha nz aa hz hd hn small
  have bb : ‖c-baseCoeff a‖ ≤ C*H := near.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le)
  refine ⟨c,bb,hz,hd,hn,glob,fun z h' => pos z (by linarith),?_,?_⟩
  · intro z h' P
    have ar (i) : |a i| * H ≤ 1 := by nlinarith [aa i,mul_nonneg (abs_nonneg (a i)) hH.le]
    have ee : E*H ≤ C*H := mul_le_mul_of_nonneg_right (eb.trans (le_max_right _ _)) hH.le
    exact (dual_pointwise_remainder hr a c v vc ar hv hz hd hn z h').trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ee (sq_nonneg P))
  · intro b
    exact (weighted_cost_stability b c (baseCoeff a)).trans (mul_le_mul_of_nonneg_left bb (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))


end T2
end
#print axioms T2.expJet_hasDerivAt
#print axioms T2.dual_pointwise_remainder

#print axioms T2.dual_global_certificate
#print axioms T2.solve_nearby
#print axioms T2.matrix_perturb
#print axioms T2.inverseJet_mul
#print axioms T2.baseJet_stability
#print axioms T2.baseCoeff_ne_zero
#print axioms T2.baseJet_baseCoeff
#print axioms T2.exponential_columns
#print axioms T2.moving_contacts
#print axioms T2.moving_dual_synthesis
#print axioms T2.weighted_cost_stability
#print axioms T2.uniform_global_dual

open Set MeasureTheory
open scoped BigOperators
noncomputable section
namespace T2

/-- Lower coefficients of the squared node polynomial are small, even if gaps collapse.
They are recovered as Hermite errors for the monomial X^(2r). -/
theorem nodal_square_coeff {r : ℕ} (hr : 0 < r) {H : ℝ} (hH : 0 ≤ H) (v : Finset ℝ)
    (vc : v.card = r) (hv : ∀ y ∈ v, |y| ≤ H) (m : ℕ) (hm : m < 2*r) :
    |((Lagrange.nodal v id)^2).coeff m| ≤ (2*H)^(2*r-m)*(2*r).factorial / m.factorial := by
  let X : Polynomial ℝ := Polynomial.X^(2*r)
  let N := Lagrange.nodal v id
  let W := N^2
  let q := X-W
  have hN : N.Monic := Lagrange.nodal_monic
  have hW : W.Monic := hN.pow 2
  have hX : X.Monic := Polynomial.monic_X_pow _
  have dX : X.natDegree = 2*r := by simp [X]
  have dW : W.natDegree = 2*r := by simp [W,hN.natDegree_pow,N,Lagrange.natDegree_nodal,vc]
  have dq : q.natDegree < 2*r := by
    by_cases eq : q = 0
    · simp [eq]; omega
    · apply (Polynomial.natDegree_lt_iff_degree_lt eq).mpr
      have d := Polynomial.degree_sub_lt (p:=X) (q:=W)
        (by rw [Polynomial.degree_eq_natDegree hX.ne_zero,Polynomial.degree_eq_natDegree hW.ne_zero,dX,dW])
        hX.ne_zero (show X.leadingCoeff = W.leadingCoeff from hX.trans hW.symm)
      simpa [q,Polynomial.degree_eq_natDegree hX.ne_zero,dX] using d
  let f (m : ℕ) (x : ℝ) := (Polynomial.derivative^[m] X).eval x
  have der (j : ℕ) (_ : j < 2*r) (x : ℝ) : HasDerivAt (f j) (f (j+1) x) x := by
    simpa [f,Function.iterate_succ_apply'] using poly_hasDerivAt (Polynomial.derivative^[j] X) x
  have zero (x : ℝ) (hx : x ∈ v) : N.eval x = 0 := Lagrange.eval_nodal_at_node (v:=id) hx
  have top : ∀ x ∈ Icc (-H) H, |f (2*r) x| ≤ ((2*r).factorial:ℝ) := by
    simp [f,top_derivative_monic hX dX]
  have co := hermite_coeff_bound hr f der v vc hH (by positivity) hv top q dq
    (by intro x hx; simp [q,W,f,zero x hx])
    (by intro x hx; simp [q,W,f,pow_two,Polynomial.derivative_mul,zero x hx]) m hm
  have fm : f m 0 = 0 := by
    simp [f,← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,X,Polynomial.coeff_X_pow,hm.ne]
  simpa [q,X,W,N,Polynomial.coeff_X_pow,hm.ne,fm] using co

/-- A degree-2r surrogate with exact top Taylor coefficient, exact reference readings
and an off-node error proportional to H P(x)^2, uniformly on the shrinking interval. -/
theorem reading_surrogate {r : ℕ} (hr : 0 < r) (a g : ℝ) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ v : Finset ℝ, v.card = r → (∀ y ∈ v, |y| ≤ H) →
      ∃ p : Polynomial ℝ, p.natDegree ≤ 2*r ∧
        p.coeff (2*r) = a^(2*r)*g/(2*r).factorial ∧
        (∀ m, m ≤ 2*r → |p.coeff m - a^m*g/m.factorial| ≤ C*H) ∧
        (∀ y ∈ v, p.eval y = g*Real.exp (a*y)) ∧
        ∀ z, |z| ≤ H → |g*Real.exp (a*z)-p.eval z| ≤ C*H * ((Lagrange.nodal v id).eval z)^2 := by
  let F : ℝ := (2*r).factorial
  let t := a^(2*r)*g/F
  let B := |a^(2*r)*g| * Real.exp 1
  let C := 1 + 2*B + |t| * (2*F) + |t| * (2 * |a|)
  have Fp : 0 < F := by dsimp [F]; positivity
  have Bn : 0 ≤ B := by dsimp [B]; positivity
  have Cp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,min (1/2) (1/(1 + |a|)),Cp,lt_min (by norm_num) (one_div_pos.mpr (by positivity)),?_⟩
  intro H hH hs v vc hv
  have ha : |a| * H ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1 + |a|)).mp (hs.trans (min_le_right _ _))
    nlinarith
  obtain ⟨q,dq,qv,qd,qr⟩ := exponential_hermite_uniform hr v vc g (-a) H (by simpa using ha) hv
  simp only [neg_neg] at qv qd qr
  let W := (Lagrange.nodal v id)^2
  let p := q + Polynomial.C t * W
  have hN : (Lagrange.nodal v id).Monic := Lagrange.nodal_monic
  have hW : W.Monic := hN.pow 2
  have dW : W.natDegree = 2*r := by simp [W,hN.natDegree_pow,Lagrange.natDegree_nodal,vc]
  have hm : W.coeff (2*r) = 1 := by rw [← dW,Polynomial.coeff_natDegree]; exact hW
  have hp : p.coeff (2*r) = t := by simp [p,Polynomial.coeff_C_mul,hm,Polynomial.coeff_eq_zero_of_natDegree_lt dq]
  refine ⟨p, (Polynomial.natDegree_add_le _ _).trans (max_le dq.le ((Polynomial.natDegree_C_mul_le _ _).trans dW.le)),hp,?_,?_,?_⟩
  · intro m hm'
    rcases eq_or_lt_of_le hm' with rfl | hm'
    · simpa [hp,t,F] using (mul_nonneg Cp.le hH.le)
    let f (j : ℕ) (x : ℝ) := a^j*g*Real.exp (a*x)
    have der (j : ℕ) (_ : j < 2*r) (x : ℝ) : HasDerivAt (f j) (f (j+1) x) x := by
      convert ((((hasDerivAt_id x).const_mul a).exp).const_mul (a^j*g)) using 1
      simp [f,pow_succ,mul_comm,mul_assoc,mul_left_comm]
    have hh := hermite_coeff_bound hr f der v vc hH.le Bn hv (fun y hy => by
      dsimp only [f,B]
      rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr hy) (abs_nonneg _)).trans ha))
      q dq (by intro y hy; simpa [f] using (qv y hy).symm)
      (by intro y hy; simpa [f,mul_assoc] using (qd y hy).symm) m hm'
    simp only [f,mul_zero,Real.exp_zero,mul_one] at hh
    have pp := pow_le_of_le_one (show 0 ≤ 2*H by positivity) (show 2*H ≤ 1 by linarith [hs.trans (min_le_left _ _)]) (show 2*r-m ≠ 0 by omega)
    have fac : 1 ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have ub := (div_le_self (a:=(2*H)^(2*r-m)*B) (by positivity) fac).trans (mul_le_mul_of_nonneg_right pp Bn)
    have wb := (nodal_square_coeff hr hH.le v vc hv m hm').trans ((div_le_self (by positivity) fac).trans (mul_le_mul_of_nonneg_right pp Fp.le))
    calc
      _ = |(q.coeff m-a^m*g/m.factorial) + t*W.coeff m| := by rw [show p.coeff m=q.coeff m+t*W.coeff m by simp [p,Polynomial.coeff_C_mul]]; ring_nf
      _ ≤ |q.coeff m-a^m*g/m.factorial| + |t| * |W.coeff m| := by simpa only [abs_mul] using abs_add_le (q.coeff m-a^m*g/m.factorial) (t*W.coeff m)
      _ ≤ 2*H*B + |t| * (2*H*F) := add_le_add (hh.trans ub) (mul_le_mul_of_nonneg_left wb (abs_nonneg _))
      _ ≤ C*H := by dsimp only [C]; nlinarith [mul_nonneg (abs_nonneg t) (mul_nonneg (abs_nonneg a) hH.le)]
  · intro y hy
    have hz : (Lagrange.nodal v id).eval y = 0 := Lagrange.eval_nodal_at_node (v:=id) hy
    simp [p,W,hz,qv y hy]
  · intro z hz
    let P := (Lagrange.nodal v id).eval z
    have e := qr z hz
    change |g*Real.exp (a*z)-q.eval z-P^2*t| ≤ P^2 * |t| * (2 * |-a| *H) at e
    have pe : g*Real.exp (a*z)-p.eval z = g*Real.exp (a*z)-q.eval z-P^2*t := by simp [p,W,P]; ring
    rw [pe]
    apply e.trans
    rw [abs_neg]
    have Bt : |t| * (2 * |a|) ≤ C := by dsimp only [C]; nlinarith [mul_nonneg (abs_nonneg t) Fp.le]
    have Bth := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Bt hH.le) (sq_nonneg P)
    linarith

/-- Weighted evaluation on an arbitrary finite law of raw physical offsets. -/
def lawEval {n : ℕ} (w x : Fin n → ℝ) (f : ℝ → ℝ) := ∑ i, w i * f (x i)

theorem eval_by_raw_moments {n M : ℕ} (w x : Fin n → ℝ) (p : Polynomial ℝ) (hp : p.natDegree ≤ M) :
    lawEval w x (fun y => p.eval y) =
      ∑ m : Fin (M+1), p.coeff m * lawEval w x (fun y => y^(m:ℕ)) := by
  unfold lawEval
  calc
    _ = ∑ i, ∑ m : Fin (M+1), w i * (p.coeff m * (x i)^(m:ℕ)) := by
      apply Finset.sum_congr rfl
      intro i _
      dsimp only
      rw [Polynomial.eval_eq_sum_range' (show p.natDegree < M+1 by omega), ← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring

theorem polynomial_moment_transfer {n k M : ℕ} (u : Fin (M+1) → ℝ) {η : ℝ}
    (w x : Fin n → ℝ) (v y : Fin k → ℝ)
    (mom : ∀ m : Fin (M+1), lawEval v y (fun s => s^(m:ℕ)) - lawEval w x (fun s => s^(m:ℕ)) = η*u m)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ M) :
    lawEval v y (fun s => p.eval s) - lawEval w x (fun s => p.eval s) =
      η * ∑ m : Fin (M+1), p.coeff m * u m := by
  rw [eval_by_raw_moments _ _ p hp,eval_by_raw_moments _ _ p hp,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← mul_sub, mom]
  ring

/-- All feasible quadrature readings obey their linearized kinetic shifts up to
O(ηH), with no smallest-weight or minimum-gap condition. -/
theorem raw_reading_transfer {r : ℕ} (hr : 0 < r) (a g U : ℝ) (hU : 0 ≤ U) :
    ∃ C H₀ : ℝ, 0 < C ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      ∀ (x w : Fin r → ℝ), Function.Injective x → (∀ i, |x i| ≤ H) →
      ∀ (k : ℕ) (y v : Fin k → ℝ), (∀ i, 0 ≤ v i) → (∀ i, |y i| ≤ H) →
      ∀ (η : ℝ) (u : Fin (2*r+1) → ℝ), 0 ≤ η → (∀ m, |u m| ≤ U) →
      (∀ m : Fin (2*r+1), lawEval v y (fun s => s^(m:ℕ)) - lawEval w x (fun s => s^(m:ℕ)) = η*u m) →
      |lawEval v y (fun s => g*Real.exp (a*s)) - lawEval w x (fun s => g*Real.exp (a*s)) -
        η*(∑ m : Fin (2*r+1), (a^(m:ℕ)*g/(m:ℕ).factorial)*u m)| ≤ C*(η*H) := by
  classical
  obtain ⟨B,h,Bp,hp,approx⟩ := reading_surrogate hr a g
  let F : ℝ := (2*r).factorial
  let N : ℝ := ((2*r+1:ℕ):ℝ)
  let K := 1+F
  let C := 1+B*(N*(K*U))+N*(B*U)
  have Fp : 0 < F := by dsimp [F]; positivity
  have Np : 0 < N := by dsimp [N]; positivity
  have Kp : 0 < K := by dsimp [K]; positivity
  have Cp : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,min h (1/2),Cp,lt_min hp (by norm_num),?_⟩
  intro H hH hsmall x w hx hv k y v hpos hy η u hη hu mom
  let V := Finset.univ.image x
  have vc : V.card = r := by simp [V,Finset.card_image_of_injective _ hx]
  have vx : ∀ z ∈ V, |z| ≤ H := by
    rintro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hv i
  have nod (i : Fin r) : x i ∈ V := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨p,dp,_,coeff,values,off⟩ := approx H hH (hsmall.trans (min_le_left _ _)) V vc vx
  let W := (Lagrange.nodal V id)^2
  have hN : (Lagrange.nodal V id).Monic := Lagrange.nodal_monic
  have Wm : W.Monic := hN.pow 2
  have Wd : W.natDegree = 2*r := by simp [W,hN.natDegree_pow,Lagrange.natDegree_nodal,vc]
  have Wzero (i : Fin r) : W.eval (x i) = 0 := by
    have z : (Lagrange.nodal V id).eval (x i) = 0 := Lagrange.eval_nodal_at_node (v:=id) (nod i)
    simp [W,z]
  have wh (m : Fin (2*r+1)) : |W.coeff m| ≤ K := by
    by_cases hm : (m:ℕ) = 2*r
    · rw [hm,← Wd,Polynomial.coeff_natDegree,show W.leadingCoeff=1 from Wm,abs_one]
      dsimp only [K]; linarith
    · have lt : (m:ℕ) < 2*r := by have := m.isLt; omega
      have c := nodal_square_coeff hr hH.le V vc vx m lt
      have po := pow_le_one₀ (n:=2*r-(m:ℕ)) (show 0 ≤ 2*H by positivity) (show 2*H ≤ 1 by linarith [hsmall.trans (min_le_right _ _)])
      have ff : 1 ≤ ((m:ℕ).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m:ℕ)
      apply c.trans
      exact (div_le_self (by positivity) ff).trans ((mul_le_of_le_one_left Fp.le po).trans (le_add_of_nonneg_left zero_le_one))
  have wm := polynomial_moment_transfer u w x v y mom W Wd.le
  have refzero : lawEval w x (fun s => W.eval s) = 0 := by simp [lawEval,Wzero]
  rw [refzero,sub_zero] at wm
  have energy : lawEval v y (fun s => W.eval s) ≤ η*(N*(K*U)) := by
    rw [wm]
    apply mul_le_mul_of_nonneg_left _ hη
    calc
      _ ≤ ∑ _ : Fin (2*r+1), K*U := Finset.sum_le_sum (fun m _ => (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (wh m) (hu m) (abs_nonneg _) Kp.le))
      _ = _ := by simp [N]
  let f (s : ℝ) := g*Real.exp (a*s)
  have er : |lawEval v y f - lawEval v y (fun s => p.eval s)| ≤ B*H * lawEval v y (fun s => W.eval s) := by
    unfold lawEval
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub,abs_mul,abs_of_nonneg (hpos i)]
    have o := mul_le_mul_of_nonneg_left (off (y i) (hy i)) (hpos i)
    simpa [W,f,mul_assoc,mul_comm,mul_left_comm] using o
  have ref : lawEval w x f = lawEval w x (fun s => p.eval s) := by
    unfold lawEval
    exact Finset.sum_congr rfl (fun i _ => congrArg (w i * ·) (values _ (nod i)).symm)
  have sc : |(∑ m : Fin (2*r+1), p.coeff m*u m) - ∑ m : Fin (2*r+1), (a^(m:ℕ)*g/(m:ℕ).factorial)*u m| ≤ N * (B*H*U) := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin (2*r+1), B*H*U := Finset.sum_le_sum (fun m _ => by
        rw [← sub_mul,abs_mul]
        exact mul_le_mul (coeff m (by have := m.isLt; omega)) (hu m) (abs_nonneg _) (mul_nonneg Bp.le hH.le))
      _ = _ := by simp [N]
  let T := ∑ m : Fin (2*r+1), (a^(m:ℕ)*g/(m:ℕ).factorial)*u m
  let S := ∑ m : Fin (2*r+1), p.coeff m*u m
  change |lawEval v y f - lawEval w x f - η*T| ≤ C*(η*H)
  have pm := polynomial_moment_transfer u w x v y mom p dp
  change _ = η*S at pm
  rw [ref, show lawEval v y f-lawEval w x (fun s => p.eval s)-η*T =
    (lawEval v y f-lawEval v y (fun s => p.eval s))+η*(S-T) by linarith]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hη]
  have e1 := er.trans (mul_le_mul_of_nonneg_left energy (mul_nonneg Bp.le hH.le))
  have e2 := mul_le_mul_of_nonneg_left sc hη
  apply (add_le_add e1 e2).trans
  dsimp only [C]
  nlinarith [mul_nonneg hη hH.le]


def taylorRead {r : ℕ} (t k : ℝ) (u : Fin (2*r+1) → ℝ) :=
  ∑ m : Fin (2*r+1), ((-t)^(m:ℕ)*Real.exp (-k*t)/(m:ℕ).factorial)*u m

/-- The maximizing polynomial supplies a full physical Taylor jet, including its
zeroth moment, factorials, signs, and normalization at every measured time. -/
theorem maximizing_jet {n r : ℕ} (hr : 0 < r) (hn : 2*r ≤ n) (t σ : Fin n → ℝ)
    (ht : StrictMono t) (hp : ∀ j, 0 < t j) (hs : ∀ j, 0 < σ j) (k : ℝ) :
    ∃ u : Fin (2*r+1) → ℝ, u 0 = 0 ∧ u (Fin.last (2*r)) = design r t σ k ∧
      ∀ j, |taylorRead (t j) k u| ≤ σ j := by
  obtain ⟨p,dp,dc,raw⟩ := (design_isGreatest hr hn t σ ht hp hs k).1
  let u : Fin (2*r+1) → ℝ := fun m => if (m:ℕ)=0 then 0 else
    (-1)^(m:ℕ)*(m:ℕ).factorial * p.coeff ((m:ℕ)-1)
  have ev : (-1:ℝ)^(2*r) = 1 := (show Even (2*r) from ⟨r, by omega⟩).neg_one_pow
  refine ⟨u,by simp [u],by simpa [u,ev,show 2*r ≠ 0 by omega] using dc.symm,?_⟩
  intro j
  have reading : taylorRead (t j) k u = Real.exp (-k*t j)*t j*p.eval (t j) := by
    have dv := Polynomial.eval_eq_sum_range' (p:=p) (n:=2*r) (by omega) (t j)
    rw [← Fin.sum_univ_eq_sum_range] at dv
    rw [taylorRead,Fin.sum_univ_succ,dv,Finset.mul_sum]
    simp only [Fin.val_zero,pow_zero,one_mul,Nat.factorial_zero,Nat.cast_one,div_one,
      show u 0 = 0 by simp [u], mul_zero,zero_add]
    apply Finset.sum_congr rfl
    intro i _
    simp only [u,Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    have hfact : ((i:ℕ)+1).factorial ≠ 0 := Nat.factorial_ne_zero _
    field_simp
    have signpow (m : ℕ) : (-t j)^m * (-1:ℝ)^m = (t j)^m := by rw [← mul_pow]; simp
    rw [show (-t j)^((i:ℕ)+1) * Real.exp (-(k*t j)) * ((-1:ℝ)^((i:ℕ)+1) * ↑((i:ℕ)+1).factorial * p.coeff i) =
      ((-t j)^((i:ℕ)+1) * (-1:ℝ)^((i:ℕ)+1)) * (Real.exp (-(k*t j)) * ↑((i:ℕ)+1).factorial * p.coeff i) by ring,signpow,pow_succ]
    ring
  rw [reading]
  exact raw j

/-- Shrinking the moment optimum by 1−K H makes every kinetic measurement feasible.
The constant is uniform over all moving reference configurations and all finite
positive recovery rules with the specified moments in the radius H. -/
theorem contracted_raw_feasible {n r : ℕ} (hr : 0 < r) (hn : 2*r ≤ n) (t σ : Fin n → ℝ)
    (ht : StrictMono t) (hp : ∀ j, 0 < t j) (hs : ∀ j, 0 < σ j) (k : ℝ) :
    ∃ u : Fin (2*r+1) → ℝ, u 0 = 0 ∧ u (Fin.last (2*r)) = design r t σ k ∧
    ∃ K H₀ : ℝ, 0 < K ∧ 0 < H₀ ∧ ∀ H, 0 < H → H ≤ H₀ →
      let θ := 1-K*H
      1/2 ≤ θ ∧ θ ≤ 1 ∧
      ∀ (x w : Fin r → ℝ), Function.Injective x → (∀ i, |x i| ≤ H) →
      ∀ (s : ℕ) (y v : Fin s → ℝ), (∀ i, 0 ≤ v i) → (∀ i, |y i| ≤ H) →
      ∀ η : ℝ, 0 ≤ η → (∀ m : Fin (2*r+1),
        lawEval v y (fun z => z^(m:ℕ)) - lawEval w x (fun z => z^(m:ℕ)) = η*(θ*u m)) →
      ∀ j, |lawEval v y (fun z => Real.exp (-(k+z)*t j)) -
        lawEval w x (fun z => Real.exp (-(k+z)*t j))| ≤ η*σ j := by
  obtain ⟨u,u0,ul,uj⟩ := maximizing_jet hr hn t σ ht hp hs k
  let U := ∑ m, |u m|
  have hu (m) : |u m| ≤ U := Finset.single_le_sum (f:=fun i => |u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m)
  have Un : 0 ≤ U := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  choose C R Cp Rp near using fun j => raw_reading_transfer hr (-t j) (Real.exp (-k*t j)) U Un
  have unit : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  obtain ⟨j₀,_,least⟩ := Finset.exists_min_image _ R unit
  let K := 1 + ∑ j, C j/σ j
  have Kp : 0 < K := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => div_nonneg (Cp i).le (hs i).le)))
  refine ⟨u,u0,ul,K,min (R j₀) (1/(2*K)),Kp,lt_min (Rp _) (one_div_pos.mpr (by positivity)),?_⟩
  intro H hH hsmall θ
  have hcon := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (hsmall.trans (min_le_right _ _))
  have half : 2*(K*H) ≤ 1 := by convert hcon using 1; ring
  have kh : K*H ≤ (1/2:ℝ) := (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rwa [mul_comm])
  have hθ : (1/2:ℝ) ≤ θ := calc
    _ = 1-(1/2:ℝ) := by norm_num
    _ ≤ _ := sub_le_sub_left kh 1
  have hθn : 0 ≤ θ := (by norm_num : (0:ℝ) ≤ 1/2).trans hθ
  have hθu : θ ≤ 1 := by dsimp only [θ]; linarith [mul_nonneg Kp.le hH.le]
  refine ⟨hθ,hθu,?_⟩
  intro x w hx hv s y v vy ys η hη mom j
  have tr := near j H hH ((hsmall.trans (min_le_left _ _)).trans (least _ (Finset.mem_univ j)))
    x w hx hv s y v vy ys η (fun m => θ*u m) hη (fun m => by
      rw [abs_mul,abs_of_nonneg hθn]; exact (mul_le_of_le_one_left (abs_nonneg _) hθu).trans (hu m)) mom
  have rd : (∑ m : Fin (2*r+1), ((-t j)^(m:ℕ)*Real.exp (-k*t j)/(m:ℕ).factorial)*(θ*u m)) =
      θ*taylorRead (t j) k u := by
    rw [taylorRead,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have ph (z : ℝ) : Real.exp (-k*t j)*Real.exp (-t j*z) = Real.exp (-(k+z)*t j) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [rd,ph] at tr
  have cr : C j ≤ K*σ j := by
    apply (div_le_iff₀ (hs j)).mp
    exact (Finset.single_le_sum (s:=Finset.univ) (f:=fun l => C l/σ l) (fun i _ => div_nonneg (Cp i).le (hs i).le)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  let Δ := lawEval v y (fun z => Real.exp (-(k+z)*t j)) - lawEval w x (fun z => Real.exp (-(k+z)*t j))
  change |Δ - η*(θ*taylorRead (t j) k u)| ≤ C j*(η*H) at tr
  calc
    |Δ| ≤ |Δ-η*(θ*taylorRead (t j) k u)| + |η*(θ*taylorRead (t j) k u)| := by simpa using abs_add_le (Δ-η*(θ*taylorRead (t j) k u)) (η*(θ*taylorRead (t j) k u))
    _ ≤ C j*(η*H) + η*(θ*σ j) := by
      simp only [abs_mul,abs_of_nonneg hη,abs_of_nonneg hθn]
      exact add_le_add tr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (uj j) hθn) hη)
    _ ≤ η*σ j := by
      dsimp only [θ]
      nlinarith [mul_le_mul_of_nonneg_right cr (mul_nonneg hη hH.le)]


/-- Convert a positive finite physical quadrature into a feasible probability
measure, retaining its exact anchor mass and its support-cardinality certificate. -/
theorem physical_atomic_recovery {r n s : ℕ} (t σ : Fin n → ℝ) (k η z : ℝ)
    (x w : Fin r → ℝ) (y v : Fin s → ℝ) (anchor : Fin s)
    (hinj : Function.Injective y) (hz : y anchor = z) (hy : ∀ i, 0 ≤ k+y i)
    (hv : ∀ i, 0 < v i) (hw : ∑ i, v i = 1)
    (bands : ∀ j, |lawEval v y (fun h => Real.exp (-(k+h)*t j)) -
        lawEval w x (fun h => Real.exp (-(k+h)*t j))| ≤ η*σ j) :
    ∃ (μ : Measure ℝ) (support : Finset ℝ), fits t σ k η x w μ ∧ physical μ ∧
      ↑support ⊆ Ioc (0:ℝ) 1 ∧ μ (support : Set ℝ)ᶜ = 0 ∧ support.card = s ∧
      Real.exp (-(k+z)) ∈ support ∧ μ.real {Real.exp (-(k+z))} = v anchor := by
  classical
  let a (i : Fin s) := Real.exp (-(k+y i))
  let p (i : Fin s) := ENNReal.ofReal (v i)
  let μ : Measure ℝ := ∑ i, p i • Measure.dirac (a i)
  let S := Finset.univ.image a
  have ha : Function.Injective a := by
    intro i j he
    exact hinj (by simpa using Real.exp_injective he)
  have am (i) : a i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have ap (i) : 0 < a i := Real.exp_pos _
  have ai (i) : a i ∈ Ioc (0:ℝ) 1 := ⟨ap i, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hy i))⟩
  have zero (B : Set ℝ) (hB : MeasurableSet B) (h0 : ∀ i, a i ∉ B) : μ B = 0 := by
    simp [μ,Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply' _ hB,h0]
  have prob : IsProbabilityMeasure μ := by
    constructor
    have ps : ∑ i, p i = 1 := by simp [p,← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hv i).le),hw]
    simpa [μ,Measure.finset_sum_apply,Measure.smul_apply] using ps
  have obs (j) : (∫ u : ℝ, u^(t j) ∂μ) = lawEval v y (fun h => Real.exp (-(k+h)*t j)) := by
    dsimp only [μ]
    rw [integral_finset_sum_measure (fun i _ => integrable_dirac.smul_measure (c:=p i) ENNReal.ofReal_ne_top)]
    simp [p,integral_smul_measure,ENNReal.toReal_ofReal (hv _).le,lawEval,a,← Real.exp_mul]
  have fit : fits t σ k η x w μ := by
    refine ⟨prob,zero _ (measurableSet_Icc.compl) (fun i => fun hh => hh ⟨(ai i).1.le,(ai i).2⟩),?_⟩
    intro j
    simpa only [obs,lawEval] using bands j
  have hq : a anchor = Real.exp (-(k+z)) := by simp [a,hz]
  have hmass : μ {a anchor} = p anchor := by
    rw [show μ = ∑ i, p i • Measure.dirac (a i) by rfl, Measure.finset_sum_apply]
    rw [Finset.sum_eq_single anchor]
    · simp
    · intro i _ hine
      have ne : a i ≠ a anchor := fun eq => hine (ha eq)
      simp [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _),ne]
    · simp
  refine ⟨μ,S,fit,zero _ (measurableSet_singleton _) (fun i => ne_of_gt (ap i)),?_,
    zero _ S.measurableSet.compl (fun i => fun hh => hh (am i)),
    by simp [S,Finset.card_image_of_injective _ ha],hq ▸ am anchor,?_⟩
  · rintro u hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    exact ai i
  · rw [← hq,measureReal_def,hmass,ENNReal.toReal_ofReal (hv _).le]


end T2
end
#print axioms T2.nodal_square_coeff
#print axioms T2.reading_surrogate

#print axioms T2.eval_by_raw_moments
#print axioms T2.polynomial_moment_transfer
#print axioms T2.raw_reading_transfer
#print axioms T2.maximizing_jet
#print axioms T2.contracted_raw_feasible
#print axioms T2.physical_atomic_recovery
