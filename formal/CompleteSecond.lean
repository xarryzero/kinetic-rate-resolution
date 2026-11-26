import T2Primal
import T2Bounds

open T2 T2Primal MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace CompleteSecond

/-- Simultaneous upper estimate on all compactified Borel laws. Both the
configuration-dependent quadrature and the dual are generated from the data. -/
theorem universalUpper (r n : ℕ) (hr : 0<r) (hn : 2*r≤n) (k : ℝ)
    (t σ : Fin n→ℝ) (ht : StrictMono t) (hp : ∀ j,0<t j) (hs : ∀ j,0<σ j)
    (lo hi : ℝ) (hl : 0<lo) (hhi : lo≤hi) :
    ∃ C H₀ : ℝ, 0<C ∧ 0<H₀ ∧ ∀ (x w : Fin r→ℝ) (z η H : ℝ),
      Function.Injective x → (∀ i,z≠x i) → (∀ i,0<w i) → (∑ i,w i)=1 →
      0<H → H≤H₀ → |z|≤H → (∀ i,|x i|≤H) → 0<η →
      let ξ := η*design r t σ k/gapScale x w z
      lo≤ξ → ξ≤hi → ∀ μ, fits t σ k η x w μ →
      μ.real {Real.exp (-(k+z))}≤massScale x w z*profile ξ + C*massScale x w z*H := by
  classical
  let des := design r t σ k
  have hd : 0<des := T2Bounds.designPositive hr hn k t σ ht hp hs
  obtain ⟨u,uz,ut,_⟩ := maximizing_jet hr hn t σ ht hp hs k
  let B := ‖u‖
  have Bu (j) : |u j|≤B := by simpa [B,Real.norm_eq_abs] using norm_le_pi_norm u j
  have Gp : 0<hi/des := div_pos (hl.trans_le hhi) hd
  obtain ⟨R,M,h,hR,hM,hp0,generate⟩ := uniformPolynomial r hr B (hi/des) lo hi (norm_nonneg _) Gp hl hhi
  let N := max 1 M
  have hN : 1≤N := le_max_left .. 
  have MN : M≤N := le_max_right ..
  obtain ⟨K,δ,hK,hδ,upper⟩ := T2Bounds.relativeUpperOnNodes hr hn k t σ ht hp R N hR hN hd.le
  refine ⟨M+K,min h δ,add_pos hM hK,lt_min hp0 hδ,?_⟩
  intro x w z η H hx hz hw hw1 hH hcut hZ hX hη ξ hLo hHi μ hf
  let ω := massScale x w z
  have hω : 0≤ω := inv_nonneg.mpr (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hw i).le))
  have gn := (harmonic_positive hr hx hz hw).ne'
  have α : η/gapScale x w z*u (Fin.last (2*r))=ξ := by
    rw [ut]; dsimp only [ξ]; ring
  have hΓ : η/gapScale x w z≤hi/des := by
    apply (le_div_iff₀ hd).2
    rw [show des=u (Fin.last (2*r)) from ut.symm,α]; exact hHi
  obtain ⟨data⟩ := generate x w z η H u hx hz hw hw1 hH (hcut.trans (min_le_left ..)) hZ hX uz Bu hη.le hΓ (α.symm ▸ hLo) (α.symm ▸ hHi)
  let ρ := data.rep.factor/data.rep.Q.eval z
  let gain := T2Gram.perturb u (data.rep.Q^2)
  have hiH : H≤R*H := le_mul_of_one_le_left hH.le hR
  have gainb : |gain-des|≤N*H := by
    change |T2Gram.perturb u (data.rep.Q^2)-des|≤_
    rw [show des = u (Fin.last (2*r)) from ut.symm]
    exact data.gain.trans (mul_le_mul_of_nonneg_right MN hH.le)
  have lv : η≤N*ω*(data.rep.Q.eval z)^2 :=
    data.leverage.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right MN hω) (sq_nonneg _))
  have mb : ρ≤N*ω := data.mass_le.trans (mul_le_mul_of_nonneg_right MN hω)
  have bnd := upper H hH (hcut.trans (min_le_right ..)) data.V x w η z ω ρ gain data.cardV data.knots
    (fun i => (hX i).trans hiH) (hZ.trans hiH) (fun i => (hw i).le) hw1 hη.le hω
  simp only [←data.poly_eq] at bnd
  have ans := bnd data.query_sq_pos data.energy gainb lv mb μ hf
  have near := (abs_le.mp data.near).2
  rw [α] at near
  change ρ-ω*profile ξ ≤ M*ω*H at near
  change _≤ω*profile ξ+(M+K)*ω*H
  linarith only [ans,near]

/-- Full cluster theorem in the survival-law model of the paper. -/
theorem paperTheorem2 : Theorem2Statement := by
  intro r n hr hn k hk t σ ht hp hs lo hi hl hhi
  have hd := T2Bounds.designPositive hr hn k t σ ht hp hs
  obtain ⟨a,h,ap,hp',upper⟩ := universalUpper r n hr hn k t σ ht hp hs lo hi hl hhi
  obtain ⟨b,g,bp,gp,lower⟩ := T2Primal.physicalLower r n hr hn k hk t σ ht hp hs hd lo hi hl hhi
  refine ⟨a+b,min h g,add_pos ap bp,lt_min hp' gp,?_⟩
  intro x w z η H hx hz hw hw1 hH hcut hZ hX _ _ hη ξ ω q hlo hhi'
  have ow : 0≤ω := inv_nonneg.mpr (sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hw i).le))
  have up := upper x w z η H hx hz hw hw1 hH (hcut.trans (min_le_left ..)) hZ hX hη hlo hhi'
  obtain ⟨μ,S,hf,ph,sp,out,card,mem,mp,close⟩ :=
    lower x w z η H hx hz hw hw1 hH (hcut.trans (min_le_right ..)) hZ hX hη hlo hhi'
  have aterm := mul_nonneg (mul_nonneg ap.le ow) hH.le
  have bterm := mul_nonneg (mul_nonneg bp.le ow) hH.le
  have up' : ∀ ν, fits t σ k η x w ν → ν.real {q}≤ω*profile ξ+(a+b)*ω*H := by
    intro ν hν
    have u := up ν hν
    change ν.real {q}≤ω*profile ξ+a*ω*H at u
    nlinarith only [u,bterm]
  have l := (abs_le.mp close).1
  change -(b*ω*H) ≤ μ.real {q}-ω*profile ξ at l
  have lw : ω*profile ξ-(a+b)*ω*H≤μ.real {q} := by nlinarith only [l,aterm]
  exact ⟨recover_supremum up' hf ph lw,up',μ,S,hf,ph,sp,out,card.le,mem,mp,lw⟩

end CompleteSecond
#print axioms CompleteSecond.universalUpper
#print axioms CompleteSecond.paperTheorem2
