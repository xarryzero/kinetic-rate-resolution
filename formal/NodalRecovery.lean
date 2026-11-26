import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

open Polynomial Finset
open scoped Polynomial BigOperators
namespace NodalRecovery
noncomputable section

/-- Orthogonality of the nodal polynomial turns cardinal interpolation
into exact quadrature through twice the number of free nodes. -/
theorem exactQuadrature {r : ℕ} (hr : 0 < r) (v : Fin (r+1) → ℝ)
    (hv : Function.Injective v) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (horth : ∀ q : ℝ[X], q.natDegree < r → L (Lagrange.nodal univ v * q) = 0)
    (p : ℝ[X]) (hp : p.natDegree ≤ 2*r) :
    L p = ∑ i, p.eval (v i) * L (Lagrange.basis univ v i) := by
  classical
  let F := Lagrange.nodal univ v
  have hm : F.Monic := Lagrange.nodal_monic
  have hd : F.natDegree = r+1 := by simp [F, Lagrange.natDegree_nodal]
  have hq : (p /ₘ F).natDegree < r := by
    rw [natDegree_divByMonic _ hm, hd]
    omega
  have hrem : (p %ₘ F).degree < ((univ : Finset (Fin (r+1))).card : WithBot ℕ) := by
    simpa [F, Lagrange.degree_nodal] using degree_modByMonic_lt p hm
  have he (i : Fin (r+1)) : (p %ₘ F).eval (v i) = p.eval (v i) := by
    have e := congrArg (Polynomial.eval (v i)) (modByMonic_add_div p hm)
    simpa [F, Lagrange.eval_nodal_at_node] using e
  calc
    L p = L (p %ₘ F) := by
      conv_lhs => rw [← modByMonic_add_div p hm]
      rw [map_add, horth _ hq, add_zero]
    _ = _ := by
      have e := Lagrange.eq_interpolate (f := p %ₘ F) hv.injOn hrem
      conv_lhs => rw [e, Lagrange.interpolate_apply]
      simp only [map_sum, ← smul_eq_C_mul, map_smul, smul_eq_mul, he]

/-- Positive definiteness yields strictly positive quadrature weights, normalized
on constants. This also fixes the weights uniquely on the given nodes. -/
theorem positiveRecovery {r : ℕ} (hr : 0 < r) (v : Fin (r+1) → ℝ)
    (hv : Function.Injective v) (L : ℝ[X] →ₗ[ℝ] ℝ) (h1 : L 1 = 1)
    (hpos : ∀ p : ℝ[X], p ≠ 0 → p.natDegree ≤ r → 0 < L (p^2))
    (horth : ∀ q : ℝ[X], q.natDegree < r → L (Lagrange.nodal univ v * q) = 0) :
    ∃! w : Fin (r+1) → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ p : ℝ[X], p.natDegree ≤ 2*r → L p = ∑ i, p.eval (v i) * w i := by
  classical
  let b := Lagrange.basis univ v
  have hb (i : Fin (r+1)) : (b i).natDegree = r := by
    simp [b, Lagrange.natDegree_basis hv.injOn]
  have he (i j : Fin (r+1)) : (b i).eval (v j) = if j = i then 1 else 0 := by
    split_ifs with h
    · subst j; exact Lagrange.eval_basis_self hv.injOn (mem_univ i)
    · exact Lagrange.eval_basis_of_ne (Ne.symm h) (mem_univ j)
  have exact' := exactQuadrature hr v hv L horth
  refine ⟨fun i => L (b i), ⟨?_, ?_, exact'⟩, ?_⟩
  · intro i
    have hn := Lagrange.basis_ne_zero hv.injOn (mem_univ i)
    have e := exact' ((b i)^2) (by rw [natDegree_pow, hb])
    have pos := hpos _ hn (hb i).le
    rw [e] at pos
    simpa [Polynomial.eval_pow, he] using pos
  · simpa [b, h1] using (exact' 1 (by simp)).symm
  · rintro w ⟨_, _, hw⟩
    funext i
    have e := hw (b i) (by rw [hb]; omega)
    simpa [he] using e.symm

end
end NodalRecovery
#print axioms NodalRecovery.exactQuadrature
#print axioms NodalRecovery.positiveRecovery
