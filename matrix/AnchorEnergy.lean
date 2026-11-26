import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The normalized anchor energy and its deterministic second-order trial bound.
No nonsingularity of the original physical moment matrices is assumed here. -/
namespace AnchorEnergy

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The normalized block energy decomposes exactly into its sharp minimum
and two squared displacement energies around its feasible trial point. -/
theorem anchorSquareIdentity
    (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsym : ∀ x y, B x y = B y x)
    {v : E} (hv : B v v = 1) {a : ℝ} (ha : 0 < a)
    (x : E) (s : ℝ) (hx : B v x + s = 1) :
    B x x + a*s^2 = a/(1+a) +
      B (x - (a/(1+a)) • v) (x - (a/(1+a)) • v) +
      a*(s-1/(1+a))^2 := by
  have hx' : B v x = 1 - s := by linarith
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, hsym x v, hv, hx']
  field_simp
  ring

/-- An attainable normalized minimum; the PSD form can live on any real module. -/
theorem sharpAnchorEnergy (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, B x y = B y x) (hpsd : ∀ x, 0 ≤ B x x)
    {v : E} (hv : B v v = 1) {a : ℝ} (ha : 0 < a) :
    IsLeast {q : ℝ | ∃ (x : E) (s : ℝ), B v x + s = 1 ∧ q = B x x + a*s^2}
      (a/(1+a)) := by
  constructor
  · refine ⟨(a/(1+a)) • v, 1/(1+a), ?_, ?_⟩
    · simp only [map_smul, smul_eq_mul, hv, mul_one]
      field_simp
      ring
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hv, mul_one]
      field_simp
      ring
  · rintro q ⟨x,s,hf,rfl⟩
    rw [anchorSquareIdentity B hsym hv ha x s hf]
    have h := hpsd (x - (a/(1+a)) • v)
    have hk := mul_nonneg ha.le (sq_nonneg (s-1/(1+a)))
    linarith

/-- On an affine normalization, the squared residual divided by coercivity
bounds the excess of a feasible trial energy over the true infimum.
Only the tangent subspace needs the lower coercivity and residual bounds. -/
theorem trialInfimumBracket (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, G x y = G y x) (F : E →ₗ[ℝ] ℝ)
    {x₀ : E} (hx₀ : F x₀ = 1) (size : E → ℝ) {c δ : ℝ} (hc : 0 < c)
    (hcoer : ∀ h, F h = 0 → c * size h ^ 2 ≤ G h h)
    (hres : ∀ h, F h = 0 → -(δ * size h) ≤ G x₀ h) :
    let energies := {q : ℝ | ∃ x : E, F x = 1 ∧ q = G x x}
    G x₀ x₀ - δ^2/c ≤ sInf energies ∧ sInf energies ≤ G x₀ x₀ := by
  dsimp only
  have hmem : G x₀ x₀ ∈ {q : ℝ | ∃ x : E, F x = 1 ∧ q = G x x} :=
    ⟨x₀, hx₀, rfl⟩
  have low : ∀ q ∈ {q : ℝ | ∃ x : E, F x = 1 ∧ q = G x x},
      G x₀ x₀ - δ^2/c ≤ q := by
    rintro q ⟨x, hx, rfl⟩
    let h := x - x₀
    have hz : F h = 0 := by simp [h, hx, hx₀]
    have hsplit : G x x = G x₀ x₀ + 2*G x₀ h + G h h := by
      simp [h, map_sub, hsym x x₀]
      ring
    have hsq : 0 ≤ c * size h ^ 2 - 2*δ * size h + δ^2 / c := by
      have hid : c * size h ^ 2 - 2*δ * size h + δ^2 / c =
          (c*size h-δ)^2/c := by field_simp; ring
      rw [hid]
      exact div_nonneg (sq_nonneg _) hc.le
    linarith only [hsplit, hsq, hcoer h hz, hres h hz]
  exact ⟨le_csInf ⟨_, hmem⟩ low, csInf_le ⟨_,low⟩ hmem⟩


/-- Explicit quadratic remainder from a first-order trial energy and a tangent
stationarity defect bounded by D times eps. -/
theorem signedCorrectionError (G : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hsym : ∀ x y, G x y = G y x) (F : E →ₗ[ℝ] ℝ)
    {x₀ : E} (hx₀ : F x₀ = 1) (size : E → ℝ)
    {c D eps base first b : ℝ} (hc : 0 < c)
    (hcoer : ∀ h, F h = 0 → c * size h ^ 2 ≤ G h h)
    (hres : ∀ h, F h = 0 → -(D * eps * size h) ≤ G x₀ h)
    (htrial : |G x₀ x₀ - (base + first)| ≤ b*eps^2) :
    |sInf {q : ℝ | ∃ x : E, F x = 1 ∧ q = G x x} - (base + first)| ≤
      (b+D^2/c)*eps^2 := by
  have h := trialInfimumBracket G hsym F hx₀ size hc hcoer hres
  dsimp only at h
  have hid : (b+D^2/c)*eps^2 = b*eps^2+(D*eps)^2/c := by ring
  rw [hid, abs_le]
  have hp := div_nonneg (sq_nonneg (D*eps)) hc.le
  obtain ⟨hl, hu⟩ := abs_le.mp htrial
  constructor <;> linarith only [h.1,h.2,hl,hu,hp]

end AnchorEnergy

#print axioms AnchorEnergy.anchorSquareIdentity
#print axioms AnchorEnergy.sharpAnchorEnergy
#print axioms AnchorEnergy.trialInfimumBracket
#print axioms AnchorEnergy.signedCorrectionError
