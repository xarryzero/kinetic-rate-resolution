import PhysicalLaw

open T3 MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace Acceptance3

/-- Concrete remaining passage from the degree-r reproducing polynomial to a
positive quadrature in the physical interval. All normalized estimates, the
existence of the minimizer and both root bounds are supplied by the caller. -/
def RecoveryBridge : Prop :=
  ∀ (r : ℕ) (c : T3.Config r) (a b m : ℝ),
    0<r → 0<a → b<1 → 0<m →
    Function.Injective c.x → (∀ i, c.z ≠ c.x i) →
    (c.z:ℝ) ∈ Set.Icc a b → (∀ i, (c.x i:ℝ) ∈ Set.Icc a b) →
    (∀ i, 0<c.w i) → (∑ i, c.w i)=1 →
    (∀ j, 1≤j → j≤2*r → 0≤c.η*c.width j) →
    (∀ (x : Fin r → ℝ) (s : ℝ), m*(T3.blockSize x s)^2 ≤ T3.normEnergy c x s) →
    ∀ X : T3.Coordinates r, T3.coordinateEval c X=1 →
    0<T3.minEnergy c → T3.normEnergy c X.1 X.2=T3.minEnergy c →
    (∀ Y : T3.Coordinates r, T3.coordinateGram c X Y=T3.minEnergy c*T3.coordinateEval c Y) →
    0<X.2 → (∑ i, |X.1 i*T3.scaledCardinal c i/X.2|)<min a (1-b) →
    PhysicalLaw.ExactVertex c ∧ T3.S c*T3.christoffel c=T3.minEnergy c

/-- Reindex any prescribed anchor as node zero to read off its actual
Christoffel mass directly from the kernel-checked raw moment formula. -/
theorem christoffelAtAnchor {r} (c : Config r) (x w : Fin (r+1) → ℝ) (a : Fin (r+1))
    (hx : Function.Injective x) (hz : x a = (c.z:ℝ)) (hw : ∀ i, 0<w i)
    (hm : ∀ j ≤ 2*r, vertex c j = ∑ i, w i * x i^j) : christoffel c = w a := by
  classical
  let e := Equiv.swap (0 : Fin (r+1)) a
  have he : e 0 = a := by simp [e]
  have h := (christoffelFromQuadrature c (x ∘ e) (w ∘ e) (hx.comp e.injective)
    (by simpa [he] using hz) (fun i => hw _) (fun j hj =>
      (hm j hj).trans (Equiv.sum_comp e (fun i => w i*x i^j)).symm)).2
  simpa [Function.comp_def,he] using h

/-- Combines the uniform variational error bound and recovery window, constructs
the optimizing coordinates, and transfers every quantitative conclusion to the
attained physical measure. -/
theorem fullOfRecovery (realize : RecoveryBridge) : T3.FullStatement := by
  intro r hr a b M low l u ha _ hb hc hM hl hu
  obtain ⟨δ₁,K,hδ₁,hK,herr⟩ := uniformVariationalResolution r hr M low l u hc hM hl hu
  obtain ⟨δ₂,hδ₂,hrec⟩ := uniformRecoveryWindow r hr a b M low l u ha hb hc hM hl hu
  refine ⟨min δ₁ δ₂,K,lt_min hδ₁ hδ₂,hK,?_⟩
  intro c hx hz hzI hI hw hw1 hη hwidth htop hξ heps
  obtain ⟨coercive,recover⟩ := hrec c hx hz hI hw hη hwidth htop hξ (heps.trans_le (min_le_right ..))
  have hm : 0 < min (1:ℝ) l / 2 := div_pos (lt_min zero_lt_one hl) (by norm_num)
  obtain ⟨X,hX,hpos,hval,hrepr,hopt⟩ := attainedReproducer c hm coercive
  let v := normalizedAnchor c
  let f := profile (ξ c)
  let p := 1/(1+ξ c)
  have hα := hl.trans_le hξ.1
  obtain ⟨_,_,hsum,_,_⟩ := normalizedGeometry c hr hx hz hw
  have hv : dotProduct v v = 1 := by simpa [v,dotProduct,pow_two] using hsum
  have trial : coordinateEval c (f • v,p)=1 := by
    change dotProduct v (f • v)+p=1
    rw [dotProduct_smul,hv,smul_eq_mul,mul_one]
    dsimp [f,profile,p]
    field_simp
    ring
  have improve : normEnergy c X.1 X.2 ≤ normEnergy c (f • v) p := hval.le.trans (hopt _ trial)
  obtain ⟨hlast,hroots⟩ := recover X.1 X.2 hX improve
  obtain ⟨ex,hscale⟩ := realize r c a b _ hr ha hb hm hx hz hzI hI hw hw1
    (fun j hp hj => mul_nonneg hη.le (hwidth j hp hj).1) coercive X hX hpos hval hrepr hlast hroots
  obtain ⟨n,p',ν,ha',hinj,hi,hp,hp1,hν,hf,hv',hg,hmass,hub,huniq⟩ := ex
  refine ⟨n,p',ν,ha',hinj,hi,hp,hp1,hν,hf,hv',hg,hmass,hub,huniq,?_⟩
  rw [hmass,hscale]
  exact herr c hx hz (fun i => ha.trans_le (hI i).1) hw hη hwidth htop hξ
    (heps.trans_le (min_le_left ..))

end Acceptance3

#print axioms Acceptance3.fullOfRecovery
#print axioms Acceptance3.christoffelAtAnchor
