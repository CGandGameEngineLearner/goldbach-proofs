import New.Derivatives.Vacuum.MarkedScalePeriod
import Lib.CM.Colmez.PeriodAction

/-! # Comparing marked conjugate charts over the coefficient-field embeddings

In coordinates dual to the native marked directions the CM endomorphisms
are diagonal over the coefficient field. This makes the conjugate CM type
and the permutation of its marked places independent of the lift of an
embedding to an automorphism of the complex field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CommRingCat NumberField New New.Arakelov New.Space
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : IntermediateField ℚ ℂ} [NumberField K] {E : Type} [Field E] [CMType E] [WeilData E]
  {M : CubicalFibreModel (Spec (of (𝓞 K)))}
local notation "I" => InfinitePlace E

/-- In coordinates dual to the scaled marked tangent basis, each CM character
is the corresponding diagonal column of the generic CM action. -/
theorem GeometricFibreChart.markedCMColumn (G : GeometricFibreChart K.val.toRingHom M E)
    [ModuleObj (𝓞 E) M.group] (hG : G.IsCMMarked) (s : I → ℂ)
    {U : M.X.Opens} {w : I → Γ(M.X,U)} {m : 𝓞 E → Matrix I I (of K)}
    (hw : IsLieChart M.group (genericBase K) U w m)
    (dual : ∀ x : I → ℂ, G.chart.coordinateDeriv w (fun p ↦ s p.1 * x p.1) = x)
    (a : 𝓞 E) (i j : I) : K.val (m a j i) = if j = i then Φ i (a : E) else 0 := by
  let single : I → ℂ := Pi.single i 1
  let v (p : I × Unit) := s p.1 * single p.1
  have hv : G.chart.coordinateDeriv w v = single := dual single
  have hact (a : 𝓞 E) (z : I × Unit → ℂ) :
      G.chart.expMap (cmActionFock E Unit a z) = a • G.chart.expMap z := by
    rw [G.exp_eq]
    exact hG a z
  have comm := fderiv_chart_of_equivariant hw K.val.toRingHom G.chart.expMap (G.chart.holomorphic 0)
    a (cmActionFock E Unit a) (hact a) v
  change G.chart.coordinateDeriv w (cmActionFock E Unit a v) = ((m a).map K.val.toRingHom).mulVec
    (G.chart.coordinateDeriv w v) at comm
  have eig : cmActionFock E Unit a v = Φ i (a : E) • v := by
    funext p
    by_cases h : p.1 = i <;> simp [cmActionFock_apply,v,single, Pi.single_apply,h]
  rw [eig,map_smul,hv] at comm
  have h := congrFun comm j
  by_cases eqn : j = i <;> simpa [single, Matrix.mulVec, dotProduct, Pi.single_apply, eqn] using h.symm

/-- In coordinates dual to the scaled marked tangent basis, each CM character
is the corresponding diagonal entry of the generic CM action. -/
theorem GeometricFibreChart.markedCMEntry (G : GeometricFibreChart K.val.toRingHom M E)
    [ModuleObj (𝓞 E) M.group] (hG : G.IsCMMarked) (s : I → ℂ)
    {U : M.X.Opens} {w : I → Γ(M.X,U)} {m : 𝓞 E → Matrix I I (of K)}
    (hw : IsLieChart M.group (genericBase K) U w m)
    (dual : ∀ x : I → ℂ, G.chart.coordinateDeriv w (fun p ↦ s p.1 * x p.1) = x)
    (a : 𝓞 E) (i : I) : K.val (m a i i) = Φ i (a : E) := by
  simpa using G.markedCMColumn hG s hw dual a i i

/-- The model field contains every native CM reading if its chart is dual to
the scaled CM tangent vectors. -/
theorem GeometricFibreChart.markedCMValues_mem (G : GeometricFibreChart K.val.toRingHom M E)
    [ModuleObj (𝓞 E) M.group] (hG : G.IsCMMarked) (s : I → ℂ)
    {U : M.X.Opens} {w : I → Γ(M.X,U)} {m : 𝓞 E → Matrix I I (of K)}
    (hw : IsLieChart M.group (genericBase K) U w m)
    (dual : ∀ x : I → ℂ, G.chart.coordinateDeriv w (fun p ↦ s p.1 * x p.1) = x)
    (i : I) (x : E) : Φ i x ∈ K := by
  have integral (a : 𝓞 E) : Φ i (a : E) ∈ K := G.markedCMEntry hG s hw dual a i ▸ (m a i i).property
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  exact map_div₀ (Φ i) _ _ ▸ K.div_mem (integral a) (integral b)

omit [NumberField K] [WeilData E] in
/-- Two lifts of the same coefficient-field embedding have identical marked
place labels and identical conjugate CM embeddings. -/
theorem conjBy_eq_of_markedCMValues {σ τ : ℂ ≃+* ℂ} (mem : ∀ (i : I) (a : E), Φ i a ∈ K)
    (eqn : σ.toRingHom.comp K.val.toRingHom = τ.toRingHom.comp K.val.toRingHom) :
    placeEquivOfRingEquiv E σ = placeEquivOfRingEquiv E τ ∧
    (CMType.conjBy (E := E) σ).toPlaceEmbedding = (CMType.conjBy (E := E) τ).toPlaceEmbedding := by
  have eqv (i : I) (a : E) : σ (Φ i a) = τ (Φ i a) := RingHom.congr_fun eqn ⟨_,mem i a⟩
  have ee : placeEquivOfRingEquiv E σ = placeEquivOfRingEquiv E τ := by
    ext1 i
    exact congrArg InfinitePlace.mk (RingHom.ext (eqv i))
  refine ⟨ee,?_⟩
  have eqΦ : (CMType.conjBy (E := E) σ).toPlaceEmbedding.Φ =
      (CMType.conjBy (E := E) τ).toPlaceEmbedding.Φ := by
    funext i
    obtain ⟨j,rfl⟩ := (placeEquivOfRingEquiv E σ).surjective i
    ext a
    rw [← CMType.conjBy_Phi, ee, ← CMType.conjBy_Phi]
    exact eqv j a
  cases h₁ : (CMType.conjBy (E := E) σ).toPlaceEmbedding
  cases h₂ : (CMType.conjBy (E := E) τ).toPlaceEmbedding
  rw [h₁,h₂] at eqΦ
  cases eqΦ
  rfl

end ERH.VacuumDescent.CubicalFibreModel
