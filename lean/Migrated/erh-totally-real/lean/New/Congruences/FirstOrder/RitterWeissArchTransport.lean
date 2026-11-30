import New.Congruences.FirstOrder.RitterWeissGalois

/-!
# Transport of the archimedean smoothing factors

A smoothing component is an additive completion. Extending its coordinates
by zero identifies the action with the usual action on adèles. Its local
exponential consequently commutes with that action.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open GroundTheory.Global.AdeleBaseChange NumberField
open scoped NumberField.AdeleRing NumberField.LiesOver

variable {F K : Type} [Field F] [Field K] [NumberField K] [Algebra F K]

/-- The product of additive completions at the smoothing places, with
multiplicative notation to match the local coefficient map. -/
abbrev archSource (A : Finset (InfinitePlace K)) :=
  ∀ w : {w : InfinitePlace K // w ∉ A}, Multiplicative w.val.Completion

/-- Extend smoothing coordinates by zero at the other places. -/
def archLift (A : Finset (InfinitePlace K)) (x : archSource A) : 𝔸[K] := by
  classical
  exact (fun w ↦ if h : w ∈ A then 0 else (x ⟨w, h⟩).toAdd, 0)

private theorem archLift_one (A : Finset (InfinitePlace K)) : archLift A 1 = 0 := by
  classical
  refine Prod.ext (funext fun w ↦ ?_) rfl
  change (archLift A 1).1 w = 0
  by_cases h : w ∈ A <;> simp [archLift, h]

private theorem archLift_mul (A : Finset (InfinitePlace K)) (x y : archSource A) :
    archLift A (x * y) = archLift A x + archLift A y := by
  classical
  refine Prod.ext (funext fun w ↦ ?_) (show (0 : 𝔸f K) = 0 + 0 from (add_zero _).symm)
  change (archLift A (x * y)).1 w = (archLift A x).1 w + (archLift A y).1 w
  by_cases h : w ∈ A <;> simp [archLift, h]

theorem archLift_injective (A : Finset (InfinitePlace K)) : Function.Injective (archLift A) := by
  classical
  intro x y e
  funext w
  have h := congrArg (fun z : 𝔸[K] ↦ z.1 w.val) e
  simpa [archLift, w.property] using h

/-- Read the conjugate smoothing coordinates from the action on full adèles. -/
def archTransport (A : Finset (InfinitePlace K)) (g : K ≃ₐ[F] K) : archSource A →* archSource A where
  toFun x w := Multiplicative.ofAdd ((g • archLift A x).1 w.val)
  map_one' := by
    funext w
    rw [archLift_one, smul_zero]
    rfl
  map_mul' x y := by
    funext w
    rw [archLift_mul, smul_add]
    rfl

theorem archLift_transport (A : Finset (InfinitePlace K))
    (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A) (g : K ≃ₐ[F] K) (x : archSource A) :
    archLift A (archTransport A g x) = g • archLift A x := by
  classical
  apply Prod.ext
  · funext w
    by_cases hw : w ∈ A
    · have hc : w.comap (g.toRingEquiv : K →+* K) ∈ A :=
        (comap_eq_inv_smul g w).symm ▸ hA g⁻¹ w hw
      rw [smul_fst]
      have he : (archLift A x).1 (w.comap (g.toRingEquiv : K →+* K)) = 0 := dite_eq_left hc
      exact (dite_eq_left hw).trans (((congrArg (infiniteCompletionMap g.toRingEquiv w) he).trans (map_zero _)).symm)
    · simp [archLift, hw, archTransport]
  · apply Subtype.ext
    funext w
    change 0 = (g • archLift A x).2 w
    rw [smul_snd]
    exact (map_zero _).symm

theorem archTransport_one (A : Finset (InfinitePlace K))
    (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A) (x : archSource A) :
    archTransport A (1 : K ≃ₐ[F] K) x = x := by
  apply archLift_injective A
  rw [archLift_transport A hA, one_smul]

theorem archTransport_mul (A : Finset (InfinitePlace K))
    (hA : ∀ (g : K ≃ₐ[F] K) w, w ∈ A → g • w ∈ A) (g h : K ≃ₐ[F] K) (x : archSource A) :
    archTransport A (g * h) x = archTransport A g (archTransport A h x) := by
  apply archLift_injective A
  rw [archLift_transport A hA, archLift_transport A hA, archLift_transport A hA, mul_smul]

omit [NumberField K] in
/-- The exponential at a complex completion is natural for continuous
homomorphisms of the completion fields, including conjugate-linear maps. -/
theorem smoothingExp_map {w v : InfinitePlace K} (hw : w.IsComplex) (hv : v.IsComplex)
    (f : w.Completion →+* v.Completion) (hf : Continuous f) (x : Multiplicative w.Completion) :
    f (smoothingExp hw x).val = (smoothingExp hv (Multiplicative.ofAdd (f x.toAdd))).val := by
  let a := InfinitePlace.Completion.ringEquivComplexOfIsComplex hw
  let b := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
  let t := b.toRingHom.comp (f.comp a.symm.toRingHom)
  have ht : Continuous t := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv).continuous.comp
    (hf.comp (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous)
  apply b.injective
  change b (f (a.symm (Complex.exp (a x.toAdd)))) = b (b.symm (Complex.exp (b (f x.toAdd))))
  rw [b.apply_symm_apply, Complex.exp_eq_exp_ℂ]
  calc
    _ = NormedSpace.exp (t (a x.toAdd)) := NormedSpace.map_exp t ht _
    _ = _ := by simp [t]

omit [NumberField K] in
theorem continuous_infiniteTransport (g : K ≃ₐ[F] K) (w : InfinitePlace K) :
    Continuous (infiniteCompletionMap g.toRingEquiv w) := by
  let : Algebra K K := g.toRingHom.toAlgebra
  change Continuous (algebraMap (w.comap (algebraMap K K)).Completion w.Completion)
  exact continuous_algebraMap _ _

end New.OddPart.RitterWeiss.Tate
