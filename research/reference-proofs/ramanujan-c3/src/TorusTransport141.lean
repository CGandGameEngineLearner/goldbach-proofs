import Change141
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm
variable (E : End ℂ (Fin m → ℂ) ≃ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ)

def barT (t : SplitPoints r ℂ) : SplitPoints r ℂ :=
  fun i => Units.map (starRingEnd ℂ).toMonoidHom (t i)

theorem bar_weight (t : SplitPoints r ℂ) (a : Weight r) :
    wtEval a (barT t) = Units.map (starRingEnd ℂ).toMonoidHom (wtEval a t) := by
  simp only [wtEval,barT,map_prod,map_zpow]

theorem character_separate (s t : SplitPoints r ℂ) (h : ∀ a, wtEval a s = wtEval a t) :
    s = t := by
  funext i
  simpa [wtEval,Pi.single_apply,apply_ite] using h (Pi.single i 1)

theorem torus_transport (C : PinnedAction D) (g : absoluteGaloisGroup F) (t : SplitPoints r ℂ) :
    ∃ s, dualConj (B := B) (C.lift g) (D.target.t t) = D.target.t s ∧
      dualConj (B := B) (C.lift g) (D.target.t (barT t)) = D.target.t (barT s) := by
  obtain ⟨s,hs,es⟩ := C.transport g t
  obtain ⟨u,hu,eu⟩ := C.transport g (barT t)
  refine ⟨s,hs,hu.trans (congrArg D.target.t (character_separate _ _ ?_))⟩
  intro a
  obtain ⟨b,rfl⟩ := (C.chars g).surjective a
  rw [eu,bar_weight,bar_weight,es]

theorem finite_lifts (C : PinnedAction D) : Finite C.lift.range := by
  let _ := B.finiteDelta
  refine Finite.of_injective (fun x : C.lift.range => B.proj x.val) ?_
  rintro ⟨_,g,rfl⟩ ⟨_,h,rfl⟩ e
  apply Subtype.ext
  apply C.factors
  rwa [← C.section_proj,← C.section_proj]

#print axioms torus_transport
#print axioms finite_lifts
