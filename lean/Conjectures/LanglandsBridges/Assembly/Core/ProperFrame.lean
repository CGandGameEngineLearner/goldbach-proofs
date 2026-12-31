import Conjectures.LanglandsBridges.Assembly.Core.GeometricFrame
import Conjectures.LanglandsBridges.V215Part2ProperStageAffineRigidity
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Conjectures.LanglandsBridges
noncomputable section
namespace LiuRoot
variable {X S : Scheme.{0}}
theorem global_at_point {K : Type} [Field K] [IsAlgClosed K]
    [IsReduced X] [ConnectedSpace X]
    (f : X ⟶ Spec (.of K)) [IsProper f] (t : Spec (.of K) ⟶ X) (ht : t ≫ f = 𝟙 _) :
    Function.Bijective t.appTop.hom := by
  let Z := Spec (.of K)
  obtain ⟨a,ha,_⟩ := V215Part2ProperStageAffineRigidity K X Z (Spec Γ(X, ⊤))
    f (𝟙 Z) (pullback.fst f (𝟙 Z) ≫ X.toSpecΓ)
  let j := pullback.lift (𝟙 X) f (by rw [Category.id_comp,Category.comp_id] : 𝟙 X ≫ f = f ≫ 𝟙 Z)
  have e : f ≫ a = X.toSpecΓ := by
    simpa only [j,← Category.assoc,pullback.lift_fst,pullback.lift_snd,Category.id_comp] using
      congrArg (fun g => j ≫ g) ha
  have h : f ≫ t ≫ X.toSpecΓ = X.toSpecΓ := by
    rw [← e,← Category.assoc t,ht,Category.id_comp]
  have hc : t.appTop ≫ f.appTop = 𝟙 _ := by
    apply (cancel_epi (Scheme.ΓSpecIso Γ(X, ⊤)).hom).mp
    simpa only [Scheme.Hom.comp_appTop,Scheme.toSpecΓ_appTop,Category.assoc,Category.comp_id]
      using congrArg Scheme.Hom.appTop h
  have hd : f.appTop ≫ t.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop,ht]; rfl
  exact ⟨Function.LeftInverse.injective (g := f.appTop.hom)
      (fun x => congrArg (fun g : Γ(X, ⊤) ⟶ Γ(X, ⊤) => g x) hc),
    fun x => ⟨f.appTop x,congrArg (fun g : Γ(Z, ⊤) ⟶ Γ(Z, ⊤) => g x) hd⟩⟩

theorem complex_point {K : Type} [Field K] (s : Spec (.of K) ⟶ S)
    (a : S ⟶ Spec (.of ℂ)) : CharZero K := by
  let g : ℂ →+* K := (Scheme.ΓSpecIso (.of K)).hom.hom.comp
    ((s ≫ a).appTop.hom.comp (Scheme.ΓSpecIso (.of ℂ)).inv.hom)
  constructor
  intro m n e
  apply Nat.cast_injective (R := ℂ)
  apply g.injective
  simpa using e

variable {I : Type} {U : I → X.Opens} {D : Square U}
theorem roots_on_fibers (f : X ⟶ S) [IsProper f] (b : S ⟶ X)
    (z : Root D b) (a : S ⟶ Spec (.of ℂ))
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S),
      IsReduced (pullback f s) ∧ ConnectedSpace ↥(pullback f s) ∧ TrivialFrame D (pullback.fst f s)) :
    FiberRoots f b z := by
  intro K _ _ s
  have : CharZero K := complex_point s a
  obtain ⟨red,conn,hfr⟩ := h K s
  refine ⟨inferInstance,?_⟩
  intro t ht ht'
  have he : ∀ (p : Spec (.of K) ⟶ X), p = s ≫ b →
      ∃ y : Root D p, ∀ i, HEq (y.x i) ((pull z s).x i) := by
    rintro _ rfl
    exact ⟨pull z s,fun _ => HEq.rfl⟩
  obtain ⟨y,hy⟩ := he _ ht
  obtain ⟨x,hx⟩ := fiber_root D _ t (global_at_point _ t ht') hfr y
  exact ⟨x,ht,fun i => (hx.2 i).trans (hy i)⟩
end LiuRoot
#print axioms LiuRoot.roots_on_fibers
