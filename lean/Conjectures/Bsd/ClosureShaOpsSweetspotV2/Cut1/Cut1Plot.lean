import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Law
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Box

/- Internal spaces and predicates adapted from openai/math
   RankCircuits.NSA.InternalLaw, 25d68c071b4859f800ddbe07a3d51f37830104d2
   (Apache-2.0). The probes and laws here are exactly the ones in W2. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2

universe u v
open Conjectures.Bsd.ShaAvArenaV2.NSA

def internalSpace (A : Obj.{u}) : Space where
  Carrier := A
  plot {I} x := InternalMap (A := I.obj) (B := A) x
  empty h x := InternalMap.empty h x
  reindex h r := InternalMap.comp h (internalMap_iff.mpr (isInternal_arr r))
  patch {I} p {x y z} hx hy hl hr := InternalMap.patch p hx hy hl hr

instance (A : Obj.{u}) : Law A.El (internalSpace Dyn.{u}) := ⟨ibox⟩

instance (A : Obj.{u}) : AllLegal A.El :=
  ⟨fun x I => InternalMap.const I.obj (ibox x)⟩

theorem plot_internalU {I : Probe} {A : Obj.{u}} (x : I → A) :
    Plot x ↔ InternalMap x := internalMap_ibox x

theorem plot_internal {I : Probe} {A : Obj.{0}} (x : I → A) :
    Plot x ↔ IsInternal x := (plot_internalU x).trans internalMap_iff

theorem Plot.internal {I : Probe} {A : Obj.{0}} {x : I → A} (h : Plot x) :
    IsInternal x := (plot_internal x).mp h

theorem Plot.internalU {I : Probe} {A : Obj.{u}} {x : I → A} (h : Plot x) :
    InternalMap x := (plot_internalU x).mp h

theorem plot_arr {I : Probe} {A : Obj.{0}} (x : Arr I.obj A) :
    Plot (fun i => ieval x i) := (plot_internal _).mpr (isInternal_arr x)

theorem plot_id (I : Probe) : Plot (fun i : I => i) :=
  (plot_internal (I := I) (A := I.obj) _).mpr ⟨iid I, funext fun _ => (iid_apply ..).symm⟩

theorem IsInternal.legal {A B : Obj.{0}} {f : A → B} (hf : IsInternal f) : Legal f :=
  legal_fun fun _ _ hx => (plot_internal _).mpr (hf.comp hx.internal)

theorem legal_of_internalMap {A : Obj.{u}} {B : Obj.{v}} {f : A → B}
    (hf : InternalMap f) : Legal f :=
  legal_fun fun _ _ hx => (plot_internalU _).mpr (hf.comp hx.internalU)

theorem plot_iff_legal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} : Plot x ↔ Legal x := by
  constructor
  · intro h
    apply legal_fun
    intro J r hr
    obtain ⟨r, rfl⟩ := hr.internal
    exact h.reindex r
  · exact fun h => h.map (plot_id I)

theorem Plot.asLegal {I : Probe} {α : I → Type u} {S : Space} [∀ i, Law (α i) S]
    {x : ∀ i, α i} (h : Plot x) : Legal x := plot_iff_legal.mp h

theorem Legal.internalU {A : Obj.{0}} {B : Obj.{v}} [ht : Testable A] {f : A → B}
    (h : Legal f) : InternalMap f :=
  (h.map (plot_id ⟨A,ht⟩)).internalU

theorem Legal.internal {A B : Obj.{0}} [Testable A] {f : A → B} (h : Legal f) :
    IsInternal f := internalMap_iff.mp h.internalU

instance : Law Prop (internalSpace (fixed Prop)) := ⟨std⟩

instance : AllLegal Prop := ⟨fun p I => InternalMap.const I.obj (std p)⟩

def IsPredicate {A : Obj.{0}} (p : A → Prop) : Prop :=
  ∃ q : IPred A, ∀ a, p a ↔ a ∈ q

theorem predicate_iff {A : Obj.{0}} (p : A → Prop) :
    IsPredicate p ↔ IsInternal (fun a => std (p a)) := by
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q,funext fun a => truth_ext ((truth_std _).trans (h a))⟩
  · rintro ⟨q,h⟩
    exact ⟨q,fun a => (truth_std _).symm.trans
      (iff_of_eq (congrArg Truth (congrFun h a)))⟩

theorem plot_prop {I : Probe} (p : I → Prop) :
    Plot p ↔ IsPredicate p :=
  (internalMap_iff (f := fun a => std (p a))).trans (predicate_iff p).symm

theorem legal_std_prop : Legal (fun p : Prop => std p) :=
  legal_fun fun _ _ h => (plot_internalU _).mpr h

theorem legal_truth : Legal Truth :=
  legal_fun fun _ x h =>
    show InternalMap (fun i => std (Truth (x i))) from by simpa using h.internalU

theorem Legal.predicate {A : Obj.{0}} [Testable A] {p : A → Prop} (h : Legal p) :
    IsPredicate p :=
  (predicate_iff p).mpr <| Legal.internal <|
    legal_fun fun _ _ hx => legal_std_prop.map (h.map hx)

theorem IsPredicate.legal {A : Obj.{0}} {p : A → Prop} (h : IsPredicate p) : Legal p :=
  legal_fun fun _ _ hx => internalMap_iff.mpr (((predicate_iff p).mp h).comp hx.internal)

theorem plot_ibox {I : Probe} {A : I → Obj.{u}} {x : ∀ i, A i} (h : Plot x) :
    Plot (fun i => ibox (x i)) :=
  (plot_internalU _).mpr h

end Conjectures.Bsd.ShaInitialV2.W2
