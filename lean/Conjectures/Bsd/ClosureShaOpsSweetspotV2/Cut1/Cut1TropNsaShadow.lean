import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Trop
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1InternalLaw
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Subtype
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Shelf
import Conjectures.Bsd.ClosureShaOpsSweetspotV2.Cut1.Cut1Universe

/- One entry point for the two CUT1 roots. Short names from the reference
   interface resolve to the arena and W2 declarations. No duplicate objects,
   laws or comparison predicates are introduced. -/
noncomputable section
namespace OAI.NumberTheory.RankCircuits

namespace Growth
export Conjectures.Bsd.ShaAvArenaV2.Growth
  (Grow Much AlmostLE AlmostEq scale two_le_scale scale_pos)
namespace Grow
export Conjectures.Bsd.ShaAvArenaV2.Growth.Grow
  (of_abs_le refl rfl trans zero eq_zero nonzero mul pow scale_self mono_scale
   weaken add_of_abs_le add nsmul trans_much)
end Grow
namespace Much
export Conjectures.Bsd.ShaAvArenaV2.Growth.Much
  (abs_lt grow nonzero trans_grow trans add neg_left mul_bounded)
end Much
namespace AlmostLE
export Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostLE
  (of_le refl trans antisymm add mul_right_nonneg mul_left_nonneg)
end AlmostLE
namespace AlmostEq
export Conjectures.Bsd.ShaAvArenaV2.Growth.AlmostEq
  (refl symm trans le add mul_right mul_left mul pow)
end AlmostEq
end Growth

namespace NSA
universe u v
export Conjectures.Bsd.ShaAvArenaV2.NSA
  (Obj fixed Hy std base Reidx payload tok_payload payload_inj fromPayload
   payload_fromPayload germEquiv germ germ_const germ_eq Rep rep_obj rep_hy rep_std
   rep_germ exists_rep_hy pair_rep_hy Arr ieval arr_ext ProdObj ipair ifst isnd
   ifst_ipair isnd_ipair ipair_eta prodEquiv Truth truth_std truth_ext std_truth
   IPred ipred_ext IsHFinite HFinite hcard ISub ival ival_mem ival_inj isub ival_isub
   subEquiv HFin hval hcard_hFin ArrU evalU evalU_eq InternalMap internalMap_iff
   DArr deval darr_ext itransport itransport_eq icond ite_internal Dyn ibox ibox_inj)
export Conjectures.Bsd.ShaInitialV2.W1 (idx horizonN atIndex atIndex_idx)
export Conjectures.Bsd.ShaInitialV2.W2
  (iid icomp iconst iid_apply icomp_apply iconst_apply underN Probe Space
   IsInternal isInternal_arr isInternal_const Law Plot Legal AllLegal legal_all
   trivialSpace plot_proof plot_locality plot_fun legal_fun plot_present legal_present
   internalSpace plot_internal plot_internalU plot_arr plot_id plot_iff_legal
   legal_std_prop legal_truth plot_ibox legal_auto)

abbrev Testable (A : Obj.{u}) := Conjectures.Bsd.ShaInitialV2.W2.TestableU A
abbrev IsPredicate {A : Obj.{u}} (p : A → Prop) :=
  Conjectures.Bsd.ShaInitialV2.W2.IsPredicateU p

scoped instance {A : Obj.{u}} {B : Obj.{v}} :
    CoeFun (ArrU A B).El (fun _ => A → B) := ⟨evalU⟩

theorem predicate_iff {A : Obj.{u}} (p : A → Prop) :
    IsPredicate p ↔ InternalMap (fun a => std (p a)) :=
  Conjectures.Bsd.ShaInitialV2.W2.predicateU_iff p

theorem plot_prop {I : Probe} (p : I → Prop) : Plot p ↔ IsPredicate p :=
  (Conjectures.Bsd.ShaInitialV2.W2.plot_prop p).trans
    (Conjectures.Bsd.ShaInitialV2.W2.isPredicateU_iff p).symm

namespace IsInternal
export Conjectures.Bsd.ShaInitialV2.W2.IsInternal (comp patch legal)
end IsInternal
namespace IsPredicate
theorem legal {A : Obj.{u}} {p : A → Prop} (h : IsPredicate p) : Legal p :=
  Conjectures.Bsd.ShaInitialV2.W2.IsPredicateU.legal h
end IsPredicate
namespace Plot
export Conjectures.Bsd.ShaInitialV2.W2.Plot (reindex legal app internal internalU asLegal)
end Plot
namespace Legal
export Conjectures.Bsd.ShaInitialV2.W2.Legal (plot app map internal internalU)

theorem predicate {A : Obj.{u}} [Testable A] {p : A → Prop} (h : Legal p) :
    IsPredicate p := Conjectures.Bsd.ShaInitialV2.W2.Legal.predicateU h

theorem dinternal {A : Obj.{u}} [Testable A] {B : ArrU A (fixed (Type v))}
    {x : ∀ a : A, B a} (h : Legal x) : ∃ g : DArr B, x = g :=
  Conjectures.Bsd.ShaInitialV2.W2.Legal.dinternalU h
end Legal
namespace Testable
export Conjectures.Bsd.ShaInitialV2.W2.TestableU (exists_retract)
end Testable
namespace Space
export Conjectures.Bsd.ShaInitialV2.W2.Space (locality prod hom witness)
end Space
namespace Law
export Conjectures.Bsd.ShaInitialV2.W2.Law (trivial pull present)
end Law
end NSA

end OAI.NumberTheory.RankCircuits

/- Check the consumer signatures against the W1 aliases and W2 probe types. -/
namespace Conjectures.Bsd.ShaInitialV2.Cut1
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2
universe u v

section
variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

example (h : W1.AlmostEq g x y) (b : W1.Grow g z 1) : W1.AlmostEq g (x*z) (y*z) :=
  OAI.NumberTheory.RankCircuits.Growth.AlmostEq.mul_right h b

example (h : W1.AlmostEq g x y) (b : W1.Grow g z 1) : W1.AlmostEq g (z*x) (z*y) :=
  OAI.NumberTheory.RankCircuits.Growth.AlmostEq.mul_left h b

example (h : W1.AlmostEq g x y) (j : W1.AlmostEq g z w)
    (a : W1.Grow g x 1) (b : W1.Grow g z 1) : W1.AlmostEq g (x*z) (y*w) :=
  OAI.NumberTheory.RankCircuits.Growth.AlmostEq.mul h j a b

example (h : W1.AlmostEq g x y) (a : W1.Grow g x 1) (n : ℕ) :
    W1.AlmostEq g (x^n) (y^n) :=
  OAI.NumberTheory.RankCircuits.Growth.AlmostEq.pow h a n

end

example {A : Obj.{0}} {p : A → Prop} (h : IsPredicate p) : Legal p :=
  OAI.NumberTheory.RankCircuits.NSA.IsPredicate.legal ((isPredicateU_iff p).mpr h)

example {I : Probe} {A : I → Obj.{u}} {x : ∀ i, A i} (h : Plot x) :
    Plot (fun i => ibox (x i)) :=
  OAI.NumberTheory.RankCircuits.NSA.plot_ibox h

example {A : Obj.{0}} [Testable A] {B : ArrU A (fixed (Type v))}
    {x : ∀ a : A, Obj.El (evalU B a)} (h : Legal x) :
    ∃ g : DArr B, x = deval g :=
  OAI.NumberTheory.RankCircuits.NSA.Legal.dinternal h

example {α : Sort u} {S : Space} [Law α S] [AllLegal α] (x : α) : Legal x :=
  OAI.NumberTheory.RankCircuits.NSA.legal_auto x

end Conjectures.Bsd.ShaInitialV2.Cut1
