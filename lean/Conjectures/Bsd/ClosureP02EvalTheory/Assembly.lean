import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Geometry

/- Adapted from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean,
   revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Copyright OpenAI contributors. Apache License 2.0.
   Reworked using the verified cut, object and map structures. -/
noncomputable section
open MeasureTheory Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
namespace EvalReduction.Core

variable {W : Coh} {v : W.Place} {X : W.C.Ob} {U : W.C.Cut}

def total (L : W.C.Ob → ℝ) (U : W.C.Cut) := ∑ A ∈ U.support, L (A.sub U)

class CutLift {W : Coh} (v : W.Place) : Prop where
  extend {L : W.C.Ob → ℝ} : IsState v L → ∃ l : W.C.LocLen,
    (∀ X : W.C.Ob, l.Local X.full ↔ v.Local X) ∧ (∀ U, l U = total L U) ∧
    ∀ (X : W.C.Ob) (U), U ≤ X.full → l U = L (X.sub U)

class Rectangles {W : Coh} (v : W.Place) : Prop where
  rect {l : W.C.LocLen} : (∀ X : W.C.Ob, l.Local X.full ↔ v.Local X) →
    IsState v l.obj → v.Crosses l.obj → ∀ {s A R B U}, 0 ≤ s → v.Dom A R →
    W.Bundle B → U ≤ (v.red s B).full → l (v.spec s A R * U) = l (v.spec s A R) * l U / s

theorem sub_seq {C : Sheet} [C.Ab] (X : C.Ob) (U : C.Cut) :
    SES (X.sub U) X (X.quot U) :=
  ⟨_,_,X.incl_on U,X.proj_on U,⟨⟨(X.tgt_incl _).trans (X.src_proj _).symm,
    (X.im_incl_inf U).trans (X.ker_proj_inf U).symm⟩,X.mono_incl _,X.epi_proj _⟩⟩

namespace Space
variable [W.Strict] [Layers v] [CutLift v]

def length (x : Ω v) := (CutLift.extend x.1.state).choose

theorem length_local (x : Ω v) (A : W.C.Ob) : (length x).Local A.full ↔ v.Local A :=
  (CutLift.extend x.1.state).choose_spec.1 A

theorem length_eval (x : Ω v) (u : U ≤ X.full) : length x U = x.1.val (X.sub U) :=
  (CutLift.extend x.1.state).choose_spec.2.2 X U u

theorem length_obj (x : Ω v) : (length x).obj = x.1.val := by
  funext A
  rw [LocLen.obj,length_eval x (le_refl A.full),Ob.sub,StrictZero.incl_full,Ob.src_id]

theorem continuous_length (v : W.Place) [Layers v] [CutLift v] (U : W.C.Cut) :
    Continuous fun x : Ω v => length x U := by
  have e : (fun x : Ω v => length x U) = fun x => ∑ A ∈ U.support, x.1.val (A.sub U) :=
    funext fun x => (CutLift.extend x.1.state).choose_spec.2.1 U
  rw [e]
  exact continuous_finsetSum _ fun A _ => (continuous_coord v (A.sub U)).comp continuous_subtype_val

theorem average_length (hx : v.Local X) (u : U ≤ X.full) :
    (∫ x, length x U ∂prob v) = W.charge U / v.weight := by
  simp_rw [fun x => length_eval x u]
  rw [avg_prob,ordinary_eq ((sub_seq X U).left hx)]
  exact congrArg (· / v.weight) (W.charge.obj_sub X U u)

def model (v : W.Place) [Layers v] [CutLift v] [Rectangles v] : Model v where
  Ω := Ω v
  compact := compact v
  law := prob v
  L := length
  local_full := length_local
  cont := continuous_length v
  sep := by
    intro a b h
    apply Subtype.ext
    apply ext_local
    simpa only [length_obj] using h
  average := average_length
  tape x _ hs := by rw [length_obj]; exact x.1.state.tape hs
  bundle_mul x _ _ ha hx := by rw [length_obj]; exact x.1.state.bundle ha hx
  mul_pos x _ _ hx hy := by rw [length_obj]; exact x.1.state.mul_pos x.1.cross hx hy
  crosses x := by rw [length_obj]; exact x.1.cross
  rect x := Rectangles.rect (length_local x) (by rw [length_obj];exact x.1.state)
    (by rw [length_obj]; exact x.1.cross)

theorem compatible {V : Coh} [V.Strict] {w : V.Place} [Layers w] [CutLift w]
    {F : W.Map V} (p : F.Places v w) (x : Ω w) (u : U ≤ X.full) :
    length (restrict p x) U = length x (F.c.cut U) := by
  rw [length_eval _ u,length_eval x (F.c.cut_le_full (Sheet.Map.Total.all X) U u)]
  change x.1.val (F.c.ob (X.sub U)) = _
  rw [ob_sub F u]

end Space

theorem of_algebra
    (layers : ∀ {W : Coh} [W.Strict] (v : W.Place), Layers v)
    (lift : ∀ {W : Coh} [W.Strict] (v : W.Place), CutLift v)
    (rect : ∀ {W : Coh} [W.Strict] (v : W.Place), Rectangles v) :
    Conjectures.Bsd.SeedC04.EvalTheory := by
  letI {W : Coh} [W.Strict] (v : W.Place) : Layers v := layers v
  letI {W : Coh} [W.Strict] (v : W.Place) : CutLift v := lift v
  letI {W : Coh} [W.Strict] (v : W.Place) : Rectangles v := rect v
  refine assemble (fun v => geometry (Space.model v)) (fun v => Space.model v) ?_
  intro W V hw hv F v w p
  exact ⟨Space.restrict p,Space.continuous_restrict p,Space.map_restrict p,
    fun x _ _ _ u => Space.compatible p x u⟩

end EvalReduction.Core
