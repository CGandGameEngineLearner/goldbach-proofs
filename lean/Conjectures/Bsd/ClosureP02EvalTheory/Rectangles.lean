import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Quotient

/- Modified from openai/math, BSD/RADCOM/C04/Eval/Specialization.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Here the extended and regular cases are handled separately. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {W : Coh} [W.Strict] {v : W.Place} {A B X Y : W.C.Ob}
  {R : W.G.Cut} {U V : W.C.Cut} {l : W.C.LocLen} {s : ℝ} {f : W.C.Arr}

theorem epi_val (a : f.On X Y) (e : f.Epi) (h : l.Local X.full) :
    l.obj Y + l f.ker = l.obj X := by
  have z := l.map f (U := f.src.full) (by rw [a.src];exact h) le_rfl
  rw [inf_eq_right.mpr f.ker_le_full,Arr.map_full rfl,e,a.tgt,a.src] at z
  exact z

theorem length_quot (h : l.Local X.full) (u : U ≤ X.full) :
    l.obj (X.quot U) = l.obj X - l U := by
  have a := epi_val (X.proj_on U) (X.epi_proj U) h
  rw [Ob.ker_proj u] at a
  exact eq_sub_of_add_eq a

theorem flat_cut (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (hx : FlatValue v l.obj s X) (ky : v.Killed s Y) (u : U ≤ Y.full) :
    l (X.full * U) = l.obj X * l U / s := by
  have a := epi_val (pair_on (id_on X) (Y.proj_on U)) (tensor_epi X.epi_id (Y.epi_proj U))
    ((loc _).mpr (localR (killedLocal hx.1) Y))
  rw [ker_tensor_l (Y.epi_proj U),Ob.ker_proj u,
    hx.2 (killed_epi (Y.proj_on U) (Y.epi_proj U) ky),hx.2 ky,
    length_quot ((loc _).mpr (killedLocal ky)) u,mul_sub,sub_div] at a
  linarith

theorem extended_rect (loc : ∀ X : W.C.Ob, l.Local X.full ↔ v.Local X)
    (h : IsState v l.obj) (c : v.Crosses l.obj) (e : v.Extended)
    (hs : 0 < s) (a : W.Host A R) (b : W.Bundle B) (u : U ≤ (v.red s B).full)
    (ne : v.spec s A R ≠ ⊥) :
    l (v.spec s A R * U) = l (v.spec s A R) * l U / s := by
  have ka := killed_red v hs.le A
  have kb := killed_red v hs.le B
  let p := (v.red s A).proj (v.spec s A R)
  let Y := v.red s B
  have ep : p.Epi := Ob.epi_proj ..
  have sp : p.src = v.red s A := Ob.src_proj ..
  have tp : p.tgt = Q v s A R := rfl
  have lv := ((loc _).mpr (localR (killedLocal ka) Y)).of_le
    (prod_le (le_refl (v.red s A).full) u)
  have z := l.map (p * Y.id) lv (by rw [Tensor.src_mul,sp,Ob.src_id];exact prod_le le_rfl u)
  have k : p.ker = v.spec s A R := Ob.ker_proj (e.spec_le hs.le a)
  rw [ker_tensor_r ep,k,inf_comm,show v.spec s A R * Y.full ⊓ (v.red s A).full * U =
      v.spec s A R * U from e.exchange hs.le a b u,
    Rectangle.map_mul (show (v.red s A).full ≤ p.src.full by rw [sp])
      (show U ≤ Y.id.src.full from u),Arr.map_full sp,ep,tp,Ob.map_id,
    inf_eq_left.mpr (show U ≤ Y.full from u),
    flat_cut loc (flat_Q h c e hs a ne) kb u,flat_cut loc (flat_red h hs a.bundle) kb u] at z
  unfold Q at z
  rw [length_quot ((loc _).mpr (killedLocal ka)) (e.spec_le hs.le a),sub_mul,sub_div] at z
  linarith

theorem rectangles (v : W.Place) : Rectangles v where
  rect := by
    intro l loc h c s A R B U hs a b u
    rcases a.ok with e|r
    · rcases hs.eq_or_lt with z|p
      · subst s
        letI := layers v
        rw [red_zero v] at u
        rw [bot_unique u,Rectangle.mul_bot,l.zero,mul_zero,zero_div]
      by_cases n : v.spec s A R = ⊥
      · rw [n,Rectangle.bot_mul,l.zero,zero_mul,zero_div]
      exact extended_rect loc h c e p a.toHost b u n
    · exact regular_rect loc h hs r u

end EvalReduction.Core
