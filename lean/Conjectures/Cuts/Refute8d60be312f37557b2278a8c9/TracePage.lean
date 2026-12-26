import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.PositiveGeo
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.NormalEmbedding
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.SmallPage

/- Gaussian pages on finite alphabets.
The opposite point is the tag with its distinguished coordinate reversed,
as in C02/Book/EnterStage of openai/math@25d68c071b (Apache-2.0). -/

noncomputable section

namespace Conjectures.Bsd.BookModel.PositiveGeo.Source

open SeedC03.HeckeWeil AR G Ent Information
open SeedC02.BookData

variable (S : Source) {A : Reg .single}

theorem centered (x : S.geo A) : Center (S.embed x) :=
  TrivialCenter.center _ (S.embed_len x)

def mark (x : S.geo A) : Repeat.Space S.V A :=
  Repeat.realize (S.embed x) (S.centered x)

theorem mark_zero : S.mark (0 : S.geo A) = 0 := by
  unfold mark
  exact Repeat.realize_zero S.V A

theorem mark_dist (x y : S.geo A) : dist (S.mark x) (S.mark y) = dist x y :=
  (Repeat.realize_dist (S.centered x) (S.centered y)).trans (S.embed_dist x y)

theorem mark_injective : Function.Injective (S.mark (A := A)) :=
  (Isometry.of_dist_eq S.mark_dist).injective

theorem mark_cadd (x y : S.geo A) : S.mark (cadd x y) = cadd (S.mark x) (S.mark y) := by
  apply Region.ext
  rw [Region.val_cadd]
  exact (congrArg Repeat.normalized (S.embed_cadd x y)).trans
    (Repeat.normalized_cadd (S.centered x) (S.centered y))

theorem mark_displ (x y : S.geo A) :
    displ (S.mark x) (S.mark y) = gauss (dist x y) :=
  (Repeat.realize_displ (S.centered x) (S.centered y)).trans (congrArg gauss (S.embed_dist x y))

theorem mark_law {α : Type} (x : S.geo A) (h : size x ^ 2 = Real.log (Nat.card α)) :
    displ 0 (S.mark x) = readLaw α := by
  rw [← S.mark_zero (A := A), S.mark_displ, dist_comm]
  change gauss (size x) = readLaw α
  rw [gauss, h]

theorem tag_opposite {α : Type} {f : A () → α} (hf : Uniform f) :
    ∃ y : S.geo A, size y ^ 2 = Real.log (Nat.card α) ∧ cadd (tag S.geo A f) y = 0 := by
  obtain ⟨C, g, hg⟩ := Ent.coords hf
  have hx := act_tag S.geo g hg
  let y := g.symm.act (tensor (anch S.geo (regOf hf) (-1)) (0 : S.geo C))
  have hy : g.act y = tensor (anchor (-1)) 0 := g.act_symm_act _
  refine ⟨y, ?_, ?_⟩
  · rw [← g.size_act, hy, size_sq_tensor, size_sq_anchor, S.geo.rate_eq,
      Reg.rate_single, size_zero]
    change Real.log (Nat.card α) * _ + _ = _
    ring
  · apply g.act_injective
    rw [g.act_cadd, g.act_zero, hx, hy, cadd_tensor, cadd_anchor, shift_anchor, add_neg_cancel,
      anchor_zero, cadd_zero, tensor_zero]

def page (A : Reg .single) : Page (A ()) (Repeat.Space S.V A) (fun _ => True) where
  read f := S.mark (tag S.geo A f)
  read_map h e := congrArg S.mark (tag_map S.geo h e)
  read_joint h := by rw [← cadd_tag_pair S.geo h, S.mark_cadd]
  read_ok _ := trivial
  displ_zero h := S.mark_law _ (size_sq_tag S.geo h)
  opp h := by
    obtain ⟨y, hy, hxy⟩ := S.tag_opposite h
    exact ⟨S.mark y, trivial, S.mark_law _ hy, by rw [← S.mark_cadd, hxy, S.mark_zero]⟩
  displ_read _ _ := by rw [S.mark_displ, S.mark_dist]; rfl
  dist_le_info hf hg := by
    rw [S.mark_dist]
    exact BookData.tag_close S.geo A hf hg

end Conjectures.Bsd.BookModel.PositiveGeo.Source
