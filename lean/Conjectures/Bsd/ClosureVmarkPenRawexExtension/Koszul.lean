import Mathlib
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Arrows

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Koszul columns and rows for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

namespace Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} {C : Sheet}
variable (F : Pen T C) (u d : HMat ℕ) (s t : T.A)

@[simp] theorem map_mem (u v s) (x : C.El) :
    F.map u v s x ∈ (F.obj v).full := (F.map_on ..).apply_mem x

@[simp] theorem src_col : (F.col u d s t).src = F.obj u := F.src_map ..

@[simp] theorem tgt_col :
    (F.col u d s t).tgt = HasPlus.plus (F.obj (u+d)) (F.obj (u+d)) := by
  rw [col, Arr.tgt_pair, tgt_map, tgt_map]
  rfl

@[simp] theorem src_row :
    (F.row u d s t).src = HasPlus.plus (F.obj (u+d)) (F.obj (u+d)) := by
  rw [row, Arr.src_copair, Arr.src_neg, src_map, src_map]
  rfl

@[simp] theorem tgt_row :
    (F.row u d s t).tgt = F.obj (u+d+d) := F.tgt_map ..

theorem col_apply (x : C.El) :
    F.col u d s t x =
    (F.obj (u+d)).zip (F.obj (u+d)) (F.map u (u+d) s x) (F.map u (u+d) t x) :=
  (F.map_on ..).pair_apply (F.map_on ..) x


@[simp] theorem fst_col :
    ((F.obj (u+d)).fst (F.obj (u+d))).comp (F.col u d s t) = F.map u (u+d) s := by
  simpa only [col, tgt_map] using Arr.fst_comp_pair (F.map u (u+d) s) (F.map u (u+d) t)

@[simp] theorem snd_col :
    ((F.obj (u+d)).snd (F.obj (u+d))).comp (F.col u d s t) = F.map u (u+d) t := by
  simpa only [col, tgt_map] using Arr.snd_comp_pair (f := F.map u (u+d) s)
    (g := F.map u (u+d) t) (by simp)

@[simp] theorem row_zip (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) =
    -F.map (u+d) (u+d+d) t x + F.map (u+d) (u+d+d) s y := by
  rw [row, Arr.copair_zip (by simp [Arr.src_neg]) (by simp) (by simp [Arr.tgt_neg]), Arr.neg_apply]

theorem row_zip_eq_zero (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) = 0 ↔
    F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y := by
  rw [row_zip, neg_add_eq_zero]

variable {F u d s t}

theorem row_epi_iff :
    (F.row u d s t).Epi ↔
    ∀ z ∈ (F.obj (u+d+d)).full,
      ∃ x ∈ (F.obj (u+d)).full, ∃ y ∈ (F.obj (u+d)).full,
      F.map (u+d) (u+d+d) s x + F.map (u+d) (u+d+d) t y = z := by
  rw [Arr.epi_iff, tgt_row, src_row]
  constructor
  · intro h z hz
    obtain ⟨p, hp, rfl⟩ := h hz
    obtain ⟨y, hy, x, hx, rfl⟩ := Ob.exists_zip hp
    exact ⟨x, hx, -y, Cut.neg_mem _ hy, by rw [map_neg, row_zip, add_comm]⟩
  · intro h z hz
    obtain ⟨x, _, y, _, rfl⟩ := h z hz
    exact ⟨_, Ob.zip_mem (-y) x, by rw [row_zip, map_neg, neg_neg, add_comm]⟩


theorem Act.map_square (h : F.Act) {u v v' w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hv' : v' ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (v'-u)) (par : w-v = v'-u) :
    (F.map v w t).comp (F.map u v s) = (F.map v' w s).comp (F.map u v' t) := by
  have par' : w-v' = v-u :=
    sub_eq_iff_eq_add.mpr (by calc
      w = (w-v)+v := (sub_add_cancel ..).symm
      _ = (v-u)+v' := by rw [par]; abel)
  rw [h.map_comp hu hv hw hs (par.symm ▸ ht),
      h.map_comp hu hv' hw ht (par'.symm ▸ hs), mul_comm]


theorem RawEx.rawLex (h : F.RawEx) : F.RawLex := by
  refine { h with exists_lex := ?_ }
  intro i hi
  obtain ⟨q, s, t, hq, hp, he⟩ := h.exists_ex hi
  exact ⟨q, s, t, hq, hp, fun u hu => ⟨(he u hu).mono, (he u hu).toExact⟩⟩


end Conjectures.Bsd.TowerUnified.Pen

namespace Conjectures.Bsd.RadcomMegaC07C08.PenExt

open Conjectures.Bsd.TowerUnified.Pen

variable {T : Tower} {C : Sheet} {F : Pen T C} {u d : HMat ℕ} {s t : T.A}

theorem LexAt.inj (h : LexAt F u d s t) {x x' : C.El}
    (hx : x ∈ (F.obj u).full) (hx' : x' ∈ (F.obj u).full)
    (hs : F.map u (u+d) s x = F.map u (u+d) s x')
    (ht : F.map u (u+d) t x = F.map u (u+d) t x') : x = x' :=
  h.mono.inj (by rwa [src_col]) (by rwa [src_col]) (by rw [col_apply, col_apply, hs, ht])

theorem LexAt.lift (h : LexAt F u d s t) {x y : C.El}
    (hx : x ∈ (F.obj (u+d)).full) (hy : y ∈ (F.obj (u+d)).full)
    (he : F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y) :
    ∃ z ∈ (F.obj u).full, F.map u (u+d) s z = x ∧ F.map u (u+d) t z = y := by
  have hm : (F.obj (u+d)).zip (F.obj (u+d)) x y ∈ (F.row u d s t).src.full := by
    rw [src_row]
    exact Ob.zip_mem x y
  have hk := Arr.mem_ker.mpr ⟨hm, (row_zip_eq_zero ..).mpr he⟩
  rw [← h.exact.eq] at hk
  obtain ⟨z, hz, eq⟩ := Arr.mem_im.mp hk
  rw [src_col] at hz
  rw [col_apply, Ob.zip_eq_iff (map_mem ..) (map_mem ..) hx hy] at eq
  exact ⟨z, hz, eq⟩



end Conjectures.Bsd.RadcomMegaC07C08.PenExt
