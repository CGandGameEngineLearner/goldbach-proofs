import Mathlib
import Conjectures.Bsd.ClosureC04RTheory.Compat
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Domains

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD/RADCOM/Pencil/Koszul and Basic, Apache-2.0. -/
noncomputable section
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.TowerUnified

namespace Conjectures.Bsd.SeedEcTower

variable {T : Tower} {C : Sheet}

lemma Tower.Pencil.left_at {d s t} (h : T.Pencil d s t) (u : HMat ℕ) :
    s ∈ T.H (u+d-u) := by
  rw [add_sub_cancel_left]
  exact h.left

lemma Tower.Pencil.right_at {d s t} (h : T.Pencil d s t) (u : HMat ℕ) :
    t ∈ T.H (u+d-u) := by
  rw [add_sub_cancel_left]
  exact h.right

namespace Tower

variable (T : Tower) [T.BasicLaws]

lemma one_at (u : HMat ℕ) : (1 : T.A) ∈ T.H (u-u) := by
  rw [sub_self]; exact T.one_mem

lemma scalar_at (u : HMat ℕ) (a : KB) : algebraMap KB T.A a ∈ T.H (u-u) := by
  rw [sub_self]; exact T.scalar_mem a

lemma comp_mem {u v w s t} (ht : t ∈ T.H (w-v)) (hs : s ∈ T.H (v-u)) :
    t*s ∈ T.H (w-u) := by
  simpa using T.mul_mem ht hs

end Tower

end Conjectures.Bsd.SeedEcTower

namespace Conjectures.Bsd.SeedC03.Sheet
variable {C : Sheet}

theorem Ob.exists_zip {X Y : C.Ob} {z : C.El} (h : z ∈ (X.plus Y).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨_,(X.fst Y).apply_mem z,_,(X.snd Y).apply_mem z,Ob.unzip z h⟩

theorem Ob.zip_eq_iff {X Y : C.Ob} {a b c d : C.El}
    (ha : a ∈ X.full) (hb : b ∈ Y.full) (hc : c ∈ X.full) (hd : d ∈ Y.full) :
    X.zip Y a b = X.zip Y c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have l := congrArg (X.fst Y) h
    have r := congrArg (X.snd Y) h
    rw [Ob.fst_zip, Ob.fst_zip, Ob.id_apply ha, Ob.id_apply hc] at l
    rw [Ob.snd_zip, Ob.snd_zip, Ob.id_apply hb, Ob.id_apply hd] at r
    exact ⟨l,r⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem Arr.snd_comp_pair (f g : C.Arr) (e : f.src = g.src) :
    (f.tgt.snd g.tgt).comp (f.pair g) = g := by
  refine extA _ _ e rfl ?_
  intro x
  change f.tgt.snd g.tgt ((f.pair g) x) = g x
  rw [pair_apply e, Ob.snd_zip, Ob.id_apply (g.apply_mem x)]

theorem Arr.exists_comp_eq_iff {i f : C.Arr} (m : i.Mono) (ht : f.tgt = i.tgt) :
    (∃ g, g.On f.src i.src ∧ i.comp g = f) ↔ f.im ≤ i.im := by
  constructor
  · rintro ⟨g, _, rfl⟩
    exact Arr.im_comp_le_im i g
  · intro h
    exact ⟨f.into i, ⟨Arr.src_into .., Arr.tgt_into ..⟩, C04RTheoryCompat.comp_into m ht h⟩
end Conjectures.Bsd.SeedC03.Sheet

namespace Conjectures.Bsd.TowerUnified.Pen
open Conjectures.Bsd.SeedC03.Sheet
variable {T : Tower} {C : Sheet} (F : Pen T C) (u d : HMat ℕ) (s t : T.A)

theorem map_mem (u v s) (x : C.El) :
    F.map u v s x ∈ (F.obj v).full := (F.map_on ..).apply_mem x

theorem src_col : (F.col u d s t).src = F.obj u := F.src_map ..

theorem tgt_col : (F.col u d s t).tgt = (F.obj (u+d)).plus (F.obj (u+d)) := by
  simp [col]

theorem src_row : (F.row u d s t).src = (F.obj (u+d)).plus (F.obj (u+d)) := by
  change (F.map (u+d) (u+d+d) t).src.plus (F.map (u+d) (u+d+d) s).src = _
  rw [src_map,src_map]

theorem tgt_row : (F.row u d s t).tgt = F.obj (u+d+d) := F.tgt_map ..

theorem col_apply (x : C.El) :
    F.col u d s t x =
    (F.obj (u+d)).zip (F.obj (u+d)) (F.map u (u+d) s x) (F.map u (u+d) t x) := by
  rw [col, Arr.pair_apply (by simp), tgt_map, tgt_map]

theorem fst_col :
    ((F.obj (u+d)).fst (F.obj (u+d))).comp (F.col u d s t) = F.map u (u+d) s := by
  simpa only [col, tgt_map] using Arr.fst_comp_pair (F.map u (u+d) s) (F.map u (u+d) t)

theorem snd_col :
    ((F.obj (u+d)).snd (F.obj (u+d))).comp (F.col u d s t) = F.map u (u+d) t := by
  simpa only [col, tgt_map] using Arr.snd_comp_pair (F.map u (u+d) s) (F.map u (u+d) t) (by simp)

theorem row_zip (x y : C.El) :
    F.row u d s t ((F.obj (u+d)).zip (F.obj (u+d)) x y) =
    -F.map (u+d) (u+d+d) t x + F.map (u+d) (u+d+d) s y := by
  let X := F.obj (u+d)
  let f := F.map (u+d) (u+d+d) t
  let g := F.map (u+d) (u+d+d) s
  have eq (z : C.El) : ((-f).copair g) z =
      (-f) (f.src.fst g.src z) + g (f.src.snd g.src z) :=
    Arr.add_apply (f := (-f).comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src))
      ⟨rfl, (F.tgt_map ..).trans (F.tgt_map ..).symm⟩ z
  change ((-f).copair g) (X.zip X x y) = -f x + g y
  rw [eq, show f.src = X from F.src_map .., show g.src = X from F.src_map ..,
    Ob.fst_zip, Ob.snd_zip, Arr.neg_apply]
  have a : f (X.id x) = f x := Arr.apply_id (F.src_map ..) x
  have b : g (X.id y) = g y := Arr.apply_id (F.src_map ..) y
  rw [a,b]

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

theorem LexAt.inj (h : F.LexAt u d s t) {x x' : C.El}
    (hx : x ∈ (F.obj u).full) (hx' : x' ∈ (F.obj u).full)
    (hs : F.map u (u+d) s x = F.map u (u+d) s x')
    (ht : F.map u (u+d) t x = F.map u (u+d) t x') : x = x' :=
  h.mono.inj (by rwa [src_col]) (by rwa [src_col]) (by rw [col_apply, col_apply, hs, ht])

theorem LexAt.lift (h : F.LexAt u d s t) {x y : C.El}
    (hx : x ∈ (F.obj (u+d)).full) (hy : y ∈ (F.obj (u+d)).full)
    (he : F.map (u+d) (u+d+d) t x = F.map (u+d) (u+d+d) s y) :
    ∃ z ∈ (F.obj u).full, F.map u (u+d) s z = x ∧ F.map u (u+d) t z = y := by
  obtain ⟨z, hz, eq⟩ := Arr.Exact.lift h.exact
    (by rw [src_row]; exact Ob.zip_mem x y)
    ((row_zip_eq_zero ..).mpr he)
  rw [src_col] at hz
  rw [col_apply, Ob.zip_eq_iff (map_mem ..) (map_mem ..) hx hy] at eq
  exact ⟨z, hz, eq⟩

theorem Act.map_comp_apply (h : F.Act) {u v w s t}
    (hu : u ∈ F.dom) (hv : v ∈ F.dom) (hw : w ∈ F.dom)
    (hs : s ∈ T.H (v-u)) (ht : t ∈ T.H (w-v)) (x : C.El) :
    F.map v w t (F.map u v s x) = F.map u w (t*s) x :=
  Arr.congr_apply (h.map_comp hu hv hw hs ht) x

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

theorem ExAt.lexAt (h : F.ExAt u d s t) : F.LexAt u d s t :=
  ⟨h.mono, h.toExact⟩

theorem RawEx.rawLex (h : F.RawEx) : F.RawLex := by
  refine { h with exists_lex := ?_ }
  intro i hi
  obtain ⟨q, s, t, hq, hp, he⟩ := h.exists_ex hi
  exact ⟨q, s, t, hq, hp, fun u hu => (he u hu).lexAt⟩

end Conjectures.Bsd.TowerUnified.Pen
