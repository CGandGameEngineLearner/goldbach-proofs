import Mathlib
import Conjectures.Bsd.ClosureVmarkPenRawexExtension.Widths

/- Adapted from OpenAI math, BSD/RADCOM/Pencil, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Sheet factorizations for the verified tower and sheet definitions. -/
noncomputable section

open Conjectures.Bsd.SeedEcTower hiding KB
open Conjectures.Bsd.SeedC03 (Sheet KB)
open Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.TowerUnified
open Conjectures.Bsd.RadcomMegaC07C08.PenExt

/- Graph and factorization arguments adapted from ClosureExportRadcomC10C13g.
   Pair identities use ClosureC07LocalTheory/SheetOps and ClosureP01SheetUpTheory/Sheet. -/
namespace Conjectures.Bsd.SeedC03.Sheet

open Ob Arr
variable {C : Sheet} {X Y Z : C.Ob} {U V W : C.Cut} {f g h : C.Arr} {x y z : C.El}

namespace Ob

theorem zip_eq_iff {X Y : C.Ob} {x x' y y' : C.El}
    (hx : x ∈ X.full) (hy : y ∈ Y.full) (hx' : x' ∈ X.full) (hy' : y' ∈ Y.full) :
    X.zip Y x y = X.zip Y x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro e
    constructor
    · have h1 := congrArg (X.fst Y) e
      rw [Ob.fst_zip, Ob.fst_zip, Ob.id_apply hx, Ob.id_apply hx'] at h1
      exact h1
    · have h2 := congrArg (X.snd Y) e
      rw [Ob.snd_zip, Ob.snd_zip, Ob.id_apply hy, Ob.id_apply hy'] at h2
      exact h2
  · rintro ⟨rfl, rfl⟩
    rfl

theorem exists_zip {X Y : C.Ob} {z : C.El} (hz : z ∈ (X.plus Y).full) :
    ∃ x ∈ X.full, ∃ y ∈ Y.full, X.zip Y x y = z :=
  ⟨X.fst Y z, Ob.fst_mem z, X.snd Y z, Ob.snd_mem z, Ob.unzip z hz⟩

end Ob

namespace Cut

theorem ext_zip {X Y : C.Ob} {U V : C.Cut}
    (hU : U ≤ (X.plus Y).full) (hV : V ≤ (X.plus Y).full)
    (h : ∀ x ∈ X.full, ∀ y ∈ Y.full, X.zip Y x y ∈ U ↔ X.zip Y x y ∈ V) : U = V := by
  refine Cut.ext (fun z => ?_)
  constructor
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip (hU hz)
    exact (h x hx y hy).mp hz
  · intro hz
    obtain ⟨x, hx, y, hy, rfl⟩ := Ob.exists_zip (hV hz)
    exact (h x hx y hy).mpr hz

end Cut

namespace Arr

theorem src_copair (f g : C.Arr) : (f.copair g).src = f.src.plus g.src := by
  unfold Arr.copair
  rfl

theorem tgt_copair (f g : C.Arr) : (f.copair g).tgt = f.tgt := by
  unfold Arr.copair
  rfl

theorem On.mem_graph_apply {X Y : C.Ob} {f : C.Arr} (hf : f.On X Y) (x : C.El) :
    X.zip Y x (f x) ∈ f.graph := by
  rw [hf.zip_mem_graph (x := x) (y := f x)
    (show f x ∈ Y.full from hf.tgt ▸ f.apply_mem x)]


end Arr

namespace Ob

/-- Functional relation gives an arrow, by graph admissibility
(source Cat/Graph.lean:81). -/
theorem exists_arr (X Y : C.Ob) (U : C.Cut) (hu : U ≤ (X.plus Y).full)
    (hg : ∀ x ∈ X.full, ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U) :
    ∃ f : C.Arr, f.On X Y ∧ f.graph = U := by
  have h (x : C.El) : ∃! y, y ∈ Y.full ∧ X.zip Y x y ∈ U := by
    simpa only [Ob.zip_id_left] using hg _ (X.id_mem x)
  let val (x : C.El) := (h x).exists.choose
  have mem (x : C.El) : val x ∈ Y.full := (h x).exists.choose_spec.1
  have zipval (x : C.El) : X.zip Y x (val x) ∈ U := (h x).exists.choose_spec.2
  have uniq {x y : C.El} (hy : y ∈ Y.full) (e : X.zip Y x y ∈ U) : val x = y :=
    (h x).unique ⟨mem _, zipval _⟩ ⟨hy, e⟩
  let g : C.El →+ C.El := {
    toFun := val
    map_zero' := uniq (Cut.zero_mem Y.full) (by rw [Ob.zip_zero_zero]; exact Cut.zero_mem U)
    map_add' := fun x x' => uniq (Cut.add_mem Y.full (mem x) (mem x')) (by
      rw [Ob.zip_add]
      exact Cut.add_mem U (zipval x) (zipval x'))
  }
  have hshift (a b : C.El) : X.zip Y (C.pr X a) b = X.zip Y a b := by
    show X.zip Y (X.id a) b = X.zip Y a b
    exact Ob.zip_id_left (x := a) (y := b)
  have good : g ∈ C.arrows X Y := by
    refine C.graph_rule X Y g ?_ mem ?_
    · intro a
      exact uniq (mem a) (by rw [hshift]; exact zipval a)
    · have e : (C.fiber X).map (C.inl X Y + (C.inr X Y).comp g) = U.sg := by
        ext z
        change (∃ a ∈ X.full, X.zip Y a (val a) = z) ↔ z ∈ U
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact zipval a
        · intro hz
          obtain ⟨a, ha, b, hb, rfl⟩ := Ob.exists_zip (hu hz)
          exact ⟨a, ha, by rw [uniq hb hz]⟩
      rw [e]
      exact U.adm
  let f : C.Arr := ⟨X, Y, g, good⟩
  have hf : f.On X Y := ⟨rfl, rfl⟩
  refine ⟨f, hf, Cut.ext_zip hf.graph_le_full hu ?_⟩
  intro a _ b hb
  rw [hf.zip_mem_graph hb]
  change val a = b ↔ X.zip Y a b ∈ U
  constructor
  · intro e
    rw [← e]
    exact zipval a
  · exact uniq hb
end Ob

namespace Arr

variable {i p : C.Arr}

/-- Factor through a mono on the left, provided the image fits. -/
theorem comp_into (m : i.Mono) (t : f.tgt = i.tgt) (h : f.im ≤ i.im) :
    Arr.comp i (f.into i) = f := by
  unfold Arr.into
  apply Arr.pick_spec (X := f.src) (Y := i.src) (P := fun g => Arr.comp i g = f)
  let R : C.Cut := (f.copair (-i)).ker
  have mem {x y : C.El} : f.src.zip i.src x y ∈ R ↔ f x = i y := by
    have hmem : f.src.zip i.src x y ∈ (f.copair (-i)).src.full := by
      rw [src_copair, Arr.src_neg]
      exact Ob.zip_mem (X := f.src) (Y := i.src) x y
    rw [show R = (f.copair (-i)).ker from rfl, Arr.mem_ker, and_iff_right hmem]
    have hc : (f.copair (-i)) (f.src.zip i.src x y) = f x - i y := by
      have hneg : (-i).src = i.src := Arr.src_neg i
      unfold Arr.copair
      rw [Arr.add_apply (f := Arr.comp f (f.src.fst (-i).src))
        (g := Arr.comp (-i) (f.src.snd (-i).src)) ⟨rfl, t⟩]
      rw [Arr.comp_apply f (f.src.fst (-i).src) (f.src.zip i.src x y),
        Arr.comp_apply (-i) (f.src.snd (-i).src) (f.src.zip i.src x y)]
      rw [hneg, Ob.fst_zip, Ob.snd_zip, Arr.neg_apply,
        Arr.apply_id (f := f) rfl x, Arr.apply_id (f := i) rfl y, sub_eq_add_neg]
    rw [hc, sub_eq_zero]
  have total (x : C.El) :
      ∃! y, y ∈ i.src.full ∧ f.src.zip i.src x y ∈ R := by
    obtain ⟨y, hy, e⟩ := Arr.mem_im.mp (h (Arr.apply_mem_im f x))
    exact ⟨y, ⟨hy, mem.mpr e.symm⟩,
      fun _ hy' => m.inj hy'.1 hy ((mem.mp hy'.2).symm.trans e.symm)⟩
  obtain ⟨g, hg, he⟩ := Ob.exists_arr f.src i.src R
    (by
      show (f.copair (-i)).ker ≤ (f.src.plus i.src).full
      rw [show f.src.plus i.src = (f.copair (-i)).src by rw [src_copair, Arr.src_neg]]
      exact Arr.ker_le_full (f.copair (-i)))
    (fun x _ => total x)
  have eq : Arr.comp i g = f := by
    refine Arr.ext hg.src t.symm (fun x => ?_)
    exact (mem.mp (he ▸ hg.mem_graph_apply x)).symm
  exact ⟨g, ⟨hg, eq⟩, fun _ hh => m.cancel hh.1.tgt hg.tgt (hh.2.trans eq.symm)⟩

theorem exists_comp_eq_iff (m : i.Mono) (t : f.tgt = i.tgt) :
    (∃ g, g.On f.src i.src ∧ Arr.comp i g = f) ↔ f.im ≤ i.im := by
  constructor
  · rintro ⟨g, _, rfl⟩
    exact Arr.im_comp_le_im i g
  · intro h
    exact ⟨f.into i, ⟨Arr.src_into f i, Arr.tgt_into f i⟩, comp_into m t h⟩

theorem copair_apply (h : f.tgt = g.tgt) (x : C.El) :
    (f.copair g) x = f (f.src.fst g.src x) + g (f.src.snd g.src x) := by
  unfold Arr.copair
  rw [Arr.add_apply (f := f.comp (f.src.fst g.src)) (g := g.comp (f.src.snd g.src)) ⟨rfl, h⟩ x]
  simp only [Arr.comp_apply]

theorem snd_comp_pair (h : f.src = g.src) :
    Arr.comp (f.tgt.snd g.tgt) (f.pair g) = g := by
  refine Arr.ext h rfl fun x => ?_
  rw [Arr.comp_apply, pair_apply h, snd_zip, Arr.id_apply_apply rfl]

theorem pair_comp (h : f.src = g.src) (k : C.Arr) :
    Arr.comp (f.pair g) k = (Arr.comp f k).pair (Arr.comp g k) := by
  refine Arr.ext rfl rfl fun x => ?_
  rw [Arr.comp_apply, pair_apply h, pair_apply (f := f.comp k) (g := g.comp k) rfl,
    Arr.comp_apply, Arr.comp_apply]
  simp only [Arr.tgt_comp]
theorem On.pair_apply (hf : f.On X Y) (hg : g.On X Z) (x : C.El) :
    f.pair g x = Y.zip Z (f x) (g x) := by
  rw [Arr.pair_apply (hf.src.trans hg.src.symm), hf.tgt, hg.tgt]

theorem copair_zip (hf : f.src = X) (hg : g.src = Y) (h : f.tgt = g.tgt)
    (x y : C.El) : f.copair g (X.zip Y x y) = f x + g y := by
  rw [copair_apply h, hf, hg, fst_zip, snd_zip, apply_id hf, apply_id hg]

theorem pair_eta (h : f.tgt = X.plus Y) :
    ((X.fst Y).comp f).pair ((X.snd Y).comp f) = f := by
  refine Arr.ext rfl h.symm fun x => ?_
  rw [pair_apply (f := (X.fst Y).comp f) (g := (X.snd Y).comp f) rfl]
  exact Ob.unzip _ (h ▸ f.apply_mem x)

end Arr
end Conjectures.Bsd.SeedC03.Sheet
