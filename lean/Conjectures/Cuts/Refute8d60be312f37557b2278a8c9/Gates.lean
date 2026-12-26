import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Registers

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Rows -/
noncomputable section FromC02Rows

section
noncomputable section
namespace Conjectures.Bsd.BookModel

structure Rows (ι : Type*) where
  carrier : ι → Type
  [fin : ∀ i, Fintype (carrier i)]
  [ne : ∀ i, Nonempty (carrier i)]

instance rowsFinite {α : Type*} (A : Rows α) (i) : Fintype (A.carrier i) := A.fin i
instance rowsNonempty {α : Type*} (A : Rows α) (i) : Nonempty (A.carrier i) := A.ne i

namespace Rows

variable {ι : Type*}

instance : CoeFun (Rows ι) (fun _ => ι → Type) := ⟨carrier⟩

abbrev const (ι : Type*) (X : Type) [Fintype X] [Nonempty X] : Rows ι where
  carrier _ := X

abbrev unit (ι : Type*) : Rows ι := const ι Unit

abbrev prod (A B : Rows ι) : Rows ι where
  carrier i := A i × B i

abbrev sum (A B : Rows ι) : Rows ι where
  carrier i := A i ⊕ B i

abbrev Gate (A B : Rows ι) := ∀ i, A i ≃ B i

namespace Gate

variable {A B C D : Rows ι}

abbrev refl (A : Rows ι) : A.Gate A := fun _ => .refl _
abbrev symm (e : A.Gate B) : B.Gate A := fun i => (e i).symm
abbrev trans (e : A.Gate B) (f : B.Gate C) : A.Gate C := fun i => (e i).trans (f i)

abbrev prod (e : A.Gate B) (f : C.Gate D) : (A.prod C).Gate (B.prod D) :=
  fun i => .prodCongr (e i) (f i)

abbrev sum (e : A.Gate B) (f : C.Gate D) : (A.sum C).Gate (B.sum D) :=
  fun i => .sumCongr (e i) (f i)

abbrev swap (A B : Rows ι) : (A.prod B).Gate (B.prod A) := fun _ => .prodComm _ _

abbrev assoc (A B C : Rows ι) : ((A.prod B).prod C).Gate (A.prod (B.prod C)) :=
  fun _ => .prodAssoc _ _ _

abbrev runit (A : Rows ι) : (A.prod (unit ι)).Gate A :=
  fun _ => .prodPUnit _

end Gate

end Rows
end Conjectures.Bsd.BookModel

end
end
end FromC02Rows

/- C02.RowsFrame -/
noncomputable section FromC02RowsFrame

section
noncomputable section
namespace Conjectures.Bsd.BookModel.Rows

open Conjectures.Bsd.SeedC03.HeckeWeil.G

variable {ι : Type*}

abbrev copy (ι : Type*) (I : Slots) : Rows ι := const ι I

def Gate.ctrl (I : Slots) {A B : Rows ι} (g : I → A.Gate B) :
    ((copy ι I).prod A).Gate ((copy ι I).prod B) :=
  fun i =>
    { toFun := fun (j, a) => (j, g j i a)
      invFun := fun (j, b) => (j, (g j i).symm b)
      left_inv := fun (j, a) => Prod.ext rfl ((g j i).symm_apply_apply a)
      right_inv := fun (j, b) => Prod.ext rfl ((g j i).apply_symm_apply b) }

abbrev frame (ι : Type 1) [Nonempty ι] : Frame where
  Reg := Rows ι
  box := prod
  unit := unit ι
  Gate := Gate
  Ω := ι
  L A i := ULift (A i)
  pack := (Equiv.ulift.prodCongr .ulift).trans (.symm .ulift)
  eval g i := Equiv.ulift.trans ((g i).trans (.symm .ulift))
  faithful h := by
    funext i
    exact Equiv.ext fun a => congrArg ULift.down (h i (.up a))
  id := .refl
  inv := .symm
  seq := .trans
  par := .prod
  swap := .swap
  assoc := .assoc
  unitor := .runit
  eval_id _ _ _ := rfl
  eval_inv _ _ := rfl
  eval_seq _ _ _ _ := rfl
  eval_par _ _ _ _ _ := rfl
  eval_swap _ _ _ _ _ := rfl
  eval_assoc _ _ _ _ _ _ _ := rfl
  eval_unitor _ _ _ _ := rfl

instance (ι : Type 1) [Nonempty ι] : Copies (frame ι) where
  copy := copy ι
  write _ _ := .symm .ulift
  perm _ _ e := fun _ => e
  fuse _ _ := fun _ => .refl _
  ctrl := Gate.ctrl
  eval_perm _ _ _ _ _ := rfl
  eval_fuse _ _ _ _ _ := rfl
  eval_ctrl _ _ _ _ _ _ _ := rfl

end Conjectures.Bsd.BookModel.Rows

end
end
end FromC02RowsFrame

/- C02.Layout -/
noncomputable section FromC02Layout

section
noncomputable section
namespace Conjectures.Bsd.BookModel

structure Layout (τ : Type*) where
  idx : Type
  [fin : Fintype idx]
  tag : idx → τ

instance layoutFinite {α : Type*} (L : Layout α) : Fintype L.idx := L.fin

namespace Layout

variable {τ : Type*}

abbrev empty : Layout τ := ⟨Empty, Empty.elim⟩
abbrev one (t : τ) : Layout τ := ⟨Unit, fun _ => t⟩
abbrev append (L M : Layout τ) : Layout τ :=
  ⟨L.idx ⊕ M.idx, Sum.elim L.tag M.tag⟩

abbrev Letters (L : Layout τ) (A : τ → Type*) := (i : L.idx) → A (L.tag i)

structure Hom (L M : Layout τ) where
  e : L.idx ≃ M.idx
  tag_map : ∀ i, M.tag (e i) = L.tag i

variable {L L' M M' N P : Layout τ}

namespace Hom

lemma ext (g h : Hom L M) (e : ∀ i, g.e i = h.e i) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

instance : Fintype (Hom L M) := by
  classical
  exact Fintype.ofInjective (fun g => (g.e : L.idx → M.idx)) fun g h e =>
    ext g h (congrFun e)

def refl (L : Layout τ) : Hom L L := ⟨Equiv.refl _, fun _ => rfl⟩

def symm (g : Hom L M) : Hom M L :=
  ⟨g.e.symm, fun j => by rw [← g.tag_map, g.e.apply_symm_apply]⟩

def trans (g : Hom L M) (h : Hom M N) : Hom L N :=
  ⟨g.e.trans h.e, fun i => (h.tag_map _).trans (g.tag_map i)⟩

def append (g : Hom L L') (h : Hom M M') : Hom ((Layout.append L M)) ((Layout.append L' M')) :=
  ⟨Equiv.sumCongr g.e h.e, by rintro (_|_); exact g.tag_map _; exact h.tag_map _⟩

def left (L : Layout τ) : Hom ((Layout.append empty L)) L :=
  ⟨Equiv.emptySum Empty _, by rintro (x|_); cases x; rfl⟩

def right (L : Layout τ) : Hom ((Layout.append L empty)) L :=
  ⟨Equiv.sumEmpty _ Empty, by rintro (_|x); rfl; cases x⟩

def swap (L M : Layout τ) : Hom ((Layout.append L M)) ((Layout.append M L)) :=
  ⟨Equiv.sumComm .., by rintro (_|_) <;> rfl⟩

def assoc (L M N : Layout τ) : Hom ((Layout.append (((Layout.append L M))) N)) ((Layout.append L (Layout.append M N))) :=
  ⟨Equiv.sumAssoc .., by rintro ((_|_)|_) <;> rfl⟩

instance : Nonempty (Hom L L) := ⟨refl L⟩

@[simp] lemma refl_e : (refl L).e = Equiv.refl _ := rfl
@[simp] lemma symm_e (g : Hom L M) : g.symm.e = g.e.symm := rfl
@[simp] lemma trans_e (g : Hom L M) (h : Hom M N) :
    (g.trans h).e = g.e.trans h.e := rfl
@[simp] lemma append_e (g : Hom L L') (h : Hom M M') :
    (g.append h).e = Equiv.sumCongr g.e h.e := rfl
@[simp] lemma left_e : (left L).e = Equiv.emptySum Empty _ := rfl
@[simp] lemma right_e : (right L).e = Equiv.sumEmpty _ Empty := rfl
@[simp] lemma swap_e : (swap L M).e = Equiv.sumComm .. := rfl
@[simp] lemma assoc_e : (assoc L M N).e = Equiv.sumAssoc .. := rfl

@[simp] lemma refl_trans (g : Hom L M) : (refl L).trans g = g := rfl
@[simp] lemma trans_refl (g : Hom L M) : g.trans (refl M) = g := rfl
@[simp] lemma symm_trans (g : Hom L M) : g.symm.trans g = refl M :=
  ext _ _ g.e.apply_symm_apply
@[simp] lemma trans_symm (g : Hom L M) : g.trans g.symm = refl L :=
  ext _ _ g.e.symm_apply_apply
lemma trans_assoc (g : Hom L M) (h : Hom M N) (i : Hom N P) :
    (g.trans h).trans i = g.trans (h.trans i) := rfl

def relabel (g : Hom L M) (A : τ → Type*) : L.Letters A ≃ M.Letters A :=
  Equiv.piCongr' g.e fun j => Equiv.cast (congrArg A (g.symm.tag_map j))

end Hom

def pack (L M : Layout τ) (A : τ → Type*) :
    L.Letters A × M.Letters A ≃ ((Layout.append L M)).Letters A :=
  (Equiv.sumPiEquivProdPi (fun i => A (((Layout.append L M)).tag i))).symm

variable {A : τ → Type*}

@[simp] lemma pack_inl (x : L.Letters A × M.Letters A) (i) :
    pack L M A x (.inl i) = x.1 i := rfl

@[simp] lemma pack_inr (x : L.Letters A × M.Letters A) (j) :
    pack L M A x (.inr j) = x.2 j := rfl

lemma forall_pack (P : ((Layout.append L M)).Letters A → Prop) :
    (∀ x, P x) ↔ ∀ a b, P (pack L M A (a, b)) :=
  (pack L M A).surjective.forall.trans Prod.forall

namespace Hom

lemma relabel_apply (g : Hom L M) (x : L.Letters A) (j) :
    g.relabel A x j = cast (congrArg A (g.symm.tag_map j)) (x (g.e.symm j)) := rfl

lemma relabel_sigma (g : Hom L M) (x : L.Letters A) (j) :
    (⟨_, g.relabel A x j⟩ : Sigma A) = ⟨_, x (g.e.symm j)⟩ := by
  rw [relabel_apply]
  exact Sigma.ext (g.symm.tag_map j).symm (cast_heq ..)

@[simp] lemma relabel_refl : (refl L).relabel A = Equiv.refl _ := rfl

@[simp] lemma relabel_trans (g : Hom L M) (h : Hom M N) :
    (g.trans h).relabel A = (g.relabel A).trans (h.relabel A) := by
  ext x j
  simp [relabel_apply]
  exact eq_of_heq ((cast_heq ..).trans ((cast_heq ..).trans (cast_heq ..)).symm)

@[simp] lemma relabel_symm (g : Hom L M) :
    g.symm.relabel A = (g.relabel A).symm := by
  refine Equiv.ext fun y => ?_
  rw [Equiv.eq_symm_apply (g.relabel A)]
  rw [← Equiv.trans_apply, ← relabel_trans, symm_trans, relabel_refl]
  rfl

@[simp] lemma relabel_append (g : Hom L L') (h : Hom M M')
    (x : L.Letters A) (y : M.Letters A) :
    (g.append h).relabel A (pack L M A (x, y)) =
      pack L' M' A (g.relabel A x, h.relabel A y) := by
  funext i; cases i <;> rfl

@[simp] lemma relabel_left (x : empty.Letters A) (y : L.Letters A) :
    (left L).relabel A (pack empty L A (x, y)) = y := rfl

@[simp] lemma relabel_right (x : L.Letters A) (y : empty.Letters A) :
    (right L).relabel A (pack L empty A (x, y)) = x := rfl

@[simp] lemma relabel_swap (x : L.Letters A) (y : M.Letters A) :
    (swap L M).relabel A (pack L M A (x, y)) = pack M L A (y, x) := by
  funext i; cases i <;> rfl

@[simp] lemma relabel_assoc (x : L.Letters A) (y : M.Letters A) (z : N.Letters A) :
    (assoc L M N).relabel A (pack _ N A (pack L M A (x, y), z)) =
      pack L _ A (x, pack M N A (y, z)) := by
  funext i; rcases i with _|(_|_) <;> rfl

end Hom

end Layout

end Conjectures.Bsd.BookModel

end
end
end FromC02Layout

/- C02.Mark -/
noncomputable section FromC02Mark

section
noncomputable section
namespace Conjectures.Bsd.BookModel.Mark
open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR Layout

section Labels

abbrev Bits {τ : Type} (L : Layout τ) := L.Letters (fun _ => Bool)

variable {τ : Type} {L M : Layout τ}

abbrev bitMap (h : L.Hom M) : Bits L ≃ Bits M := h.relabel _

lemma bit_faithful (g h : L.Hom M) (he : ∀ x, bitMap g x = bitMap h x) : g = h := by
  classical
  apply Layout.Hom.ext
  intro i
  let x : Bits L := fun j => decide (j = i)
  have hx : x (g.e.symm (g.e i)) = x (h.e.symm (g.e i)) :=
    congrFun (he x) (g.e i)
  have hh : h.e.symm (g.e i) = i := by simpa [x] using hx.symm
  exact h.e.symm_apply_eq.mp hh

end Labels

abbrev frame (F : Frame) (τ : Type) : Frame where
  Reg := F × Layout τ
  box A B := ((Frame.box _ A.1 B.1), (Layout.append A.2 B.2))
  unit := (F.unit, empty)
  Gate A B := ((Frame.Gate _ A.1 B.1)) × A.2.Hom B.2

  id A := (F.id _, .refl _)
  inv g := ((Frame.inv _ g.1), g.2.symm)
  seq g h := ((Frame.seq _ g.1 h.1), g.2.trans h.2)
  par g h := ((Frame.par _ g.1 h.1), g.2.append h.2)
  swap _ _ := (F.swap .., .swap ..)
  assoc _ _ _ := (F.assoc .., .assoc ..)
  unitor _ := (F.unitor _, .right _)

  Ω := F.Ω
  L A ω := F.L A.1 ω × Bits A.2
  ne _ _ := by infer_instance
  sub ω := by change Subsingleton (_ × (Empty → Bool)); infer_instance
  pack := (Equiv.prodProdProdComm ..).trans (F.pack.prodCongr (pack ..))
  eval g ω := (F.eval g.1 ω).prodCongr (g.2.relabel _)

  faithful {A B} {g h} he := Prod.ext
    (F.faithful fun ω x => congrArg Prod.fst (he ω (x, fun _ => false)))
    (bit_faithful _ _ fun x => by
      obtain ⟨ω⟩ := F.axes
      obtain ⟨a⟩ := F.ne A.1 ω
      exact congrArg Prod.snd (he ω (a, x)))
  eval_id := by simp
  eval_inv := by simp [F.eval_inv]
  eval_seq := by simp
  eval_par := by simp
  eval_swap := by simp
  eval_assoc := by simp
  eval_unitor := by simp

variable {F : Frame} {τ : Type}

abbrev reg (A : F) (L : Layout τ) : frame F τ := (A, L)

abbrev gate {A B : F} {L M : Layout τ} (g : (Frame.Gate _ A B)) (h : L.Hom M) :
    (Frame.Gate _ (((Mark.reg A L))) (((Mark.reg B M)))) := (g, h)

variable [Copies F]

abbrev array (I : Slots) (A : (frame F τ)) : (frame F τ) := ((Frame.box _ (F.copy I) A.1), A.2)

def arrayZip (I : Slots) (A : (frame F τ)) : (Frame.Gate _ (((Frame.box _ (((Mark.reg (F.copy I) empty))) A))) (((Mark.array I A)))) :=
  (F.id _, .left _)

def arrayAssoc (I : Slots) (A B : (frame F τ)) : (Frame.Gate _ (((Frame.box _ (((Mark.array I A))) B))) (((Mark.array I (Frame.box _ A B))))) :=
  (F.assoc .., .refl _)

def arrayMap (I : Slots) {A B : (frame F τ)} (g : (Frame.Gate _ A B)) :
    (Frame.Gate _ (((Mark.array I A))) (((Mark.array I B)))) :=
  ((Frame.par _ (F.id _) g.1), g.2)

def arrayPerm (I J : Slots) (A : (frame F τ)) (e : I ≃ J) :
    (Frame.Gate _ (((Mark.array I A))) (((Mark.array J A)))) :=
  ((Frame.par _ (F.perm I J e) (F.id _)), .refl _)

def arrayFuse (I J : Slots) (A : (frame F τ)) :
    (Frame.Gate _ (((Mark.array I (Mark.array J A)))) (((Mark.array (I.prod J) A)))) :=
  ((Frame.seq _ (Frame.inv _ (F.assoc ..)) (Frame.par _ (F.fuse I J) (F.id _))), .refl _)

class LooseData (W : Web (frame F τ)) where
  lstk (I : Slots) {A : (frame F τ)} : (I → W A) → W ((Mark.array I A))
  lmix (I : Slots) {A : (frame F τ)} : I.GLQ → W ((Mark.array I A)) → W ((Mark.array I A))

export LooseData (lstk lmix)

section
variable {W : Web (frame F τ)} [LooseData W] {A : (frame F τ)}

abbrev lpair (x y : W A) : W ((Mark.array Slots.two A)) :=
  lstk .two fun | false => x | true => y

abbrev lshear (x y : W A) : W ((Mark.array Slots.two A)) :=
  lmix .two Slots.boolShear ((Mark.lpair x y))
end

class Loose (W : Web (frame F τ)) [Lat W] extends LooseData W where
  lstk_inf (I : Slots) {A : (frame F τ)} (x y : I → W A) :
    lstk I (fun i => x i ⊓ y i) = lstk I x ⊓ lstk I y
  lstk_sup (I : Slots) {A : (frame F τ)} (x y : I → W A) :
    lstk I (fun i => x i ⊔ y i) = lstk I x ⊔ lstk I y
  lstk_shift (I : Slots) {A : (frame F τ)} (x : I → W A) (s : ℝ) :
    lstk I (fun i => shift (x i) s) = shift (lstk I x) s
  dist_lstk (I : Slots) {A : (frame F τ)} (x y : I → W A) :
    dist (lstk I x) (lstk I y) ^ 2 = (∑ i, dist (x i) (y i) ^ 2) / Fintype.card I
  lstk_const (I : Slots) {A : (frame F τ)} (x : W A) :
    lstk I (fun _ => x) = (Web.act _ (arrayZip I A) (((Web.ten _ 0 x))))
  lstk_ten (I : Slots) {A B : (frame F τ)} (x : I → W A) (y : W B) :
    (Web.act _ (arrayAssoc I A B) (((Web.ten _ (lstk I x) y)))) = lstk I (fun i => (Web.ten _ (x i) y))
  ctrl_lstk (I : Slots) {A B : (frame F τ)} (g : I → ((Frame.Gate _ A.1 B.1)))
      (h : A.2.Hom B.2) (x : I → W A) :
    (Web.act _ (((Mark.gate (F.ctrl I g) h))) (lstk I x)) = lstk I (fun i => (Web.act _ (((Mark.gate (g i) h))) (x i)))
  perm_lstk (I J : Slots) {A : (frame F τ)} (e : I ≃ J) (x : I → W A) :
    (Web.act _ (arrayPerm I J A e) (lstk I x)) = lstk J (fun j => x (e.symm j))
  fuse_lstk (I J : Slots) {A : (frame F τ)} (x : I → J → W A) :
    (Web.act _ (arrayFuse I J A) (lstk I (fun i => lstk J (x i)))) =
      lstk (I.prod J) (fun ij => x ij.1 ij.2)

  lmix_id (I : Slots) {A : (frame F τ)} (x : W ((Mark.array I A))) :
    lmix I (.refl ..) x = x
  lmix_trans (I : Slots) {A : (frame F τ)} (g h : I.GLQ) (x : W ((Mark.array I A))) :
    lmix I (g.trans h) x = lmix I h (lmix I g x)
  lmix_inf (I : Slots) {A : (frame F τ)} (g : I.GLQ) (x y : W ((Mark.array I A))) :
    lmix I g (x ⊓ y) = lmix I g x ⊓ lmix I g y
  lmix_shift (I : Slots) {A : (frame F τ)} (g : I.GLQ) (x : W ((Mark.array I A))) (s : ℝ) :
    lmix I g (shift x s) = shift (lmix I g x) s
  dist_lmix (I : Slots) {A : (frame F τ)} (g : I.GLQ) (x y : W ((Mark.array I A))) :
    dist (lmix I g x) (lmix I g y) = dist x y
  lmix_act (I : Slots) {A B : (frame F τ)} (g : I.GLQ) (e : (Frame.Gate _ A B)) (x : W ((Mark.array I A))) :
    lmix I g ((Web.act _ (arrayMap I e) x)) = (Web.act _ (arrayMap I e) (lmix I g x))
  lmix_ten (I : Slots) {A B : (frame F τ)} (g : I.GLQ) (x : W ((Mark.array I A))) (y : W B) :
    lmix I g ((Web.act _ (arrayAssoc I A B) (((Web.ten _ x y))))) =
      (Web.act _ (arrayAssoc I A B) (((Web.ten _ (lmix I g x) y))))
  lmix_const (I : Slots) {A : (frame F τ)} (g : I.GLQ) (x : W A) :
    lmix I g (lstk I (fun _ => x)) = lstk I (fun _ => x)
  lmix_only (I : Slots) {A : (frame F τ)} (g : I.GLQ) (i j : I) (hg : I.Single g i j)
      (x u : W A) (h : u ≤ x) :
    lmix I g (lstk I (I.only i x u)) = lstk I (I.only j x u)

  lshear_elim {A : (frame F τ)} (x y u v : W A) (h₁ : u ≤ x) (h₂ : u ≤ y)
      (h₃ : x ≤ v) (h₄ : y ≤ v) :
    lshear x y ⊓ ((Mark.lpair v u)) = ((Mark.lpair (x ⊓ y) u)) ∧
    lshear x y ⊔ ((Mark.lpair v u)) = ((Mark.lpair v (x ⊔ y)))

section components

omit [Copies F]

variable {A B C D : frame F τ}

@[simp] lemma box_fst (A B : (frame F τ)) : ((Frame.box _ A B)).1 = (Frame.box _ A.1 B.1) := rfl
@[simp] lemma box_snd (A B : (frame F τ)) : ((Frame.box _ A B)).2 = (Layout.append A.2 B.2) := rfl

@[simp] lemma id_fst (A : (frame F τ)) : ((frame F τ).id A).1 = F.id A.1 := rfl
@[simp] lemma id_snd (A : (frame F τ)) : ((frame F τ).id A).2 = .refl A.2 := rfl

@[simp] lemma inv_fst (g : (Frame.Gate _ A B)) : ((Frame.inv _ g)).1 = (Frame.inv _ g.1) := rfl
@[simp] lemma inv_snd (g : (Frame.Gate _ A B)) : ((Frame.inv _ g)).2 = g.2.symm := rfl

@[simp] lemma seq_fst (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) :
    ((Frame.seq _ g h)).1 = (Frame.seq _ g.1 h.1) := rfl
@[simp] lemma seq_snd (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ B C)) :
    ((Frame.seq _ g h)).2 = g.2.trans h.2 := rfl

@[simp] lemma par_fst (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ C D)) :
    ((Frame.par _ g h)).1 = (Frame.par _ g.1 h.1) := rfl
@[simp] lemma par_snd (g : (Frame.Gate _ A B)) (h : (Frame.Gate _ C D)) :
    ((Frame.par _ g h)).2 = g.2.append h.2 := rfl

@[simp] lemma swap_fst (A B : (frame F τ)) :
    ((frame F τ).swap A B).1 = F.swap A.1 B.1 := rfl
@[simp] lemma swap_snd (A B : (frame F τ)) :
    ((frame F τ).swap A B).2 = .swap A.2 B.2 := rfl

@[simp] lemma assoc_fst (A B C : (frame F τ)) :
    ((frame F τ).assoc A B C).1 = F.assoc A.1 B.1 C.1 := rfl
@[simp] lemma assoc_snd (A B C : (frame F τ)) :
    ((frame F τ).assoc A B C).2 = .assoc A.2 B.2 C.2 := rfl

@[simp] lemma unitor_fst (A : (frame F τ)) :
    ((frame F τ).unitor A).1 = F.unitor A.1 := rfl
@[simp] lemma unitor_snd (A : (frame F τ)) :
    ((frame F τ).unitor A).2 = .right A.2 := rfl

lemma ext_empty_layout (g h : (Frame.Gate _ A B)) [IsEmpty B.2.idx] (e : g.1 = h.1) : g = h :=
  Prod.ext e (Layout.Hom.ext _ _ fun i => isEmptyElim (g.2.e i))

end components

section

omit [Copies F]

abbrev includeBase (F : Frame) (τ : Type) : Recode F (frame F τ) where
  obj A := (A, empty)
  map g := (g, .refl _)
  zip _ _ := (F.id _, .left _)
  start := (frame F τ).id _
  map_id _ := rfl
  map_seq _ _ := rfl
  zip_par g h := by apply ext_empty_layout; simp
  zip_swap _ _ := by apply ext_empty_layout; simp
  zip_assoc _ _ _ := by apply ext_empty_layout; simp
  zip_unitor _ := by apply ext_empty_layout; simp

abbrev base (W : Web (frame F τ)) : Web F := W.pull (includeBase F τ)

end

lemma act_lstk {A B : (frame F τ)} {W : Web (frame F τ)} [Lat W] [Loose W] (I : Slots)
    (g : (Frame.Gate _ A B)) (x : I → W A) :
    (Web.act _ (arrayMap I g) (lstk I x)) = lstk I (fun i => (Web.act _ g (x i))) := by
  have h : F.ctrl I (fun _ => g.1) = (Frame.par _ (F.id _) g.1) := by
    apply F.faithful
    intro ω; rw [F.forall_pack]
    intro i a; obtain ⟨j,rfl⟩ := (F.write I ω).surjective i
    simp only [Copies.eval_ctrl, Frame.eval_par, Frame.eval_id]
  have e := Loose.ctrl_lstk (A := A) (B := B) I (fun _ => g.1) g.2 x
  rw [h] at e
  exact e

private lemma zip_assoc_array (I : Slots) (A B : F) :
    let r := includeBase F τ
    ((Frame.seq _ (r.zip ((Frame.box _ (F.copy I) A)) B) (r.map (F.assoc (F.copy I) A B)))) =
      (Frame.seq _ (arrayAssoc I (r A) (r B)) (arrayMap I (r.zip A B))) := by
  intro r
  let : IsEmpty (r ((Frame.box _ (F.copy I) (Frame.box _ A B)))).2.idx := inferInstanceAs (IsEmpty Empty)
  apply ext_empty_layout
  change ((Frame.seq _ (F.id _) (F.assoc ..))) = ((Frame.seq _ (F.assoc _ _ _) (Frame.par _ (F.id _) (F.id _))))
  simp

open Loose Web

instance baseBlocks (W : Web (frame F τ)) [Lat W] [Loose W] : Blocks (base W) where
  stack I {A} := lstk I (A := includeBase F τ A) (W := W)
  mix I {A} := lmix I (A := includeBase F τ A) (W := W)
  stack_inf I {A} := lstk_inf (A := includeBase F τ A) (W := W) I
  stack_sup I {A} := lstk_sup (A := includeBase F τ A) (W := W) I
  stack_shift I {A} := lstk_shift (A := includeBase F τ A) (W := W) I
  dist_stack I {A} := dist_lstk (A := includeBase F τ A) (W := W) I
  stack_const I {A} := lstk_const (A := includeBase F τ A) (W := W) I
  stack_ten I {A B} x y := by
    let r := includeBase F τ
    change (Web.act _ (r.map (F.assoc (F.copy I) A B)) (Web.act _ (r.zip ((Frame.box _ (F.copy I) A)) B)
      ((W.ten (lstk I (A := r A) (W := W) x) (show W (r B) from y))))) = _
    rw [← W.act_seq, zip_assoc_array, W.act_seq, lstk_ten, act_lstk]

  ctrl_stack I {A B} g :=
    ctrl_lstk (A := includeBase F τ A) (B := includeBase F τ B) (W := W) I g (.refl _)
  perm_stack I J {A} := perm_lstk (A := includeBase F τ A) (W := W) I J
  fuse_stack I J {A} := fuse_lstk (A := includeBase F τ A) (W := W) I J
  mix_id I {A} := lmix_id (A := includeBase F τ A) (W := W) I
  mix_trans I {A} := lmix_trans (A := includeBase F τ A) (W := W) I
  mix_inf I {A} := lmix_inf (A := includeBase F τ A) (W := W) I
  mix_shift I {A} := lmix_shift (A := includeBase F τ A) (W := W) I
  dist_mix I {A} := dist_lmix (A := includeBase F τ A) (W := W) I
  mix_const I {A} := lmix_const (A := includeBase F τ A) (W := W) I
  mix_only I {A} := lmix_only (A := includeBase F τ A) (W := W) I
  mix_act I {A B} g e :=
    lmix_act (W := W) I g ((includeBase F τ).map e)
  mix_ten I {A B} g x y := by
    let r := includeBase F τ
    let f := r.map (F.assoc (F.copy I) A B)
    let z := r.zip ((Frame.box _ (F.copy I) A)) B
    change W ((Mark.array I (r A))) at x
    change W (r B) at y
    change lmix I (A := r ((Frame.box _ A B))) g ((Web.act _ f (Web.act _ z (((Web.ten _ x y)))))) =
      (Web.act _ f (Web.act _ z (((Web.ten _ (lmix I g x) y)))))
    rw [← W.act_seq, ← W.act_seq, zip_assoc_array, W.act_seq, W.act_seq,
      lmix_act, lmix_ten]
  shear_elim {A} := lshear_elim (A := includeBase F τ A) (W := W)

end Conjectures.Bsd.BookModel.Mark

end
end
end FromC02Mark

/- C02.Window.Cell -/
noncomputable section FromC02WindowCell

section
noncomputable section

namespace Conjectures.Bsd.BookModel.C02

open Conjectures.Bsd.SeedC03.HeckeWeil.G

namespace SlotsLA

variable {ι κ : Type*} (V : Type*) [AddCommGroup V] [Module ℚ V]

open scoped Classical in

def expand [Fintype ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ)) : (ι → V) →ₗ[ℚ] (κ → V) where
  toFun x j := ∑ i, (f (Pi.single i 1) j) • x i
  map_add' := by intro x y; ext; simp [Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext j
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ c _

lemma expand_apply [Fintype ι] [d : DecidableEq ι] (f : (ι → ℚ) →ₗ[ℚ] (κ → ℚ))
    (x : ι → V) (j : κ) :
    expand V f x j = ∑ i, (f (Pi.single i 1) j) • x i := by
  cases Subsingleton.elim d (Classical.typeDecidableEq ι)
  rfl

def relabel (e : ι ≃ κ) : (ι → V) ≃ₗ[ℚ] (κ → V) :=
  LinearEquiv.piCongrLeft' ℚ (fun _ => V) e

@[simp]
lemma relabel_apply (e : ι ≃ κ) (x : ι → V) (j : κ) :
    relabel V e x j = x (e.symm j) := rfl

def striped (x : ι → Submodule ℚ (κ → V)) : Submodule ℚ (ι × κ → V) :=
  { add_mem' ha hb i := (x i).add_mem (ha i) (hb i)
    carrier := {a | ∀ i, (fun j => a (i,j)) ∈ x i}
    zero_mem' i := (x i).zero_mem
    smul_mem' c _ ha i := (x i).smul_mem c (ha i) }
@[simp]
lemma mem_striped (x : ι → Submodule ℚ (κ → V)) (a : ι × κ → V) :
    a ∈ striped V x ↔ ∀ i, (fun j => a (i,j)) ∈ x i := Iff.rfl

end SlotsLA

structure Cell (Pt : Slots → Type*) where
  stack (K I : Slots) : (K → Pt I) → Pt (K.prod I)
  perm (I J : Slots) : (I ≃ J) → Pt I → Pt J
  mix (I : Slots) : I.GLQ → Pt I → Pt I

namespace Cell

variable {Pt : Slots → Type*} (c : Cell Pt) [∀ I, Lattice (Pt I)]
  (lo hi : ∀ I, Pt I)

structure Cover (V : Type*) [AddCommGroup V] [Module ℚ V] where
  rel {I} : Pt I → Submodule ℚ (I → V) → Prop
  total {I} (x : Pt I) : lo I ≤ x → x ≤ hi I → ∃ B, rel x B
  uniq {I} {x y : Pt I} {B} : rel x B → rel y B → x = y
  bot (I) : rel (lo I) ⊥
  top (I) : rel (hi I) ⊤
  inf {I} {x y : Pt I} {B D} : rel x B → rel y D → rel (x ⊓ y) (B ⊓ D)
  sup {I} {x y : Pt I} {B D} : rel x B → rel y D → rel (x ⊔ y) (B ⊔ D)
  stack (K I : Slots) {x : K → Pt I} {B} : (∀ i, rel (x i) (B i)) →
    rel (c.stack K I x) (SlotsLA.striped V B)
  perm (I J : Slots) (e : I ≃ J) {x B} : rel x B →
    rel (c.perm I J e x) (B.map (SlotsLA.relabel V e).toLinearMap)
  mix (I : Slots) (g : I.GLQ) {x B} : rel x B →
    rel (c.mix I g x) (B.map (SlotsLA.expand V g.toLinearMap))

def Win : Prop :=
  ∃ (V : Type 1) (_ : AddCommGroup V) (_ : Module ℚ V),
    Nonempty (c.Cover lo hi V)

theorem win_of_cover (V : Type 1) [AddCommGroup V] [Module ℚ V]
    (d : c.Cover lo hi V) : c.Win lo hi :=
  ⟨V, _, _, ⟨d⟩⟩

namespace Cover

variable {c lo hi}
  {V : Type*} [AddCommGroup V] [Module ℚ V]
  (d : c.Cover lo hi V)

theorem le {I} {x y : Pt I} {B D} (hx : d.rel x B) (hy : d.rel y D)
    (h : B ≤ D) : x ≤ y := by
  have := d.inf hx hy
  rw [inf_eq_left.mpr h] at this
  exact inf_eq_left.mp (d.uniq this hx)

theorem bounds {I} {x : Pt I} {B} (hx : d.rel x B) : lo I ≤ x ∧ x ≤ hi I :=
  ⟨d.le (d.bot _) hx bot_le, d.le hx (d.top _) le_top⟩

end Cover
end Cell
end Conjectures.Bsd.BookModel.C02

end
end
end FromC02WindowCell

/- C02.ExtendGL -/
noncomputable section FromC02ExtendGL

section
noncomputable section
namespace Conjectures.Bsd.SeedC03.HeckeWeil.G

def extendGL (I J : Slots) (g : I.GLQ) : (I.prod J).GLQ where
  toFun x ij := g (fun i => x (i,ij.2)) ij.1
  map_add' x y := by
    funext ⟨i,j⟩
    exact congrFun (map_add g (fun i => x (i,j)) (fun i => y (i,j))) i
  map_smul' c x := by
    funext ⟨i,j⟩
    exact congrFun (map_smul g c (fun i => x (i,j))) i
  invFun y ij := g.symm (fun i => y (i,ij.2)) ij.1
  left_inv x := by
    funext ⟨i,j⟩
    exact congrFun (g.symm_apply_apply (fun i => x (i,j))) i
  right_inv y := by
    funext ⟨i,j⟩
    exact congrFun (g.apply_symm_apply (fun i => y (i,j))) i

theorem extendGL_apply (I J : Slots) (g : I.GLQ) (x) (i : I) (j : J) :
    extendGL I J g x (i,j) = g (fun i => x (i,j)) i := rfl

end Conjectures.Bsd.SeedC03.HeckeWeil.G

end
end
end FromC02ExtendGL

/- C02.MarkWindow -/
noncomputable section FromC02MarkWindow

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Mark
open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR

variable {F : Frame} {τ : Type} [Copies F]

abbrev looseCell (W : Web (frame F τ)) [LooseData W] (A : (frame F τ)) :
    C02.Cell (fun I => W ((Mark.array I A))) where
  stack K I x := (Web.act _ (arrayFuse K I A) (lstk K x))
  perm I J e x := (Web.act _ (arrayPerm I J A e) x)
  mix I g x := lmix I g x

def LooseWindow (W : Web (frame F τ)) [Lat W] [LooseData W] : Prop :=
  ∀ (A : (frame F τ)) (x y : W A), x ≤ y →
    (looseCell W A).Win (fun I => lstk I (fun _ => x)) (fun I => lstk I (fun _ => y))

def FuseMix (W : Web (frame F τ)) [LooseData W] : Prop :=
  ∀ (I J : Slots) (A : (frame F τ)) (g : I.GLQ) (x : W ((Mark.array I (Mark.array J A)))),
    (Web.act _ (arrayFuse I J A) (lmix I g x)) =
      lmix (I.prod J) (extendGL I J g) ((Web.act _ (arrayFuse I J A) x))

end Conjectures.Bsd.BookModel.Mark

end
end
end FromC02MarkWindow
