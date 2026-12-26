import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCodePos
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.RealCodeNeg

noncomputable section
open WeierstrassCurve NumberField PRank PRank.Witness
open scoped Classical
namespace RealSel

open Conjectures.CenterManuscripts FieldSysCommon Computable PRank.Build

variable {X : Type} [Primcodable X]

open PRank.Witness.Code

def yes (T : Ops) (s : Input) (gs : List A) (ps : List PtCode)
    (w : Word) (ys : List (List A)) :=
  gs.all fun x => ys.any fun z => quick T s gs ps w x || checkNeg s.1 x z

def no (T : Ops) (s : Input) (gs : List A) (ps : List PtCode)
    (w : Word) (t : PosData) :=
  gs.any fun x => !quick T s gs ps w x && checkPos T s.1 x t

section
variable (T : Ops) {s : X → Input} {gs : X → List A} {ps : X → List PtCode}
  {w : X → Word}

theorem yesC {ys : X → List (List A)} (hs : Computable s) (hg : Computable gs)
    (hp : Computable ps) (hw : Computable w) (hy : Computable ys) :
    Computable (fun a => yes T (s a) (gs a) (ps a) (w a) (ys a)) := by
  unfold yes
  apply allC hg
  unfold Computable₂
  dsimp only
  apply anyC (hy.comp fst)
  unfold Computable₂
  dsimp only
  have f := fst.comp (fst (α:=X × A) (β:=List A))
  have x := snd.comp (fst (α:=X × A) (β:=List A))
  exact Primrec.or.to_comp.comp
    (quickC T (hs.comp f) (hg.comp f) (hp.comp f) (hw.comp f) x)
    (checkNegC (fst.comp (hs.comp f)) x snd)

theorem noC {t : X → PosData} (hs : Computable s) (hg : Computable gs)
    (hp : Computable ps) (hw : Computable w) (ht : Computable t) :
    Computable (fun a => no T (s a) (gs a) (ps a) (w a) (t a)) := by
  unfold no
  apply anyC hg
  unfold Computable₂
  dsimp only
  exact Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp (quickC T (hs.comp fst) (hg.comp fst)
      (hp.comp fst) (hw.comp fst) snd))
    (checkPosC T (fst.comp (hs.comp fst)) snd (ht.comp fst))
end

abbrev Data := List (List A) × PosData

def verify (T : Ops) (a : Args) (z : Data) : Bool :=
  bif a.2.2.2.2.2 then yes T a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 z.1
  else no T a.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 z.2

lemma verifyC (T : Ops) : Computable₂ (verify T) := by
  have a := fst (α:=Args) (β:=Data)
  have b := snd.comp (snd.comp a)
  have p := snd.comp b
  have w := snd.comp p
  have y := yesC T (fst.comp a) (fst.comp b) (fst.comp p) (fst.comp w)
    (fst.comp snd)
  have n := noC T (fst.comp a) (fst.comp b) (fst.comp p) (fst.comp w)
    (snd.comp snd)
  exact (Computable.cond (snd.comp w) y n).to₂

private theorem pool {A B : Type} [Inhabited B] (xs : List A) (f : A → B → Bool) :
    (∃ ys : List B, (xs.all fun x => ys.any (f x)) = true) ↔
      ∀ x ∈ xs, ∃ y, f x y = true := by
  simp only [List.all_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨ys,h⟩ x hx
    obtain ⟨y,_,hy⟩ := h x hx
    exact ⟨y,hy⟩
  intro h
  let g := fun x => if hx : x ∈ xs then (h x hx).choose else default
  refine ⟨xs.map g, fun x hx => ⟨g x,List.mem_map_of_mem hx,?_⟩⟩
  simp only [g,dif_pos hx]
  exact (h x hx).choose_spec

variable {K : Type} [Field K] [NumberField K] {H M : IntermediateField K (L K)}
  [NumberField H] [NumberField M] [Normal K H] {m : ℕ}
  {E : WeierstrassCurve K} [E.IsElliptic]

variable {β : H} {s : Input} {gs : List A} {ps : List PtCode}
  {w : Word} {c : Cand E H (4*m)}

lemma yes_iff (T : Ops) (h : Setup β E (4*m) s gs ps) (hw : read β s gs w c) :
    (∃ ys, yes T s gs ps w ys = true) ↔ Test E c := by
  unfold yes Test
  rw [pool]
  have gate (x : A) (σ : GalH K H) (hx : Key β x σ) :
      (∃ y, (quick T s gs ps w x || checkNeg s.1 x y) = true) ↔
      σ*σ ≠ 1 ∨ Neg σ ∨ ∃ t : Tors E H (4*m),
          Action E σ t.val - t.val = (c σ).val := by
    simp only [Bool.or_eq_true,exists_or,exists_const,quick_iff T h hw hx,
      checkNeg_iff h.pres hx]
    tauto
  constructor
  · intro he σ
    obtain ⟨x,hg,hx⟩ := h.keys.2 σ
    exact (gate x σ hx).mp (he x hg)
  · intro he x hg
    obtain ⟨σ,hx⟩ := h.keys.1 x hg
    exact (gate x σ hx).mpr (he σ)

lemma no_iff (T : Ops) (d : SplitData E (4*m) M H)
    (h : Setup β E (4*m) s gs ps) (hw : read β s gs w c) :
    (∃ t, no T s gs ps w t = true) ↔ ¬ Test E c := by
  have gate (x : A) (σ : GalH K H) (hx : Key β x σ) :
      (∃ t, (!quick T s gs ps w x && checkPos T s.1 x t) = true) ↔
      ¬ (σ*σ ≠ 1 ∨ Neg σ ∨ ∃ t : Tors E H (4*m),
          Action E σ t.val - t.val = (c σ).val) := by
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
      quick_iff T h hw hx,exists_and_left,checkPos_iff T h.pres hx]
    by_cases he : σ * σ = 1
    · rw [← test_signs d σ he]
      tauto
    · tauto
  unfold no Test
  simp only [List.any_eq_true,not_forall]
  constructor
  · rintro ⟨t,x,hg,he⟩
    obtain ⟨σ,hx⟩ := h.keys.1 x hg
    exact ⟨σ,(gate _ _ hx).mp ⟨t,he⟩⟩
  · rintro ⟨σ,he⟩
    obtain ⟨x,hg,hx⟩ := h.keys.2 σ
    obtain ⟨t,ht⟩ := (gate _ _ hx).mpr he
    exact ⟨t,x,hg,ht⟩

theorem code_done : CodeSpec := by
  obtain ⟨T⟩ := ops
  refine ⟨_,existsRE (verifyC T),?_⟩
  intro K _ _ H M _ _ _ m E _ β s gs ps w c d h hw b
  cases b with
  | false =>
    change (∃ z : Data, no T s gs ps w z.2 = true) ↔ (false = true ↔ Test E c)
    simp only [Bool.false_eq_true,false_iff,← no_iff T d h hw]
    exact ⟨fun ⟨z,hz⟩ => ⟨z.2,hz⟩,fun ⟨z,hz⟩ => ⟨([],z),hz⟩⟩
  | true =>
    change (∃ z : Data, yes T s gs ps w z.1 = true) ↔ (true = true ↔ Test E c)
    simp only [true_iff,← yes_iff T h hw]
    exact ⟨fun ⟨z,hz⟩ => ⟨z.1,hz⟩,fun ⟨z,hz⟩ => ⟨(z,default),hz⟩⟩

end RealSel
end
