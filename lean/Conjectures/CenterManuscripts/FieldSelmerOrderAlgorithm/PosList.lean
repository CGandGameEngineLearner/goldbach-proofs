import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.PosEntry

namespace SelOrder.Pos
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness PRank.Build NumberField IntegralOrbit
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
  {M H : IntermediateField K (L K)} [NumberField M] [NumberField H] [Normal K H]
  {m q D : ℕ} {β : H}

variable {J : IntermediateField K (L K)} [NumberField J]
  {a : K} {x : Input} {t j : Cert} {w : Code.Word} {u : A} {δ : J}
  {i : H →ₐ[K] J} {c : Cand E H q} {T : Ops}
variable {X : Type} [Primcodable X]

open DoubleCoset (minus minusC)

def tagSum (ps : List Entry) := ps.foldr (fun p z => addA p.1 z) []

lemma tagSumC : Computable tagSum := by
  have h : Computable (fun v : List Entry × Entry × A => addA v.2.1.1 v.2.2) :=
    addAC.comp (fst.comp (fst.comp snd)) (snd.comp snd)
  exact foldC Computable.id (const []) h.to₂

lemma sum_eq (δ : J) (ps : List Entry) :
    val δ (minus (tagSum ps) [1]) = (ps.map (fun p => val δ p.1)).sum - 1 := by
  have he : val δ (tagSum ps) = (ps.map (fun p => val δ p.1)).sum := by
    induction ps with
    | nil => exact val_nil δ
    | cons p ps ih =>
      change val δ (addA p.1 (tagSum ps)) = _
      rw [val_addA,ih];rfl
  rw [val_minus,he,val_single];simp

def listCheck (T : Ops) (x : Input) (t : Cert) (w : Code.Word) (j : Cert) (u : A)
    (D : ℕ) (ps : List Entry) : Bool :=
  intDiv T j.h D (minus (tagSum ps) [1]) && ps.all (entryCheck T x t w j u D)

lemma listCheckC (T : Ops) {x : X → Input} {t j : X → Cert} {w : X → Code.Word}
    {u : X → A} {d : X → ℕ} {ps : X → List Entry}
    (hx : Computable x) (ht : Computable t) (hw : Computable w) (hj : Computable j)
    (hu : Computable u) (hd : Computable d) (hp : Computable ps) :
    Computable fun a => listCheck T (x a) (t a) (w a) (j a) (u a) (d a) (ps a) :=
  Primrec.and.to_comp.comp (intDivC T (fst.comp hj) hd
    (minusC.comp (tagSumC.comp hp) (const [1]))) (allC hp
      (entryCheckC T (hx.comp fst) (ht.comp fst) (hw.comp fst) (hj.comp fst)
        (hu.comp fst) (hd.comp fst) snd).to₂)

lemma pack_entries (hd : valid δ j.h) (l : List (J × Pts E J))
    (hl : ∀ p ∈ l, Honest β c D i p) : ∃ ps : List Entry,
      (ps.map (fun p => val δ p.1)) = l.map Prod.fst ∧
      ∀ p ∈ ps, ∃ P : Pts E J, Code.Dec δ p.2 P ∧ Honest β c D i (val δ p.1,P) := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons z l ih =>
    obtain ⟨ps,hps,hp⟩ := ih fun _ hy => hl _ (List.mem_cons_of_mem _ hy)
    obtain ⟨a,ha⟩ := (show Function.Surjective (val δ) from FieldRect.val_onto δ hd.2) z.1
    obtain ⟨p,hp'⟩ := encode_dec hd z.2
    refine ⟨(a,p)::ps,by simp only [List.map_cons,ha,hps],fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨z.2,hp',by simpa only [ha] using hl z List.mem_cons_self⟩
    exact hp r hr

lemma unpack_entries (ps : List Entry)
    (hp : ∀ p ∈ ps, ∃ P : Pts E J, Code.Dec δ p.2 P ∧ Honest β c D i (val δ p.1,P)) :
    ∃ l : List (J × Pts E J), (ps.map (fun p => val δ p.1)) = l.map Prod.fst ∧
      ∀ p ∈ l, Honest β c D i p := by
  induction ps with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons p ps ih =>
    obtain ⟨l,hl,h⟩ := ih fun _ hy => hp _ (List.mem_cons_of_mem _ hy)
    obtain ⟨P,_,hP⟩ := hp _ List.mem_cons_self
    refine ⟨(val δ p.1,P)::l,by simp only [List.map_cons,hl],fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hP
    exact h z hz

lemma listCheck_iff [E.IsElliptic] (T : Ops) (ht : baseSetup β E q x t)
    (hj : extSetup δ E x j) (hw : Code.read β (tr x t) (Code.autos t) w c)
    (hi : val δ u = i β) (D : ℕ) :
    (∃ ps, listCheck T x t w j u D ps = true) ↔ ∃ l, Places.Tagged E β c D i l := by
  have hd : valid δ j.h := hj.pres
  simp only [listCheck,Bool.and_eq_true,intDiv_iff T hd,sum_eq,List.all_eq_true,
    entryCheck_iff T ht hj hw hi]
  constructor
  · rintro ⟨ps,hz,hp⟩
    obtain ⟨l,hl,h⟩ := unpack_entries ps hp
    rw [hl] at hz
    exact ⟨l,hz,h⟩
  · rintro ⟨l,hz,h⟩
    obtain ⟨ps,hl,hp⟩ := pack_entries hd l h
    rw [← hl] at hz
    exact ⟨ps,hz,hp⟩

end
end SelOrder.Pos
