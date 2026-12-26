import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Table
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildTorsion

namespace PRank
noncomputable section
open Conjectures.CenterManuscripts
open WeierstrassCurve hiding IsIntegral
open scoped Classical

open Geo Adic Filter NumberField
open WeierstrassCurve.Projective
open scoped WeierstrassCurve.Projective
namespace Witness
open FieldSysCommon Computable Build
namespace Code
variable {X : Type} [Primcodable X]

variable {K : Type} [Field K] [NumberField K] {E : WeierstrassCurve K}
variable {H : IntermediateField K (L K)} [NumberField H] {β : H}
variable {s : Input} {q m : ℕ} {gs : List A} {ps : List PtCode}

def Key (β : H) (x : A) (σ : GalH K H) := val β x = σ β
def Dec (β : H) (x : PtCode) (P : Pts E H) := decodePt (val β) x = coords P
def TDec (β : H) (x : PtCode) (t : Tors E H q) := Dec β x t.val

structure Setup (β : H) (E : WeierstrassCurve K) (q : ℕ) (s : Input)
    (gs : List A) (ps : List PtCode) : Prop where
  pres : valid β s.1
  curve_eq : curve (val β) s = E.toAffine.baseChange H
  keys : total gs (Key β)
  pts : total ps (TDec (E:=E) (q:=q) β)

lemma val_map {F D : Type} [Field F] [NumberField F] [Field D] [NumberField D]
    (ι : F →+* D) (x : F) (u : A) : ι (val x u) = val (ι x) u :=
  (Polynomial.aeval_algHom_apply ι.toRatAlgHom x (pol u)).symm

lemma transform {x : A} {σ : GalH K H} (h : Key β x σ) (u : A) :
    val β (subA x u) = σ (val β u) := by
  rw [val_subA,show val β x = σ β from h]
  exact (val_map σ.toAlgHom.toRingHom β u).symm

lemma key_unique {x : A} {σ τ : GalH K H} {l : A} (h : valid β l)
    (hs : Key β x σ) (ht : Key β x τ) : σ=τ := by
  have e : σ β = τ β := Eq.trans (Eq.symm hs) ht
  apply AlgEquiv.ext;intro a
  obtain ⟨u,rfl⟩ := (show Function.Surjective (val β) from FieldRect.val_onto β h.2) a
  change σ.toAlgHom.toRingHom (val β u) = τ.toAlgHom.toRingHom (val β u)
  rw [val_map,val_map];exact congrArg (fun z => val z u) e

def indexOf (l : A) (g : List A) (u : A) :=
  g.foldr (fun x n => bif eqA l x u then 0 else n+1) 0
lemma indexC {l u : X → A} {g : X → List A} (hl : Computable l)
    (hg : Computable g) (hu : Computable u) :
    Computable fun x => indexOf (l x) (g x) (u x) :=
  foldC hg (const 0) (Computable.cond
    (eqAC.comp ((hl.comp fst).pair ((fst.comp snd).pair (hu.comp fst))))
    (const 0) (Primrec.succ.to_comp.comp (snd.comp snd))).to₂

lemma index_spec {u : A} {σ : GalH K H} (h : Setup β E q s gs ps) (hu : Key β u σ) :
    ∃ i : Fin gs.length, indexOf s.1 gs u = i.val ∧ Key β (gs.get i) σ := by
  obtain ⟨x,hx,he⟩ := h.keys.2 σ
  have hf (g : List A) (hm : ∃ x ∈ g, Key β x σ) :
      ∃ i : Fin g.length, indexOf s.1 g u = i.val ∧ Key β (g.get i) σ := by
    induction g with
    | nil => simp at hm
    | cons a g ih =>
      by_cases ha : Key β a σ
      · have heq := (eqA_iff β h.pres.1 a u).mpr (Eq.trans ha (Eq.symm hu))
        exact ⟨⟨0,by simp⟩,by simp [indexOf,heq],ha⟩
      obtain ⟨x,hx,hk⟩ := hm
      have hne : eqA s.1 a u = false := Bool.eq_false_iff.mpr fun heq =>
        ha (((eqA_iff β h.pres.1 a u).mp heq).trans hu)
      obtain ⟨i,hi,hii⟩ := ih ⟨x,(List.mem_cons.mp hx).resolve_left
        (fun he' => ha (he' ▸ hk)),hk⟩
      exact ⟨i.succ,by simp [indexOf,hne] at hi ⊢;exact hi,hii⟩
  exact hf gs ⟨x,hx,he⟩

abbrev Word := List PtCode
def fetch (s : Input) (gs : List A) (w : Word) (x : A) := atI w (indexOf s.1 gs x)
def read (β : H) (s : Input) (gs : List A) (w : Word) (c : Cand E H q) :=
  ∀ x σ, Key β x σ → TDec β (fetch s gs w x) (c σ)

lemma words (h : Setup β E q s gs ps) :
    total (arrays ps gs.length) (read (E:=E) (q:=q) β s gs) := by
  choose σ hσ using fun i => h.keys.1 (gs.get i) (gs.get_mem i)
  constructor
  · intro w hw
    obtain ⟨f,hf⟩ := (h.pts.arrays _).1 w hw
    have hh (τ) : ∃ t : Tors E H q, ∀ x, Key β x τ → TDec β (fetch s gs w x) t := by
      obtain ⟨y,_,hy⟩ := h.keys.2 τ
      obtain ⟨i,hi,_⟩ := index_spec h hy
      refine ⟨f i,fun x hx => ?_⟩
      have he : indexOf s.1 gs x = indexOf s.1 gs y := by
        have ee : ∀ z, eqA s.1 z x = eqA s.1 z y := by
          intro z;apply Bool.eq_iff_iff.mpr
          rw [eqA_iff β h.pres.1,eqA_iff β h.pres.1,show val β x = val β y from
            Eq.trans hx (Eq.symm hy)]
        unfold indexOf;simp only [ee]
      rw [fetch,he,hi];exact hf i
    choose c hc using hh
    exact ⟨c,fun x τ hx => hc τ x hx⟩
  intro c
  choose w hw he using fun i => h.pts.2 (c (σ i))
  refine ⟨_,make_array hw,fun x τ hx => ?_⟩
  obtain ⟨i,hi,hτ⟩ := index_spec h hx
  rw [fetch,hi,array_of,← key_unique h.pres (hσ i) hτ]
  exact he i
end Code
end Witness
end
end PRank
