import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.CountSpec

namespace SelOrder.Count
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField IsDedekindDomain
open WeierstrassCurve hiding IsIntegral
open IntegralOrbit (Place)
open FieldSysCommon Computable PRank.Build

open Code
variable {U Y X : Type}

private def tally (f : U → U → Bool) (l : List U) : ℕ × List U :=
  l.foldr (fun a t => (bif t.2.any (f a) then t.1 else t.1+1, a::t.2)) (0,[])

def classes (f : U → U → Bool) (l : List U) : ℕ := (tally f l).1

private lemma tally_snd (f : U → U → Bool) (l : List U) : (tally f l).2 = l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

private lemma classes_cons (f : U → U → Bool) (a : U) (l : List U) :
    classes f (a :: l) = bif l.any (f a) then classes f l else classes f l + 1 := by
  change (bif (tally f l).2.any (f a) then _ else _) = _
  rw [tally_snd];rfl

private lemma counted {f : U → U → Bool} {l : List U} {R : U → Y → Prop}
    (ht : ∀ a ∈ l, ∃ x, R a x)
    (he : ∀ a ∈ l, ∀ b ∈ l, ∀ x y, R a x → R b y → (f a b = true ↔ x = y)) :
    ∃ s : Finset Y, classes f l = s.card ∧ ∀ y, y ∈ s ↔ ∃ a ∈ l, R a y := by
  induction l with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons a l ih =>
    have hin (b : U) (hb : b ∈ l) := List.mem_cons_of_mem a hb
    obtain ⟨x,hx⟩ := ht a (List.mem_cons_self ..)
    obtain ⟨s,hc,hs⟩ := ih (fun b hb => ht b (hin b hb))
      (fun b hb c hc => he b (hin b hb) c (hin c hc))
    have eq := fun b => he a (List.mem_cons_self ..) b
    have e : l.any (f a) = true ↔ x ∈ s := by
      rw [List.any_eq_true,hs]
      constructor
      · rintro ⟨b,hb,h⟩
        obtain ⟨y,hy⟩ := ht b (hin b hb)
        exact ⟨b,hb,(eq b (hin b hb) x y hx hy |>.mp h).symm ▸ hy⟩
      rintro ⟨b,hb,h⟩
      exact ⟨b,hb,(eq b (hin b hb) _ _ hx h).mpr rfl⟩
    refine ⟨insert x s,?_,fun y => ?_⟩
    · rw [classes_cons,hc]
      by_cases h : x ∈ s
      · rw [e.mpr h,Finset.insert_eq_of_mem h];rfl
      rw [Bool.eq_false_iff.mpr (mt e.mp h),Finset.card_insert_of_notMem h];rfl
    have hy : R a y ↔ y = x := by
      refine ⟨fun t => ?_,fun h => h.symm ▸ hx⟩
      exact (eq a (List.mem_cons_self ..) _ _ t hx).mp
        ((eq a (List.mem_cons_self ..) _ _ hx hx).mpr rfl)
    rw [Finset.mem_insert,hs,← hy]
    constructor
    · rintro (h|⟨b,hb,h⟩)
      · exact ⟨a,List.mem_cons_self ..,h⟩
      exact ⟨b,hin b hb,h⟩
    rintro ⟨b,hb,h⟩
    rcases List.mem_cons.mp hb with rfl|hb
    · exact .inl h
    exact .inr ⟨b,hb,h⟩

lemma classes_card {f : U → U → Bool} {l : List U} {R : U → Y → Prop}
    (ht : total l R)
    (he : ∀ a ∈ l, ∀ b ∈ l, ∀ x y, R a x → R b y → (f a b = true ↔ x = y)) :
    classes f l = Nat.card Y := by
  obtain ⟨s,hc,hs⟩ := counted ht.1 he
  have hm (y) := (hs y).mpr (ht.2 y)
  let : Fintype Y := ⟨s,hm⟩
  rw [Nat.card_eq_fintype_card,hc,Finset.eq_univ_iff_forall.mpr hm]
  exact Finset.card_univ

lemma classesC [Primcodable X] [Primcodable U] [Inhabited U] {l : X → List U}
    {f : X → U → U → Bool} (hl : Computable l)
    (hf : ∀ {Z : Type} [Primcodable Z] {x : Z → X} {a b : Z → U},
      Computable x → Computable a → Computable b →
        Computable fun z => f (x z) (a z) (b z)) :
    Computable fun x => classes (f x) (l x) := by
  have h : Computable fun x : X × U × ℕ × List U => x.2.2.2.any (f x.1 x.2.1) :=
    anyC (snd.comp (snd.comp snd))
      (hf (fst.comp fst) (fst.comp (snd.comp fst)) snd).to₂
  have n := fst.comp (snd.comp (snd (α:=X) (β:=U × ℕ × List U)))
  exact fst.comp (foldC hl (const ((0:ℕ),([] : List U)))
    ((Computable.cond h n (Primrec.succ.to_comp.comp n)).pair
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂)

end
end SelOrder.Count
