import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Integer
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Exceptions

namespace SFB
noncomputable section

namespace PR
open Primrec
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
variable {x y : α → ℕ} {f g : α → ℤ}

lemma atFin {n : ℕ} {p : α → Fin n → β} (hp : Primrec p) (i : Fin n) :
    Primrec fun a => p a i := fin_app.comp hp (const i)
lemma build {n : ℕ} {p : α → Fin n → β} (h : ∀ i, Primrec fun a => p a i) : Primrec p :=
  fin_curry.mpr (((fin_curry₁ (f:=fun i a => p a i)).mpr h).swap)
lemma iffP {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) :
    PrimrecPred fun a => p a ↔ q a :=
  ((hp.and hq).or (hp.not.and hq.not)).of_eq fun _ => by tauto
lemma anyL {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecPred (fun r : α × β => p r.1 r.2)) : PrimrecPred fun a => ∃ i ∈ l a, p a i := by
  have hh : PrimrecRel (fun i a => p a i) := hp.primrecRel.swap
  exact hh.exists_mem_list.comp hl Primrec.id
lemma allL {l : α → List β} {p : α → β → Prop} (hl : Primrec l)
    (hp : PrimrecPred (fun r : α × β => p r.1 r.2)) : PrimrecPred fun a => ∀ i ∈ l a, p a i := by
  have hh : PrimrecRel (fun i a => p a i) := hp.primrecRel.swap
  exact hh.forall_mem_list.comp hl Primrec.id

def next (l : List Word) : List Word :=
  [] :: (l.map (0 :: ·) ++ l.map (1 :: ·) ++ l.map (2 :: ·))
def words (n : ℕ) := Nat.rec (motive:=fun _ => List Word) [[]] (fun _ => next) n
lemma words_iff (w : Word) (n : ℕ) : w ∈ words n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    change w ∈ next (words n) ↔ _
    cases w with
    | nil => simp [next]
    | cons i w =>
      fin_cases i <;> simp [next,ih]

lemma list_words : Primrec words := by
  refine nat_rec₁ (f:=fun _ l => next l) [[]] ?_
  have hh (i : I) : Primrec fun p : ℕ × List Word => p.2.map (i :: ·) :=
    list_map (g:=fun _ w => i :: w) snd (to₂ (list_cons.comp (const i) snd))
  exact to₂ (list_cons.comp (const []) (list_append.comp (list_append.comp (hh 0) (hh 1)) (hh 2)))

lemma anyW {l : α → ℕ} {p : α → Word → Prop} (hl : Primrec l)
    (hp : PrimrecPred (fun r : α × Word => p r.1 r.2)) :
    PrimrecPred fun a => ∃ w : Word, w.length ≤ l a ∧ p a w := by
  refine (anyL (p:=p) (list_words.comp hl) hp).of_eq fun _ => ?_
  simp only [words_iff]

open SurfaceCore
lemma reduced {w : α → Word} (hw : Primrec w) : PrimrecPred fun a => Reduced (w a) := by
  let l (a : α) := List.range ((w a).length-1)
  have hl : Primrec l := list_range.comp (nat_sub.comp (list_length.comp hw) (const 1))
  have hh := allL (p:=fun a i => (w a)[i]? ≠ (w a)[i+1]?) hl
    ((Primrec.eq.comp (list_getElem?.comp (hw.comp fst) snd)
      (list_getElem?.comp (hw.comp fst) (add snd (const 1)))).not)
  refine hh.of_eq fun a => ?_
  simp only [l,List.mem_range,Reduced]
  constructor
  · intro h i hi
    have := h i (by omega)
    simpa [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by omega : i < (w a).length)] using this
  intro h i hi
  have hi' : i+1 < (w a).length := by omega
  rw [List.getElem?_eq_getElem hi',List.getElem?_eq_getElem (by omega : i < (w a).length)]
  exact fun e => h i hi' (Option.some.inj e)

lemma tall {w : α → Word} (hw : Primrec w) (hx : Primrec x) :
    PrimrecPred fun a => Tall (x a) (w a) := by
  have hm (i : I) : PrimrecPred fun a => i ∈ (w a).take ((w a).length-x a) := by
    have hl := list_take.comp (nat_sub.comp (list_length.comp hw) hx) hw
    exact (anyL (p:=fun _ j => j = i) hl (Primrec.eq.comp snd (const i))).of_eq fun _ => by simp
  refine ((hm 0).and ((hm 1).and (hm 2))).of_eq fun a => ?_
  rw [tall_iff]
  exact ⟨fun h i => by fin_cases i;exact h.1;exact h.2.1;exact h.2.2,fun h => ⟨h 0,h 1,h 2⟩⟩

end PR

end
end SFB
