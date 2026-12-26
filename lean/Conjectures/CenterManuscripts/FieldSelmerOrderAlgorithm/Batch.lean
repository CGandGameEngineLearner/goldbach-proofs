import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Final

namespace SelOrder
noncomputable section
open scoped Classical

private lemma commonBound {Y : Type} {r : Y → Bool → ℕ → Prop} (ys : List Y)
    (h : ∀ y ∈ ys, ∃ b n, r y b n) :
    ∃ k, ∀ y ∈ ys, ∃ b n, n < k ∧ r y b n := by
  induction ys with
  | nil => exact ⟨0, by simp⟩
  | cons y ys ih =>
    obtain ⟨b,n,hn⟩ := h y (List.mem_cons_self ..)
    obtain ⟨k,hk⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    refine ⟨n+k+1,fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨b,n,by omega,hn⟩
    obtain ⟨b',n',hn',e⟩ := hk z hz
    exact ⟨b',n',by omega,e⟩

lemma batch {X Y : Type} [Primcodable X] [Primcodable Y]
    {p : X × Y × Bool → Prop} (hp : REPred p)
    {l : X → List Y} (hl : Computable l) :
    ∃ ok : (X × ℕ) → Y → Bool, Computable₂ ok ∧
    ∃ check : X × ℕ → Bool, Computable check ∧
    (∀ x, (∀ y ∈ l x, ∃ b, p (x,y,b)) → ∃ k, check (x,k) = true) ∧
    ∀ x k, check (x,k) = true → ∀ y ∈ l x, p (x,y,ok (x,k) y) := by
  obtain ⟨r,hr,er⟩ := PRank.Upper.robust hp
  let found (b : Bool) (u : X × ℕ) (y : Y) :=
    (List.range u.2).any fun n => r ((u.1,y,b),n)
  have cf (b : Bool) : Primrec₂ (found b) := by
    open Primrec in
      exact list_any (list_range.comp (snd.comp fst))
        (hr.comp (((fst.comp (fst.comp fst)).pair
          ((snd.comp fst).pair (const b))).pair snd)).to₂
  let check (u : X × ℕ) := (l u.1).all fun y => found true u y || found false u y
  have cc : Computable check := by
    have h : Primrec (fun a : (X × ℕ) × List Y =>
        a.2.all fun y => found true a.1 y || found false a.1 y) := by
      open Primrec in
        exact list_all snd (Primrec.or.comp ((cf true).comp (fst.comp fst) snd)
          ((cf false).comp (fst.comp fst) snd)).to₂
    exact h.to_comp.comp (Computable.id.pair (hl.comp Computable.fst))
  refine ⟨found true,(cf true).to_comp,check,cc,?_,?_⟩
  · intro x hx
    have hy (y : Y) (h : y ∈ l x) : ∃ b n, r ((x,y,b),n) = true := by
      obtain ⟨b,hb⟩ := hx y h
      exact ⟨b,(er _).mp hb⟩
    obtain ⟨k,hk⟩ := commonBound (r:=fun y b n => r ((x,y,b),n) = true) _ hy
    refine ⟨k,List.all_eq_true.mpr ?_⟩
    intro y h
    obtain ⟨b,n,hn,e⟩ := hk y h
    have he : found b (x,k) y = true := List.any_eq_true.mpr ⟨n,List.mem_range.mpr hn,e⟩
    cases b
    · rw [Bool.or_eq_true];exact Or.inr he
    · rw [Bool.or_eq_true];exact Or.inl he
  · intro x k h y hy
    have he : found true (x,k) y = true ∨ found false (x,k) y = true :=
      by rw [← Bool.or_eq_true];exact List.all_eq_true.mp h y hy
    have sound (b) (e : found b (x,k) y = true) : p (x,y,b) := by
      obtain ⟨n,_,hn⟩ := List.any_eq_true.mp e
      exact (er _).mpr ⟨n,hn⟩
    cases e : found true (x,k) y with
    | true => exact sound _ e
    | false => exact sound _ (he.resolve_left (by simp [e]))

end
end SelOrder
