import Conjectures.EdgePublic.FerroFixedLengthConcentration.Base

noncomputable section
namespace FTOD.FLC
open Finset Equiv FixedClock
open scoped Classical

variable {l D : ℕ}

def endsAt (e : E l) (x : X l) := x = e.1 ∨ x = tip e

def picks (S : Finset (E l)) (e : E l) (x : X l) :=
  e ∈ S ∧ alone S e ∧ endsAt e x

lemma touch_of_ends {e f : E l} {x : X l} (he : endsAt e x) (hf : endsAt f x) :
    f ∈ Patch.touch {e.1,tip e} := by
  rw [Patch.touch_iff]
  change f.1 ∈ ({e.1,tip e} : Finset (X l)) ∨ tip f ∈ ({e.1,tip e} : Finset (X l))
  simp only [mem_insert,mem_singleton]
  rcases hf with h|h <;> rcases he with h'|h' <;> grind

lemma ends_swap {e : E l} {x : X l} (hx : endsAt e x) : endsAt e (tau l e x) := by
  change endsAt e (swap e.1 (tip e) x)
  rcases hx with rfl|rfl
  · rw [swap_apply_left]
    exact Or.inr rfl
  · rw [swap_apply_right]
    exact Or.inl rfl

lemma picks_unique {e f : E l} {x : X l} {S : Finset (E l)}
    (he : picks S e x) (hf : picks S f x) : e = f :=
  hf.2.1 e he.1 (touch_of_ends hf.2.2 he.2.2)

def chosen (S : Finset (E l)) (x : X l) :=
  if h : ∃ e, picks S e x then tau l h.choose x else x

lemma chosen_eq {e : E l} {S : Finset (E l)} {x : X l} (h : picks S e x) :
    chosen S x = tau l e x := by
  have he : ∃ e, picks S e x := ⟨e,h⟩
  rw [chosen,dite_eq_left he,picks_unique he.choose_spec h]

lemma chosen_inv (S : Finset (E l)) : Function.Involutive (chosen S) := by
  intro x
  by_cases h : ∃ e, picks S e x
  · obtain ⟨e,he⟩ := h
    have he' : picks S e (tau l e x) := ⟨he.1,he.2.1,ends_swap he.2.2⟩
    rw [chosen_eq he,chosen_eq he']
    rw [← Perm.mul_apply,tau,FSM.tau,swap_mul_self,Perm.one_apply]
  have hu : chosen S x = x := dite_eq_right h
  rw [hu,hu]

def roundPerm (S : Finset (E l)) := (chosen_inv S).toPerm

lemma round_eq {e : E l} {S : Finset (E l)} {x : X l} (h : picks S e x) :
    roundPerm S x = tau l e x := chosen_eq h

lemma round_fix {S : Finset (E l)} {x : X l} (h : ¬ ∃ e, picks S e x) :
    roundPerm S x = x := dite_eq_right h

lemma round_agree {S R : Finset (E l)} (x : X l)
    (h : ∀ e, picks S e x ↔ picks R e x) : roundPerm S x = roundPerm R x := by
  by_cases he : ∃ e, picks S e x
  · obtain ⟨e,he⟩ := he
    rw [round_eq he,round_eq ((h e).mp he)]
  rw [round_fix he,round_fix (by simpa only [←h] using he : ¬ ∃ e, picks R e x)]

def layer (b : Bits l D) (i : T D) : Finset (E l) := univ.filter fun e => b (i,e)

lemma layer_mem (b : Bits l D) (i : T D) (e : E l) : e ∈ layer b i ↔ b (i,e) = true := by
  simp [layer]

lemma layer_mask (p : FixedClock.Path l D) (i : T D) : layer (mask p) i = (p i).2 := by
  ext e
  simp only [layer_mem,mask,decide_eq_true_eq]

def sorted (b : Bits l D) : Perm (X l) := Clock.joined (fun i => roundPerm (layer b i))

end FTOD.FLC
