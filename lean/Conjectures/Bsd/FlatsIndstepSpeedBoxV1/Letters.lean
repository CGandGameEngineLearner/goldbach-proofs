import Conjectures.Bsd.FlatsIndstepSpeedBoxV1.SealCore

/- Adapted from openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   OAI/NumberTheory/HeckeWeil/Flats/Speed/Box/{Letters,Pins,Bill}.lean and Deploy/Code.lean.
   Direct port to the Goldbach gate-counting interface. -/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box
open Stamp RadixWire
open scoped Classical

def weld {I J : Type} (A : I ⊕ J → Type)
    (x : ∀ i, A (.inl i)) (y : ∀ j, A (.inr j)) : ∀ k, A k :=
  Sum.rec x y

lemma weld_gates {I J : Type} (A : I ⊕ J → Type) [∀ i, Bus (A i)] :
    Gates (fun p : _ × _ => weld A p.1 p.2) 0 := by
  apply Cost.piZero
  rintro (i | j)
  · exact (Cost.own _).fst.eval i
  · exact (Cost.own _).snd.eval j

variable {n w : ℕ} {I J : Type}

def Good (q : Query n w) : Prop := (called q).Valid
@[simp] lemma good_none : Good (n := n) (w := w) none := Call.valid_idle n w
@[simp] lemma good_some (q : Call n w) : Good (some q) ↔ q.Valid := Iff.rfl

def Pass (q : I → Query n w) := ∀ i, Good (q i)

def uses (q : I → Query n w) := pop (fun i => (q i).isSome)

lemma uses_eq [Fintype I] (q : I → Query n w) :
    uses q = ∑ i, if (q i).isSome then 1 else 0 := by
  simp only [uses, pop_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> rfl

lemma weight_eq [Fintype I] (z : SignType) (q : I → Query n w) :
    weight (z, q) = (z : ℚ) * check (Pass q) := by
  rw [weight, Pass, ← check_prod, cast_sign_prod]
  simp [check_cast, valid, Call.eval, Good]

def concat (q : I → Query n w) (r : J → Query n w) :
    I ⊕ J → Query n w := weld (fun _ => _) q r

lemma concat_gates :
    Gates (fun p : (I → Query n w) × (J → Query n w) => concat p.1 p.2) 0 :=
  weld_gates (I := I) (J := J) (fun _ => Query n w)

lemma pass_concat (q : I → Query n w) (r : J → Query n w) :
    Pass (concat q r) ↔ Pass q ∧ Pass r :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨a, b⟩ (i | j)
      · exact a i
      · exact b j⟩

lemma uses_concat [Finite I] [Finite J] (q : I → Query n w) (r : J → Query n w) :
    uses (concat q r) = uses q + uses r := by
  cases nonempty_fintype I
  cases nonempty_fintype J
  rw [uses_eq, Fintype.sum_sum_type, uses_eq, uses_eq]
  rfl

lemma pass_unit (q : Query n w) : Pass (fun _ : Unit => q) ↔ Good q :=
  ⟨fun h => h (), fun h _ => h⟩

lemma uses_unit (q : Call n w) : uses (fun _ : Unit => some q) = 1 := by simp [uses_eq]

lemma pass_pi (q : I → J → Query n w) :
    Pass (fun p : I × J => q p.1 p.2) ↔ ∀ i, Pass (q i) :=
  ⟨fun h i j => h (i, j), fun h p => h p.1 p.2⟩

lemma uses_pi [Fintype I] [Finite J] (q : I → J → Query n w) :
    uses (fun p : I × J => q p.1 p.2) = ∑ i, uses (q i) := by
  cases nonempty_fintype J
  simp only [uses_eq, Fintype.sum_prod_type]

variable {α : Type} [Bus α] [Finite (Bus.Pin α)]

def enc (_h : width α ≤ w) (a : α) : Bits w := fun i =>
  if hi : i.val < width α then Bus.send a ((Finite.equivFin (Bus.Pin α)).symm ⟨i.val, hi⟩)
  else false

lemma enc_injective (h : width α ≤ w) : Function.Injective (enc h) := by
  intro x y e
  apply Bus.inj
  funext i
  let j := Finite.equivFin (Bus.Pin α) i
  have hj : (j.castLE h).val < width α := j.isLt
  have u := congrFun e (j.castLE h)
  simp only [enc, dite_eq_left hj] at u
  change Bus.send x ((Finite.equivFin (Bus.Pin α)).symm j) =
    Bus.send y ((Finite.equivFin (Bus.Pin α)).symm j) at u
  simpa only [j, Equiv.symm_apply_apply] using u

lemma enc_gates (h : width α ≤ w) : Gates (enc h) 0 := by
  apply Cost.piZero
  intro i
  by_cases hi : i.val < width α
  · simp only [enc, dite_eq_left hi]
    exact (Cost.own α).send_wire.eval _
  · simp only [enc, dite_eq_right hi]
    exact Cost.const _ false

def letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Query n w :=
  some ⟨tag, fun i => enc h (x i), fun i => enc h (y i)⟩

lemma good_letter (h : width α ≤ w) (tag : Fin n → Fin n) (x y : Fin n → α) :
    Good (letter h tag x y) ↔ Function.Bijective tag ∧ ∀ i, y (tag i) = x i := by
  simp only [letter, good_some, Call.Valid, (enc_injective h).eq_iff]

lemma letter_gates (h : width α ≤ w) :
    Gates (fun p : (Fin n → Fin n) × (Fin n → α) × (Fin n → α) =>
      letter h p.1 p.2.1 p.2.2) 0 := by
  let D := (Fin n → Fin n) × (Fin n → α) × (Fin n → α)
  have z := Cost.own D
  have a : Cost (.own D) (fun p : D => fun i => enc h (p.2.1 i)) 0 :=
    Cost.piZero fun i => (z.snd.fst.eval i).map (enc_gates h)
  have b : Cost (.own D) (fun p : D => fun i => enc h (p.2.2 i)) 0 :=
    Cost.piZero fun i => (z.snd.snd.eval i).map (enc_gates h)
  have v : Cost (.own D) (fun p : D => Call.mk p.1
      (fun i => enc h (p.2.1 i)) (fun i => enc h (p.2.2 i))) 0 :=
    z.fst.pair (a.pair b)
  exact v.someFree

section Extend
variable [Finite I] {p : ℕ}

def widen (q : I → Query n w) (j : Fin p) : Query n w :=
  if h : j.val < Nat.card I then q ((Finite.equivFin I).symm ⟨j.val, h⟩) else none

lemma widen_gates :
    Gates (widen (p := p) (I := I) (n := n) (w := w)) 0 := by
  apply Cost.piZero
  intro j
  by_cases hj : j.val < Nat.card I
  · simp only [widen, dite_eq_left hj]
    exact (Cost.own _).eval _
  · simp only [widen, dite_eq_right hj]
    exact Cost.const _ none

lemma pass_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    Pass (widen (p := p) q) ↔ Pass q := by
  constructor
  · intro g i
    simpa [widen] using g ((Finite.equivFin I i).castLE h)
  · intro g i
    unfold widen
    split
    · exact g _
    · exact good_none

lemma uses_widen (q : I → Query n w) (h : Nat.card I ≤ p) :
    uses (widen (p := p) q) = uses q := by
  cases nonempty_fintype I
  rw [uses_eq, uses_eq]
  symm
  apply Fintype.sum_of_injective (fun i => (Finite.equivFin I i).castLE h)
    (Fin.castLE_injective h |>.comp (Finite.equivFin I).injective)
  · intro j out
    have : ¬ j.val < Nat.card I := by
      intro e
      exact out ⟨(Finite.equivFin I).symm ⟨j.val, e⟩, by simp⟩
    rw [widen, dite_eq_right this]
    simp
  · intro i
    have : ((Finite.equivFin I i).castLE h).val < Nat.card I := (Finite.equivFin I i).isLt
    rw [widen, dite_eq_left this]
    simp

end Extend

abbrev Slot {c : Scale} (f : Focus c) := Fin f.b
abbrev Perm {c : Scale} (f : Focus c) := Equiv.Perm (Slot f)

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Box

end
