
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Mono


namespace LanglandsGroups.HigherRankBT
noncomputable section
open Matrix
open scoped Matrix

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F]
  {π : R} {n : ℕ}
open Weyl


variable {i j : Fin n}

def root (h : i ≠ j) (x : F) : GL (Fin n) F :=
  ⟨transvection i j x, transvection i j (-x),
   by rw [transvection_mul_transvection_same _ _ h]; simp,
   by rw [transvection_mul_transvection_same _ _ h]; simp⟩

theorem root_mul (h : i ≠ j) (x y : F) : root h x * root h y = root h (x+y) :=
  Units.ext (transvection_mul_transvection_same i j h x y)

theorem root_inv (h : i ≠ j) (x : F) : (root h x)⁻¹ = root h (-x) := Units.ext rfl

theorem root_entry (h : i ≠ j) (x : F) (a b : Fin n) :
    (root h x).val a b = (if a = b then 1 else 0) + if a = i ∧ b = j then x else 0 := by
  change (transvection i j x) a b = _
  simp [transvection, Matrix.one_apply, Matrix.single_apply, eq_comm]

theorem good_root (h : i ≠ j) {x : F} (hx : Level π (d i j) x) : Good π (root h x) := by
  intro a b
  rw [root_entry, ← Matrix.one_apply]
  refine (Good.one (F := F) π a b).add ?_
  split
  · next e => rwa [e.1,e.2]
  · exact Level.zero _ _

variable [IsFractionRing R F]

theorem root_mem (hp : Irreducible π) (h : i ≠ j) {x : F} (hx : Level π (d i j) x) :
    root h x ∈ iw π F n hp := ⟨good_root h hx, by rw [root_inv]; exact good_root h hx.neg⟩

theorem row_op (h : i ≠ j) (x : F) (A : GL (Fin n) F) (a b : Fin n) :
    (root h x * A).val a b = A.val a b + if a = i then x * A.val j b else 0 := by
  change (transvection i j x * A.val) a b = _
  by_cases ha : a = i
  · subst a; simp
  · simp [ha]

theorem col_op (h : i ≠ j) (x : F) (A : GL (Fin n) F) (a b : Fin n) :
    (A * root h x).val a b = A.val a b + if b = j then x * A.val a i else 0 := by
  change (A.val * transvection i j x) a b = _
  by_cases hb : b = j
  · subst b; simp
  · simp [hb]

theorem clear_rows (hp : Irreducible π) (i : Fin n) (u : Fin n → F)
    (hu : ∀ k, Level π (d k i) (u k)) (A : GL (Fin n) F) (s : Finset (Fin n)) :
    ∃ a ∈ iw π F n hp, ∀ k l, (a*A).val k l =
      A.val k l + if k ∈ s ∧ k ≠ i then u k * A.val i l else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (iw π F n hp).one_mem, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a,ha,e⟩ := ih
    by_cases h : j = i
    · subst j
      exact ⟨a,ha,by intro k l; rw [e]; simp; grind⟩
    refine ⟨root h (u j) * a, (iw π F n hp).mul_mem (root_mem hp h (hu j)) ha, ?_⟩
    intro k l
    rw [mul_assoc, row_op, e, e]
    by_cases hk : k = j
    · subst k; simp [hj,h]
    · simp [hk]

theorem clear_cols (hp : Irreducible π) (j : Fin n) (u : Fin n → F)
    (hu : ∀ l, Level π (d j l) (u l)) (A : GL (Fin n) F) (s : Finset (Fin n)) :
    ∃ b ∈ iw π F n hp, ∀ k l, (A*b).val k l =
      A.val k l + if l ∈ s ∧ l ≠ j then u l * A.val k j else 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, (iw π F n hp).one_mem, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨b,hb,e⟩ := ih
    by_cases h : j = i
    · subst i
      exact ⟨b,hb,by intro k l; rw [e]; simp; grind⟩
    refine ⟨b * root h (u i), (iw π F n hp).mul_mem hb (root_mem hp h (hu i)), ?_⟩
    intro k l
    rw [← mul_assoc, col_op, e, e]
    by_cases hl : l = i
    · subst l; simp [hi,Ne.symm h]
    · simp [hl]

end
end LanglandsGroups.HigherRankBT
