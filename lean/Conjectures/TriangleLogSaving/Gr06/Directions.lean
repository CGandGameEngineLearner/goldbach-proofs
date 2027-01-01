import Conjectures.TriangleLogSaving.Gr06.Proto

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Directions with fresh witnesses.
-- Integer directions found with Z3 and verified below by kernel reduction.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV

def ray (k : K) (b : Bool) : V :=
  match k.1.val, k.2.val with
  | 0, 0 => if b then ![-1, -1, 0, 0, 0, -1, 1, 1, 1, -1, 1, 1] else ![-1, -1, 0, 0, 0, 0, -1, -1, -1, 1, -1, -1]
  | 0, 1 => if b then ![-1, 1, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1] else ![2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]
  | 0, 2 => if b then ![2, 0, -2, 0, -1, -1, 2, 0, 0, 0, 2, 2] else ![2, 0, 2, 0, 1, 0, 0, 2, 2, 2, 0, 0]
  | 1, 0 => if b then ![-1, -1, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
  | 1, 1 => if b then ![-1, 1, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
  | 1, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
  | 2, 0 => if b then ![-1, -1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
  | 2, 1 => if b then ![-1, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
  | 2, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
  | 3, 0 => if b then ![-1, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
  | 3, 1 => if b then ![-1, 1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
  | 3, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
  | 4, 0 => if b then ![-1, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
  | 4, 1 => if b then ![-1, 1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
  | 4, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]
  | 5, 0 => if b then ![-1, -1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0] else ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0]
  | 5, 1 => if b then ![-1, 1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0] else ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0]
  | 5, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0]
  | 6, 0 => if b then ![-1, -1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 1 => if b then ![-1, 1, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7, 0 => if b then ![-1, -1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7, 1 => if b then ![-1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]
  | 8, 0 => if b then ![-1, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1] else ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2]
  | 8, 1 => if b then ![-1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, -1] else ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2]
  | 8, 2 => if b then ![1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2]
  | 9, 0 => if b then ![1, 1, 0, 0, 0, -2, -1, -1, -1, 1, 1, 1] else ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 9, 1 => if b then ![-1, -1, 0, 0, 1, -1, -1, -1, -1, -1, -1, -1] else ![2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]
  | 9, 2 => if b then ![-1, 0, 0, 0, -1, -1, 0, 0, -1, 0, 0, 0] else ![2, 0, 0, 0, -1, 0, 2, 2, 0, 2, 2, 2]
  | 0, 3 => if b then ![1, 1, 0, 0, 0, -1, -1, 1, -1, -1, -1, -1] else ![1, 1, 0, 0, 0, 1, 1, -1, 1, 1, 1, 1]
  | 1, 4 => if b then ![0, 0, -1, 0, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0]
  | 2, 5 => if b then ![0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0]
  | 3, 6 => if b then ![0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0] else ![0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0]
  | _, _ => 0

private def diag (i : Fin 4) : K := (i.castLE (by decide), ⟨i.val+3, by omega⟩)

private abbrev verified (k : K) :=
  (∀ b, test k (ray k b) ≠ 0 ∧ |test k (ray k b)| ≤ 20) ∧
  (∀ i : Fin 10, ∀ j : Fin 3, let l : K := (i, j.castLE (by decide))
    l ≠ k → test l (ray k false) = 0 ∨ test l (ray k true) = 0) ∧
  (∀ i : Fin 4, let l := diag i
    l ≠ k → (k.2.val < 4 → l.2.val < 4) →
    test l (ray k false) = 0 ∨ test l (ray k true) = 0) ∧
  ∀ b i, |ray k b i| ≤ 2

private lemma cert00 : verified (0, 0) := by decide +kernel
private lemma cert01 : verified (0, 1) := by decide +kernel
private lemma cert02 : verified (0, 2) := by decide +kernel
private lemma cert10 : verified (1, 0) := by decide +kernel
private lemma cert11 : verified (1, 1) := by decide +kernel
private lemma cert12 : verified (1, 2) := by decide +kernel
private lemma cert20 : verified (2, 0) := by decide +kernel
private lemma cert21 : verified (2, 1) := by decide +kernel
private lemma cert22 : verified (2, 2) := by decide +kernel
private lemma cert30 : verified (3, 0) := by decide +kernel
private lemma cert31 : verified (3, 1) := by decide +kernel
private lemma cert32 : verified (3, 2) := by decide +kernel
private lemma cert40 : verified (4, 0) := by decide +kernel
private lemma cert41 : verified (4, 1) := by decide +kernel
private lemma cert42 : verified (4, 2) := by decide +kernel
private lemma cert50 : verified (5, 0) := by decide +kernel
private lemma cert51 : verified (5, 1) := by decide +kernel
private lemma cert52 : verified (5, 2) := by decide +kernel
private lemma cert60 : verified (6, 0) := by decide +kernel
private lemma cert61 : verified (6, 1) := by decide +kernel
private lemma cert62 : verified (6, 2) := by decide +kernel
private lemma cert70 : verified (7, 0) := by decide +kernel
private lemma cert71 : verified (7, 1) := by decide +kernel
private lemma cert72 : verified (7, 2) := by decide +kernel
private lemma cert80 : verified (8, 0) := by decide +kernel
private lemma cert81 : verified (8, 1) := by decide +kernel
private lemma cert82 : verified (8, 2) := by decide +kernel
private lemma cert90 : verified (9, 0) := by decide +kernel
private lemma cert91 : verified (9, 1) := by decide +kernel
private lemma cert92 : verified (9, 2) := by decide +kernel
private lemma cert03 : verified (0, 3) := by decide +kernel
private lemma cert14 : verified (1, 4) := by decide +kernel
private lemma cert25 : verified (2, 5) := by decide +kernel
private lemma cert36 : verified (3, 6) := by decide +kernel

private lemma verify (k : K) (hk : k ∈ chosen) : verified k := by
  obtain ⟨i,j⟩ := k
  have h := (mem_filter.mp hk).2
  change j.val < 3 ∨ (i.val < 4 ∧ j.val = i.val+3) at h
  rcases h with h | ⟨hi,hj⟩
  · let m : Fin 3 := ⟨j.val, h⟩
    suffices ∀ x : Fin 10, ∀ y : Fin 3, verified (x, y.castLE (by decide)) from this i m
    intro x y
    fin_cases x <;> fin_cases y
    · exact cert00
    · exact cert01
    · exact cert02
    · exact cert10
    · exact cert11
    · exact cert12
    · exact cert20
    · exact cert21
    · exact cert22
    · exact cert30
    · exact cert31
    · exact cert32
    · exact cert40
    · exact cert41
    · exact cert42
    · exact cert50
    · exact cert51
    · exact cert52
    · exact cert60
    · exact cert61
    · exact cert62
    · exact cert70
    · exact cert71
    · exact cert72
    · exact cert80
    · exact cert81
    · exact cert82
    · exact cert90
    · exact cert91
    · exact cert92
  · have eq : (i,j) = diag ⟨i.val,hi⟩ := Prod.ext rfl (Fin.ext hj)
    rw [eq]
    suffices ∀ x : Fin 4, verified (diag x) from this ⟨i.val,hi⟩
    intro x
    fin_cases x
    · exact cert03
    · exact cert14
    · exact cert25
    · exact cert36

theorem rays (k : K) (hk : k ∈ chosen) :
    (∀ b, test k (ray k b) ≠ 0 ∧ |test k (ray k b)| ≤ 20) ∧
    (∀ j ∈ chosen, j ≠ k → (early k → early j) →
      test j (ray k false) = 0 ∨ test j (ray k true) = 0) := by
  obtain ⟨a,e,f,_⟩ := verify k hk
  refine ⟨a,?_⟩
  rintro ⟨i,j⟩ hj
  have h := (mem_filter.mp hj).2
  change j.val < 3 ∨ (i.val < 4 ∧ j.val = i.val+3) at h
  rcases h with h | ⟨hi,hj'⟩
  · exact fun hn _ => e i ⟨j.val,h⟩ hn
  · have eq : (i,j) = diag ⟨i.val,hi⟩ := Prod.ext rfl (Fin.ext hj')
    rw [eq]
    exact f ⟨i.val,hi⟩

theorem rayBound (k : K) (b : Bool) (i : Fin 12) : |ray k b i| ≤ 2 := by
  by_cases h : k ∈ chosen
  · exact (verify k h).2.2.2 b i
  have hz : ray k b = 0 := by
    simp only [chosen, mem_filter, mem_univ, true_and, sharp] at h
    unfold ray
    split <;> first | rfl | omega
  simp [hz]


theorem fee (i : Fin 7) : (towers i).card + (towers i ∩ chosen).card = charge i := by
  let P : K → Prop := fun k => k.2.val < 3 ∨ (k.1.val < 4 ∧ k.2.val = k.1.val+3)
  have eq : chosen = univ.filter P := by ext; simp [chosen,sharp,P]
  rw [eq]
  unfold P towers
  fin_cases i <;> decide +kernel

end PairV
