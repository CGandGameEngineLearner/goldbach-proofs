import Conjectures.TriangleLogSaving.Ra01.Split

namespace RAOne.Table
open Finset

variable {α : Type} [DecidableEq α]

lemma word_add (a b : ℕ) : word (a+b) = word a * word b := by
  rw [word, word, word, mul_add, pow_add]

lemma union_hit {R I X Y : Finset α} (J : Finset α)
    (hx : X ⊆ R ∩ I) (hy : Y ⊆ R \ I) :
    ((X ∪ Y) ∩ J).card = (X ∩ J).card + (Y ∩ J).card := by
  rw [union_inter_distrib_right, card_union_of_disjoint]
  exact (join hx hy).1.mono inter_subset_left inter_subset_left

lemma convolution_sum (R I J : Finset α) (k : ℕ) (flag : Bool) (F : ℕ → ℕ) :
    ∑ S ∈ R.powersetCard k,
      mark flag (S ∩ I ∩ J).card * word (S ∩ J).card * F (S ∩ I).card =
    ∑ x ∈ range (k+1),
      convolution flag R.card (R ∩ I).card (R ∩ J).card (R ∩ I ∩ J).card k x * F x := by
  rw [sum_split R I]
  refine sum_congr rfl fun x _ => ?_
  have hr : (R \ I).card = R.card-(R ∩ I).card := by
    have := card_inter_add_card_sdiff R I; omega
  have hj : ((R \ I) ∩ J).card = (R ∩ J).card-(R ∩ I ∩ J).card := by
    have eq : (R ∩ I) ∪ R \ I = R := by
      ext s; simp
    have hc := union_hit (X:=R ∩ I) (Y:=R \ I) J Subset.rfl Subset.rfl
    rw [eq] at hc
    omega
  rw [convolution, ← hr, ← hj, ← sum_block, ← sum_block, sum_mul, sum_mul]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp hX
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun Y hY => ?_
  have h3 := (mem_powersetCard.mp hY).1
  rw [(join h1 h3).2.1, h2, union_hit J h1 h3, word_add]
  simp only [mark, Bool.false_eq_true, ↓reduceIte, one_mul]
  ring

variable {n k : ℕ}
def pool (z : Fin n) := (univ : Finset (Fin n)) \ {z}
def eligible (z : Fin n) (k : ℕ) := (pool z).powersetCard k
def residual (z i j : Fin n) := (univ : Finset (Fin n)) \ {z,i,j}

lemma mem_eligible {z : Fin n} {C : Finset (Fin n)} :
    C ∈ eligible z k ↔ z ∉ C ∧ C.card = k := by
  simp [eligible, mem_powersetCard, pool, subset_iff]

lemma mem_residual {z i j : Fin n} {C : Finset (Fin n)} :
    C ∈ (residual z i j).powersetCard k ↔ z ∉ C ∧ i ∉ C ∧ j ∉ C ∧ C.card = k := by
  simp [residual, mem_powersetCard, subset_iff]
  grind

lemma outer_switch (z : Fin n) (k : ℕ) (f : Finset (Fin n) → Fin n → Fin n → ℕ) :
    ∑ C ∈ eligible z k, ∑ i ∈ univ \ C, ∑ j ∈ univ \ C, f C i j =
    ∑ i, ∑ j, ∑ C ∈ (residual z i j).powersetCard k, f C i j := by
  have hl C : ∑ i ∈ univ \ C, ∑ j ∈ univ \ C, f C i j =
      ∑ i, ∑ j, if i ∉ C ∧ j ∉ C then f C i j else 0 := by
    rw [← sum_filter_of_ne (p := fun i => i ∉ C) (s := univ)
      (f := fun i => ∑ j, if i ∉ C ∧ j ∉ C then f C i j else 0) (by
        intro i _ h
        by_contra hi
        simp [hi] at h)]
    rw [show univ.filter (fun i => i ∉ C) = univ \ C by ext; simp]
    refine sum_congr rfl fun i hi => ?_
    have he := (mem_sdiff.mp hi).2
    simp_rw [he, not_false_eq_true, true_and]
    rw [← sum_filter]
    congr 1
    ext; simp
  simp_rw [hl]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext C
  rw [mem_filter, mem_eligible, mem_residual]
  tauto

end RAOne.Table
