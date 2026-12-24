import Conjectures.Cuts.Refute8e28fb178936150f184b229a.Data

namespace KAO
open Finset

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK0 : ∀ t : Fin 5, ∀ j ∈ I, (0 + t.val) < j → j ∈ nbr (0 + t.val) ∨ Disjoint (r (0 + t.val)) (r j) ∨ r (0 + t.val) ⊂ r j ∨ r j ⊂ r (0 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK1 : ∀ t : Fin 5, ∀ j ∈ I, (5 + t.val) < j → j ∈ nbr (5 + t.val) ∨ Disjoint (r (5 + t.val)) (r j) ∨ r (5 + t.val) ⊂ r j ∨ r j ⊂ r (5 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK2 : ∀ t : Fin 5, ∀ j ∈ I, (10 + t.val) < j → j ∈ nbr (10 + t.val) ∨ Disjoint (r (10 + t.val)) (r j) ∨ r (10 + t.val) ⊂ r j ∨ r j ⊂ r (10 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK3 : ∀ t : Fin 5, ∀ j ∈ I, (15 + t.val) < j → j ∈ nbr (15 + t.val) ∨ Disjoint (r (15 + t.val)) (r j) ∨ r (15 + t.val) ⊂ r j ∨ r j ⊂ r (15 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK4 : ∀ t : Fin 8, ∀ j ∈ I, (20 + t.val) < j → j ∈ nbr (20 + t.val) ∨ Disjoint (r (20 + t.val)) (r j) ∨ r (20 + t.val) ⊂ r j ∨ r j ⊂ r (20 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK5 : ∀ t : Fin 17, ∀ j ∈ I, (28 + t.val) < j → j ∈ nbr (28 + t.val) ∨ Disjoint (r (28 + t.val)) (r j) ∨ r (28 + t.val) ⊂ r j ∨ r j ⊂ r (28 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK6 : ∀ t : Fin 25, ∀ j ∈ I, (45 + t.val) < j → j ∈ nbr (45 + t.val) ∨ Disjoint (r (45 + t.val)) (r j) ∨ r (45 + t.val) ⊂ r j ∨ r j ⊂ r (45 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK7 : ∀ t : Fin 30, ∀ j ∈ I, (70 + t.val) < j → j ∈ nbr (70 + t.val) ∨ Disjoint (r (70 + t.val)) (r j) ∨ r (70 + t.val) ⊂ r j ∨ r j ⊂ r (70 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK8 : ∀ t : Fin 35, ∀ j ∈ I, (100 + t.val) < j → j ∈ nbr (100 + t.val) ∨ Disjoint (r (100 + t.val)) (r j) ∨ r (100 + t.val) ⊂ r j ∨ r j ⊂ r (100 + t.val) := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 350000000 in
lemma graphOK9 : ∀ t : Fin 40, ∀ j ∈ I, (135 + t.val) < j → j ∈ nbr (135 + t.val) ∨ Disjoint (r (135 + t.val)) (r j) ∨ r (135 + t.val) ⊂ r j ∨ r j ⊂ r (135 + t.val) := by decide +kernel

lemma graphOK : ∀ i ∈ I, ∀ j ∈ I, i < j → j ∈ nbr i ∨ Disjoint (r i) (r j) ∨ r i ⊂ r j ∨ r j ⊂ r i := by
  intro i hi
  have hh : i < 175 := mem_range.mp hi
  by_cases h0 : i < 5
  · have h : ∀ j ∈ I, (0 + (i - 0)) < j → j ∈ nbr (0 + (i - 0)) ∨ Disjoint (r (0 + (i - 0))) (r j) ∨ r (0 + (i - 0)) ⊂ r j ∨ r j ⊂ r (0 + (i - 0)) := graphOK0 ⟨i - 0, by omega⟩
    rwa [show 0 + (i - 0) = i by omega] at h
  by_cases h1 : i < 10
  · have h : ∀ j ∈ I, (5 + (i - 5)) < j → j ∈ nbr (5 + (i - 5)) ∨ Disjoint (r (5 + (i - 5))) (r j) ∨ r (5 + (i - 5)) ⊂ r j ∨ r j ⊂ r (5 + (i - 5)) := graphOK1 ⟨i - 5, by omega⟩
    rwa [show 5 + (i - 5) = i by omega] at h
  by_cases h2 : i < 15
  · have h : ∀ j ∈ I, (10 + (i - 10)) < j → j ∈ nbr (10 + (i - 10)) ∨ Disjoint (r (10 + (i - 10))) (r j) ∨ r (10 + (i - 10)) ⊂ r j ∨ r j ⊂ r (10 + (i - 10)) := graphOK2 ⟨i - 10, by omega⟩
    rwa [show 10 + (i - 10) = i by omega] at h
  by_cases h3 : i < 20
  · have h : ∀ j ∈ I, (15 + (i - 15)) < j → j ∈ nbr (15 + (i - 15)) ∨ Disjoint (r (15 + (i - 15))) (r j) ∨ r (15 + (i - 15)) ⊂ r j ∨ r j ⊂ r (15 + (i - 15)) := graphOK3 ⟨i - 15, by omega⟩
    rwa [show 15 + (i - 15) = i by omega] at h
  by_cases h4 : i < 28
  · have h : ∀ j ∈ I, (20 + (i - 20)) < j → j ∈ nbr (20 + (i - 20)) ∨ Disjoint (r (20 + (i - 20))) (r j) ∨ r (20 + (i - 20)) ⊂ r j ∨ r j ⊂ r (20 + (i - 20)) := graphOK4 ⟨i - 20, by omega⟩
    rwa [show 20 + (i - 20) = i by omega] at h
  by_cases h5 : i < 45
  · have h : ∀ j ∈ I, (28 + (i - 28)) < j → j ∈ nbr (28 + (i - 28)) ∨ Disjoint (r (28 + (i - 28))) (r j) ∨ r (28 + (i - 28)) ⊂ r j ∨ r j ⊂ r (28 + (i - 28)) := graphOK5 ⟨i - 28, by omega⟩
    rwa [show 28 + (i - 28) = i by omega] at h
  by_cases h6 : i < 70
  · have h : ∀ j ∈ I, (45 + (i - 45)) < j → j ∈ nbr (45 + (i - 45)) ∨ Disjoint (r (45 + (i - 45))) (r j) ∨ r (45 + (i - 45)) ⊂ r j ∨ r j ⊂ r (45 + (i - 45)) := graphOK6 ⟨i - 45, by omega⟩
    rwa [show 45 + (i - 45) = i by omega] at h
  by_cases h7 : i < 100
  · have h : ∀ j ∈ I, (70 + (i - 70)) < j → j ∈ nbr (70 + (i - 70)) ∨ Disjoint (r (70 + (i - 70))) (r j) ∨ r (70 + (i - 70)) ⊂ r j ∨ r j ⊂ r (70 + (i - 70)) := graphOK7 ⟨i - 70, by omega⟩
    rwa [show 70 + (i - 70) = i by omega] at h
  by_cases h8 : i < 135
  · have h : ∀ j ∈ I, (100 + (i - 100)) < j → j ∈ nbr (100 + (i - 100)) ∨ Disjoint (r (100 + (i - 100))) (r j) ∨ r (100 + (i - 100)) ⊂ r j ∨ r j ⊂ r (100 + (i - 100)) := graphOK8 ⟨i - 100, by omega⟩
    rwa [show 100 + (i - 100) = i by omega] at h
  by_cases h9 : i < 175
  · have h : ∀ j ∈ I, (135 + (i - 135)) < j → j ∈ nbr (135 + (i - 135)) ∨ Disjoint (r (135 + (i - 135))) (r j) ∨ r (135 + (i - 135)) ⊂ r j ∨ r j ⊂ r (135 + (i - 135)) := graphOK9 ⟨i - 135, by omega⟩
    rwa [show 135 + (i - 135) = i by omega] at h
  omega

end KAO
