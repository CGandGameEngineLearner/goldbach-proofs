import Conjectures.CenterManuscripts.GoelMatrixDecision.P06ListRecursion

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Primrec

def Hit (t : Input) (m n : ℕ) :=
  orbit (readMatrix t.1 t.2.1) (readVector t.1 t.2.2.1) m =
  orbit (readMatrix t.1 t.2.2.2.1) (readVector t.1 t.2.2.2.2) n

def cell (t : Input) (m n : ℕ) : List (ℕ × ℕ) :=
  if runVec t.1 t.2.1 t.2.2.1 m = runVec t.1 t.2.2.2.1 t.2.2.2.2 n then [(m,n)] else []

def scan (t : Input) :=
  (List.range (cap t + 1)).flatMap fun m ↦ (List.range (cap t + 1)).flatMap (cell t m)

def findHit (t : Input) := (scan t).head?

theorem cell_p {α : Type} [Primcodable α] {t : α → Input} {m n : α → ℕ}
    (ht : Primrec t) (hm : Primrec m) (hn : Primrec n) :
    Primrec (fun a ↦ cell (t a) (m a) (n a)) := by
  have left := runVec_p (fst.comp ht) (fst.comp (snd.comp ht))
    (fst.comp (snd.comp (snd.comp ht))) hm
  have right := runVec_p (fst.comp ht) (fst.comp (snd.comp (snd.comp (snd.comp ht))))
    (snd.comp (snd.comp (snd.comp (snd.comp ht)))) hn
  exact Primrec.ite (Primrec.eq.comp left right) (list_cons.comp (hm.pair hn) (const [])) (const [])

theorem findHit_p : Primrec findHit := by
  have range_p : Primrec (fun t : Input ↦ List.range (cap t + 1)) :=
    list_range.comp (nat_add.comp cap_p (const 1))
  have rows : Primrec₂ fun (t : Input) m ↦
      (List.range (cap t + 1)).flatMap (cell t m) :=
    (Primrec.list_flatMap (range_p.comp fst)
      (cell_p (fst.comp fst) (snd.comp fst) snd).to₂).to₂
  exact list_head?.comp (Primrec.list_flatMap range_p rows)

theorem cell_mem (t : Input) (m n i j : ℕ) :
    (m,n) ∈ cell t i j ↔ (m,n) = (i,j) ∧ Hit t i j := by
  unfold cell Hit
  rw [run_eq, run_eq]
  split
  · next h =>
    have eq := List.ofFn_injective h
    simp [eq]
  · next h =>
    have ne := mt (congrArg List.ofFn) h
    simp [ne]

theorem scan_mem (t : Input) (m n : ℕ) :
    (m,n) ∈ scan t ↔ m ≤ cap t ∧ n ≤ cap t ∧ Hit t m n := by
  simp only [scan, List.mem_flatMap, List.mem_range, Nat.lt_succ_iff, cell_mem]
  constructor
  · rintro ⟨i, hi, j, hj, eq, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact ⟨hi, hj, h⟩
  · rintro ⟨hm, hn, e⟩
    exact ⟨m, hm, n, hn, rfl, e⟩

theorem scan_covers (t : Input) {m n : ℕ} (hit : Hit t m n) :
    ∃ p, p ∈ scan t := by
  have ha := (read_bound t.2.1 t.1).mono (show _ ≤ inputHeight t by unfold inputHeight; omega)
  have hv := (vector_bound t.2.2.1 t.1).mono (show _ ≤ inputHeight t by unfold inputHeight; omega)
  have hb := (read_bound t.2.2.2.1 t.1).mono (show _ ≤ inputHeight t by unfold inputHeight; omega)
  have hw := (vector_bound t.2.2.2.2 t.1).mono (show _ ≤ inputHeight t by unfold inputHeight; omega)
  obtain ⟨i, hi, j, hj, e⟩ := bounded_intersection ha hv hb hw hit
  exact ⟨(i,j), (scan_mem t i j).2 ⟨hi, hj, e⟩⟩

theorem decision :
    ∃ f : Input → Option (ℕ × ℕ), Computable f ∧ ∀ t,
      (f t = none ↔ ¬ ∃ m n, Hit t m n) ∧ ∀ m n, f t = some (m,n) → Hit t m n := by
  refine ⟨findHit, findHit_p.to_comp, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [findHit, List.head?_eq_none_iff, List.eq_nil_iff_forall_not_mem]
    constructor
    · rintro empty ⟨m,n,e⟩
      obtain ⟨p, hp⟩ := scan_covers t e
      exact empty _ hp
    · rintro h ⟨m,n⟩ hp
      exact h ⟨m,n, ((scan_mem t m n).1 hp).2.2⟩
  · intro m n eq
    have good : (m,n) ∈ scan t := List.mem_of_mem_head? eq
    exact ((scan_mem t m n).1 good).2.2
end OrbitMeet
