import Conjectures.TriangleLogSaving.Oa04.SurviveA
import Conjectures.TriangleLogSaving.Oa04.SurviveB
import Conjectures.TriangleLogSaving.Oa04.SurviveC
import Conjectures.TriangleLogSaving.Oa04.WitnessesA
import Conjectures.TriangleLogSaving.Oa04.WitnessesB
import Conjectures.TriangleLogSaving.Oa04.WitnessesC

namespace OA04Proof

open Finset

lemma strong_of_mem {t : Fin 64} (ht : t.val ∈ ({8, 9, 23, 24, 25} : Finset ℕ)) :
    strongP (tableOfIdx t) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h
  · have hchk : checkSimdFast t.val [] = true := by rw [h]; exact surv_strong_8
    exact fun e he => survives_of_checkSimd t [] (by decide) hchk e he (by simp)
  · have hchk : checkSimdFast t.val [] = true := by rw [h]; exact surv_strong_9
    exact fun e he => survives_of_checkSimd t [] (by decide) hchk e he (by simp)
  · have hchk : checkSimdFast t.val [] = true := by rw [h]; exact surv_strong_23
    exact fun e he => survives_of_checkSimd t [] (by decide) hchk e he (by simp)
  · have hchk : checkSimdFast t.val [] = true := by rw [h]; exact surv_strong_24
    exact fun e he => survives_of_checkSimd t [] (by decide) hchk e he (by simp)
  · have hchk : checkSimdFast t.val [] = true := by rw [h]; exact surv_strong_25
    exact fun e he => survives_of_checkSimd t [] (by decide) hchk e he (by simp)

def oneVulnP (z : Finset ℕ × Finset ℕ × Finset ℕ) : Prop :=
  ¬ strongP z ∧ ∃ e ∈ I, ∀ j ∈ I, (¬ survivesP z j ↔ j = e)

def strongFin : Finset (Fin 64) :=
  ({⟨8, by decide⟩, ⟨9, by decide⟩, ⟨23, by decide⟩, ⟨24, by decide⟩, ⟨25, by decide⟩} : Finset (Fin 64))

def oneFin : Finset (Fin 64) :=
  ({⟨0, by decide⟩, ⟨11, by decide⟩, ⟨16, by decide⟩, ⟨21, by decide⟩, ⟨28, by decide⟩, ⟨53, by decide⟩} : Finset (Fin 64))

lemma not_strong_of_not_mem (t : Fin 64) (ht : t ∉ strongFin) : ¬ strongP (tableOfIdx t) := by
  rcases t with ⟨tv, htv⟩
  exact match tv, htv, ht with
  | 0, _, ht => fun hs => wit_WitnessesA_not_surv ⟨0, by decide⟩ ⟨0, by decide⟩ 133 (by decide) (by decide) (hs 133 (by decide))
  | 1, _, ht => fun hs => wit_WitnessesA_not_surv ⟨1, by decide⟩ ⟨1, by decide⟩ 41 (by decide) (by decide) (hs 41 (by decide))
  | 2, _, ht => fun hs => wit_WitnessesA_not_surv ⟨3, by decide⟩ ⟨2, by decide⟩ 0 (by decide) (by decide) (hs 0 (by decide))
  | 3, _, ht => fun hs => wit_WitnessesA_not_surv ⟨5, by decide⟩ ⟨3, by decide⟩ 16 (by decide) (by decide) (hs 16 (by decide))
  | 4, _, ht => fun hs => wit_WitnessesA_not_surv ⟨7, by decide⟩ ⟨4, by decide⟩ 53 (by decide) (by decide) (hs 53 (by decide))
  | 5, _, ht => fun hs => wit_WitnessesA_not_surv ⟨9, by decide⟩ ⟨5, by decide⟩ 11 (by decide) (by decide) (hs 11 (by decide))
  | 6, _, ht => fun hs => wit_WitnessesA_not_surv ⟨11, by decide⟩ ⟨6, by decide⟩ 31 (by decide) (by decide) (hs 31 (by decide))
  | 7, _, ht => fun hs => wit_WitnessesA_not_surv ⟨13, by decide⟩ ⟨7, by decide⟩ 63 (by decide) (by decide) (hs 63 (by decide))
  | 8, _, ht => False.elim (ht (by simp [strongFin]))
  | 9, _, ht => False.elim (ht (by simp [strongFin]))
  | 10, _, ht => fun hs => wit_WitnessesA_not_surv ⟨15, by decide⟩ ⟨10, by decide⟩ 0 (by decide) (by decide) (hs 0 (by decide))
  | 11, _, ht => fun hs => wit_WitnessesA_not_surv ⟨17, by decide⟩ ⟨11, by decide⟩ 87 (by decide) (by decide) (hs 87 (by decide))
  | 12, _, ht => fun hs => wit_WitnessesA_not_surv ⟨18, by decide⟩ ⟨12, by decide⟩ 10 (by decide) (by decide) (hs 10 (by decide))
  | 13, _, ht => fun hs => wit_WitnessesA_not_surv ⟨20, by decide⟩ ⟨13, by decide⟩ 125 (by decide) (by decide) (hs 125 (by decide))
  | 14, _, ht => fun hs => wit_WitnessesA_not_surv ⟨22, by decide⟩ ⟨14, by decide⟩ 33 (by decide) (by decide) (hs 33 (by decide))
  | 15, _, ht => fun hs => wit_WitnessesA_not_surv ⟨24, by decide⟩ ⟨15, by decide⟩ 91 (by decide) (by decide) (hs 91 (by decide))
  | 16, _, ht => fun hs => wit_WitnessesA_not_surv ⟨26, by decide⟩ ⟨16, by decide⟩ 97 (by decide) (by decide) (hs 97 (by decide))
  | 17, _, ht => fun hs => wit_WitnessesA_not_surv ⟨27, by decide⟩ ⟨17, by decide⟩ 93 (by decide) (by decide) (hs 93 (by decide))
  | 18, _, ht => fun hs => wit_WitnessesA_not_surv ⟨29, by decide⟩ ⟨18, by decide⟩ 33 (by decide) (by decide) (hs 33 (by decide))
  | 19, _, ht => fun hs => wit_WitnessesA_not_surv ⟨31, by decide⟩ ⟨19, by decide⟩ 145 (by decide) (by decide) (hs 145 (by decide))
  | 20, _, ht => fun hs => wit_WitnessesA_not_surv ⟨33, by decide⟩ ⟨20, by decide⟩ 66 (by decide) (by decide) (hs 66 (by decide))
  | 21, _, ht => fun hs => wit_WitnessesA_not_surv ⟨35, by decide⟩ ⟨21, by decide⟩ 85 (by decide) (by decide) (hs 85 (by decide))
  | 22, _, ht => fun hs => wit_WitnessesA_not_surv ⟨36, by decide⟩ ⟨22, by decide⟩ 23 (by decide) (by decide) (hs 23 (by decide))
  | 23, _, ht => False.elim (ht (by simp [strongFin]))
  | 24, _, ht => False.elim (ht (by simp [strongFin]))
  | 25, _, ht => False.elim (ht (by simp [strongFin]))
  | 26, _, ht => fun hs => wit_WitnessesB_not_surv ⟨0, by decide⟩ ⟨26, by decide⟩ 33 (by decide) (by decide) (hs 33 (by decide))
  | 27, _, ht => fun hs => wit_WitnessesB_not_surv ⟨2, by decide⟩ ⟨27, by decide⟩ 65 (by decide) (by decide) (hs 65 (by decide))
  | 28, _, ht => fun hs => wit_WitnessesB_not_surv ⟨4, by decide⟩ ⟨28, by decide⟩ 142 (by decide) (by decide) (hs 142 (by decide))
  | 29, _, ht => fun hs => wit_WitnessesB_not_surv ⟨5, by decide⟩ ⟨29, by decide⟩ 93 (by decide) (by decide) (hs 93 (by decide))
  | 30, _, ht => fun hs => wit_WitnessesB_not_surv ⟨7, by decide⟩ ⟨30, by decide⟩ 29 (by decide) (by decide) (hs 29 (by decide))
  | 31, _, ht => fun hs => wit_WitnessesB_not_surv ⟨9, by decide⟩ ⟨31, by decide⟩ 29 (by decide) (by decide) (hs 29 (by decide))
  | 32, _, ht => fun hs => wit_WitnessesB_not_surv ⟨11, by decide⟩ ⟨32, by decide⟩ 63 (by decide) (by decide) (hs 63 (by decide))
  | 33, _, ht => fun hs => wit_WitnessesB_not_surv ⟨13, by decide⟩ ⟨33, by decide⟩ 12 (by decide) (by decide) (hs 12 (by decide))
  | 34, _, ht => fun hs => wit_WitnessesB_not_surv ⟨15, by decide⟩ ⟨34, by decide⟩ 86 (by decide) (by decide) (hs 86 (by decide))
  | 35, _, ht => fun hs => wit_WitnessesB_not_surv ⟨17, by decide⟩ ⟨35, by decide⟩ 105 (by decide) (by decide) (hs 105 (by decide))
  | 36, _, ht => fun hs => wit_WitnessesB_not_surv ⟨19, by decide⟩ ⟨36, by decide⟩ 54 (by decide) (by decide) (hs 54 (by decide))
  | 37, _, ht => fun hs => wit_WitnessesB_not_surv ⟨21, by decide⟩ ⟨37, by decide⟩ 3 (by decide) (by decide) (hs 3 (by decide))
  | 38, _, ht => fun hs => wit_WitnessesB_not_surv ⟨23, by decide⟩ ⟨38, by decide⟩ 31 (by decide) (by decide) (hs 31 (by decide))
  | 39, _, ht => fun hs => wit_WitnessesB_not_surv ⟨25, by decide⟩ ⟨39, by decide⟩ 3 (by decide) (by decide) (hs 3 (by decide))
  | 40, _, ht => fun hs => wit_WitnessesB_not_surv ⟨27, by decide⟩ ⟨40, by decide⟩ 39 (by decide) (by decide) (hs 39 (by decide))
  | 41, _, ht => fun hs => wit_WitnessesB_not_surv ⟨29, by decide⟩ ⟨41, by decide⟩ 33 (by decide) (by decide) (hs 33 (by decide))
  | 42, _, ht => fun hs => wit_WitnessesB_not_surv ⟨31, by decide⟩ ⟨42, by decide⟩ 72 (by decide) (by decide) (hs 72 (by decide))
  | 43, _, ht => fun hs => wit_WitnessesB_not_surv ⟨33, by decide⟩ ⟨43, by decide⟩ 43 (by decide) (by decide) (hs 43 (by decide))
  | 44, _, ht => fun hs => wit_WitnessesB_not_surv ⟨35, by decide⟩ ⟨44, by decide⟩ 91 (by decide) (by decide) (hs 91 (by decide))
  | 45, _, ht => fun hs => wit_WitnessesC_not_surv ⟨0, by decide⟩ ⟨45, by decide⟩ 1 (by decide) (by decide) (hs 1 (by decide))
  | 46, _, ht => fun hs => wit_WitnessesC_not_surv ⟨2, by decide⟩ ⟨46, by decide⟩ 26 (by decide) (by decide) (hs 26 (by decide))
  | 47, _, ht => fun hs => wit_WitnessesC_not_surv ⟨4, by decide⟩ ⟨47, by decide⟩ 19 (by decide) (by decide) (hs 19 (by decide))
  | 48, _, ht => fun hs => wit_WitnessesC_not_surv ⟨6, by decide⟩ ⟨48, by decide⟩ 78 (by decide) (by decide) (hs 78 (by decide))
  | 49, _, ht => fun hs => wit_WitnessesC_not_surv ⟨8, by decide⟩ ⟨49, by decide⟩ 93 (by decide) (by decide) (hs 93 (by decide))
  | 50, _, ht => fun hs => wit_WitnessesC_not_surv ⟨10, by decide⟩ ⟨50, by decide⟩ 72 (by decide) (by decide) (hs 72 (by decide))
  | 51, _, ht => fun hs => wit_WitnessesC_not_surv ⟨12, by decide⟩ ⟨51, by decide⟩ 3 (by decide) (by decide) (hs 3 (by decide))
  | 52, _, ht => fun hs => wit_WitnessesC_not_surv ⟨14, by decide⟩ ⟨52, by decide⟩ 19 (by decide) (by decide) (hs 19 (by decide))
  | 53, _, ht => fun hs => wit_WitnessesC_not_surv ⟨16, by decide⟩ ⟨53, by decide⟩ 91 (by decide) (by decide) (hs 91 (by decide))
  | 54, _, ht => fun hs => wit_WitnessesC_not_surv ⟨17, by decide⟩ ⟨54, by decide⟩ 49 (by decide) (by decide) (hs 49 (by decide))
  | 55, _, ht => fun hs => wit_WitnessesC_not_surv ⟨19, by decide⟩ ⟨55, by decide⟩ 12 (by decide) (by decide) (hs 12 (by decide))
  | 56, _, ht => fun hs => wit_WitnessesC_not_surv ⟨21, by decide⟩ ⟨56, by decide⟩ 6 (by decide) (by decide) (hs 6 (by decide))
  | 57, _, ht => fun hs => wit_WitnessesC_not_surv ⟨23, by decide⟩ ⟨57, by decide⟩ 12 (by decide) (by decide) (hs 12 (by decide))
  | 58, _, ht => fun hs => wit_WitnessesC_not_surv ⟨25, by decide⟩ ⟨58, by decide⟩ 25 (by decide) (by decide) (hs 25 (by decide))
  | 59, _, ht => fun hs => wit_WitnessesC_not_surv ⟨27, by decide⟩ ⟨59, by decide⟩ 3 (by decide) (by decide) (hs 3 (by decide))
  | 60, _, ht => fun hs => wit_WitnessesC_not_surv ⟨29, by decide⟩ ⟨60, by decide⟩ 9 (by decide) (by decide) (hs 9 (by decide))
  | 61, _, ht => fun hs => wit_WitnessesC_not_surv ⟨31, by decide⟩ ⟨61, by decide⟩ 53 (by decide) (by decide) (hs 53 (by decide))
  | 62, _, ht => fun hs => wit_WitnessesC_not_surv ⟨33, by decide⟩ ⟨62, by decide⟩ 69 (by decide) (by decide) (hs 69 (by decide))
  | 63, _, ht => fun hs => wit_WitnessesC_not_surv ⟨35, by decide⟩ ⟨63, by decide⟩ 12 (by decide) (by decide) (hs 12 (by decide))
  | _ + 64, htv, _ => absurd htv (by omega)

lemma strong_iff_mem (t : Fin 64) : strongP (tableOfIdx t) ↔ t ∈ strongFin := by
  constructor
  · intro hs; by_contra h; exact not_strong_of_not_mem t h hs
  · intro hm
    apply strong_of_mem
    simp only [strongFin, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide

lemma two_vuln_of_other (t : Fin 64) (ht : t ∉ strongFin ∧ t ∉ oneFin) :
    ∃ e1 ∈ I, ∃ e2 ∈ I, e1 ≠ e2 ∧ ¬ survivesP (tableOfIdx t) e1 ∧ ¬ survivesP (tableOfIdx t) e2 := by
  rcases t with ⟨tv, htv⟩
  exact match tv, htv, ht with
  | 0, _, ht => False.elim (ht.2 (by simp [oneFin]))
  | 1, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨1, by decide⟩ ⟨1, by decide⟩ 41 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨2, by decide⟩ ⟨1, by decide⟩ 85 (by decide) (by decide)
      exact ⟨41, by decide, 85, by decide, by decide, h1, h2⟩
  | 2, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨3, by decide⟩ ⟨2, by decide⟩ 0 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨4, by decide⟩ ⟨2, by decide⟩ 33 (by decide) (by decide)
      exact ⟨0, by decide, 33, by decide, by decide, h1, h2⟩
  | 3, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨5, by decide⟩ ⟨3, by decide⟩ 16 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨6, by decide⟩ ⟨3, by decide⟩ 53 (by decide) (by decide)
      exact ⟨16, by decide, 53, by decide, by decide, h1, h2⟩
  | 4, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨7, by decide⟩ ⟨4, by decide⟩ 53 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨8, by decide⟩ ⟨4, by decide⟩ 87 (by decide) (by decide)
      exact ⟨53, by decide, 87, by decide, by decide, h1, h2⟩
  | 5, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨9, by decide⟩ ⟨5, by decide⟩ 11 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨10, by decide⟩ ⟨5, by decide⟩ 131 (by decide) (by decide)
      exact ⟨11, by decide, 131, by decide, by decide, h1, h2⟩
  | 6, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨11, by decide⟩ ⟨6, by decide⟩ 31 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨12, by decide⟩ ⟨6, by decide⟩ 33 (by decide) (by decide)
      exact ⟨31, by decide, 33, by decide, by decide, h1, h2⟩
  | 7, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨13, by decide⟩ ⟨7, by decide⟩ 63 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨14, by decide⟩ ⟨7, by decide⟩ 91 (by decide) (by decide)
      exact ⟨63, by decide, 91, by decide, by decide, h1, h2⟩
  | 8, _, ht => False.elim (ht.1 (by simp [strongFin]))
  | 9, _, ht => False.elim (ht.1 (by simp [strongFin]))
  | 10, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨15, by decide⟩ ⟨10, by decide⟩ 0 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨16, by decide⟩ ⟨10, by decide⟩ 33 (by decide) (by decide)
      exact ⟨0, by decide, 33, by decide, by decide, h1, h2⟩
  | 11, _, ht => False.elim (ht.2 (by simp [oneFin]))
  | 12, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨18, by decide⟩ ⟨12, by decide⟩ 10 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨19, by decide⟩ ⟨12, by decide⟩ 66 (by decide) (by decide)
      exact ⟨10, by decide, 66, by decide, by decide, h1, h2⟩
  | 13, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨20, by decide⟩ ⟨13, by decide⟩ 125 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨21, by decide⟩ ⟨13, by decide⟩ 164 (by decide) (by decide)
      exact ⟨125, by decide, 164, by decide, by decide, h1, h2⟩
  | 14, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨22, by decide⟩ ⟨14, by decide⟩ 33 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨23, by decide⟩ ⟨14, by decide⟩ 73 (by decide) (by decide)
      exact ⟨33, by decide, 73, by decide, by decide, h1, h2⟩
  | 15, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨24, by decide⟩ ⟨15, by decide⟩ 91 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨25, by decide⟩ ⟨15, by decide⟩ 105 (by decide) (by decide)
      exact ⟨91, by decide, 105, by decide, by decide, h1, h2⟩
  | 16, _, ht => False.elim (ht.2 (by simp [oneFin]))
  | 17, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨27, by decide⟩ ⟨17, by decide⟩ 93 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨28, by decide⟩ ⟨17, by decide⟩ 159 (by decide) (by decide)
      exact ⟨93, by decide, 159, by decide, by decide, h1, h2⟩
  | 18, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨29, by decide⟩ ⟨18, by decide⟩ 33 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨30, by decide⟩ ⟨18, by decide⟩ 39 (by decide) (by decide)
      exact ⟨33, by decide, 39, by decide, by decide, h1, h2⟩
  | 19, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨31, by decide⟩ ⟨19, by decide⟩ 145 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨32, by decide⟩ ⟨19, by decide⟩ 175 (by decide) (by decide)
      exact ⟨145, by decide, 175, by decide, by decide, h1, h2⟩
  | 20, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨33, by decide⟩ ⟨20, by decide⟩ 66 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨34, by decide⟩ ⟨20, by decide⟩ 90 (by decide) (by decide)
      exact ⟨66, by decide, 90, by decide, by decide, h1, h2⟩
  | 21, _, ht => False.elim (ht.2 (by simp [oneFin]))
  | 22, _, ht => by
      have h1 := wit_WitnessesA_not_surv ⟨36, by decide⟩ ⟨22, by decide⟩ 23 (by decide) (by decide)
      have h2 := wit_WitnessesA_not_surv ⟨37, by decide⟩ ⟨22, by decide⟩ 33 (by decide) (by decide)
      exact ⟨23, by decide, 33, by decide, by decide, h1, h2⟩
  | 23, _, ht => False.elim (ht.1 (by simp [strongFin]))
  | 24, _, ht => False.elim (ht.1 (by simp [strongFin]))
  | 25, _, ht => False.elim (ht.1 (by simp [strongFin]))
  | 26, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨0, by decide⟩ ⟨26, by decide⟩ 33 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨1, by decide⟩ ⟨26, by decide⟩ 79 (by decide) (by decide)
      exact ⟨33, by decide, 79, by decide, by decide, h1, h2⟩
  | 27, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨2, by decide⟩ ⟨27, by decide⟩ 65 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨3, by decide⟩ ⟨27, by decide⟩ 146 (by decide) (by decide)
      exact ⟨65, by decide, 146, by decide, by decide, h1, h2⟩
  | 28, _, ht => False.elim (ht.2 (by simp [oneFin]))
  | 29, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨5, by decide⟩ ⟨29, by decide⟩ 93 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨6, by decide⟩ ⟨29, by decide⟩ 104 (by decide) (by decide)
      exact ⟨93, by decide, 104, by decide, by decide, h1, h2⟩
  | 30, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨7, by decide⟩ ⟨30, by decide⟩ 29 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨8, by decide⟩ ⟨30, by decide⟩ 33 (by decide) (by decide)
      exact ⟨29, by decide, 33, by decide, by decide, h1, h2⟩
  | 31, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨9, by decide⟩ ⟨31, by decide⟩ 29 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨10, by decide⟩ ⟨31, by decide⟩ 44 (by decide) (by decide)
      exact ⟨29, by decide, 44, by decide, by decide, h1, h2⟩
  | 32, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨11, by decide⟩ ⟨32, by decide⟩ 63 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨12, by decide⟩ ⟨32, by decide⟩ 166 (by decide) (by decide)
      exact ⟨63, by decide, 166, by decide, by decide, h1, h2⟩
  | 33, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨13, by decide⟩ ⟨33, by decide⟩ 12 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨14, by decide⟩ ⟨33, by decide⟩ 18 (by decide) (by decide)
      exact ⟨12, by decide, 18, by decide, by decide, h1, h2⟩
  | 34, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨15, by decide⟩ ⟨34, by decide⟩ 86 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨16, by decide⟩ ⟨34, by decide⟩ 177 (by decide) (by decide)
      exact ⟨86, by decide, 177, by decide, by decide, h1, h2⟩
  | 35, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨17, by decide⟩ ⟨35, by decide⟩ 105 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨18, by decide⟩ ⟨35, by decide⟩ 114 (by decide) (by decide)
      exact ⟨105, by decide, 114, by decide, by decide, h1, h2⟩
  | 36, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨19, by decide⟩ ⟨36, by decide⟩ 54 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨20, by decide⟩ ⟨36, by decide⟩ 85 (by decide) (by decide)
      exact ⟨54, by decide, 85, by decide, by decide, h1, h2⟩
  | 37, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨21, by decide⟩ ⟨37, by decide⟩ 3 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨22, by decide⟩ ⟨37, by decide⟩ 35 (by decide) (by decide)
      exact ⟨3, by decide, 35, by decide, by decide, h1, h2⟩
  | 38, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨23, by decide⟩ ⟨38, by decide⟩ 31 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨24, by decide⟩ ⟨38, by decide⟩ 72 (by decide) (by decide)
      exact ⟨31, by decide, 72, by decide, by decide, h1, h2⟩
  | 39, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨25, by decide⟩ ⟨39, by decide⟩ 3 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨26, by decide⟩ ⟨39, by decide⟩ 33 (by decide) (by decide)
      exact ⟨3, by decide, 33, by decide, by decide, h1, h2⟩
  | 40, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨27, by decide⟩ ⟨40, by decide⟩ 39 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨28, by decide⟩ ⟨40, by decide⟩ 160 (by decide) (by decide)
      exact ⟨39, by decide, 160, by decide, by decide, h1, h2⟩
  | 41, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨29, by decide⟩ ⟨41, by decide⟩ 33 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨30, by decide⟩ ⟨41, by decide⟩ 82 (by decide) (by decide)
      exact ⟨33, by decide, 82, by decide, by decide, h1, h2⟩
  | 42, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨31, by decide⟩ ⟨42, by decide⟩ 72 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨32, by decide⟩ ⟨42, by decide⟩ 4 (by decide) (by decide)
      exact ⟨72, by decide, 4, by decide, by decide, h1, h2⟩
  | 43, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨33, by decide⟩ ⟨43, by decide⟩ 43 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨34, by decide⟩ ⟨43, by decide⟩ 89 (by decide) (by decide)
      exact ⟨43, by decide, 89, by decide, by decide, h1, h2⟩
  | 44, _, ht => by
      have h1 := wit_WitnessesB_not_surv ⟨35, by decide⟩ ⟨44, by decide⟩ 91 (by decide) (by decide)
      have h2 := wit_WitnessesB_not_surv ⟨36, by decide⟩ ⟨44, by decide⟩ 159 (by decide) (by decide)
      exact ⟨91, by decide, 159, by decide, by decide, h1, h2⟩
  | 45, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨0, by decide⟩ ⟨45, by decide⟩ 1 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨1, by decide⟩ ⟨45, by decide⟩ 22 (by decide) (by decide)
      exact ⟨1, by decide, 22, by decide, by decide, h1, h2⟩
  | 46, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨2, by decide⟩ ⟨46, by decide⟩ 26 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨3, by decide⟩ ⟨46, by decide⟩ 44 (by decide) (by decide)
      exact ⟨26, by decide, 44, by decide, by decide, h1, h2⟩
  | 47, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨4, by decide⟩ ⟨47, by decide⟩ 19 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨5, by decide⟩ ⟨47, by decide⟩ 45 (by decide) (by decide)
      exact ⟨19, by decide, 45, by decide, by decide, h1, h2⟩
  | 48, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨6, by decide⟩ ⟨48, by decide⟩ 78 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨7, by decide⟩ ⟨48, by decide⟩ 153 (by decide) (by decide)
      exact ⟨78, by decide, 153, by decide, by decide, h1, h2⟩
  | 49, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨8, by decide⟩ ⟨49, by decide⟩ 93 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨9, by decide⟩ ⟨49, by decide⟩ 95 (by decide) (by decide)
      exact ⟨93, by decide, 95, by decide, by decide, h1, h2⟩
  | 50, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨10, by decide⟩ ⟨50, by decide⟩ 72 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨11, by decide⟩ ⟨50, by decide⟩ 88 (by decide) (by decide)
      exact ⟨72, by decide, 88, by decide, by decide, h1, h2⟩
  | 51, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨12, by decide⟩ ⟨51, by decide⟩ 3 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨13, by decide⟩ ⟨51, by decide⟩ 41 (by decide) (by decide)
      exact ⟨3, by decide, 41, by decide, by decide, h1, h2⟩
  | 52, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨14, by decide⟩ ⟨52, by decide⟩ 19 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨15, by decide⟩ ⟨52, by decide⟩ 21 (by decide) (by decide)
      exact ⟨19, by decide, 21, by decide, by decide, h1, h2⟩
  | 53, _, ht => False.elim (ht.2 (by simp [oneFin]))
  | 54, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨17, by decide⟩ ⟨54, by decide⟩ 49 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨18, by decide⟩ ⟨54, by decide⟩ 67 (by decide) (by decide)
      exact ⟨49, by decide, 67, by decide, by decide, h1, h2⟩
  | 55, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨19, by decide⟩ ⟨55, by decide⟩ 12 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨20, by decide⟩ ⟨55, by decide⟩ 16 (by decide) (by decide)
      exact ⟨12, by decide, 16, by decide, by decide, h1, h2⟩
  | _ + 64, htv, _ => absurd htv (by omega)
  | 56, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨21, by decide⟩ ⟨56, by decide⟩ 6 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨22, by decide⟩ ⟨56, by decide⟩ 62 (by decide) (by decide)
      exact ⟨6, by decide, 62, by decide, by decide, h1, h2⟩
  | 57, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨23, by decide⟩ ⟨57, by decide⟩ 12 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨24, by decide⟩ ⟨57, by decide⟩ 33 (by decide) (by decide)
      exact ⟨12, by decide, 33, by decide, by decide, h1, h2⟩
  | 58, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨25, by decide⟩ ⟨58, by decide⟩ 25 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨26, by decide⟩ ⟨58, by decide⟩ 27 (by decide) (by decide)
      exact ⟨25, by decide, 27, by decide, by decide, h1, h2⟩
  | 59, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨27, by decide⟩ ⟨59, by decide⟩ 3 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨28, by decide⟩ ⟨59, by decide⟩ 71 (by decide) (by decide)
      exact ⟨3, by decide, 71, by decide, by decide, h1, h2⟩
  | 60, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨29, by decide⟩ ⟨60, by decide⟩ 9 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨30, by decide⟩ ⟨60, by decide⟩ 60 (by decide) (by decide)
      exact ⟨9, by decide, 60, by decide, by decide, h1, h2⟩
  | 61, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨31, by decide⟩ ⟨61, by decide⟩ 53 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨32, by decide⟩ ⟨61, by decide⟩ 82 (by decide) (by decide)
      exact ⟨53, by decide, 82, by decide, by decide, h1, h2⟩
  | 62, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨33, by decide⟩ ⟨62, by decide⟩ 69 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨34, by decide⟩ ⟨62, by decide⟩ 72 (by decide) (by decide)
      exact ⟨69, by decide, 72, by decide, by decide, h1, h2⟩
  | 63, _, ht => by
      have h1 := wit_WitnessesC_not_surv ⟨35, by decide⟩ ⟨63, by decide⟩ 12 (by decide) (by decide)
      have h2 := wit_WitnessesC_not_surv ⟨36, by decide⟩ ⟨63, by decide⟩ 16 (by decide) (by decide)
      exact ⟨12, by decide, 16, by decide, by decide, h1, h2⟩

lemma oneVuln_of_mem (t : Fin 64) (ht : t ∈ oneFin) : oneVulnP (tableOfIdx t) := by
  simp only [oneFin, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · have hw := wit_WitnessesA_not_surv ⟨0, by decide⟩ ⟨0, by decide⟩ 133 (by decide) (by decide)
    have hs := survives_of_checkSimd ⟨0, by decide⟩ [133] (by decide) surv_one_0
    refine ⟨fun hst => hw (hst 133 (by decide)), 133, by decide, fun j hj => ?_⟩
    constructor
    · intro hns; by_contra hne
      exact hns (hs j hj (by simp [hne]))
    · intro hje; rw [hje]; exact hw
  · have hw := wit_WitnessesA_not_surv ⟨17, by decide⟩ ⟨11, by decide⟩ 87 (by decide) (by decide)
    have hs := survives_of_checkSimd ⟨11, by decide⟩ [87] (by decide) surv_one_11
    refine ⟨fun hst => hw (hst 87 (by decide)), 87, by decide, fun j hj => ?_⟩
    constructor
    · intro hns; by_contra hne
      exact hns (hs j hj (by simp [hne]))
    · intro hje; rw [hje]; exact hw
  · have hw := wit_WitnessesA_not_surv ⟨26, by decide⟩ ⟨16, by decide⟩ 97 (by decide) (by decide)
    have hs := survives_of_checkSimd ⟨16, by decide⟩ [97] (by decide) surv_one_16
    refine ⟨fun hst => hw (hst 97 (by decide)), 97, by decide, fun j hj => ?_⟩
    constructor
    · intro hns; by_contra hne
      exact hns (hs j hj (by simp [hne]))
    · intro hje; rw [hje]; exact hw
  · have hw := wit_WitnessesA_not_surv ⟨35, by decide⟩ ⟨21, by decide⟩ 85 (by decide) (by decide)
    have hs := survives_of_checkSimd ⟨21, by decide⟩ [85] (by decide) surv_one_21
    refine ⟨fun hst => hw (hst 85 (by decide)), 85, by decide, fun j hj => ?_⟩
    constructor
    · intro hns; by_contra hne
      exact hns (hs j hj (by simp [hne]))
    · intro hje; rw [hje]; exact hw
  · have hw := wit_WitnessesB_not_surv ⟨4, by decide⟩ ⟨28, by decide⟩ 142 (by decide) (by decide)
    have hs := survives_of_checkSimd ⟨28, by decide⟩ [142] (by decide) surv_one_28
    refine ⟨fun hst => hw (hst 142 (by decide)), 142, by decide, fun j hj => ?_⟩
    constructor
    · intro hns; by_contra hne
      exact hns (hs j hj (by simp [hne]))
    · intro hje; rw [hje]; exact hw
  · have hw := wit_WitnessesC_not_surv ⟨16, by decide⟩ ⟨53, by decide⟩ 91 (by decide) (by decide)
    have hs := survives_of_checkSimd ⟨53, by decide⟩ [91] (by decide) surv_one_53
    refine ⟨fun hst => hw (hst 91 (by decide)), 91, by decide, fun j hj => ?_⟩
    constructor
    · intro hns; by_contra hne
      exact hns (hs j hj (by simp [hne]))
    · intro hje; rw [hje]; exact hw

lemma oneVuln_iff_mem (t : Fin 64) : oneVulnP (tableOfIdx t) ↔ t ∈ oneFin := by
  constructor
  · intro ho
    by_contra hno
    by_cases hs : t ∈ strongFin
    · exact ho.1 ((strong_iff_mem t).mpr hs)
    · obtain ⟨e1, he1, e2, he2, hne, h1, h2⟩ := two_vuln_of_other t ⟨hs, hno⟩
      obtain ⟨_, e, _, he_iff⟩ := ho
      have eq1 : e1 = e := (he_iff e1 he1).mp h1
      have eq2 : e2 = e := (he_iff e2 he2).mp h2
      exact hne (eq1.trans eq2.symm)
  · exact oneVuln_of_mem t

lemma strongFin_card : strongFin.card = 5 := by decide
lemma oneFin_card : oneFin.card = 6 := by decide

end OA04Proof
