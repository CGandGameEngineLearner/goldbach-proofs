import Conjectures.TriangleLogSaving.Oa05.SurviveA
import Conjectures.TriangleLogSaving.Oa05.SurviveB
import Conjectures.TriangleLogSaving.Oa05.SurviveC
import Conjectures.TriangleLogSaving.Oa05.SurviveD
import Conjectures.TriangleLogSaving.Oa05.SurviveE
import Conjectures.TriangleLogSaving.Oa05.SurviveF
import Conjectures.TriangleLogSaving.Oa05.SurviveG
import Conjectures.TriangleLogSaving.Oa05.SurviveH
import Conjectures.TriangleLogSaving.Oa05.WitnessesA
import Conjectures.TriangleLogSaving.Oa05.WitnessesB
import Conjectures.TriangleLogSaving.Oa05.WitnessesC
import Conjectures.TriangleLogSaving.Oa05.WitnessesD
import Conjectures.TriangleLogSaving.Oa05.WitnessesE

namespace OA05Proof

open Finset

def certP (J : Finset ℕ) : Prop :=
  ∀ t : Fin 64, (∀ e ∈ J, survivesP (tableOfIdx t) e) → strongP (tableOfIdx t)

def minSetsL : List (List ℕ) :=
[
  [85],
  [87],
  [91],
  [97],
  [133],
  [142],
  [39, 160],
  [66, 90],
  [78, 153],
  [145, 175],
  [10, 66, 125],
  [11, 131, 160],
  [16, 53, 132],
  [65, 146, 178],
  [93, 95, 171],
  [93, 104, 143],
  [93, 159, 172],
  [105, 114, 118],
  [125, 164, 178],
  [1, 22, 26, 126],
  [9, 60, 96, 161],
  [43, 89, 118, 175],
  [12, 16, 45, 64, 111, 118],
  [63, 166, 173, 175, 176, 178],
  [12, 18, 107, 125, 134, 144, 172],
  [33, 79, 95, 96, 168, 172, 175],
  [3, 33, 39, 63, 81, 93, 118, 167],
  [19, 21, 64, 73, 76, 103, 176, 178],
  [23, 33, 60, 72, 79, 96, 172, 175],
  [33, 73, 79, 96, 105, 172, 174, 175],
  [33, 82, 95, 126, 128, 136, 147, 161],
  [26, 44, 50, 72, 73, 86, 96, 118, 126, 160, 172],
  [29, 44, 50, 66, 95, 96, 105, 113, 136, 159, 160],
  [12, 16, 33, 44, 45, 52, 72, 88, 90, 118, 131, 165]
]

def hitsAll34 (J : Finset ℕ) : Prop :=
  ∀ k : Fin 34, ∃ e ∈ J, e ∈ minSetsL.getD k.val []

lemma certP_iff_hitsAll34 (J : Finset ℕ) (hJ : J ⊆ I) : certP J ↔ hitsAll34 J := by
  constructor
  · intro hc k
    rcases k with ⟨kv, hkv⟩
    exact match kv, hkv with
  | 0, _ => by
      have hw := wit_WitnessesB_not_surv ⟨2, by decide⟩ ⟨21, by decide⟩ 85 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨21, by decide⟩) := fun hs => hw (hs 85 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨21, by decide⟩) e) := fun h => hns (hc ⟨21, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨21, by decide⟩ _ (by decide) surv_min_0 e heI
      have heM : e ∈ minSetsL.getD 0 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 1, _ => by
      have hw := wit_WitnessesA_not_surv ⟨13, by decide⟩ ⟨11, by decide⟩ 87 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨11, by decide⟩) := fun hs => hw (hs 87 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨11, by decide⟩) e) := fun h => hns (hc ⟨11, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨11, by decide⟩ _ (by decide) surv_min_1 e heI
      have heM : e ∈ minSetsL.getD 1 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 2, _ => by
      have hw := wit_WitnessesE_not_surv ⟨5, by decide⟩ ⟨53, by decide⟩ 91 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨53, by decide⟩) := fun hs => hw (hs 91 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨53, by decide⟩) e) := fun h => hns (hc ⟨53, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨53, by decide⟩ _ (by decide) surv_min_2 e heI
      have heM : e ∈ minSetsL.getD 2 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 3, _ => by
      have hw := wit_WitnessesA_not_surv ⟨29, by decide⟩ ⟨16, by decide⟩ 97 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨16, by decide⟩) := fun hs => hw (hs 97 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨16, by decide⟩) e) := fun h => hns (hc ⟨16, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨16, by decide⟩ _ (by decide) surv_min_3 e heI
      have heM : e ∈ minSetsL.getD 3 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 4, _ => by
      have hw := wit_WitnessesA_not_surv ⟨0, by decide⟩ ⟨0, by decide⟩ 133 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨0, by decide⟩) := fun hs => hw (hs 133 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨0, by decide⟩) e) := fun h => hns (hc ⟨0, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨0, by decide⟩ _ (by decide) surv_min_4 e heI
      have heM : e ∈ minSetsL.getD 4 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 5, _ => by
      have hw := wit_WitnessesB_not_surv ⟨21, by decide⟩ ⟨28, by decide⟩ 142 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨28, by decide⟩) := fun hs => hw (hs 142 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨28, by decide⟩) e) := fun h => hns (hc ⟨28, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨28, by decide⟩ _ (by decide) surv_min_5 e heI
      have heM : e ∈ minSetsL.getD 5 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 6, _ => by
      have hw := wit_WitnessesC_not_surv ⟨29, by decide⟩ ⟨40, by decide⟩ 39 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨40, by decide⟩) := fun hs => hw (hs 39 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨40, by decide⟩) e) := fun h => hns (hc ⟨40, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨40, by decide⟩ _ (by decide) surv_min_6 e heI
      have heM : e ∈ minSetsL.getD 6 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 7, _ => by
      have hw := wit_WitnessesB_not_surv ⟨0, by decide⟩ ⟨20, by decide⟩ 66 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨20, by decide⟩) := fun hs => hw (hs 66 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨20, by decide⟩) e) := fun h => hns (hc ⟨20, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨20, by decide⟩ _ (by decide) surv_min_7 e heI
      have heM : e ∈ minSetsL.getD 7 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 8, _ => by
      have hw := wit_WitnessesD_not_surv ⟨25, by decide⟩ ⟨48, by decide⟩ 78 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨48, by decide⟩) := fun hs => hw (hs 78 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨48, by decide⟩) e) := fun h => hns (hc ⟨48, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨48, by decide⟩ _ (by decide) surv_min_8 e heI
      have heM : e ∈ minSetsL.getD 8 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 9, _ => by
      have hw := wit_WitnessesA_not_surv ⟨34, by decide⟩ ⟨19, by decide⟩ 145 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨19, by decide⟩) := fun hs => hw (hs 145 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨19, by decide⟩) e) := fun h => hns (hc ⟨19, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨19, by decide⟩ _ (by decide) surv_min_9 e heI
      have heM : e ∈ minSetsL.getD 9 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 10, _ => by
      have hw := wit_WitnessesA_not_surv ⟨14, by decide⟩ ⟨12, by decide⟩ 10 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨12, by decide⟩) := fun hs => hw (hs 10 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨12, by decide⟩) e) := fun h => hns (hc ⟨12, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨12, by decide⟩ _ (by decide) surv_min_10 e heI
      have heM : e ∈ minSetsL.getD 10 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 11, _ => by
      have hw := wit_WitnessesA_not_surv ⟨7, by decide⟩ ⟨5, by decide⟩ 11 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨5, by decide⟩) := fun hs => hw (hs 11 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨5, by decide⟩) e) := fun h => hns (hc ⟨5, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨5, by decide⟩ _ (by decide) surv_min_11 e heI
      have heM : e ∈ minSetsL.getD 11 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 12, _ => by
      have hw := wit_WitnessesA_not_surv ⟨3, by decide⟩ ⟨3, by decide⟩ 16 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨3, by decide⟩) := fun hs => hw (hs 16 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨3, by decide⟩) e) := fun h => hns (hc ⟨3, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨3, by decide⟩ _ (by decide) surv_min_12 e heI
      have heM : e ∈ minSetsL.getD 12 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 13, _ => by
      have hw := wit_WitnessesB_not_surv ⟨18, by decide⟩ ⟨27, by decide⟩ 65 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨27, by decide⟩) := fun hs => hw (hs 65 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨27, by decide⟩) e) := fun h => hns (hc ⟨27, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨27, by decide⟩ _ (by decide) surv_min_13 e heI
      have heM : e ∈ minSetsL.getD 13 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 14, _ => by
      have hw := wit_WitnessesD_not_surv ⟨27, by decide⟩ ⟨49, by decide⟩ 93 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨49, by decide⟩) := fun hs => hw (hs 93 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨49, by decide⟩) e) := fun h => hns (hc ⟨49, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨49, by decide⟩ _ (by decide) surv_min_14 e heI
      have heM : e ∈ minSetsL.getD 14 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 15, _ => by
      have hw := wit_WitnessesB_not_surv ⟨22, by decide⟩ ⟨29, by decide⟩ 93 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨29, by decide⟩) := fun hs => hw (hs 93 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨29, by decide⟩) e) := fun h => hns (hc ⟨29, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨29, by decide⟩ _ (by decide) surv_min_15 e heI
      have heM : e ∈ minSetsL.getD 15 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 16, _ => by
      have hw := wit_WitnessesA_not_surv ⟨30, by decide⟩ ⟨17, by decide⟩ 93 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨17, by decide⟩) := fun hs => hw (hs 93 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨17, by decide⟩) e) := fun h => hns (hc ⟨17, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨17, by decide⟩ _ (by decide) surv_min_16 e heI
      have heM : e ∈ minSetsL.getD 16 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 17, _ => by
      have hw := wit_WitnessesC_not_surv ⟨15, by decide⟩ ⟨35, by decide⟩ 105 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨35, by decide⟩) := fun hs => hw (hs 105 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨35, by decide⟩) e) := fun h => hns (hc ⟨35, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨35, by decide⟩ _ (by decide) surv_min_17 e heI
      have heM : e ∈ minSetsL.getD 17 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 18, _ => by
      have hw := wit_WitnessesA_not_surv ⟨17, by decide⟩ ⟨13, by decide⟩ 125 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨13, by decide⟩) := fun hs => hw (hs 125 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨13, by decide⟩) e) := fun h => hns (hc ⟨13, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨13, by decide⟩ _ (by decide) surv_min_18 e heI
      have heM : e ∈ minSetsL.getD 18 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 19, _ => by
      have hw := wit_WitnessesD_not_surv ⟨9, by decide⟩ ⟨45, by decide⟩ 1 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨45, by decide⟩) := fun hs => hw (hs 1 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨45, by decide⟩) e) := fun h => hns (hc ⟨45, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨45, by decide⟩ _ (by decide) surv_min_19 e heI
      have heM : e ∈ minSetsL.getD 19 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 20, _ => by
      have hw := wit_WitnessesE_not_surv ⟨23, by decide⟩ ⟨60, by decide⟩ 9 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨60, by decide⟩) := fun hs => hw (hs 9 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨60, by decide⟩) e) := fun h => hns (hc ⟨60, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨60, by decide⟩ _ (by decide) surv_min_20 e heI
      have heM : e ∈ minSetsL.getD 20 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 21, _ => by
      have hw := wit_WitnessesD_not_surv ⟨4, by decide⟩ ⟨43, by decide⟩ 43 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨43, by decide⟩) := fun hs => hw (hs 43 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨43, by decide⟩) e) := fun h => hns (hc ⟨43, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨43, by decide⟩ _ (by decide) surv_min_21 e heI
      have heM : e ∈ minSetsL.getD 21 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 22, _ => by
      have hw := wit_WitnessesE_not_surv ⟨29, by decide⟩ ⟨63, by decide⟩ 12 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨63, by decide⟩) := fun hs => hw (hs 12 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨63, by decide⟩) e) := fun h => hns (hc ⟨63, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨63, by decide⟩ _ (by decide) surv_min_22 e heI
      have heM : e ∈ minSetsL.getD 22 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 23, _ => by
      have hw := wit_WitnessesC_not_surv ⟨1, by decide⟩ ⟨32, by decide⟩ 63 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨32, by decide⟩) := fun hs => hw (hs 63 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨32, by decide⟩) e) := fun h => hns (hc ⟨32, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨32, by decide⟩ _ (by decide) surv_min_23 e heI
      have heM : e ∈ minSetsL.getD 23 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 24, _ => by
      have hw := wit_WitnessesC_not_surv ⟨7, by decide⟩ ⟨33, by decide⟩ 12 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨33, by decide⟩) := fun hs => hw (hs 12 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨33, by decide⟩) e) := fun h => hns (hc ⟨33, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨33, by decide⟩ _ (by decide) surv_min_24 e heI
      have heM : e ∈ minSetsL.getD 24 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 25, _ => by
      have hw := wit_WitnessesB_not_surv ⟨11, by decide⟩ ⟨26, by decide⟩ 33 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨26, by decide⟩) := fun hs => hw (hs 33 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨26, by decide⟩) e) := fun h => hns (hc ⟨26, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨26, by decide⟩ _ (by decide) surv_min_25 e heI
      have heM : e ∈ minSetsL.getD 25 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 26, _ => by
      have hw := wit_WitnessesC_not_surv ⟨21, by decide⟩ ⟨39, by decide⟩ 3 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨39, by decide⟩) := fun hs => hw (hs 3 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨39, by decide⟩) e) := fun h => hns (hc ⟨39, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨39, by decide⟩ _ (by decide) surv_min_26 e heI
      have heM : e ∈ minSetsL.getD 26 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 27, _ => by
      have hw := wit_WitnessesD_not_surv ⟨32, by decide⟩ ⟨52, by decide⟩ 19 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨52, by decide⟩) := fun hs => hw (hs 19 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨52, by decide⟩) e) := fun h => hns (hc ⟨52, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨52, by decide⟩ _ (by decide) surv_min_27 e heI
      have heM : e ∈ minSetsL.getD 27 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 28, _ => by
      have hw := wit_WitnessesB_not_surv ⟨3, by decide⟩ ⟨22, by decide⟩ 23 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨22, by decide⟩) := fun hs => hw (hs 23 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨22, by decide⟩) e) := fun h => hns (hc ⟨22, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨22, by decide⟩ _ (by decide) surv_min_28 e heI
      have heM : e ∈ minSetsL.getD 28 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 29, _ => by
      have hw := wit_WitnessesA_not_surv ⟨20, by decide⟩ ⟨14, by decide⟩ 33 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨14, by decide⟩) := fun hs => hw (hs 33 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨14, by decide⟩) e) := fun h => hns (hc ⟨14, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨14, by decide⟩ _ (by decide) surv_min_29 e heI
      have heM : e ∈ minSetsL.getD 29 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 30, _ => by
      have hw := wit_WitnessesC_not_surv ⟨31, by decide⟩ ⟨41, by decide⟩ 33 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨41, by decide⟩) := fun hs => hw (hs 33 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨41, by decide⟩) e) := fun h => hns (hc ⟨41, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨41, by decide⟩ _ (by decide) surv_min_30 e heI
      have heM : e ∈ minSetsL.getD 30 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 31, _ => by
      have hw := wit_WitnessesD_not_surv ⟨13, by decide⟩ ⟨46, by decide⟩ 26 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨46, by decide⟩) := fun hs => hw (hs 26 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨46, by decide⟩) e) := fun h => hns (hc ⟨46, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨46, by decide⟩ _ (by decide) surv_min_31 e heI
      have heM : e ∈ minSetsL.getD 31 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 32, _ => by
      have hw := wit_WitnessesB_not_surv ⟨26, by decide⟩ ⟨31, by decide⟩ 29 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨31, by decide⟩) := fun hs => hw (hs 29 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨31, by decide⟩) e) := fun h => hns (hc ⟨31, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨31, by decide⟩ _ (by decide) surv_min_32 e heI
      have heM : e ∈ minSetsL.getD 32 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | 33, _ => by
      have hw := wit_WitnessesE_not_surv ⟨7, by decide⟩ ⟨55, by decide⟩ 12 (by decide) (by decide)
      have hns : ¬ strongP (tableOfIdx ⟨55, by decide⟩) := fun hs => hw (hs 12 (by decide))
      have hnotall : ¬ (∀ e ∈ J, survivesP (tableOfIdx ⟨55, by decide⟩) e) := fun h => hns (hc ⟨55, by decide⟩ h)
      push Not at hnotall
      obtain ⟨e, heJ, he_ns⟩ := hnotall
      have heI : e ∈ I := hJ heJ
      have hsurv := survives_of_checkSimd ⟨55, by decide⟩ _ (by decide) surv_min_33 e heI
      have heM : e ∈ minSetsL.getD 33 [] := by
        by_contra hnm; exact he_ns (hsurv hnm)
      exact ⟨e, heJ, heM⟩
  | _ + 34, hkv => absurd hkv (by omega)
  · intro hh t
    rcases t with ⟨tv, htv⟩
    exact match tv, htv with
  | 0, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨4, by decide⟩
      change e ∈ [133] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 133 heJ) (wit_WitnessesA_not_surv ⟨0, by decide⟩ ⟨0, by decide⟩ 133 (by decide) (by decide))
  | 1, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesA_not_surv ⟨1, by decide⟩ ⟨1, by decide⟩ 85 (by decide) (by decide))
  | 2, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesA_not_surv ⟨2, by decide⟩ ⟨2, by decide⟩ 85 (by decide) (by decide))
  | 3, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨12, by decide⟩
      change e ∈ [16, 53, 132] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 16 heJ) (wit_WitnessesA_not_surv ⟨3, by decide⟩ ⟨3, by decide⟩ 16 (by decide) (by decide))
      · subst h; exact absurd (hsurv 53 heJ) (wit_WitnessesA_not_surv ⟨4, by decide⟩ ⟨3, by decide⟩ 53 (by decide) (by decide))
      · subst h; exact absurd (hsurv 132 heJ) (wit_WitnessesA_not_surv ⟨5, by decide⟩ ⟨3, by decide⟩ 132 (by decide) (by decide))
  | 4, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨1, by decide⟩
      change e ∈ [87] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 87 heJ) (wit_WitnessesA_not_surv ⟨6, by decide⟩ ⟨4, by decide⟩ 87 (by decide) (by decide))
  | 5, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨11, by decide⟩
      change e ∈ [11, 131, 160] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 11 heJ) (wit_WitnessesA_not_surv ⟨7, by decide⟩ ⟨5, by decide⟩ 11 (by decide) (by decide))
      · subst h; exact absurd (hsurv 131 heJ) (wit_WitnessesA_not_surv ⟨8, by decide⟩ ⟨5, by decide⟩ 131 (by decide) (by decide))
      · subst h; exact absurd (hsurv 160 heJ) (wit_WitnessesA_not_surv ⟨9, by decide⟩ ⟨5, by decide⟩ 160 (by decide) (by decide))
  | 6, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesA_not_surv ⟨10, by decide⟩ ⟨6, by decide⟩ 85 (by decide) (by decide))
  | 7, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesA_not_surv ⟨11, by decide⟩ ⟨7, by decide⟩ 91 (by decide) (by decide))
  | 8, _ => fun _ e he => survives_of_checkSimd ⟨8, by decide⟩ [] (by decide) surv_strong_8 e he (by simp)
  | 9, _ => fun _ e he => survives_of_checkSimd ⟨9, by decide⟩ [] (by decide) surv_strong_9 e he (by simp)
  | 10, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨1, by decide⟩
      change e ∈ [87] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 87 heJ) (wit_WitnessesA_not_surv ⟨12, by decide⟩ ⟨10, by decide⟩ 87 (by decide) (by decide))
  | 11, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨1, by decide⟩
      change e ∈ [87] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 87 heJ) (wit_WitnessesA_not_surv ⟨13, by decide⟩ ⟨11, by decide⟩ 87 (by decide) (by decide))
  | 12, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨10, by decide⟩
      change e ∈ [10, 66, 125] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 10 heJ) (wit_WitnessesA_not_surv ⟨14, by decide⟩ ⟨12, by decide⟩ 10 (by decide) (by decide))
      · subst h; exact absurd (hsurv 66 heJ) (wit_WitnessesA_not_surv ⟨15, by decide⟩ ⟨12, by decide⟩ 66 (by decide) (by decide))
      · subst h; exact absurd (hsurv 125 heJ) (wit_WitnessesA_not_surv ⟨16, by decide⟩ ⟨12, by decide⟩ 125 (by decide) (by decide))
  | 13, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨18, by decide⟩
      change e ∈ [125, 164, 178] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 125 heJ) (wit_WitnessesA_not_surv ⟨17, by decide⟩ ⟨13, by decide⟩ 125 (by decide) (by decide))
      · subst h; exact absurd (hsurv 164 heJ) (wit_WitnessesA_not_surv ⟨18, by decide⟩ ⟨13, by decide⟩ 164 (by decide) (by decide))
      · subst h; exact absurd (hsurv 178 heJ) (wit_WitnessesA_not_surv ⟨19, by decide⟩ ⟨13, by decide⟩ 178 (by decide) (by decide))
  | 14, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨29, by decide⟩
      change e ∈ [33, 73, 79, 96, 105, 172, 174, 175] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 33 heJ) (wit_WitnessesA_not_surv ⟨20, by decide⟩ ⟨14, by decide⟩ 33 (by decide) (by decide))
      · subst h; exact absurd (hsurv 73 heJ) (wit_WitnessesA_not_surv ⟨21, by decide⟩ ⟨14, by decide⟩ 73 (by decide) (by decide))
      · subst h; exact absurd (hsurv 79 heJ) (wit_WitnessesA_not_surv ⟨22, by decide⟩ ⟨14, by decide⟩ 79 (by decide) (by decide))
      · subst h; exact absurd (hsurv 96 heJ) (wit_WitnessesA_not_surv ⟨23, by decide⟩ ⟨14, by decide⟩ 96 (by decide) (by decide))
      · subst h; exact absurd (hsurv 105 heJ) (wit_WitnessesA_not_surv ⟨24, by decide⟩ ⟨14, by decide⟩ 105 (by decide) (by decide))
      · subst h; exact absurd (hsurv 172 heJ) (wit_WitnessesA_not_surv ⟨25, by decide⟩ ⟨14, by decide⟩ 172 (by decide) (by decide))
      · subst h; exact absurd (hsurv 174 heJ) (wit_WitnessesA_not_surv ⟨26, by decide⟩ ⟨14, by decide⟩ 174 (by decide) (by decide))
      · subst h; exact absurd (hsurv 175 heJ) (wit_WitnessesA_not_surv ⟨27, by decide⟩ ⟨14, by decide⟩ 175 (by decide) (by decide))
  | 15, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesA_not_surv ⟨28, by decide⟩ ⟨15, by decide⟩ 91 (by decide) (by decide))
  | 16, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨3, by decide⟩
      change e ∈ [97] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 97 heJ) (wit_WitnessesA_not_surv ⟨29, by decide⟩ ⟨16, by decide⟩ 97 (by decide) (by decide))
  | 17, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨16, by decide⟩
      change e ∈ [93, 159, 172] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 93 heJ) (wit_WitnessesA_not_surv ⟨30, by decide⟩ ⟨17, by decide⟩ 93 (by decide) (by decide))
      · subst h; exact absurd (hsurv 159 heJ) (wit_WitnessesA_not_surv ⟨31, by decide⟩ ⟨17, by decide⟩ 159 (by decide) (by decide))
      · subst h; exact absurd (hsurv 172 heJ) (wit_WitnessesA_not_surv ⟨32, by decide⟩ ⟨17, by decide⟩ 172 (by decide) (by decide))
  | 18, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨1, by decide⟩
      change e ∈ [87] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 87 heJ) (wit_WitnessesA_not_surv ⟨33, by decide⟩ ⟨18, by decide⟩ 87 (by decide) (by decide))
  | 19, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨9, by decide⟩
      change e ∈ [145, 175] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h
      · subst h; exact absurd (hsurv 145 heJ) (wit_WitnessesA_not_surv ⟨34, by decide⟩ ⟨19, by decide⟩ 145 (by decide) (by decide))
      · subst h; exact absurd (hsurv 175 heJ) (wit_WitnessesA_not_surv ⟨35, by decide⟩ ⟨19, by decide⟩ 175 (by decide) (by decide))
  | 20, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨7, by decide⟩
      change e ∈ [66, 90] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h
      · subst h; exact absurd (hsurv 66 heJ) (wit_WitnessesB_not_surv ⟨0, by decide⟩ ⟨20, by decide⟩ 66 (by decide) (by decide))
      · subst h; exact absurd (hsurv 90 heJ) (wit_WitnessesB_not_surv ⟨1, by decide⟩ ⟨20, by decide⟩ 90 (by decide) (by decide))
  | 21, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesB_not_surv ⟨2, by decide⟩ ⟨21, by decide⟩ 85 (by decide) (by decide))
  | 22, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨28, by decide⟩
      change e ∈ [23, 33, 60, 72, 79, 96, 172, 175] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 23 heJ) (wit_WitnessesB_not_surv ⟨3, by decide⟩ ⟨22, by decide⟩ 23 (by decide) (by decide))
      · subst h; exact absurd (hsurv 33 heJ) (wit_WitnessesB_not_surv ⟨4, by decide⟩ ⟨22, by decide⟩ 33 (by decide) (by decide))
      · subst h; exact absurd (hsurv 60 heJ) (wit_WitnessesB_not_surv ⟨5, by decide⟩ ⟨22, by decide⟩ 60 (by decide) (by decide))
      · subst h; exact absurd (hsurv 72 heJ) (wit_WitnessesB_not_surv ⟨6, by decide⟩ ⟨22, by decide⟩ 72 (by decide) (by decide))
      · subst h; exact absurd (hsurv 79 heJ) (wit_WitnessesB_not_surv ⟨7, by decide⟩ ⟨22, by decide⟩ 79 (by decide) (by decide))
      · subst h; exact absurd (hsurv 96 heJ) (wit_WitnessesB_not_surv ⟨8, by decide⟩ ⟨22, by decide⟩ 96 (by decide) (by decide))
      · subst h; exact absurd (hsurv 172 heJ) (wit_WitnessesB_not_surv ⟨9, by decide⟩ ⟨22, by decide⟩ 172 (by decide) (by decide))
      · subst h; exact absurd (hsurv 175 heJ) (wit_WitnessesB_not_surv ⟨10, by decide⟩ ⟨22, by decide⟩ 175 (by decide) (by decide))
  | 23, _ => fun _ e he => survives_of_checkSimd ⟨23, by decide⟩ [] (by decide) surv_strong_23 e he (by simp)
  | 24, _ => fun _ e he => survives_of_checkSimd ⟨24, by decide⟩ [] (by decide) surv_strong_24 e he (by simp)
  | 25, _ => fun _ e he => survives_of_checkSimd ⟨25, by decide⟩ [] (by decide) surv_strong_25 e he (by simp)
  | 26, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨25, by decide⟩
      change e ∈ [33, 79, 95, 96, 168, 172, 175] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 33 heJ) (wit_WitnessesB_not_surv ⟨11, by decide⟩ ⟨26, by decide⟩ 33 (by decide) (by decide))
      · subst h; exact absurd (hsurv 79 heJ) (wit_WitnessesB_not_surv ⟨12, by decide⟩ ⟨26, by decide⟩ 79 (by decide) (by decide))
      · subst h; exact absurd (hsurv 95 heJ) (wit_WitnessesB_not_surv ⟨13, by decide⟩ ⟨26, by decide⟩ 95 (by decide) (by decide))
      · subst h; exact absurd (hsurv 96 heJ) (wit_WitnessesB_not_surv ⟨14, by decide⟩ ⟨26, by decide⟩ 96 (by decide) (by decide))
      · subst h; exact absurd (hsurv 168 heJ) (wit_WitnessesB_not_surv ⟨15, by decide⟩ ⟨26, by decide⟩ 168 (by decide) (by decide))
      · subst h; exact absurd (hsurv 172 heJ) (wit_WitnessesB_not_surv ⟨16, by decide⟩ ⟨26, by decide⟩ 172 (by decide) (by decide))
      · subst h; exact absurd (hsurv 175 heJ) (wit_WitnessesB_not_surv ⟨17, by decide⟩ ⟨26, by decide⟩ 175 (by decide) (by decide))
  | 27, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨13, by decide⟩
      change e ∈ [65, 146, 178] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 65 heJ) (wit_WitnessesB_not_surv ⟨18, by decide⟩ ⟨27, by decide⟩ 65 (by decide) (by decide))
      · subst h; exact absurd (hsurv 146 heJ) (wit_WitnessesB_not_surv ⟨19, by decide⟩ ⟨27, by decide⟩ 146 (by decide) (by decide))
      · subst h; exact absurd (hsurv 178 heJ) (wit_WitnessesB_not_surv ⟨20, by decide⟩ ⟨27, by decide⟩ 178 (by decide) (by decide))
  | 28, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨5, by decide⟩
      change e ∈ [142] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 142 heJ) (wit_WitnessesB_not_surv ⟨21, by decide⟩ ⟨28, by decide⟩ 142 (by decide) (by decide))
  | 29, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨15, by decide⟩
      change e ∈ [93, 104, 143] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 93 heJ) (wit_WitnessesB_not_surv ⟨22, by decide⟩ ⟨29, by decide⟩ 93 (by decide) (by decide))
      · subst h; exact absurd (hsurv 104 heJ) (wit_WitnessesB_not_surv ⟨23, by decide⟩ ⟨29, by decide⟩ 104 (by decide) (by decide))
      · subst h; exact absurd (hsurv 143 heJ) (wit_WitnessesB_not_surv ⟨24, by decide⟩ ⟨29, by decide⟩ 143 (by decide) (by decide))
  | 30, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesB_not_surv ⟨25, by decide⟩ ⟨30, by decide⟩ 91 (by decide) (by decide))
  | 31, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨32, by decide⟩
      change e ∈ [29, 44, 50, 66, 95, 96, 105, 113, 136, 159, 160] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 29 heJ) (wit_WitnessesB_not_surv ⟨26, by decide⟩ ⟨31, by decide⟩ 29 (by decide) (by decide))
      · subst h; exact absurd (hsurv 44 heJ) (wit_WitnessesB_not_surv ⟨27, by decide⟩ ⟨31, by decide⟩ 44 (by decide) (by decide))
      · subst h; exact absurd (hsurv 50 heJ) (wit_WitnessesB_not_surv ⟨28, by decide⟩ ⟨31, by decide⟩ 50 (by decide) (by decide))
      · subst h; exact absurd (hsurv 66 heJ) (wit_WitnessesB_not_surv ⟨29, by decide⟩ ⟨31, by decide⟩ 66 (by decide) (by decide))
      · subst h; exact absurd (hsurv 95 heJ) (wit_WitnessesB_not_surv ⟨30, by decide⟩ ⟨31, by decide⟩ 95 (by decide) (by decide))
      · subst h; exact absurd (hsurv 96 heJ) (wit_WitnessesB_not_surv ⟨31, by decide⟩ ⟨31, by decide⟩ 96 (by decide) (by decide))
      · subst h; exact absurd (hsurv 105 heJ) (wit_WitnessesB_not_surv ⟨32, by decide⟩ ⟨31, by decide⟩ 105 (by decide) (by decide))
      · subst h; exact absurd (hsurv 113 heJ) (wit_WitnessesB_not_surv ⟨33, by decide⟩ ⟨31, by decide⟩ 113 (by decide) (by decide))
      · subst h; exact absurd (hsurv 136 heJ) (wit_WitnessesB_not_surv ⟨34, by decide⟩ ⟨31, by decide⟩ 136 (by decide) (by decide))
      · subst h; exact absurd (hsurv 159 heJ) (wit_WitnessesB_not_surv ⟨35, by decide⟩ ⟨31, by decide⟩ 159 (by decide) (by decide))
      · subst h; exact absurd (hsurv 160 heJ) (wit_WitnessesC_not_surv ⟨0, by decide⟩ ⟨31, by decide⟩ 160 (by decide) (by decide))
  | 32, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨23, by decide⟩
      change e ∈ [63, 166, 173, 175, 176, 178] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h
      · subst h; exact absurd (hsurv 63 heJ) (wit_WitnessesC_not_surv ⟨1, by decide⟩ ⟨32, by decide⟩ 63 (by decide) (by decide))
      · subst h; exact absurd (hsurv 166 heJ) (wit_WitnessesC_not_surv ⟨2, by decide⟩ ⟨32, by decide⟩ 166 (by decide) (by decide))
      · subst h; exact absurd (hsurv 173 heJ) (wit_WitnessesC_not_surv ⟨3, by decide⟩ ⟨32, by decide⟩ 173 (by decide) (by decide))
      · subst h; exact absurd (hsurv 175 heJ) (wit_WitnessesC_not_surv ⟨4, by decide⟩ ⟨32, by decide⟩ 175 (by decide) (by decide))
      · subst h; exact absurd (hsurv 176 heJ) (wit_WitnessesC_not_surv ⟨5, by decide⟩ ⟨32, by decide⟩ 176 (by decide) (by decide))
      · subst h; exact absurd (hsurv 178 heJ) (wit_WitnessesC_not_surv ⟨6, by decide⟩ ⟨32, by decide⟩ 178 (by decide) (by decide))
  | 33, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨24, by decide⟩
      change e ∈ [12, 18, 107, 125, 134, 144, 172] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 12 heJ) (wit_WitnessesC_not_surv ⟨7, by decide⟩ ⟨33, by decide⟩ 12 (by decide) (by decide))
      · subst h; exact absurd (hsurv 18 heJ) (wit_WitnessesC_not_surv ⟨8, by decide⟩ ⟨33, by decide⟩ 18 (by decide) (by decide))
      · subst h; exact absurd (hsurv 107 heJ) (wit_WitnessesC_not_surv ⟨9, by decide⟩ ⟨33, by decide⟩ 107 (by decide) (by decide))
      · subst h; exact absurd (hsurv 125 heJ) (wit_WitnessesC_not_surv ⟨10, by decide⟩ ⟨33, by decide⟩ 125 (by decide) (by decide))
      · subst h; exact absurd (hsurv 134 heJ) (wit_WitnessesC_not_surv ⟨11, by decide⟩ ⟨33, by decide⟩ 134 (by decide) (by decide))
      · subst h; exact absurd (hsurv 144 heJ) (wit_WitnessesC_not_surv ⟨12, by decide⟩ ⟨33, by decide⟩ 144 (by decide) (by decide))
      · subst h; exact absurd (hsurv 172 heJ) (wit_WitnessesC_not_surv ⟨13, by decide⟩ ⟨33, by decide⟩ 172 (by decide) (by decide))
  | 34, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesC_not_surv ⟨14, by decide⟩ ⟨34, by decide⟩ 85 (by decide) (by decide))
  | 35, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨17, by decide⟩
      change e ∈ [105, 114, 118] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 105 heJ) (wit_WitnessesC_not_surv ⟨15, by decide⟩ ⟨35, by decide⟩ 105 (by decide) (by decide))
      · subst h; exact absurd (hsurv 114 heJ) (wit_WitnessesC_not_surv ⟨16, by decide⟩ ⟨35, by decide⟩ 114 (by decide) (by decide))
      · subst h; exact absurd (hsurv 118 heJ) (wit_WitnessesC_not_surv ⟨17, by decide⟩ ⟨35, by decide⟩ 118 (by decide) (by decide))
  | 36, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesC_not_surv ⟨18, by decide⟩ ⟨36, by decide⟩ 85 (by decide) (by decide))
  | 37, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesC_not_surv ⟨19, by decide⟩ ⟨37, by decide⟩ 91 (by decide) (by decide))
  | 38, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesC_not_surv ⟨20, by decide⟩ ⟨38, by decide⟩ 85 (by decide) (by decide))
  | 39, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨26, by decide⟩
      change e ∈ [3, 33, 39, 63, 81, 93, 118, 167] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 3 heJ) (wit_WitnessesC_not_surv ⟨21, by decide⟩ ⟨39, by decide⟩ 3 (by decide) (by decide))
      · subst h; exact absurd (hsurv 33 heJ) (wit_WitnessesC_not_surv ⟨22, by decide⟩ ⟨39, by decide⟩ 33 (by decide) (by decide))
      · subst h; exact absurd (hsurv 39 heJ) (wit_WitnessesC_not_surv ⟨23, by decide⟩ ⟨39, by decide⟩ 39 (by decide) (by decide))
      · subst h; exact absurd (hsurv 63 heJ) (wit_WitnessesC_not_surv ⟨24, by decide⟩ ⟨39, by decide⟩ 63 (by decide) (by decide))
      · subst h; exact absurd (hsurv 81 heJ) (wit_WitnessesC_not_surv ⟨25, by decide⟩ ⟨39, by decide⟩ 81 (by decide) (by decide))
      · subst h; exact absurd (hsurv 93 heJ) (wit_WitnessesC_not_surv ⟨26, by decide⟩ ⟨39, by decide⟩ 93 (by decide) (by decide))
      · subst h; exact absurd (hsurv 118 heJ) (wit_WitnessesC_not_surv ⟨27, by decide⟩ ⟨39, by decide⟩ 118 (by decide) (by decide))
      · subst h; exact absurd (hsurv 167 heJ) (wit_WitnessesC_not_surv ⟨28, by decide⟩ ⟨39, by decide⟩ 167 (by decide) (by decide))
  | 40, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨6, by decide⟩
      change e ∈ [39, 160] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h
      · subst h; exact absurd (hsurv 39 heJ) (wit_WitnessesC_not_surv ⟨29, by decide⟩ ⟨40, by decide⟩ 39 (by decide) (by decide))
      · subst h; exact absurd (hsurv 160 heJ) (wit_WitnessesC_not_surv ⟨30, by decide⟩ ⟨40, by decide⟩ 160 (by decide) (by decide))
  | 41, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨30, by decide⟩
      change e ∈ [33, 82, 95, 126, 128, 136, 147, 161] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 33 heJ) (wit_WitnessesC_not_surv ⟨31, by decide⟩ ⟨41, by decide⟩ 33 (by decide) (by decide))
      · subst h; exact absurd (hsurv 82 heJ) (wit_WitnessesC_not_surv ⟨32, by decide⟩ ⟨41, by decide⟩ 82 (by decide) (by decide))
      · subst h; exact absurd (hsurv 95 heJ) (wit_WitnessesC_not_surv ⟨33, by decide⟩ ⟨41, by decide⟩ 95 (by decide) (by decide))
      · subst h; exact absurd (hsurv 126 heJ) (wit_WitnessesC_not_surv ⟨34, by decide⟩ ⟨41, by decide⟩ 126 (by decide) (by decide))
      · subst h; exact absurd (hsurv 128 heJ) (wit_WitnessesC_not_surv ⟨35, by decide⟩ ⟨41, by decide⟩ 128 (by decide) (by decide))
      · subst h; exact absurd (hsurv 136 heJ) (wit_WitnessesD_not_surv ⟨0, by decide⟩ ⟨41, by decide⟩ 136 (by decide) (by decide))
      · subst h; exact absurd (hsurv 147 heJ) (wit_WitnessesD_not_surv ⟨1, by decide⟩ ⟨41, by decide⟩ 147 (by decide) (by decide))
      · subst h; exact absurd (hsurv 161 heJ) (wit_WitnessesD_not_surv ⟨2, by decide⟩ ⟨41, by decide⟩ 161 (by decide) (by decide))
  | 42, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨1, by decide⟩
      change e ∈ [87] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 87 heJ) (wit_WitnessesD_not_surv ⟨3, by decide⟩ ⟨42, by decide⟩ 87 (by decide) (by decide))
  | 43, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨21, by decide⟩
      change e ∈ [43, 89, 118, 175] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h
      · subst h; exact absurd (hsurv 43 heJ) (wit_WitnessesD_not_surv ⟨4, by decide⟩ ⟨43, by decide⟩ 43 (by decide) (by decide))
      · subst h; exact absurd (hsurv 89 heJ) (wit_WitnessesD_not_surv ⟨5, by decide⟩ ⟨43, by decide⟩ 89 (by decide) (by decide))
      · subst h; exact absurd (hsurv 118 heJ) (wit_WitnessesD_not_surv ⟨6, by decide⟩ ⟨43, by decide⟩ 118 (by decide) (by decide))
      · subst h; exact absurd (hsurv 175 heJ) (wit_WitnessesD_not_surv ⟨7, by decide⟩ ⟨43, by decide⟩ 175 (by decide) (by decide))
  | 44, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesD_not_surv ⟨8, by decide⟩ ⟨44, by decide⟩ 91 (by decide) (by decide))
  | 45, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨19, by decide⟩
      change e ∈ [1, 22, 26, 126] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h
      · subst h; exact absurd (hsurv 1 heJ) (wit_WitnessesD_not_surv ⟨9, by decide⟩ ⟨45, by decide⟩ 1 (by decide) (by decide))
      · subst h; exact absurd (hsurv 22 heJ) (wit_WitnessesD_not_surv ⟨10, by decide⟩ ⟨45, by decide⟩ 22 (by decide) (by decide))
      · subst h; exact absurd (hsurv 26 heJ) (wit_WitnessesD_not_surv ⟨11, by decide⟩ ⟨45, by decide⟩ 26 (by decide) (by decide))
      · subst h; exact absurd (hsurv 126 heJ) (wit_WitnessesD_not_surv ⟨12, by decide⟩ ⟨45, by decide⟩ 126 (by decide) (by decide))
  | 46, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨31, by decide⟩
      change e ∈ [26, 44, 50, 72, 73, 86, 96, 118, 126, 160, 172] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 26 heJ) (wit_WitnessesD_not_surv ⟨13, by decide⟩ ⟨46, by decide⟩ 26 (by decide) (by decide))
      · subst h; exact absurd (hsurv 44 heJ) (wit_WitnessesD_not_surv ⟨14, by decide⟩ ⟨46, by decide⟩ 44 (by decide) (by decide))
      · subst h; exact absurd (hsurv 50 heJ) (wit_WitnessesD_not_surv ⟨15, by decide⟩ ⟨46, by decide⟩ 50 (by decide) (by decide))
      · subst h; exact absurd (hsurv 72 heJ) (wit_WitnessesD_not_surv ⟨16, by decide⟩ ⟨46, by decide⟩ 72 (by decide) (by decide))
      · subst h; exact absurd (hsurv 73 heJ) (wit_WitnessesD_not_surv ⟨17, by decide⟩ ⟨46, by decide⟩ 73 (by decide) (by decide))
      · subst h; exact absurd (hsurv 86 heJ) (wit_WitnessesD_not_surv ⟨18, by decide⟩ ⟨46, by decide⟩ 86 (by decide) (by decide))
      · subst h; exact absurd (hsurv 96 heJ) (wit_WitnessesD_not_surv ⟨19, by decide⟩ ⟨46, by decide⟩ 96 (by decide) (by decide))
      · subst h; exact absurd (hsurv 118 heJ) (wit_WitnessesD_not_surv ⟨20, by decide⟩ ⟨46, by decide⟩ 118 (by decide) (by decide))
      · subst h; exact absurd (hsurv 126 heJ) (wit_WitnessesD_not_surv ⟨21, by decide⟩ ⟨46, by decide⟩ 126 (by decide) (by decide))
      · subst h; exact absurd (hsurv 160 heJ) (wit_WitnessesD_not_surv ⟨22, by decide⟩ ⟨46, by decide⟩ 160 (by decide) (by decide))
      · subst h; exact absurd (hsurv 172 heJ) (wit_WitnessesD_not_surv ⟨23, by decide⟩ ⟨46, by decide⟩ 172 (by decide) (by decide))
  | 47, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesD_not_surv ⟨24, by decide⟩ ⟨47, by decide⟩ 91 (by decide) (by decide))
  | 48, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨8, by decide⟩
      change e ∈ [78, 153] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h
      · subst h; exact absurd (hsurv 78 heJ) (wit_WitnessesD_not_surv ⟨25, by decide⟩ ⟨48, by decide⟩ 78 (by decide) (by decide))
      · subst h; exact absurd (hsurv 153 heJ) (wit_WitnessesD_not_surv ⟨26, by decide⟩ ⟨48, by decide⟩ 153 (by decide) (by decide))
  | 49, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨14, by decide⟩
      change e ∈ [93, 95, 171] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h
      · subst h; exact absurd (hsurv 93 heJ) (wit_WitnessesD_not_surv ⟨27, by decide⟩ ⟨49, by decide⟩ 93 (by decide) (by decide))
      · subst h; exact absurd (hsurv 95 heJ) (wit_WitnessesD_not_surv ⟨28, by decide⟩ ⟨49, by decide⟩ 95 (by decide) (by decide))
      · subst h; exact absurd (hsurv 171 heJ) (wit_WitnessesD_not_surv ⟨29, by decide⟩ ⟨49, by decide⟩ 171 (by decide) (by decide))
  | 50, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesD_not_surv ⟨30, by decide⟩ ⟨50, by decide⟩ 91 (by decide) (by decide))
  | 51, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesD_not_surv ⟨31, by decide⟩ ⟨51, by decide⟩ 91 (by decide) (by decide))
  | 52, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨27, by decide⟩
      change e ∈ [19, 21, 64, 73, 76, 103, 176, 178] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 19 heJ) (wit_WitnessesD_not_surv ⟨32, by decide⟩ ⟨52, by decide⟩ 19 (by decide) (by decide))
      · subst h; exact absurd (hsurv 21 heJ) (wit_WitnessesD_not_surv ⟨33, by decide⟩ ⟨52, by decide⟩ 21 (by decide) (by decide))
      · subst h; exact absurd (hsurv 64 heJ) (wit_WitnessesD_not_surv ⟨34, by decide⟩ ⟨52, by decide⟩ 64 (by decide) (by decide))
      · subst h; exact absurd (hsurv 73 heJ) (wit_WitnessesE_not_surv ⟨0, by decide⟩ ⟨52, by decide⟩ 73 (by decide) (by decide))
      · subst h; exact absurd (hsurv 76 heJ) (wit_WitnessesE_not_surv ⟨1, by decide⟩ ⟨52, by decide⟩ 76 (by decide) (by decide))
      · subst h; exact absurd (hsurv 103 heJ) (wit_WitnessesE_not_surv ⟨2, by decide⟩ ⟨52, by decide⟩ 103 (by decide) (by decide))
      · subst h; exact absurd (hsurv 176 heJ) (wit_WitnessesE_not_surv ⟨3, by decide⟩ ⟨52, by decide⟩ 176 (by decide) (by decide))
      · subst h; exact absurd (hsurv 178 heJ) (wit_WitnessesE_not_surv ⟨4, by decide⟩ ⟨52, by decide⟩ 178 (by decide) (by decide))
  | 53, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨2, by decide⟩
      change e ∈ [91] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 91 heJ) (wit_WitnessesE_not_surv ⟨5, by decide⟩ ⟨53, by decide⟩ 91 (by decide) (by decide))
  | 54, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨4, by decide⟩
      change e ∈ [133] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 133 heJ) (wit_WitnessesE_not_surv ⟨6, by decide⟩ ⟨54, by decide⟩ 133 (by decide) (by decide))
  | 55, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨33, by decide⟩
      change e ∈ [12, 16, 33, 44, 45, 52, 72, 88, 90, 118, 131, 165] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h | h | h | h | h | h | h
      · subst h; exact absurd (hsurv 12 heJ) (wit_WitnessesE_not_surv ⟨7, by decide⟩ ⟨55, by decide⟩ 12 (by decide) (by decide))
      · subst h; exact absurd (hsurv 16 heJ) (wit_WitnessesE_not_surv ⟨8, by decide⟩ ⟨55, by decide⟩ 16 (by decide) (by decide))
      · subst h; exact absurd (hsurv 33 heJ) (wit_WitnessesE_not_surv ⟨9, by decide⟩ ⟨55, by decide⟩ 33 (by decide) (by decide))
      · subst h; exact absurd (hsurv 44 heJ) (wit_WitnessesE_not_surv ⟨10, by decide⟩ ⟨55, by decide⟩ 44 (by decide) (by decide))
      · subst h; exact absurd (hsurv 45 heJ) (wit_WitnessesE_not_surv ⟨11, by decide⟩ ⟨55, by decide⟩ 45 (by decide) (by decide))
      · subst h; exact absurd (hsurv 52 heJ) (wit_WitnessesE_not_surv ⟨12, by decide⟩ ⟨55, by decide⟩ 52 (by decide) (by decide))
      · subst h; exact absurd (hsurv 72 heJ) (wit_WitnessesE_not_surv ⟨13, by decide⟩ ⟨55, by decide⟩ 72 (by decide) (by decide))
      · subst h; exact absurd (hsurv 88 heJ) (wit_WitnessesE_not_surv ⟨14, by decide⟩ ⟨55, by decide⟩ 88 (by decide) (by decide))
      · subst h; exact absurd (hsurv 90 heJ) (wit_WitnessesE_not_surv ⟨15, by decide⟩ ⟨55, by decide⟩ 90 (by decide) (by decide))
      · subst h; exact absurd (hsurv 118 heJ) (wit_WitnessesE_not_surv ⟨16, by decide⟩ ⟨55, by decide⟩ 118 (by decide) (by decide))
      · subst h; exact absurd (hsurv 131 heJ) (wit_WitnessesE_not_surv ⟨17, by decide⟩ ⟨55, by decide⟩ 131 (by decide) (by decide))
      · subst h; exact absurd (hsurv 165 heJ) (wit_WitnessesE_not_surv ⟨18, by decide⟩ ⟨55, by decide⟩ 165 (by decide) (by decide))
  | 56, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesE_not_surv ⟨19, by decide⟩ ⟨56, by decide⟩ 85 (by decide) (by decide))
  | 57, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesE_not_surv ⟨20, by decide⟩ ⟨57, by decide⟩ 85 (by decide) (by decide))
  | 58, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨4, by decide⟩
      change e ∈ [133] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 133 heJ) (wit_WitnessesE_not_surv ⟨21, by decide⟩ ⟨58, by decide⟩ 133 (by decide) (by decide))
  | 59, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨0, by decide⟩
      change e ∈ [85] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 85 heJ) (wit_WitnessesE_not_surv ⟨22, by decide⟩ ⟨59, by decide⟩ 85 (by decide) (by decide))
  | 60, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨20, by decide⟩
      change e ∈ [9, 60, 96, 161] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h
      · subst h; exact absurd (hsurv 9 heJ) (wit_WitnessesE_not_surv ⟨23, by decide⟩ ⟨60, by decide⟩ 9 (by decide) (by decide))
      · subst h; exact absurd (hsurv 60 heJ) (wit_WitnessesE_not_surv ⟨24, by decide⟩ ⟨60, by decide⟩ 60 (by decide) (by decide))
      · subst h; exact absurd (hsurv 96 heJ) (wit_WitnessesE_not_surv ⟨25, by decide⟩ ⟨60, by decide⟩ 96 (by decide) (by decide))
      · subst h; exact absurd (hsurv 161 heJ) (wit_WitnessesE_not_surv ⟨26, by decide⟩ ⟨60, by decide⟩ 161 (by decide) (by decide))
  | 61, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨1, by decide⟩
      change e ∈ [87] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 87 heJ) (wit_WitnessesE_not_surv ⟨27, by decide⟩ ⟨61, by decide⟩ 87 (by decide) (by decide))
  | 62, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨4, by decide⟩
      change e ∈ [133] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      subst heM; exact absurd (hsurv 133 heJ) (wit_WitnessesE_not_surv ⟨28, by decide⟩ ⟨62, by decide⟩ 133 (by decide) (by decide))
  | 63, _ => fun hsurv => by
      exfalso
      obtain ⟨e, heJ, heM⟩ := hh ⟨22, by decide⟩
      change e ∈ [12, 16, 45, 64, 111, 118] at heM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at heM
      rcases heM with h | h | h | h | h | h
      · subst h; exact absurd (hsurv 12 heJ) (wit_WitnessesE_not_surv ⟨29, by decide⟩ ⟨63, by decide⟩ 12 (by decide) (by decide))
      · subst h; exact absurd (hsurv 16 heJ) (wit_WitnessesE_not_surv ⟨30, by decide⟩ ⟨63, by decide⟩ 16 (by decide) (by decide))
      · subst h; exact absurd (hsurv 45 heJ) (wit_WitnessesE_not_surv ⟨31, by decide⟩ ⟨63, by decide⟩ 45 (by decide) (by decide))
      · subst h; exact absurd (hsurv 64 heJ) (wit_WitnessesE_not_surv ⟨32, by decide⟩ ⟨63, by decide⟩ 64 (by decide) (by decide))
      · subst h; exact absurd (hsurv 111 heJ) (wit_WitnessesE_not_surv ⟨33, by decide⟩ ⟨63, by decide⟩ 111 (by decide) (by decide))
      · subst h; exact absurd (hsurv 118 heJ) (wit_WitnessesE_not_surv ⟨34, by decide⟩ ⟨63, by decide⟩ 118 (by decide) (by decide))

-- 17 pairwise disjoint minimal blocks!
  | _ + 64, htv => absurd htv (by omega)
def disjBlocksL : List (List ℕ) :=
[
  [85],
  [87],
  [91],
  [97],
  [133],
  [142],
  [78, 153],
  [39, 160],
  [66, 90],
  [145, 175],
  [16, 53, 132],
  [65, 146, 178],
  [93, 104, 143],
  [105, 114, 118],
  [1, 22, 26, 126],
  [9, 60, 96, 161],
  [12, 18, 107, 125, 134, 144, 172]
]

def disjBlockMinIdx : List ℕ := [0, 1, 2, 3, 4, 5, 8, 6, 7, 9, 12, 13, 15, 17, 19, 20, 24]

lemma disjBlocks_eq_minSets :
    ∀ i : Fin 17, disjBlocksL.getD i.val [] = minSetsL.getD (disjBlockMinIdx.getD i.val 0) [] ∧
      disjBlockMinIdx.getD i.val 0 < 34 := by
  decide +kernel

lemma disjBlocks_disj :
    ∀ i j : Fin 17, i ≠ j →
      ∀ x ∈ disjBlocksL.getD i.val [], x ∉ disjBlocksL.getD j.val [] := by
  decide +kernel

def blockFS (i : Fin 17) : Finset ℕ := (disjBlocksL.getD i.val []).toFinset

def U17 : Finset ℕ := Finset.univ.biUnion blockFS

lemma blockFS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 17)) blockFS := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  exact disjBlocks_disj i j hij x (List.mem_toFinset.mp hxi) (List.mem_toFinset.mp hxj)

lemma hitsAll34_hits_block (J : Finset ℕ) (hh : hitsAll34 J) (i : Fin 17) :
    (J ∩ blockFS i).Nonempty := by
  have ⟨heq, hlt⟩ := disjBlocks_eq_minSets i
  obtain ⟨e, heJ, heM⟩ := hh ⟨disjBlockMinIdx.getD i.val 0, hlt⟩
  rw [← heq] at heM
  exact ⟨e, Finset.mem_inter.mpr ⟨heJ, List.mem_toFinset.mpr heM⟩⟩

lemma hitsAll34_card_ge17 (J : Finset ℕ) (hh : hitsAll34 J) : 17 ≤ J.card := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 17)) (fun i => J ∩ blockFS i) := by
    intro i _ j _ hij
    exact (blockFS_disj (Finset.mem_univ i) (Finset.mem_univ j) hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsub : Finset.univ.biUnion (fun i : Fin 17 => J ∩ blockFS i) ⊆ J := by
    intro x hx
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxi).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj] at hle
  have h1 : 17 = ∑ _i : Fin 17, 1 := by simp
  have h2 : ∑ _i : Fin 17, 1 ≤ ∑ i : Fin 17, (J ∩ blockFS i).card :=
    Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hitsAll34_hits_block J hh i)
  omega

-- Exact characterization of size-17 hitting sets via the 8 variable blocks (8064 tuples -> 700)!
def varB0 : List ℕ := [78, 153]
def varB1 : List ℕ := [66, 90]
def varB2 : List ℕ := [145, 175]
def varB3 : List ℕ := [16, 53, 132]
def varB4 : List ℕ := [105, 114, 118]
def varB5 : List ℕ := [1, 22, 26, 126]
def varB6 : List ℕ := [9, 60, 96, 161]
def varB7 : List ℕ := [12, 18, 107, 125, 134, 144, 172]

def codeToList (c : ℕ) : List ℕ :=
  let c0 := c % 2; let r0 := c / 2
  let c1 := r0 % 2; let r1 := r0 / 2
  let c2 := r1 % 2; let r2 := r1 / 2
  let c3 := r2 % 3; let r3 := r2 / 3
  let c4 := r3 % 3; let r4 := r3 / 3
  let c5 := r4 % 4; let r5 := r4 / 4
  let c6 := r5 % 4; let c7 := r5 / 4
  [85, 87, 91, 97, 133, 142, 160, 93, 178,
   varB0.getD c0 0, varB1.getD c1 0, varB2.getD c2 0, varB3.getD c3 0,
   varB4.getD c4 0, varB5.getD c5 0, varB6.getD c6 0, varB7.getD c7 0]

def codeToFS (c : Fin 8064) : Finset ℕ := (codeToList c.val).toFinset

def listMask : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| listMask xs

lemma listMask_testBit (L : List ℕ) (x : ℕ) : (listMask L).testBit x = true ↔ x ∈ L := by
  induction L with
  | nil => simp [listMask]
  | cons y ys ih =>
    simp only [listMask, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      ih, List.mem_cons]
    tauto

lemma ne_zero_iff_exists_testBit {m : ℕ} : m ≠ 0 ↔ ∃ x, m.testBit x = true := by
  constructor
  · intro h; by_contra hall; push Not at hall; apply h
    apply Nat.eq_of_testBit_eq; intro x; rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall x)
  · rintro ⟨x, hx⟩ h0; rw [h0, Nat.zero_testBit] at hx; cases hx

def minMasksL : List ℕ := minSetsL.map listMask
def forcedMask : ℕ := listMask [85, 87, 91, 97, 133, 142, 160, 93, 178]
def varBits0 : List ℕ := varB0.map (fun x => 2 ^ x)
def varBits1 : List ℕ := varB1.map (fun x => 2 ^ x)
def varBits2 : List ℕ := varB2.map (fun x => 2 ^ x)
def varBits3 : List ℕ := varB3.map (fun x => 2 ^ x)
def varBits4 : List ℕ := varB4.map (fun x => 2 ^ x)
def varBits5 : List ℕ := varB5.map (fun x => 2 ^ x)
def varBits6 : List ℕ := varB6.map (fun x => 2 ^ x)
def varBits7 : List ℕ := varB7.map (fun x => 2 ^ x)

def codeMask (c : ℕ) : ℕ :=
  let c0 := c % 2; let r0 := c / 2
  let c1 := r0 % 2; let r1 := r0 / 2
  let c2 := r1 % 2; let r2 := r1 / 2
  let c3 := r2 % 3; let r3 := r2 / 3
  let c4 := r3 % 3; let r4 := r3 / 3
  let c5 := r4 % 4; let r5 := r4 / 4
  let c6 := r5 % 4; let c7 := r5 / 4
  forcedMask |||
  varBits0.getD c0 0 ||| varBits1.getD c1 0 ||| varBits2.getD c2 0 ||| varBits3.getD c3 0 |||
  varBits4.getD c4 0 ||| varBits5.getD c5 0 ||| varBits6.getD c6 0 ||| varBits7.getD c7 0

def checkCode (c : ℕ) : Bool :=
  let m := codeMask c
  minMasksL.all fun s => (m &&& s) != 0

lemma varBits_getD_ok :
    (∀ k : Fin 2, varBits0.getD k.val 0 = 2 ^ (varB0.getD k.val 0)) ∧
    (∀ k : Fin 2, varBits1.getD k.val 0 = 2 ^ (varB1.getD k.val 0)) ∧
    (∀ k : Fin 2, varBits2.getD k.val 0 = 2 ^ (varB2.getD k.val 0)) ∧
    (∀ k : Fin 3, varBits3.getD k.val 0 = 2 ^ (varB3.getD k.val 0)) ∧
    (∀ k : Fin 3, varBits4.getD k.val 0 = 2 ^ (varB4.getD k.val 0)) ∧
    (∀ k : Fin 4, varBits5.getD k.val 0 = 2 ^ (varB5.getD k.val 0)) ∧
    (∀ k : Fin 4, varBits6.getD k.val 0 = 2 ^ (varB6.getD k.val 0)) ∧
    (∀ k : Fin 7, varBits7.getD k.val 0 = 2 ^ (varB7.getD k.val 0)) := by
  decide +kernel

lemma codeMask_testBit (c : Fin 8064) (x : ℕ) :
    (codeMask c.val).testBit x = true ↔ x ∈ codeToList c.val := by
  have hb := varBits_getD_ok
  have hc0 : c.val % 2 < 2 := by omega
  have hc1 : (c.val / 2) % 2 < 2 := by omega
  have hc2 : (c.val / 2 / 2) % 2 < 2 := by omega
  have hc3 : (c.val / 2 / 2 / 2) % 3 < 3 := by omega
  have hc4 : (c.val / 2 / 2 / 2 / 3) % 3 < 3 := by omega
  have hc5 : (c.val / 2 / 2 / 2 / 3 / 3) % 4 < 4 := by omega
  have hc6 : (c.val / 2 / 2 / 2 / 3 / 3 / 4) % 4 < 4 := by omega
  have hc7 : (c.val / 2 / 2 / 2 / 3 / 3 / 4 / 4) < 7 := by omega
  dsimp only [codeMask, codeToList]
  rw [hb.1 ⟨_, hc0⟩, hb.2.1 ⟨_, hc1⟩, hb.2.2.1 ⟨_, hc2⟩, hb.2.2.2.1 ⟨_, hc3⟩,
      hb.2.2.2.2.1 ⟨_, hc4⟩, hb.2.2.2.2.2.1 ⟨_, hc5⟩, hb.2.2.2.2.2.2.1 ⟨_, hc6⟩,
      hb.2.2.2.2.2.2.2 ⟨_, hc7⟩]
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
    forcedMask, listMask_testBit, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    rcases h with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
    · rcases h with h | h | h | h | h | h | h | h | h <;> simp [h]
    · simp [h.symm]
    · simp [h.symm]
    · simp [h.symm]
    · simp [h.symm]
    · simp [h.symm]
    · simp [h.symm]
    · simp [h.symm]
    · simp [h.symm]
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [h]

def codeBlocksL : List (List ℕ) :=
  [[85], [87], [91], [97], [133], [142], [160], [93], [178],
   varB0, varB1, varB2, varB3, varB4, varB5, varB6, varB7]

lemma codeBlocks_disj_lt :
    (∀ i : Fin 17, ∀ x ∈ codeBlocksL.getD i.val [], x < 179) ∧
    (∀ i j : Fin 17, i ≠ j →
      ∀ x ∈ codeBlocksL.getD i.val [], x ∉ codeBlocksL.getD j.val []) := by
  decide +kernel

lemma varB_mem_getD :
    (∀ k : Fin 2, varB0.getD k.val 0 ∈ varB0) ∧
    (∀ k : Fin 2, varB1.getD k.val 0 ∈ varB1) ∧
    (∀ k : Fin 2, varB2.getD k.val 0 ∈ varB2) ∧
    (∀ k : Fin 3, varB3.getD k.val 0 ∈ varB3) ∧
    (∀ k : Fin 3, varB4.getD k.val 0 ∈ varB4) ∧
    (∀ k : Fin 4, varB5.getD k.val 0 ∈ varB5) ∧
    (∀ k : Fin 4, varB6.getD k.val 0 ∈ varB6) ∧
    (∀ k : Fin 7, varB7.getD k.val 0 ∈ varB7) := by
  decide +kernel

def countRange (start : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => countRange (start + 1) n (if checkCode start then acc + 1 else acc)

lemma countRange_eq (start len acc : ℕ) :
    countRange start len acc = acc + ((List.range len).countP fun r => checkCode (start + r)) := by
  induction len generalizing start acc with
  | zero => simp [countRange]
  | succ n ih =>
      rw [countRange, ih, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      simp only [add_zero, Function.comp_def]
      have hmap : (List.range n).countP (fun r => checkCode (start + (r + 1))) =
          (List.range n).countP (fun r => checkCode (start + 1 + r)) := by
        congr 1; funext r; congr 1; omega
      rw [hmap]
      cases checkCode start <;> (simp; try omega)

set_option maxHeartbeats 120000000 in
lemma goodCodes_c0 : countRange 0 1152 0 = 132 := by decide +kernel
set_option maxHeartbeats 120000000 in
lemma goodCodes_c1 : countRange 1152 1152 0 = 76 := by decide +kernel
set_option maxHeartbeats 120000000 in
lemma goodCodes_c2 : countRange 2304 1152 0 = 76 := by decide +kernel
set_option maxHeartbeats 120000000 in
lemma goodCodes_c3 : countRange 3456 1152 0 = 152 := by decide +kernel
set_option maxHeartbeats 120000000 in
lemma goodCodes_c4 : countRange 4608 1152 0 = 76 := by decide +kernel
set_option maxHeartbeats 120000000 in
lemma goodCodes_c5 : countRange 5760 1152 0 = 76 := by decide +kernel
set_option maxHeartbeats 120000000 in
lemma goodCodes_c6 : countRange 6912 1152 0 = 112 := by decide +kernel

lemma goodCodes_countP :
    (List.range 8064).countP checkCode = 700 := by
  have hsplit : ∀ a b : ℕ, (List.range (a + b)).countP checkCode =
      (List.range a).countP checkCode + (List.range b).countP (fun r => checkCode (a + r)) := by
    intro a b
    rw [List.range_add, List.countP_append, List.countP_map]; rfl
  have h0 := goodCodes_c0; rw [countRange_eq, zero_add] at h0
  have h1 := goodCodes_c1; rw [countRange_eq, zero_add] at h1
  have h2 := goodCodes_c2; rw [countRange_eq, zero_add] at h2
  have h3 := goodCodes_c3; rw [countRange_eq, zero_add] at h3
  have h4 := goodCodes_c4; rw [countRange_eq, zero_add] at h4
  have h5 := goodCodes_c5; rw [countRange_eq, zero_add] at h5
  have h6 := goodCodes_c6; rw [countRange_eq, zero_add] at h6
  have h0' : (List.range 1152).countP checkCode = 132 := by simpa using h0
  have s1 : (List.range 2304).countP checkCode = (List.range 1152).countP checkCode +
      (List.range 1152).countP (fun r => checkCode (1152 + r)) := hsplit 1152 1152
  have s2 : (List.range 3456).countP checkCode = (List.range 2304).countP checkCode +
      (List.range 1152).countP (fun r => checkCode (2304 + r)) := hsplit 2304 1152
  have s3 : (List.range 4608).countP checkCode = (List.range 3456).countP checkCode +
      (List.range 1152).countP (fun r => checkCode (3456 + r)) := hsplit 3456 1152
  have s4 : (List.range 5760).countP checkCode = (List.range 4608).countP checkCode +
      (List.range 1152).countP (fun r => checkCode (4608 + r)) := hsplit 4608 1152
  have s5 : (List.range 6912).countP checkCode = (List.range 5760).countP checkCode +
      (List.range 1152).countP (fun r => checkCode (5760 + r)) := hsplit 5760 1152
  have s6 : (List.range 8064).countP checkCode = (List.range 6912).countP checkCode +
      (List.range 1152).countP (fun r => checkCode (6912 + r)) := hsplit 6912 1152
  omega

lemma goodCodes_count :
    ((Finset.univ : Finset (Fin 8064)).filter fun c => checkCode c.val = true).card = 700 := by
  rw [← goodCodes_countP, List.countP_eq_length_filter]
  let S := ((List.range 8064).filter checkCode).toFinset
  have hS_card : S.card = ((List.range 8064).filter checkCode).length :=
    List.toFinset_card_of_nodup (List.nodup_range.filter _)
  rw [← hS_card]
  have hEq : ((Finset.univ : Finset (Fin 8064)).filter fun c => checkCode c.val = true).image Fin.val = S := by
    ext n
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c.isLt, hc⟩
    · rintro ⟨hn, hc⟩; exact ⟨⟨n, hn⟩, hc, rfl⟩
  rw [← hEq, Finset.card_image_of_injective _ Fin.val_injective]

lemma codeToList_blocks (c : Fin 8064) :
    let L := codeToList c.val
    L.length = 17 ∧
    ∀ i : Fin 17, L.getD i.val 0 ∈ codeBlocksL.getD i.val [] := by
  have hm := varB_mem_getD
  have hc0 : c.val % 2 < 2 := by omega
  have hc1 : (c.val / 2) % 2 < 2 := by omega
  have hc2 : (c.val / 2 / 2) % 2 < 2 := by omega
  have hc3 : (c.val / 2 / 2 / 2) % 3 < 3 := by omega
  have hc4 : (c.val / 2 / 2 / 2 / 3) % 3 < 3 := by omega
  have hc5 : (c.val / 2 / 2 / 2 / 3 / 3) % 4 < 4 := by omega
  have hc6 : (c.val / 2 / 2 / 2 / 3 / 3 / 4) % 4 < 4 := by omega
  have hc7 : (c.val / 2 / 2 / 2 / 3 / 3 / 4 / 4) < 7 := by omega
  refine ⟨rfl, fun i => ?_⟩
  fin_cases i
  · exact List.mem_singleton_self 85
  · exact List.mem_singleton_self 87
  · exact List.mem_singleton_self 91
  · exact List.mem_singleton_self 97
  · exact List.mem_singleton_self 133
  · exact List.mem_singleton_self 142
  · exact List.mem_singleton_self 160
  · exact List.mem_singleton_self 93
  · exact List.mem_singleton_self 178
  · exact hm.1 ⟨_, hc0⟩
  · exact hm.2.1 ⟨_, hc1⟩
  · exact hm.2.2.1 ⟨_, hc2⟩
  · exact hm.2.2.2.1 ⟨_, hc3⟩
  · exact hm.2.2.2.2.1 ⟨_, hc4⟩
  · exact hm.2.2.2.2.2.1 ⟨_, hc5⟩
  · exact hm.2.2.2.2.2.2.1 ⟨_, hc6⟩
  · exact hm.2.2.2.2.2.2.2 ⟨_, hc7⟩

lemma codeToList_nodup_lt (c : Fin 8064) :
    (codeToList c.val).Nodup ∧ (codeToList c.val).length = 17 ∧
      ∀ e ∈ codeToList c.val, e < 179 := by
  have ⟨hlen, hblk⟩ := codeToList_blocks c
  refine ⟨?_, hlen, ?_⟩
  · rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < 17 := by rw [← hlen]; exact i.isLt
    have hj : j.val < 17 := by rw [← hlen]; exact j.isLt
    by_contra hne
    have hne' : (⟨i.val, hi⟩ : Fin 17) ≠ ⟨j.val, hj⟩ := fun h => hne (Fin.ext (congrArg Fin.val h))
    have hmi := hblk ⟨i.val, hi⟩
    have hmj := hblk ⟨j.val, hj⟩
    dsimp only at hij
    rw [List.getD_eq_getElem _ _ i.isLt] at hmi
    rw [List.getD_eq_getElem _ _ j.isLt, ← hij] at hmj
    exact codeBlocks_disj_lt.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hne' _ hmi hmj
  · intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    have hk17 : k < 17 := by rw [← hlen]; exact hk
    have hmk := hblk ⟨k, hk17⟩
    rw [List.getD_eq_getElem _ _ hk] at hmk
    exact codeBlocks_disj_lt.1 ⟨k, hk17⟩ _ hmk

lemma codeToFS_card_sub (c : Fin 8064) : codeToFS c ∈ I.powersetCard 17 := by
  rw [Finset.mem_powersetCard]
  have ⟨hnd, hlen, hlt⟩ := codeToList_nodup_lt c
  refine ⟨fun e he => Finset.mem_range.mpr (hlt e (List.mem_toFinset.mp he)), ?_⟩
  rw [codeToFS, List.toFinset_card_of_nodup hnd, hlen]

lemma codeToFS_hits_iff (c : Fin 8064) : hitsAll34 (codeToFS c) ↔ checkCode c.val = true := by
  dsimp only [hitsAll34, checkCode, codeToFS, minMasksL]
  have hlen : minSetsL.length = 34 := by decide
  constructor
  · intro hh
    rw [List.all_eq_true]
    intro sm hsm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hsm
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
    obtain ⟨e, heFS, heM⟩ := hh ⟨k, by rw [← hlen]; exact hk⟩
    rw [List.getD_eq_getElem _ _ hk] at heM
    rw [bne_iff_ne, ne_zero_iff_exists_testBit]
    exact ⟨e, by rw [Nat.testBit_and, (codeMask_testBit c e).mpr (List.mem_toFinset.mp heFS),
      (listMask_testBit _ e).mpr heM]; rfl⟩
  · intro hc k
    have hsm : listMask (minSetsL.getD k.val []) ∈ minSetsL.map listMask := by
      refine List.mem_map.mpr ⟨minSetsL.getD k.val [], ?_, rfl⟩
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact k.isLt)]; exact List.getElem_mem _
    have hs := List.all_eq_true.mp hc _ hsm
    rw [bne_iff_ne, ne_zero_iff_exists_testBit] at hs
    obtain ⟨e, he⟩ := hs
    rw [Nat.testBit_and, Bool.and_eq_true] at he
    exact ⟨e, List.mem_toFinset.mpr ((codeMask_testBit c e).mp he.1), (listMask_testBit _ e).mp he.2⟩

lemma codeToFS_inj : Function.Injective codeToFS := by
  intro c1 c2 heq
  have h0 : ∀ a b : Fin 2, varB0.getD a.val 0 = varB0.getD b.val 0 → a = b := by decide
  have h1 : ∀ a b : Fin 2, varB1.getD a.val 0 = varB1.getD b.val 0 → a = b := by decide
  have h2 : ∀ a b : Fin 2, varB2.getD a.val 0 = varB2.getD b.val 0 → a = b := by decide
  have h3 : ∀ a b : Fin 3, varB3.getD a.val 0 = varB3.getD b.val 0 → a = b := by decide
  have h4 : ∀ a b : Fin 3, varB4.getD a.val 0 = varB4.getD b.val 0 → a = b := by decide
  have h5 : ∀ a b : Fin 4, varB5.getD a.val 0 = varB5.getD b.val 0 → a = b := by decide
  have h6 : ∀ a b : Fin 4, varB6.getD a.val 0 = varB6.getD b.val 0 → a = b := by decide
  have h7 : ∀ a b : Fin 7, varB7.getD a.val 0 = varB7.getD b.val 0 → a = b := by decide
  have hsame : ∀ i : Fin 17, (codeToList c1.val).getD i.val 0 = (codeToList c2.val).getD i.val 0 := by
    intro i
    have ⟨hl1, hb1⟩ := codeToList_blocks c1
    have ⟨hl2, hb2⟩ := codeToList_blocks c2
    have hmem1 : (codeToList c1.val).getD i.val 0 ∈ codeToFS c1 := by
      rw [codeToFS, List.mem_toFinset, List.getD_eq_getElem _ _ (by rw [hl1]; exact i.isLt)]
      exact List.getElem_mem _
    rw [heq, codeToFS, List.mem_toFinset] at hmem1
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hmem1
    have hj17 : j < 17 := by rw [← hl2]; exact hj
    have hmj := hb2 ⟨j, hj17⟩
    rw [List.getD_eq_getElem _ _ hj, hjeq] at hmj
    have hij : i = ⟨j, hj17⟩ := by
      by_contra hne
      exact codeBlocks_disj_lt.2 i ⟨j, hj17⟩ hne _ (hb1 i) hmj
    have hi_eq : i.val = j := congrArg Fin.val hij
    rw [← hjeq, List.getD_eq_getElem _ _ (by rw [hl2]; exact i.isLt)]
    congr 1; exact hi_eq.symm
  have e0 := congrArg Fin.val (h0 ⟨c1.val % 2, by omega⟩ ⟨c2.val % 2, by omega⟩ (hsame ⟨9, by decide⟩))
  have e1 := congrArg Fin.val (h1 ⟨(c1.val / 2) % 2, by omega⟩ ⟨(c2.val / 2) % 2, by omega⟩ (hsame ⟨10, by decide⟩))
  have e2 := congrArg Fin.val (h2 ⟨(c1.val / 2 / 2) % 2, by omega⟩ ⟨(c2.val / 2 / 2) % 2, by omega⟩ (hsame ⟨11, by decide⟩))
  have e3 := congrArg Fin.val (h3 ⟨(c1.val / 2 / 2 / 2) % 3, by omega⟩ ⟨(c2.val / 2 / 2 / 2) % 3, by omega⟩ (hsame ⟨12, by decide⟩))
  have e4 := congrArg Fin.val (h4 ⟨(c1.val / 2 / 2 / 2 / 3) % 3, by omega⟩ ⟨(c2.val / 2 / 2 / 2 / 3) % 3, by omega⟩ (hsame ⟨13, by decide⟩))
  have e5 := congrArg Fin.val (h5 ⟨(c1.val / 2 / 2 / 2 / 3 / 3) % 4, by omega⟩ ⟨(c2.val / 2 / 2 / 2 / 3 / 3) % 4, by omega⟩ (hsame ⟨14, by decide⟩))
  have e6 := congrArg Fin.val (h6 ⟨(c1.val / 2 / 2 / 2 / 3 / 3 / 4) % 4, by omega⟩ ⟨(c2.val / 2 / 2 / 2 / 3 / 3 / 4) % 4, by omega⟩ (hsame ⟨15, by decide⟩))
  have e7 := congrArg Fin.val (h7 ⟨c1.val / 2 / 2 / 2 / 3 / 3 / 4 / 4, by omega⟩ ⟨c2.val / 2 / 2 / 2 / 3 / 3 / 4 / 4, by omega⟩ (hsame ⟨16, by decide⟩))
  dsimp only at e0 e1 e2 e3 e4 e5 e6 e7
  exact Fin.ext (by omega)

lemma exists_code_of_card17 (J : Finset ℕ) (hcard : J.card = 17) (hh : hitsAll34 J) :
    ∃ c : Fin 8064, codeToFS c = J := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 17)) (fun i => J ∩ blockFS i) := by
    intro i _ j _ hij
    exact (blockFS_disj (Finset.mem_univ i) (Finset.mem_univ j) hij).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hsubU : Finset.univ.biUnion (fun i : Fin 17 => J ∩ blockFS i) ⊆ J := fun x hx => by
    obtain ⟨_, _, hxi⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hxi).1
  have hsum_ge : 17 ≤ (Finset.univ.biUnion (fun i : Fin 17 => J ∩ blockFS i)).card := by
    rw [Finset.card_biUnion hdisj]
    have h2 : ∑ _i : Fin 17, 1 ≤ ∑ i : Fin 17, (J ∩ blockFS i).card :=
      Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hitsAll34_hits_block J hh i)
    simpa using h2
  have hEqU : Finset.univ.biUnion (fun i : Fin 17 => J ∩ blockFS i) = J :=
    Finset.eq_of_subset_of_card_le hsubU (by omega)
  have hJ_sub_U : ∀ x ∈ J, x ∈ U17 := by
    intro x hx
    rw [← hEqU, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hxi⟩ := hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, (Finset.mem_inter.mp hxi).2⟩
  -- Pick one element from each block!
  have hpick : ∀ i : Fin 17, ∃ e ∈ J, e ∈ disjBlocksL.getD i.val [] := fun i => by
    obtain ⟨e, he⟩ := hitsAll34_hits_block J hh i
    exact ⟨e, (Finset.mem_inter.mp he).1, List.mem_toFinset.mp (Finset.mem_inter.mp he).2⟩
  -- 6 singleton blocks
  have h85 : 85 ∈ J := by obtain ⟨e, heJ, heB⟩ := hpick ⟨0, by decide⟩; change e ∈ [85] at heB; simp at heB; rwa [← heB]
  have h87 : 87 ∈ J := by obtain ⟨e, heJ, heB⟩ := hpick ⟨1, by decide⟩; change e ∈ [87] at heB; simp at heB; rwa [← heB]
  have h91 : 91 ∈ J := by obtain ⟨e, heJ, heB⟩ := hpick ⟨2, by decide⟩; change e ∈ [91] at heB; simp at heB; rwa [← heB]
  have h97 : 97 ∈ J := by obtain ⟨e, heJ, heB⟩ := hpick ⟨3, by decide⟩; change e ∈ [97] at heB; simp at heB; rwa [← heB]
  have h133 : 133 ∈ J := by obtain ⟨e, heJ, heB⟩ := hpick ⟨4, by decide⟩; change e ∈ [133] at heB; simp at heB; rwa [← heB]
  have h142 : 142 ∈ J := by obtain ⟨e, heJ, heB⟩ := hpick ⟨5, by decide⟩; change e ∈ [142] at heB; simp at heB; rwa [← heB]
  -- 3 forced elements via intersection with U17!
  have hU_mem : ∀ x : ℕ, x ∈ U17 ↔ x ∈ disjBlocksL.flatten := by
    intro x; simp only [U17, Finset.mem_biUnion, Finset.mem_univ, true_and, blockFS, List.mem_toFinset, List.mem_flatten]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨disjBlocksL.getD i.val [], ?_, hi⟩
      rw [List.getD_eq_getElem _ _ (by show i.val < 17; exact i.isLt)]; exact List.getElem_mem _
    · rintro ⟨L, hL, hxL⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hL
      exact ⟨⟨i, hi⟩, by rwa [List.getD_eq_getElem _ _ hi]⟩
  have hf160 : ∀ e ∈ minSetsL.getD 11 [], e ∈ disjBlocksL.flatten → e = 160 := by decide +kernel
  have hf93  : ∀ e ∈ minSetsL.getD 14 [],  e ∈ disjBlocksL.flatten → e = 93  := by decide +kernel
  have hf178 : ∀ e ∈ minSetsL.getD 27 [], e ∈ disjBlocksL.flatten → e = 178 := by decide +kernel
  have h160 : 160 ∈ J := by
    obtain ⟨e, heJ, heM⟩ := hh ⟨11, by decide⟩
    rwa [← hf160 e heM ((hU_mem e).mp (hJ_sub_U e heJ))]
  have h93 : 93 ∈ J := by
    obtain ⟨e, heJ, heM⟩ := hh ⟨14, by decide⟩
    rwa [← hf93 e heM ((hU_mem e).mp (hJ_sub_U e heJ))]
  have h178 : 178 ∈ J := by
    obtain ⟨e, heJ, heM⟩ := hh ⟨27, by decide⟩
    rwa [← hf178 e heM ((hU_mem e).mp (hJ_sub_U e heJ))]
  -- 8 variable block indices
  have hgetIdx : ∀ (L : List ℕ) (e : ℕ), e ∈ L → ∃ k < L.length, L.getD k 0 = e := fun L e he => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact ⟨k, hk, List.getD_eq_getElem _ _ hk⟩
  obtain ⟨e0, he0J, he0B⟩ := hpick ⟨6, by decide⟩
  obtain ⟨c0, hc0, hB0⟩ := hgetIdx varB0 e0 he0B
  obtain ⟨e1, he1J, he1B⟩ := hpick ⟨8, by decide⟩
  obtain ⟨c1, hc1, hB1⟩ := hgetIdx varB1 e1 he1B
  obtain ⟨e2, he2J, he2B⟩ := hpick ⟨9, by decide⟩
  obtain ⟨c2, hc2, hB2⟩ := hgetIdx varB2 e2 he2B
  obtain ⟨e3, he3J, he3B⟩ := hpick ⟨10, by decide⟩
  obtain ⟨c3, hc3, hB3⟩ := hgetIdx varB3 e3 he3B
  obtain ⟨e4, he4J, he4B⟩ := hpick ⟨13, by decide⟩
  obtain ⟨c4, hc4, hB4⟩ := hgetIdx varB4 e4 he4B
  obtain ⟨e5, he5J, he5B⟩ := hpick ⟨14, by decide⟩
  obtain ⟨c5, hc5, hB5⟩ := hgetIdx varB5 e5 he5B
  obtain ⟨e6, he6J, he6B⟩ := hpick ⟨15, by decide⟩
  obtain ⟨c6, hc6, hB6⟩ := hgetIdx varB6 e6 he6B
  obtain ⟨e7, he7J, he7B⟩ := hpick ⟨16, by decide⟩
  obtain ⟨c7, hc7, hB7⟩ := hgetIdx varB7 e7 he7B
  have hc0' : c0 < 2 := hc0; have hc1' : c1 < 2 := hc1; have hc2' : c2 < 2 := hc2
  have hc3' : c3 < 3 := hc3; have hc4' : c4 < 3 := hc4; have hc5' : c5 < 4 := hc5
  have hc6' : c6 < 4 := hc6; have hc7' : c7 < 7 := hc7
  let codeVal : ℕ := c0 + 2 * (c1 + 2 * (c2 + 2 * (c3 + 3 * (c4 + 3 * (c5 + 4 * (c6 + 4 * c7))))))
  have hcodeLt : codeVal < 8064 := by omega
  let c : Fin 8064 := ⟨codeVal, hcodeLt⟩
  refine ⟨c, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    have hlist : codeToList codeVal = [85, 87, 91, 97, 133, 142, 160, 93, 178,
        varB0.getD c0 0, varB1.getD c1 0, varB2.getD c2 0, varB3.getD c3 0,
        varB4.getD c4 0, varB5.getD c5 0, varB6.getD c6 0, varB7.getD c7 0] := by
      dsimp only [codeToList]
      have q0 : codeVal % 2 = c0 := by omega
      have q1 : (codeVal / 2) % 2 = c1 := by omega
      have q2 : (codeVal / 2 / 2) % 2 = c2 := by omega
      have q3 : (codeVal / 2 / 2 / 2) % 3 = c3 := by omega
      have q4 : (codeVal / 2 / 2 / 2 / 3) % 3 = c4 := by omega
      have q5 : (codeVal / 2 / 2 / 2 / 3 / 3) % 4 = c5 := by omega
      have q6 : (codeVal / 2 / 2 / 2 / 3 / 3 / 4) % 4 = c6 := by omega
      have q7 : (codeVal / 2 / 2 / 2 / 3 / 3 / 4 / 4) = c7 := by omega
      rw [q0, q1, q2, q3, q4, q5, q6, q7]
    rw [codeToFS, List.mem_toFinset] at hx
    change x ∈ codeToList codeVal at hx
    rw [hlist, hB0, hB1, hB2, hB3, hB4, hB5, hB6, hB7] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  · have hcc := (Finset.mem_powersetCard.mp (codeToFS_card_sub c)).2
    omega

instance (J : Finset ℕ) : Decidable (hitsAll34 J) := by
  unfold hitsAll34; infer_instance

lemma hitsAll34_card17_count :
    ((I.powersetCard 17).filter hitsAll34).card = 700 := by
  have hEq : (I.powersetCard 17).filter hitsAll34 =
      ((Finset.univ : Finset (Fin 8064)).filter fun c => checkCode c.val = true).image codeToFS := by
    ext J
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hJ17, hh⟩
      obtain ⟨c, rfl⟩ := exists_code_of_card17 J (Finset.mem_powersetCard.mp hJ17).2 hh
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, (codeToFS_hits_iff c).mp hh⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨codeToFS_card_sub c, (codeToFS_hits_iff c).mpr (Finset.mem_filter.mp hc).2⟩
  rw [hEq, Finset.card_image_of_injective _ codeToFS_inj, goodCodes_count]

end OA05Proof
