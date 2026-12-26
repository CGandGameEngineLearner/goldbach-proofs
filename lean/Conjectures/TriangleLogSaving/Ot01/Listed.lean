import Conjectures.TriangleLogSaving.Ot01.WDefs
import Conjectures.TriangleLogSaving.Ot01.TUCheck
import Conjectures.TriangleLogSaving.Ot01.Distinct

namespace OT01
open Finset

lemma cardH {n : ℕ} (hn : n ∈ budgets) : (H n).card = 11 := by
  rw [H, card_image_of_injOn (hinj hn)]
  exact (by decide +kernel : ∀ k ∈ budgets, (ix k).card = 11) n hn

lemma zeroA : A 0 = ({{12,142},{80,86,90},{83,119,132}} : Family) := by
  decide +kernel

lemma threeA : (A 0).card = 3 := by decide +kernel

set_option maxRecDepth 8192 in
lemma fourA {n : ℕ} (hn : n ∈ Ico 1 41) : (A n).card = 4 :=
  (by decide +kernel : ∀ k ∈ Ico 1 41, (A k).card = 4) n hn

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma countA : ((Ico 1 41).image A).card = 40 := by decide +kernel

/- Reading every bit recovers the original cut, so the mask image
   determines an arbitrary family without any subset hypothesis. -/
private lemma recover : Function.Injective (Finset.image mark) := by
  apply Finset.image_injective
  intro C U h
  ext x
  rw [← mem_mark, ← mem_mark, h]

lemma fromTriple {Y : Family} (h : Y.image mark = wTriple) : Y = A 0 := by
  apply recover
  rw [h]
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private lemma listed : ∀ F ∈ tPairs ∪ uPairs, ∀ J ∈ wPairs,
    ∃ n ∈ Ico 1 41, (A n).image mark = F ∪ J := by
  decide +kernel

lemma fromPair {Y : Family} {F J : Finset ℕ} (h : Y.image mark = F ∪ J)
    (f : F ∈ tPairs ∪ uPairs) (j : J ∈ wPairs) : Y ∈ (Ico 1 41).image A := by
  obtain ⟨n,hn,e⟩ := listed F f J j
  exact mem_image.mpr ⟨n,hn,recover (e.trans h.symm)⟩

end OT01
