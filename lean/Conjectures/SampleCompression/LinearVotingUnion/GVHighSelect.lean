import Mathlib
import Conjectures.SampleCompression.LinearVotingUnion.GVHighHit
import Conjectures.SampleCompression.LinearVotingUnion.GVPairsReduce

namespace GV.High

open Finset

/-- A single table for all samples with a row displaying many separated changes. -/
theorem select {P : Type} [LinearOrder P] {k : ℕ} (hk : 1 ≤ k)
    (D : Bool → Finset P → P → Bool) :
    ∃ s : Finset P → Bool × Finset P,
      ∀ (S T R : Finset P) (i j : Bool), big k ≤ S.card →
        T ⊆ S → R ⊆ S → T.card ≤ k → R.card ≤ k →
        Pairs.Many S (D j R) (len k) →
          ∃ U ⊆ S, U.card = len k ∧ T ⊆ U ∧ s U = (i,T) := by
  classical
  obtain ⟨c,hc⟩ := palette hk
  refine ⟨pick D c, ?_⟩
  intro S T R i j hs ht hr ht' hr' hm
  obtain ⟨e,he,B,A,hB,hA,hq⟩ := Pairs.reduce ht hr ht' hr' hm hs
  have hb : B.card ≤ k := by
    rw [← card_image_of_injective _ e.injective,hB]
    exact ht'
  have ha : A.card ≤ k := by
    rw [← card_image_of_injective _ e.injective,hA]
    exact hr'
  let q : Trace k (big k) := view D e
  let r : Col k (big k) := (j,⟨A,ha⟩)
  have hqr : Pairs.Many univ (q r) (len k) := by
    change Pairs.Many univ (fun z => D j (A.image e) (e z)) (len k)
    rw [hA]
    exact hq
  obtain ⟨J,hJ⟩ := many_views q ⟨B,hb⟩ i r hqr
  obtain ⟨a,hmem,hcolor⟩ := hc (q,(i,J),⟨B,hb⟩) hJ
  obtain ⟨f,hf,hpull⟩ := (mem_options _ _).mp hmem
  change J.val.image f = B at hf
  change pull (view D e) f = a at hpull
  change c a = (i,J) at hcolor
  let g := f.trans e
  refine ⟨univ.image g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,_,rfl⟩ := mem_image.mp hx
    exact he (mem_image_of_mem e (mem_univ (f p)))
  · rw [card_image_of_injective _ g.injective, card_univ, Fintype.card_fin]
  · rw [← hB, ← hf, image_image]
    exact image_mono g (subset_univ J.val)
  · have hv : c (view D g) = (i,J) := by
      rw [view_comp] at hpull
      exact (congrArg c hpull).trans hcolor
    rw [pick_eq,readKey,hv]
    change (i,J.val.image (e ∘ f)) = (i,T)
    rw [← image_image,hf,hB]

end GV.High
