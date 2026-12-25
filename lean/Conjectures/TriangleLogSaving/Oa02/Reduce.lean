import Conjectures.TriangleLogSaving.Oa02.Cases
open Finset
namespace WOa02

set_option maxHeartbeats 80000000 in
lemma subCert : (∀ U ∈ S1F, U ⊆ H1 ∧ U ⊆ D) ∧ (∀ U ∈ S2F, U ⊆ H2 ∧ U ⊆ D) ∧
    (∀ U ∈ S3F, U ⊆ H3 ∧ U ⊆ D) ∧ Disjoint (r0 94) (r0 95) ∧
    Disjoint (r0 138) (r0 140) ∧ Disjoint (r0 175) (r0 176) := by decide +kernel

def outside (z : Zed) (w : Wt) := ∀ i ∈ I \ F, lin (tab z i) w = 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma outside_iff (z : Zed) (hz : z ∈ space0) (w : Wt) :
    outside z w ↔ loose w ∧ lin z.1 w = 0 ∧ lin z.2.1 w = 0 ∧ lin z.2.2 w = 0 := by
  simp only [space0,mem_product] at hz
  obtain ⟨c1,c2,c3,d1,d2,d3⟩ := subCert
  have pair1 := lin_pair_inv H1 (r0 94) (r0 95) z.1 (H1 \ z.1) H_eqs.1 d1
    (union_sdiff_of_subset (c1 _ hz.1).1) disjoint_sdiff_self_right w
  have pair2 := lin_pair_inv H2 (r0 138) (r0 140) z.2.1 (H2 \ z.2.1) H_eqs.2.1 d2
    (union_sdiff_of_subset (c2 _ hz.2.1).1) disjoint_sdiff_self_right w
  have pair3 := lin_pair_inv H3 (r0 175) (r0 176) z.2.2 (H3 \ z.2.2) H_eqs.2.2 d3
    (union_sdiff_of_subset (c3 _ hz.2.2).1) disjoint_sdiff_self_right w
  constructor
  · intro h
    have a1 : lin z.1 w = 0 := by simpa [tab] using h 94 (by decide)
    have b1 : lin (H1 \ z.1) w = 0 := by simpa [tab] using h 95 (by decide)
    rw [a1,b1,add_zero] at pair1
    have a2 : lin z.2.1 w = 0 := by simpa [tab] using h 138 (by decide)
    have b2 : lin (H2 \ z.2.1) w = 0 := by simpa [tab] using h 140 (by decide)
    rw [a2,b2,add_zero] at pair2
    have a3 : lin z.2.2 w = 0 := by simpa [tab] using h 175 (by decide)
    have b3 : lin (H3 \ z.2.2) w = 0 := by simpa [tab] using h 176 (by decide)
    rw [a3,b3,add_zero] at pair3
    refine ⟨⟨?_,pair1,pair2,pair3⟩,a1,a2,a3⟩
    intro i hi
    obtain ⟨hfix,hf⟩ := mem_sdiff.mp hi
    rw [← tab_fix z hfix]; exact h i (mem_sdiff.mpr ⟨(mem_sdiff.mp hfix).1,hf⟩)
  · rintro ⟨⟨hk,s1,s2,s3⟩,a1,a2,a3⟩ i hi
    obtain ⟨hi,hf⟩ := mem_sdiff.mp hi
    by_cases hm : i ∈ modRows
    · simp only [modRows,mem_insert,mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa [tab] using a1
      · rw [s1,a1,zero_add] at pair1; simpa [tab] using pair1.symm
      · simpa [tab] using a2
      · rw [s2,a2,zero_add] at pair2; simpa [tab] using pair2.symm
      · simpa [tab] using a3
      · rw [s3,a3,zero_add] at pair3; simpa [tab] using pair3.symm
    · have hx : i ∈ Ifix := mem_sdiff.mpr ⟨hi,hm⟩
      rw [tab_fix z hx]; exact hk i (mem_sdiff.mpr ⟨hx,hf⟩)

def candidate (f : Bool) (z : Zed) : Prop := ∃ w : Wt, (∃ x ∈ D, w x ≠ 0) ∧ outside z w ∧
  (f = true → lin (r0 86) w ≠ 0 ∧ lin (r0 177) w ≠ 0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 32768 in
lemma reducePlane (f : Bool) (z : Zed) (hz : z ∈ space0) :
    candidate f z ↔ possible f (pr z.1) (pr z.2.1) (pr z.2.2) := by
  have hz' := hz; simp only [space0,mem_product] at hz'
  have u := (subCert.1 _ hz'.1).2
  have v := (subCert.2.1 _ hz'.2.1).2
  have t := (subCert.2.2.1 _ hz'.2.2).2
  constructor
  · rintro ⟨w,⟨x,hx,hn⟩,ho,hf⟩
    obtain ⟨hw,h1,h2,h3⟩ := (outside_iff z hz w).mp ho
    obtain ⟨a,b,he⟩ := spanning w hw
    have hl (U : Sub) := lin_ext U he
    refine ⟨a,b,?_,?_,?_,?_,?_⟩
    · by_cases ha : a = 0
      · right; intro hb; apply hn; rw [he x hx]; simp [blend,ha,hb]
      · exact .inl ha
    · intro g; have hg := hf g
      rw [hl _,hl _,(flip_blend a b).1,(flip_blend a b).2] at hg; exact hg
    · rw [← lin_blend a b _ u, ← hl]; exact h1
    · rw [← lin_blend a b _ v, ← hl]; exact h2
    · rw [← lin_blend a b _ t, ← hl]; exact h3
  · rintro ⟨a,b,hn,hf,h1,h2,h3⟩
    refine ⟨blend a b,?_,(outside_iff z hz _).mpr ⟨blendLoose a b,?_,?_,?_⟩,?_⟩
    · by_contra! h
      have hr := lin_zero (r0 86) h; have ht := lin_zero (r0 177) h
      rw [(flip_blend a b).1] at hr; rw [(flip_blend a b).2] at ht
      have hh := independent hr ht
      exact hn.elim (fun g => g hh.1) (fun g => g hh.2)
    · rw [lin_blend a b _ u]; exact h1
    · rw [lin_blend a b _ v]; exact h2
    · rw [lin_blend a b _ t]; exact h3
    · rw [(flip_blend a b).1,(flip_blend a b).2]; exact hf
end WOa02
