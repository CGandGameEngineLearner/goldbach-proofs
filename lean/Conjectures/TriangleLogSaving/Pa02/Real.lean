import Conjectures.TriangleLogSaving.Pa02.Bridge
import Conjectures.TriangleLogSaving.Pa02.Check0
import Conjectures.TriangleLogSaving.Pa02.Check1
import Conjectures.TriangleLogSaving.Pa02.Check2

namespace PA2.W
open PairErasure Finset OV2
open scoped Classical

noncomputable def readout (p i : ℕ) : ℝ := digit p i

theorem val (p a : ℕ) :
    obs (D.filter fun i => a.testBit i) (readout p) = (dot p a : ℝ) := by
  have h : ∑ i ∈ D, term p a i = dot p a := by
    rw [D,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
    rfl
  rw [← h,Int.cast_sum,obs]
  apply sum_congr rfl
  intro i hi
  simp only [readout,term,mem_filter,hi,true_and]
  split <;> simp

theorem row_val (p t : ℕ) : obs (row t) (readout p) = (dot p (code t) : ℝ) :=
  val p (code t)

theorem distinguish {p q : ℕ} (h : digit p 0 ≠ digit q 0) : ¬ eqD (readout p) (readout q) :=
  fun e => h (Int.cast_injective (e 0 (by decide)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 6500000 in
theorem realize {i j k a b u v w : ℕ} (h : cert i j k a b u v w) : qualifies (item i j k a) := by
  obtain ⟨hi,hj,hk,ha,hb,hp,huv,huw,hvw,h1,h2,all⟩ := h
  have hfix : OU02.winner a ∈ OU02.fixes := by
    rw [fix_list]
    exact mem_image_of_mem _ ha
  have htr : triad (readout u) (readout v) (readout w) := by
    refine ⟨fun x hx => Int.cast_pos.mpr (hp x (List.mem_range.mpr (mem_range.mp hx))).1,
      fun x hx => Int.cast_pos.mpr (hp x (List.mem_range.mpr (mem_range.mp hx))).2.1,
      fun x hx => Int.cast_pos.mpr (hp x (List.mem_range.mpr (mem_range.mp hx))).2.2,
      distinguish huv,distinguish huw,distinguish hvw,?_,?_⟩
    · intro U hU
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hU
      rw [row_val,row_val,← Int.cast_pow,← Int.cast_pow,(all t (List.mem_range.mpr
        (mem_range.mp ht))).1]
    · intro U hU
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hU
      rw [row_val,row_val,← Int.cast_pow,← Int.cast_pow,(all t (List.mem_range.mpr
        (mem_range.mp ht))).2.1]
  have hs : ({row i,row j,row k} : Finset (Finset ℕ)) ⊆ M :=
    insert_subset (mem_image_of_mem row hi) (insert_subset (mem_image_of_mem row hj)
      (singleton_subset_iff.mpr (mem_image_of_mem row hk)))
  unfold qualifies partialHit item
  refine ⟨⟨hs,hfix⟩,
    readout u,readout v,readout w,htr,?_,?_,?_⟩
  · change flex _ _ _ = {row i,row j,row k}
    ext U
    by_cases hm : U ∈ M
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
      have eq {s : ℕ} (hs' : s ∈ I) : row t = row s ↔ t = s :=
        ⟨fun he => PairErasure.inj ht hs' he,congrArg row⟩
      simp only [flex,diff,mem_union,mem_filter,hm,true_and,row_val,ne_eq,
        Int.cast_inj,mem_insert,mem_singleton,eq hi,eq hj,eq hk]
      exact (all t (List.mem_range.mpr (mem_range.mp ht))).2.2
    · have hn : U ∉ ({row i,row j,row k} : Finset (Finset ℕ)) := fun he => hm (hs he)
      simp only [flex,diff,mem_union,mem_filter,hm,false_and,or_self,hn]
  · change (obs (OU02.winner a) _)^2 = (obs (OU02.winner a) _)^2
    rw [hb,val,val,← Int.cast_pow,← Int.cast_pow,h1]
  · change (obs (OU02.winner a) _)^2 ≠ (obs (OU02.winner a) _)^2
    rw [hb,val,val,← Int.cast_pow,← Int.cast_pow]
    exact fun he => h2 (Int.cast_injective he)

set_option maxRecDepth 16384 in
theorem lower : ∀ p ∈ target, qualifies p := by
  intro p hp
  simp only [target,mem_insert,mem_singleton] at hp
  rcases hp with e|e|e
  · exact e.symm ▸ realize witness0
  · exact e.symm ▸ realize witness1
  · exact e.symm ▸ realize witness2

end PA2.W
