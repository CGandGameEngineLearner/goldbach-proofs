import Conjectures.TriangleLogSaving.Lc13.Defs

namespace LeafD
open Finset
open scoped Classical

private theorem avoidLarge (J : Finset ℕ) (C : Finset (Finset ℕ)) (m d : ℕ)
    (hm : 2*m ≤ J.card) (hc : C.card < 2^d)
    (hl : ∀ U ∈ C, U ⊆ J ∧ d < U.card) :
    ∃ T ⊆ J, m ≤ T.card ∧ ∀ U ∈ C, ¬ U ⊆ T := by
  let F := C.biUnion fun U => Icc U J
  have bound : F.card * 2^(d+1) ≤ C.card * 2^J.card := by
    calc
      _ ≤ (∑ U ∈ C, (Icc U J).card) * 2^(d+1) :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ ≤ ∑ _U ∈ C, 2^J.card := by
        rw [sum_mul]
        refine sum_le_sum fun U hU => ?_
        obtain ⟨h, h'⟩ := hl U hU
        have := card_le_card h
        rw [card_Icc_finset h, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ = _ := by simp
  have few : F.card + F.card < 2^J.card := by
    have h := bound.trans_lt (Nat.mul_lt_mul_of_pos_right hc (by positivity))
    rw [pow_succ, mul_left_comm F.card, mul_two] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have ex : ¬ J.powerset ⊆ F ∪ F.image (fun T => J \ T) := by
    intro h
    have h' := (card_le_card h).trans (card_union_le _ _)
    rw [card_powerset] at h'
    exact few.not_ge (h'.trans (Nat.add_le_add_left card_image_le _))
  obtain ⟨T,hT,hn⟩ := not_subset.mp ex
  have sub := mem_powerset.mp hT
  have ok : ∀ W : Finset ℕ, W ⊆ J → W ∉ F → ∀ U ∈ C, ¬ U ⊆ W :=
    fun W hw hnf U hu huw => hnf (mem_biUnion.mpr ⟨U,hu,mem_Icc.mpr ⟨huw,hw⟩⟩)
  by_cases ht : m ≤ T.card
  · exact ⟨T,sub,ht,ok _ sub fun h => hn (mem_union_left _ h)⟩
  · have := card_sdiff_add_card_eq_card sub
    refine ⟨J \ T, sdiff_subset, by omega, ok _ sdiff_subset ?_⟩
    exact fun h => hn (mem_union_right _ (mem_image.mpr ⟨_,h,Finset.sdiff_sdiff_eq_self sub⟩))

private theorem transferSum {m : ℕ} (e : Fin m ↪ ℕ) (a : Finset ℕ → ℝ)
    (T : Finset (Fin m)) :
    (∑ U ∈ T.powerset, a (U.map e)) = ∑ U ∈ (T.map e).powerset, a U := by
  refine sum_bij (fun U _ => U.map e) (fun U h => mem_powerset.mpr
    (map_subset_map.mpr (mem_powerset.mp h))) (fun _ _ _ _ h => (mapEmbedding e).injective h)
    ?_ (fun _ _ => rfl)
  intro W hw
  obtain ⟨U,hU,rfl⟩ := subset_map_iff.mp (mem_powerset.mp hw)
  exact ⟨U,mem_powerset.mpr hU,rfl⟩

theorem restrict_low {N s m : ℕ} (J : Finset ℕ) (hj : J ⊆ Finset.Icc 2 (D N)) (hs : ∀ p ∈ J, {p} ∈ B N) (he : ∅ ∈ B N) (hm : 2*m ≤ J.card) (hf : raw (D N) (B N) s) : delta m ≤ Nat.log 2 (s+1) + 1 := by
  obtain ⟨a,hbool,hval,hsize⟩ := hf
  let d := Nat.log 2 (s+1) + 1
  let C := J.powerset.filter fun U => d < U.card ∧ a U ≠ 0
  have hc : C.card < 2^d := by
    refine lt_of_le_of_lt (le_trans (card_le_card ?_) hsize)
      (lt_trans (Nat.lt_succ_self s) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s+1)))
    intro U hu
    obtain ⟨hU,hd,ha⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hU).trans hj),
      card_pos.mp (by omega) |>.ne_empty,ha⟩
  obtain ⟨T,hT,ht,hok⟩ := avoidLarge J C m d hm hc (by
    intro U hu
    obtain ⟨hU,hd,_⟩ := mem_filter.mp hu
    exact ⟨mem_powerset.mp hU,hd⟩)
  let e := (T.orderEmbOfCardLe ht).toEmbedding
  have em : ∀ i, e i ∈ T := T.orderEmbOfCardLe_mem ht
  have sub : ∀ U : Finset (Fin m), U.map e ⊆ T := by
    intro U x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact em i
  unfold delta
  apply Nat.sInf_le
  refine ⟨fun U => a (U.map e), ?_, ?_, ?_, ?_⟩
  · intro U hu
    by_contra! h
    apply hok (U.map e) _ (sub U)
    exact mem_filter.mpr ⟨mem_powerset.mpr ((sub U).trans hT), by rwa [card_map], hu⟩
  · intro U
    simp only [transferSum]
    exact hbool _ (mem_powerset.mpr (((sub U).trans hT).trans hj))
  · simp only [transferSum, map_empty]
    simpa using hval ∅ he
  · intro i
    simp only [transferSum, map_singleton]
    simpa using hval {e i} (hs _ (hT (em i)))

end LeafD
