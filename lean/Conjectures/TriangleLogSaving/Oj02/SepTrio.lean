import Conjectures.TriangleLogSaving.Oj02.SepLevels
namespace OJ.Verify
open Finset
open scoped Classical

private theorem side {f : ℕ → Finset ℕ} {x y : ℕ} (hf : fits f) (hx : x ∈ D) (hy : y ∈ D)
    (hg : (good x).testBit y = true) :
    ∃ J : List ℕ, J.Nodup ∧ J.length = 3 ∧
      (∀ i ∈ J, i ∈ N ∧ x ∈ row f i ∧ y ∉ row f i) ∧
      (∀ z ∈ D, x ≠ z → (J.filter fun i => decide (z ∈ row f i)).length ≤ 1) := by
  obtain ⟨J,_,hJ⟩ := (union_spec (x := y) (trios.getD x []) (safe x)).mp hg
  unfold safe at hJ
  split at hJ
  · rename_i h
    simp only [validTrio,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
    obtain ⟨⟨⟨ho,hl⟩,hm⟩,he⟩ := h
    obtain ⟨hn,hi⟩ := ordered ho
    refine ⟨J,hn,hl,?_,?_⟩
    · intro i h
      refine ⟨hi i h,base_bit (hi i h) hx (hm i h),?_⟩
      intro e
      have b := (union_spec (x := y) J possible).mpr ⟨i,h,poss_bit hf (hi i h) hy e⟩
      simp [Nat.testBit_xor,dom_bit hy,b] at hJ
    · intro z hz hne
      apply Nat.le_of_lt_succ
      apply lt_of_not_ge
      intro hc
      have b := (level_spec possible hz 2 J).mpr (hc.trans (upper_count hf hz J hi))
      have hv := congrArg (fun n : ℕ => n.testBit z) he
      simp [Nat.testBit_and,Nat.testBit_xor,b,dom_bit hz,hne] at hv
  · simp at hJ

private theorem one_side {f : ℕ → Finset ℕ} {x y z t : ℕ} (hf : fits f)
    (hx : x ∈ D) (hy : y ∈ D) (hg : (good x).testBit y = true)
    (hz : z ∈ D) (hxz : x ≠ z) (ht : t ∈ D) (hxt : x ≠ t) :
    ∃ i ∈ N, x ∈ row f i ∧ y ∉ row f i ∧ z ∉ row f i ∧ t ∉ row f i := by
  obtain ⟨J,_,hl,hi,hu⟩ := side hf hx hy hg
  have h1 := hu z hz hxz
  have h2 := hu t ht hxt
  have h := avoid_length (row f) z t J
  have hp : 0 < (J.filter fun i => decide (z ∉ row f i ∧ t ∉ row f i)).length := by omega
  obtain ⟨i,hb⟩ := List.length_pos_iff_exists_mem.mp hp
  obtain ⟨hm,hc⟩ := List.mem_filter.mp hb
  obtain ⟨hN,ha,hb⟩ := hi _ hm
  exact ⟨i,hN,ha,hb,of_decide_eq_true hc⟩

theorem by_trios {f : ℕ → Finset ℕ} {x y : ℕ} (hf : fits f) (hx : x ∈ D) (hy : y ∈ D)
    (hxy : (good x).testBit y = true) (hyx : (good y).testBit x = true)
    (z : ℕ) (hz : z ∈ D) (hxz : x ≠ z) (hyz : y ≠ z) :
    2 ≤ (N.filter fun i => sep (row f i) x y ∧ sep (row f i) x z).card ∧
    ∀ t ∈ D, t ≠ x → t ≠ y → t ≠ z →
      2 ≤ (N.filter fun i => sep (row f i) x y ∧ ¬ sep (row f i) z t).card := by
  constructor
  · obtain ⟨J,hn,hl,hi,hu⟩ := side hf hx hy hxy
    have h0 : (J.filter fun i => decide (y ∈ row f i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i h
      simp [(hi i h).2.2]
    have h1 := hu z hz hxz
    have h := avoid_length (row f) z y J
    rw [h0,List.length_nil] at h
    have hlo : 2 ≤ (J.filter fun i => decide (z ∉ row f i ∧ y ∉ row f i)).length := by omega
    rw [← List.toFinset_card_of_nodup (hn.filter _)] at hlo
    apply hlo.trans
    apply card_le_card
    intro i h
    obtain ⟨hJ,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    obtain ⟨hz',hy'⟩ := of_decide_eq_true hb
    obtain ⟨hN,hx',_⟩ := hi _ hJ
    exact mem_filter.mpr ⟨hN,⟨fun _ => hy',fun _ => hx'⟩,⟨fun _ => hz',fun _ => hx'⟩⟩
  intro t ht htx hty _
  obtain ⟨i,hi,hxi,hyi,hzi,hti⟩ := one_side hf hx hy hxy hz hxz ht htx.symm
  obtain ⟨j,hj,hyj,hxj,hzj,htj⟩ := one_side hf hy hx hyx hz hyz ht hty.symm
  apply one_lt_card.mpr
  refine ⟨i,mem_filter.mpr ⟨hi,⟨fun _ => hyi,fun _ => hxi⟩,fun e => hzi (e.mpr hti)⟩,
    j,mem_filter.mpr ⟨hj,⟨fun e => (hxj e).elim,fun e => (e hyj).elim⟩,
      fun e => hzj (e.mpr htj)⟩,?_⟩
  intro h
  subst j
  exact hxj hxi

end OJ.Verify
