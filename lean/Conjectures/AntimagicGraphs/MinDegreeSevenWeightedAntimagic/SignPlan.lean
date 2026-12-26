import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.SignBlocks
namespace WAM.Controls
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (J : Controls X Y)

structure Roots (W : Finset X) where
  pick : Finset X → X
  free : ∀ S ∈ J.live, J.Free S (pick S)
  avoid : ∀ S ∈ J.live, pick S ∉ W

theorem choose_roots (W : Finset X) (hw : Set.InjOn J.key ↑W) [Nonempty X] :
    Nonempty (J.Roots W) := by
  have h : ∀ S : Finset X, ∃ x : X, S ∈ J.live → J.Free S x ∧ x ∉ W := by
    intro S
    by_cases hs : S ∈ J.live
    · have hp : (J.pair S).card = 2 ∧ ∀ x ∈ J.pair S, J.Free S x :=
        (J.pick_pair S).choose_spec.2.2 hs
      obtain ⟨a,b,hne,he⟩ := card_eq_two.mp hp.1
      have ha : a ∈ J.pair S := by simp [he]
      have hb : b ∈ J.pair S := by simp [he]
      by_cases h : a ∈ W
      · have h' : b ∉ W := fun hwb => hne (hw h hwb ((J.key_of_pair hs ha).trans
          (J.key_of_pair hs hb).symm))
        exact ⟨b,fun _ => ⟨hp.2 _ hb,h'⟩⟩
      exact ⟨a,fun _ => ⟨hp.2 _ ha,h⟩⟩
    exact ⟨Classical.arbitrary _,fun h => (hs h).elim⟩
  choose f hf using h
  exact ⟨⟨f,fun S hs => (hf S hs).1,fun S hs => (hf S hs).2⟩⟩

variable {J} {W : Finset X} (P : J.Roots W)
namespace Roots

def marked := J.live.image P.pick
def A := P.marked.filter fun x => J.deg x = 1
def B := (univ.filter fun x => J.deg x = 0) ∪
    (P.marked.filter fun x => J.deg x = 2)
def cost (x : X) := (if x ∈ P.A then 3 else 0) + (if x ∈ P.B then 2 else 0)

theorem mem_marked (x : X) :
    x ∈ P.marked ↔ J.block x ∈ J.live ∧ x = P.pick (J.block x) := by
  constructor
  · intro h
    obtain ⟨S,hS,rfl⟩ := mem_image.mp h
    rw [J.of_block (mem_filter.mp hS).1 (P.free S hS).1]
    exact ⟨hS,rfl⟩
  · rintro ⟨hS,hx⟩
    exact mem_image.mpr ⟨_,hS,hx.symm⟩

theorem marked_good {x : X} (hx : x ∈ P.marked) :
    x ∉ W ∧ 1 ≤ J.deg x ∧ J.deg x ≤ 2 := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,hn,hD⟩ := mem_filter.mp hS
  have hr := P.free S hS
  refine ⟨P.avoid _ hS,J.large_deg hs hn hr.1,?_⟩
  by_contra! h
  exact hD ⟨S,Subset.rfl,J.blocks_joined hs,P.pick S,hr,by
    rw [J.atV_closed (J.blocks_closed hs) hr.1];exact h⟩

theorem A_pos {x : X} (h : x ∈ P.A) : J.deg x = 1 := (mem_filter.mp h).2
theorem B_iff (x : X) : x ∈ P.B ↔ J.deg x = 0 ∨ x ∈ P.marked ∧ J.deg x = 2 := by simp [B]
theorem B_iso {x : X} (h : J.deg x = 0) : x ∈ P.B := (P.B_iff _).mpr (.inl h)
theorem free_white {x : X} (hw : x ∈ W) (hp : 0 < J.deg x) : x ∉ P.A ∧ x ∉ P.B := by
  have hn : x ∉ P.marked := fun h => (P.marked_good h).1 hw
  simp [A,P.B_iff,hn,hp.ne']
theorem free_large {x : X} (hp : 3 ≤ J.deg x) : x ∉ P.A ∧ x ∉ P.B := by
  simp only [A,mem_filter,P.B_iff]
  omega

theorem cost_block {S : Finset X} (hs : S ∈ J.blocks) (d : X → ℕ)
    (hd : ∀ x, 7 ≤ d x) (hj : ∀ x, J.deg x + 3 ≤ d x) :
    2 * (∑ x ∈ S, P.cost x) + 3 * S.card + (∑ x ∈ S, J.deg x) ≤ ∑ x ∈ S, d x := by
  have h7 : 7 * S.card ≤ ∑ x ∈ S, d x := calc
    _ = ∑ _x ∈ S, 7 := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ _ := sum_le_sum fun x _ => hd _
  have hc := J.blocks_closed hs
  have hjoin := J.blocks_joined hs
  by_cases hn : 2 ≤ S.card
  · by_cases hD : J.Dense S
    · have h0 : ∑ x ∈ S, P.cost x = 0 := by
        apply sum_eq_zero
        intro x hx
        have hh := J.large_deg hs hn hx
        have hnm : x ∉ P.marked := by
          rw [P.mem_marked,J.of_block hs hx]
          exact fun h => (mem_filter.mp h.1).2.2 hD
        simp [cost,A,P.B_iff,hnm,Nat.ne_of_gt hh]
      have hu := sum_le_sum (s := S) (fun x _ => hj x)
      rw [sum_add_distrib,sum_const,smul_eq_mul] at hu
      omega
    · have hl : S ∈ J.live := mem_filter.mpr ⟨hs,hn,hD⟩
      let r := P.pick S
      have hr : J.Free S r := P.free _ hl
      have hrm : r ∈ P.marked := mem_image_of_mem _ hl
      have he : ∑ x ∈ S, P.cost x = P.cost r := by
        refine sum_eq_single_of_mem r hr.1 ?_
        intro x hx hxr
        have hh := J.large_deg hs hn hx
        have hnm : x ∉ P.marked := by
          rw [P.mem_marked,J.of_block hs hx]
          exact fun h => hxr h.2
        simp [cost,A,P.B_iff,hnm,Nat.ne_of_gt hh]
      have hz : P.cost r = 4 - J.deg r := by
        obtain ⟨_,h1,h2⟩ := P.marked_good hrm
        simp only [cost,A,mem_filter,hrm,true_and,P.B_iff]
        split_ifs <;> omega
      have hcost := J.sparse_cost hjoin hD hr
      rw [J.atV_closed hc hr.1] at hcost
      change (J.edges S).card + (4 - J.deg r) ≤ 2 * S.card at hcost
      rw [he,hz,J.sum_deg S hc]
      omega
  · have hk := card_pos.mpr hjoin.1
    have h1 : S.card = 1 := by omega
    obtain ⟨x,rfl⟩ := card_eq_one.mp h1
    have hx := J.single_deg hs h1 (mem_singleton_self x)
    simp [cost,A,P.B_iff,hx]
    exact hd x

theorem budget (d : X → ℕ) (hd : ∀ x, 7 ≤ d x) (hj : ∀ x, J.deg x + 3 ≤ d x) :
    2 * (3*P.A.card + 2*P.B.card) + 3*Fintype.card X + 2*Fintype.card Y ≤ ∑ x, d x := by
  have hs := sum_le_sum (s := J.blocks) (fun S h => P.cost_block h d hd hj)
  have hcard : ∑ S ∈ J.blocks, S.card = Fintype.card X := by
    simpa using J.sum_blocks (fun _ => 1)
  have hu : ∑ x, J.deg x = 2 * Fintype.card Y := by
    simpa [show J.edges univ = univ by ext; simp [mem_edges]] using
      J.sum_deg univ (fun _ _ _ _ => mem_univ _)
  have hcost : ∑ x, P.cost x = 3*P.A.card + 2*P.B.card := by
    unfold cost
    rw [sum_add_distrib,← sum_filter,← sum_filter]
    simp [mul_comm]
  simp only [sum_add_distrib,← mul_sum,J.sum_blocks,hcard,hu,hcost] at hs
  exact hs

theorem sign (z : X → ZMod 3) (ha : ∀ x ∈ P.A, z x = 0)
    (hb : ∀ x ∈ P.B, z x ≠ 0) :
    ∃ s : Y → ZMod 3, (∀ i, s i ≠ 0) ∧ ∀ x, J.score z s x ≠ 0 := by
  have hs : ∀ S : Finset X, ∃ t : Y → ZMod 3,
      (∀ i, t i ≠ 0) ∧ (S ∈ J.blocks → ∀ x ∈ S, J.score z t x ≠ 0) := by
    intro S
    by_cases h : S ∈ J.blocks
    · suffices H : ∃ t : Y → ZMod 3, (∀ i, t i ≠ 0) ∧ ∀ x ∈ S, J.score z t x ≠ 0 by
        obtain ⟨t,ht,hg⟩ := H
        exact ⟨t,ht,fun _ => hg⟩
      have hj := J.blocks_joined h
      by_cases hd : J.Dense S
      · obtain ⟨T,hT,hj',r,hr,hcard⟩ := hd
        exact J.kernel_sign hj hT hj' r hr z (fun hc => by omega)
      by_cases hn : 2 ≤ S.card
      · have hl : S ∈ J.live := mem_filter.mpr ⟨h,hn,hd⟩
        have hrm : P.pick S ∈ P.marked := mem_image_of_mem _ hl
        have hr := P.free S hl
        refine J.kernel_sign hj Subset.rfl hj (P.pick S) hr z ?_
        rw [J.atV_closed (J.blocks_closed h) hr.1]
        exact fun _ => ⟨rfl,J.blocks_closed h,fun ht => ha _ (mem_filter.mpr ⟨hrm,ht⟩),
          fun ht => hb _ ((P.B_iff _).mpr (.inr ⟨hrm,ht⟩))⟩
      · refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
        intro x hx
        have hpos := card_pos.mpr hj.1
        have hi := J.single_deg h (by omega) hx
        have hh : J.hit x = ∅ := card_eq_zero.mp hi
        simpa only [score,hh,sum_empty,add_zero] using hb x (P.B_iso hi)
    exact ⟨fun _ => 1,fun _ => one_ne_zero,fun hs => (h hs).elim⟩
  choose f hf using hs
  let s := fun i => f (J.block (J.a i)) i
  refine ⟨s,fun i => (hf _).1 i,fun x => ?_⟩
  have he : ∀ i ∈ J.hit x, s i = f (J.block x) i := by
    intro i hi
    have hax : J.a i ∈ J.block x := by
      rcases J.mem_hit.mp hi with h|h
      · rw [h]; exact J.block_self x
      · subst x
        exact J.block_closed _ (J.block_self _) (J.adj_symm (J.adj_ab i))
    simp only [s,J.block_eq hax]
  rw [J.score_congr z _ _ _ he]
  exact (hf _).2 (J.mem_blocks x) x (J.block_self x)

end Roots
end
end WAM.Controls
