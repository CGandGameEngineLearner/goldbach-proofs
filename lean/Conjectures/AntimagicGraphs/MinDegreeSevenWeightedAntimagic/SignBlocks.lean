import Conjectures.AntimagicGraphs.MinDegreeSevenWeightedAntimagic.SignFlow
namespace WAM.Controls
open Finset
noncomputable section
open scoped Classical
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (J : Controls X Y)

def block (x : X) := univ.filter (fun y => ∀ S, J.Closed S → x ∈ S → y ∈ S)
def blocks := univ.image J.block
theorem in_block {x y : X} :
    y ∈ J.block x ↔ ∀ S, J.Closed S → x ∈ S → y ∈ S := by simp [block]
theorem block_self (x : X) : x ∈ J.block x := J.in_block.mpr fun _ _ h => h
theorem block_closed (x : X) : J.Closed (J.block x) := by
  intro u v hu hv
  exact J.in_block.mpr fun S hc hx => hc (J.in_block.mp hu S hc hx) hv
theorem closed_compl {S : Finset X} (hc : J.Closed S) : J.Closed Sᶜ := by
  intro x y hx ha
  exact mem_compl.mpr fun hy => mem_compl.mp hx (hc hy (J.adj_symm ha))

theorem block_eq {x y : X} (h : y ∈ J.block x) : J.block y = J.block x := by
  ext t
  rw [J.in_block,J.in_block]
  constructor
  · exact fun ht S hc hx => ht S hc (J.in_block.mp h S hc hx)
  · intro ht S hc hy
    apply ht _ hc
    by_contra hn
    exact mem_compl.mp (J.in_block.mp h Sᶜ (J.closed_compl hc) (mem_compl.mpr hn)) hy

theorem of_block {S : Finset X} (h : S ∈ J.blocks) {x : X} (hx : x ∈ S) :
    J.block x = S := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact J.block_eq hx

theorem mem_blocks (x : X) : J.block x ∈ J.blocks := mem_image_of_mem _ (mem_univ _)

theorem blocks_closed {S : Finset X} (h : S ∈ J.blocks) : J.Closed S := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  exact J.block_closed _

theorem blocks_joined {S : Finset X} (h : S ∈ J.blocks) : J.Joined S := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  refine ⟨⟨x,J.block_self x⟩,?_⟩
  intro T ht hn hne
  by_contra hf
  have hc : J.Closed T := by
    intro u v hu ha
    by_contra h
    exact hf ⟨u,hu,v,J.block_closed x (ht hu) ha,h,ha⟩
  obtain ⟨u,hu⟩ := hn
  apply hne
  apply Subset.antisymm ht
  rw [← J.block_eq (ht hu)]
  exact fun v hv => J.in_block.mp hv T hc hu

theorem sum_blocks (f : X → ℕ) : (∑ S ∈ J.blocks, ∑ x ∈ S, f x) = ∑ x, f x := by
  have hd : (J.blocks : Set (Finset X)).PairwiseDisjoint id := by
    intro S hs T ht hne
    exact disjoint_left.mpr fun x hx hx' =>
      hne ((J.of_block hs hx).symm.trans (J.of_block ht hx'))
  have hall : J.blocks.biUnion id = univ := by
    apply eq_univ_of_forall
    exact fun x => mem_biUnion.mpr ⟨J.block x,J.mem_blocks _,J.block_self x⟩
  exact (sum_biUnion hd (f := f)).symm.trans (by rw [hall])

theorem sum_deg (S : Finset X) (hc : J.Closed S) :
    (∑ x ∈ S, J.deg x) = 2 * (J.edges S).card := by
  calc
    _ = ∑ x ∈ S, ∑ i ∈ J.edges S, if J.a i = x ∨ J.b i = x then 1 else (0:ℕ) := by
      refine sum_congr rfl fun x hx => ?_
      rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
      unfold deg
      congr 1
      rw [← J.atV_closed hc hx]
      ext i
      simp [mem_atV,mem_edges,and_left_comm,and_assoc,and_comm]
    _ = ∑ _i ∈ J.edges S, 2 := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨ha,hb⟩ := J.mem_edges.mp hi
      have he : S.filter (fun x => J.a i = x ∨ J.b i = x) = {J.a i,J.b i} := by
        ext x
        simp only [mem_filter,mem_insert,mem_singleton]
        grind
      rw [← sum_filter,he,sum_const,card_pair (J.ab _),smul_eq_mul,mul_one]
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem single_deg {S : Finset X} (h : S ∈ J.blocks) (h1 : S.card = 1)
    {x : X} (hx : x ∈ S) : J.deg x = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have ht : i ∈ J.atV S x := by rw [J.atV_closed (J.blocks_closed h) hx];exact hi
  have ha := (J.mem_atV.mp ht).1
  have hl := card_le_card (show {J.a i,J.b i} ⊆ S from
    insert_subset ha.1 (singleton_subset_iff.mpr ha.2))
  rw [card_pair (J.ab i)] at hl
  omega

theorem large_deg {S : Finset X} (h : S ∈ J.blocks) (h2 : 2 ≤ S.card)
    {x : X} (hx : x ∈ S) : 1 ≤ J.deg x := by
  obtain ⟨u,hu,y,_,_,i,hi⟩ := (J.blocks_joined h).2 {x} (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) (by intro e;rw [← e,card_singleton] at h2;omega)
  rw [mem_singleton] at hu
  subst u
  exact card_pos.mpr ⟨i,J.mem_hit.mpr (hi.imp And.left And.right)⟩

def Needs (S : Finset X) := 2 ≤ S.card ∧ ¬ J.Dense S
def live : Finset (Finset X) := J.blocks.filter J.Needs

theorem pick_pair (S : Finset X) :
    ∃ P : Finset X, P.card ≤ 2 ∧ P ⊆ S ∧
      (S ∈ J.live → P.card = 2 ∧ ∀ x ∈ P, J.Free S x) := by
  by_cases hs : S ∈ J.live
  · obtain ⟨h,h2,_⟩ := mem_filter.mp hs
    have hj := J.blocks_joined h
    obtain ⟨x,hx⟩ := hj.1
    obtain ⟨u,_,hu⟩ := J.joined_remove hj h2 hx
    obtain ⟨v,hv,ht⟩ := J.joined_remove hj h2 hu.1
    refine ⟨{v,u},(card_pair hv).le,insert_subset ht.1 (singleton_subset_iff.mpr hu.1),
      fun _ => ⟨card_pair hv,?_⟩⟩
    intro t h
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> assumption
  · exact ⟨∅,by simp,empty_subset _,fun h => (hs h).elim⟩

def pair (S : Finset X) := (J.pick_pair S).choose
def key (x : X) := if x ∈ J.pair (J.block x) then J.pair (J.block x) else {x}

theorem key_card (x : X) : (J.key x).card ≤ 2 := by
  unfold key
  split
  · exact (J.pick_pair _).choose_spec.1
  · simp
theorem key_contains (x : X) : x ∈ J.key x := by simp [key];split <;> simp_all
theorem key_of_pair {S : Finset X} (h : S ∈ J.live) {x : X} (hx : x ∈ J.pair S) :
    J.key x = J.pair S := by
  have he := J.of_block (mem_filter.mp h).1 ((J.pick_pair S).choose_spec.2.1 hx)
  simp [key,he,hx]

end
end WAM.Controls
