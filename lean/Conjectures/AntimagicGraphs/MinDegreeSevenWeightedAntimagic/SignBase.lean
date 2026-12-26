import Mathlib

/-!
The control graph for weighted antimagic labeling. We adapt Lemma 3.3
of Deng and Yu, arXiv:2612.08507. Instead of splitting off odd cycle
blocks, we look for a connected induced subgraph with a nonseparating
vertex of degree at least three.
-/
namespace WAM

open Finset

structure Controls (X Y : Type) where
  a : Y → X
  b : Y → X
  ab : ∀ i, a i ≠ b i

namespace Controls
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable (J : Controls X Y)

def edges (S : Finset X) : Finset Y := univ.filter fun i => J.a i ∈ S ∧ J.b i ∈ S
def hit (x : X) : Finset Y := univ.filter fun i => J.a i = x ∨ J.b i = x
def atV (S : Finset X) (x : X) : Finset Y := J.edges S ∩ J.hit x
def deg (x : X) := (J.hit x).card
def Adj (x y : X) : Prop := ∃ i, J.a i = x ∧ J.b i = y ∨ J.a i = y ∧ J.b i = x
def Joined (S : Finset X) : Prop := S.Nonempty ∧
  ∀ T ⊆ S, T.Nonempty → T ≠ S → ∃ x ∈ T, ∃ y ∈ S, y ∉ T ∧ J.Adj x y
def Free (S : Finset X) (r : X) : Prop := r ∈ S ∧ J.Joined (S.erase r)
def Dense (S : Finset X) : Prop :=
  ∃ T ⊆ S, J.Joined T ∧ ∃ r, J.Free T r ∧ 3 ≤ (J.atV T r).card
def Closed (S : Finset X) : Prop := ∀ ⦃x y⦄, x ∈ S → J.Adj x y → y ∈ S

theorem mem_edges {i : Y} {S : Finset X} :
    i ∈ J.edges S ↔ J.a i ∈ S ∧ J.b i ∈ S := by simp [edges]
theorem mem_hit {i : Y} {x : X} :
    i ∈ J.hit x ↔ J.a i = x ∨ J.b i = x := by simp [hit]
theorem mem_atV {i : Y} {x : X} {S : Finset X} :
    i ∈ J.atV S x ↔ (J.a i ∈ S ∧ J.b i ∈ S) ∧ (J.a i = x ∨ J.b i = x) := by
  simp [atV,mem_edges,mem_hit]
theorem adj_symm {x y : X} (h : J.Adj x y) : J.Adj y x := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.symm⟩
theorem adj_ab (i : Y) : J.Adj (J.a i) (J.b i) := ⟨i,.inl ⟨rfl,rfl⟩⟩

theorem atV_closed {S : Finset X} (hC : J.Closed S) {r : X} (hr : r ∈ S) :
    J.atV S r = J.hit r := by
  ext i
  rw [mem_atV,mem_hit]
  refine and_iff_right_of_imp ?_
  rintro (rfl|rfl)
  · exact ⟨hr,hC hr (J.adj_ab i)⟩
  · exact ⟨hC hr (J.adj_symm (J.adj_ab i)),hr⟩

theorem joined_one (r : X) : J.Joined {r} := by
  refine ⟨singleton_nonempty _, ?_⟩
  intro T hT ht hn
  exact (hn (eq_of_subset_of_card_le hT (by simpa using card_pos.mpr ht))).elim

theorem joined_insert {S : Finset X} (hs : J.Joined S) {x y : X}
    (hx : x ∈ S) (hadj : J.Adj x y) : J.Joined (insert y S) := by
  classical
  refine ⟨insert_nonempty _ _,?_⟩
  intro T hsub ht hne
  by_cases hu : (T ∩ S).Nonempty
  · by_cases he : T ∩ S = S
    · have hst := inter_eq_right.mp he
      have hy : y ∉ T := fun h => hne (Subset.antisymm hsub (insert_subset h hst))
      exact ⟨x,hst hx,y,mem_insert_self _ _,hy,hadj⟩
    obtain ⟨a,ha,b,hb,hn,h⟩ := hs.2 _ inter_subset_right hu he
    exact ⟨a,(mem_inter.mp ha).1,b,mem_insert_of_mem hb,
      fun hb' => hn (mem_inter.mpr ⟨hb',hb⟩),h⟩
  · obtain ⟨r,hr⟩ := ht
    have h : ∀ u ∈ S, u ∉ T := fun u hv hw => hu ⟨u,mem_inter.mpr ⟨hw,hv⟩⟩
    have he := (mem_insert.mp (hsub hr)).resolve_right fun hv => h r hv hr
    subst r
    exact ⟨y,hr,x,mem_insert_of_mem hx,h x hx,J.adj_symm hadj⟩

theorem joined_remove {S : Finset X} (hs : J.Joined S) (hn : 2 ≤ S.card) {x : X}
    (hx : x ∈ S) : ∃ r, r ≠ x ∧ J.Free S r := by
  classical
  suffices h : ∀ (T : Finset X), T ⊆ S → T ≠ S → J.Joined T → x ∈ T →
      ∃ r, r ≠ x ∧ J.Free S r by
    exact h {x} (singleton_subset_iff.mpr hx)
      (fun he => by rw [← he,card_singleton] at hn; omega) (J.joined_one _) (mem_singleton_self _)
  intro T hT hne hJ hxt
  generalize he : S.card - T.card = n
  induction n using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    obtain ⟨a,ha,r,hr,hnot,hadj⟩ := hs.2 T hT hJ.1 hne
    by_cases hi : insert r T = S
    · refine ⟨r,fun h => hnot (h.symm ▸ hxt),hr,?_⟩
      rw [← hi,erase_insert hnot]
      exact hJ
    · have hlt : T.card < S.card := card_lt_card ⟨hT,fun he => hne (Subset.antisymm hT he)⟩
      exact ih (S.card - (insert r T).card) (by rw [card_insert_of_notMem hnot]; omega)
        (insert r T) (insert_subset hr hT) hi (J.joined_insert hJ ha hadj)
        (mem_insert_of_mem hxt) rfl

theorem atV_pos {S : Finset X} (hs : J.Joined S) {r : X} (hr : J.Free S r) :
    1 ≤ (J.atV S r).card := by
  obtain ⟨y,hy⟩ := hr.2.1
  obtain ⟨x,hx,z,hz,_,i,hi⟩ := hs.2 {r} (singleton_subset_iff.mpr hr.1)
    (singleton_nonempty _) (by
      intro he
      have := mem_singleton.mp (show y ∈ ({r}:Finset X) from he.symm ▸ (mem_erase.mp hy).2)
      exact (mem_erase.mp hy).1 this)
  rw [mem_singleton] at hx
  subst x
  apply card_pos.mpr
  refine ⟨i,(J.mem_atV).mpr ?_⟩
  rcases hi with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [ha,hb,hr.1,hz]

theorem edges_erase (S : Finset X) (r : X) :
    (J.edges (S.erase r)).card + (J.atV S r).card = (J.edges S).card := by
  have he : J.edges (S.erase r) = J.edges S \ J.atV S r := by
    ext i
    simp only [mem_edges,mem_erase,mem_sdiff,mem_atV]
    tauto
  rw [he,card_sdiff_add_card_eq_card (show J.atV S r ⊆ J.edges S from inter_subset_left)]

theorem sparse_bound {S : Finset X} (hs : J.Joined S) (hn : 2 ≤ S.card)
    (hD : ¬ J.Dense S) : (J.edges S).card + 2 ≤ 2 * S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx⟩ := hs.1
    obtain ⟨r,_,hr⟩ := J.joined_remove hs hn hx
    have hdeg : (J.atV S r).card ≤ 2 := by
      by_contra! h
      exact hD ⟨S,Subset.rfl,hs,r,hr,h⟩
    have he := J.edges_erase S r
    have hc := card_erase_of_mem hr.1
    by_cases hn2 : 2 ≤ (S.erase r).card
    · have H := ih _ (erase_ssubset hr.1) hr.2 hn2 (by
        rintro ⟨T,hT,h⟩
        exact hD ⟨T,hT.trans (erase_subset _ _),h⟩)
      omega
    · have hempty : J.edges (S.erase r) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := J.mem_edges.mp hi
        have hl := card_le_card (show {J.a i,J.b i} ⊆ S.erase r from
          insert_subset h.1 (singleton_subset_iff.mpr h.2))
        rw [card_pair (J.ab i)] at hl
        omega
      rw [hempty,card_empty] at he
      omega

theorem sparse_cost {S : Finset X} (hs : J.Joined S)
    (hD : ¬ J.Dense S) {r : X} (hr : J.Free S r) :
    (J.edges S).card + (4 - (J.atV S r).card) ≤ 2 * S.card := by
  have hc := card_erase_of_mem hr.1
  have he := J.edges_erase S r
  have hp := J.atV_pos hs hr
  have hdeg : (J.atV S r).card ≤ 2 := by
    by_contra! h
    exact hD ⟨S,Subset.rfl,hs,r,hr,h⟩
  by_cases hn : 2 ≤ (S.erase r).card
  · have ht := J.sparse_bound hr.2 hn (by
      rintro ⟨T,hT,h⟩
      exact hD ⟨T,hT.trans (erase_subset _ _),h⟩)
    omega
  · have hempty : J.edges (S.erase r) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have h := J.mem_edges.mp hi
      have hl := card_le_card (show {J.a i,J.b i} ⊆ S.erase r from
        insert_subset h.1 (singleton_subset_iff.mpr h.2))
      rw [card_pair (J.ab i)] at hl
      omega
    rw [hempty,card_empty] at he
    have ht := card_pos.mpr hr.2.1
    omega

end Controls
end WAM
