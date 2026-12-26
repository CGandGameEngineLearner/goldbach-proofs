import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Bucket
import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Rules

open Finset OA09Fix
namespace OA09Search

def barrier (p x : ℕ) : List Hyp → ℕ
  | [] => 0
  | (q,u,v,b) :: t =>
    let tail := barrier p x t
    if q == p && !b then
      if x == u then 2^v ||| tail else if x == v then 2^u ||| tail else tail
    else tail

lemma barrier_ok {r : Table} {p i x y : ℕ}
    (hi : i ∈ mov p) (hx : x ∈ r i) (hy : y ∈ r i)
    {l : List Hyp} (hl : ∀ t ∈ l, Means r t) :
    (barrier p x l).testBit y ≠ true := by
  induction l with
  | nil => simp [barrier]
  | cons all l ih =>
    rcases all with ⟨q,u,v,b⟩
    have hh := hl (q,u,v,b) List.mem_cons_self
    have ht := ih (fun t h => hl t (List.mem_cons_of_mem _ h))
    rw [barrier]
    by_cases h : (q == p && !b) = true
    · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      rcases h with ⟨rfl,rfl⟩
      have hs : ¬ share r q u v := by
        intro H
        exact Bool.false_ne_true (hh.mp H)
      simp only [beq_self_eq_true, Bool.not_false, Bool.and_self, ite_true]
      split
      · next hu =>
        have ne : v ≠ y := by
          rintro rfl
          rw [beq_iff_eq] at hu
          exact hs ⟨i,hi,hu ▸ hx,hy⟩
        simp only [ne_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
        exact not_or.mpr ⟨ne,ht⟩
      · split
        · next hv =>
          have ne : u ≠ y := by
            rintro rfl
            rw [beq_iff_eq] at hv
            exact hs ⟨i,hi,hy,hv ▸ hx⟩
          simp only [ne_eq, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
          exact not_or.mpr ⟨ne,ht⟩
        · exact ht
    · rw [ite_eq_right h]
      exact ht

def vertices (p : ℕ) (xs : List ℕ) :=
  xs.map fun x => Vtx.mk x (hue x) (barrier p x locked)

def roster (p : ℕ) := (List.range 179).filter (fun i => decide (i ∈ mov p))
def tags (p : ℕ) := (roster p).map (fun i => grade (KAO.r i))
def original (p : ℕ) := (roster p).map (fun i => mark (KAO.r i))

lemma roster_eq (p : ℕ) : (roster p).toFinset = mov p := by
  ext i
  simp only [roster, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact and_iff_right_of_imp fun hi => (mem_Ico.mp (mem_filter.mp hi).1).2

lemma tags_grades (p : ℕ) : grades (mov p) KAO.r (tags p) := by
  intro g
  have eq : ((roster p).filter fun i => grade (KAO.r i) == g).toFinset =
      (mov p).filter fun i => grade (KAO.r i) = g := by
    rw [← roster_eq]
    ext x
    simp
  have hn : (roster p).Nodup := (List.nodup_range).filter _
  rw [← eq, List.toFinset_card_of_nodup (hn.filter _)]
  unfold tags
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  rfl

structure Board where
  order : List ℕ
  items : List Tile

def matchTile (d : Deck) (a : Paint) (p : ℕ) (c : Tile) : Prop :=
  c.fee = (if c.row ∈ original p then 0 else 1) ∧ c.flags = a p c.row ∧ d c.idx = c.row

def ready (d : Deck) (a : Paint) (p : ℕ) (g : Board) : Prop :=
  g.order.toFinset = (mov p).biUnion KAO.r ∧
  g.items.map (fun c => (c.row,c.tag)) = grow (tags p) (vertices p g.order) 0 0 ∧
  ∀ c ∈ g.items, matchTile d a p c

def runBoard (p : ℕ) (g : Board) : List Out :=
  walk (buckets g.order g.items) (mark g.order.toFinset) (tags p)


set_option maxHeartbeats 2600000 in
theorem runBoard_ok {d : Deck} {a : Paint} {r : Table} {p : ℕ} {g : Board}
    (h : Laws r)
    (hp : p ∈ P)
    (gr : ∀ i ∈ I, grade (r i) = grade (KAO.r i)) (hg : ready d a p g) :
    ∃ u ∈ runBoard p g, View d a r p (mov p) u := by
  obtain ⟨hord,hall,hgood⟩ := hg
  have hK : ∀ i ∈ mov p, i ∈ K := fun i hi => (mem_filter.mp hi).1
  have hI : ∀ i ∈ mov p, i ∈ I :=
    fun i hi => mem_range.mpr (mem_Ico.mp (hK i hi)).2
  have ht : grades (mov p) r (tags p) := by
    intro v
    rw [tags_grades p v]
    exact congrArg Finset.card (filter_congr fun i hi => by rw [gr i (hI i hi)])
  have hsub : ∀ i ∈ mov p, ∀ x ∈ r i, x ∈ g.order := by
    intro i hi x hx
    rw [← List.mem_toFinset, hord, ← h.unions p hp]
    exact mem_biUnion.mpr ⟨i,hi,hx⟩
  unfold runBoard
  rw [hord, ← h.unions p hp]
  refine walk_mem _ _ _ ?_ ht ?_ hsub ?_
  · intro i hi j hj hne
    exact h.siblings j (hK j hj) i (hK i hi) hne
      ((mem_filter.mp hj).2.1.trans (mem_filter.mp hi).2.1.symm)
  · intro i hi
    apply card_pos.mp
    rw [h.sizes i (hK i hi)]
    exact Nat.lt_trans (by decide : 0 < 2) (mem_filter.mp hi).2.2
  · intro i hi
    have mem : (mark (r i), grade (r i)) ∈ g.items.map (fun c => (c.row,c.tag)) := by
      rw [hall]
      have base : grade ∅ = 0 := by simp [grade]
      suffices hq : (mark (r i), grade (r i)) ∈ grow (tags p) (vertices p g.order)
          (mark ∅) (grade ∅) by rwa [mark_empty, base] at hq
      apply grow_mem (grades_mem ht hi) _ _ (empty_subset _)
      · intro x hx _
        simp only [vertices, List.map_map, Function.comp_def]
        simpa using hsub i hi x hx
      · intro v hv
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
        exact ⟨rfl,fun hx y hy => barrier_ok hi hx hy (locked_ok h)⟩
    obtain ⟨c,hc,he⟩ := List.mem_map.mp mem
    have hr := congrArg Prod.fst he
    have hw := congrArg Prod.snd he
    change c.row = mark (r i) at hr
    obtain ⟨fee,flags,name⟩ := hgood c hc
    refine ⟨c,hc,hr,hw,?_,by rw [flags,hr],name.trans hr⟩
    rw [fee]
    by_cases eq : r i = KAO.r i
    · have om : c.row ∈ original p := List.mem_map.mpr
        ⟨i, List.mem_toFinset.mp ((roster_eq p).symm ▸ hi), by rw [hr,eq]⟩
      rw [ite_eq_left om]
      exact Nat.zero_le _
    · rw [ite_eq_left eq]
      split <;> omega

end OA09Search
