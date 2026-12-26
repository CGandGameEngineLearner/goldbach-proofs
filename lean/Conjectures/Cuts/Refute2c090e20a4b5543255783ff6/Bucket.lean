import Conjectures.Cuts.Refute2c090e20a4b5543255783ff6.Grow

/- The partition search selects the first as-yet-uncovered point.
Each branch consumes one row profile. A row receives unit cost only
if it was absent from its entire sibling group before editing. -/
open Finset OA09Fix
namespace OA09Search
abbrev Table := ℕ → Finset ℕ
abbrev Deck := ℕ → ℕ
abbrev Paint := ℕ → ℕ → ℕ

abbrev Out := ℕ × ℕ × ℕ
def merge (s t : Out) : Out :=
  (s.1 + t.1, s.2.1 ||| t.2.1, s.2.2 ||| t.2.2)

def shows (deck : Deck) (z y : ℕ) : Prop :=
  ∃ k : ℕ, z.testBit k = true ∧ deck k = y

lemma shows_or (deck : Deck) (b c y : ℕ) :
    shows deck (b ||| c) y ↔ shows deck b y ∨ shows deck c y := by
  simp only [shows, Nat.testBit_or, Bool.or_eq_true, or_and_right, exists_or]

lemma shows_one (deck : Deck) (k y : ℕ) :
    shows deck (2^k) y ↔ deck k = y := by
  simp [shows, Nat.testBit_two_pow]

def countEd (r : Table) (s : Finset ℕ) := (s.filter fun i => r i ≠ KAO.r i).card

structure View (deck : Deck) (ink : Paint) (r : Table) (p : ℕ) (s : Finset ℕ) (t : Out) : Prop where
  fee : t.1 ≤ countEd r s
  inked : ∀ j, t.2.1.testBit j = true ↔ ∃ i ∈ s, (ink p (mark (r i))).testBit j = true
  rows : ∀ y, shows deck t.2.2 y ↔ ∃ i ∈ s, mark (r i) = y

structure Tile where
  row : ℕ
  tag : ℕ
  fee : ℕ
  flags : ℕ
  idx : ℕ

def Tile.out (c : Tile) : Out := (c.fee, c.flags, 2^c.idx)
structure Models (d : Deck) (a : Paint) (r : Table) (p i : ℕ) (c : Tile) : Prop where
  shape : c.row = mark (r i)
  weight : c.tag = grade (r i)
  budget : c.fee ≤ if r i ≠ KAO.r i then 1 else 0
  flags : c.flags = a p (mark (r i))
  names : d c.idx = mark (r i)

variable {d : Deck} {a : Paint} {r : Table} {p : ℕ} {s : Finset ℕ}
lemma view_nil : View d a r p ∅ (0,0,0) := by
  constructor <;> simp [shows]

lemma view_step {i : ℕ} {c : Tile} {u : Out} (hi : i ∈ s) (hc : Models d a r p i c)
    (hu : View d a r p (s.erase i) u) : View d a r p s (merge c.out u) := by
  constructor
  · change c.fee + u.1 ≤ _
    have hh := hu.fee
    have bf := hc.budget
    unfold countEd at *
    rw [filter_erase] at hh
    by_cases he : r i = KAO.r i
    · rw [erase_eq_of_notMem (by simp [he])] at hh
      simp [he] at bf
      omega
    · rw [card_erase_of_mem (mem_filter.mpr ⟨hi,he⟩)] at hh
      have hp : 0 < (s.filter fun j => r j ≠ KAO.r j).card :=
        Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩⟩
      simp [he] at bf
      omega
  · intro j
    change (c.flags ||| u.2.1).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, hc.flags, hu.inked]
    conv_rhs => rw [← insert_erase hi]
    simp only [mem_insert, or_and_right, exists_or, exists_eq_left]
  · intro y
    change shows d (2^c.idx ||| u.2.2) y ↔ _
    rw [shows_or, shows_one, hc.names, hu.rows]
    conv_rhs => rw [← insert_erase hi]
    simp only [mem_insert, or_and_right, exists_or, exists_eq_left]

def grades (s : Finset ℕ) (r : Table) (t : List ℕ) : Prop :=
  ∀ g, t.count g = (s.filter fun i => grade (r i) = g).card

lemma grades_mem {t : List ℕ} (h : grades s r t) {i : ℕ} (hi : i ∈ s) :
    grade (r i) ∈ t := by
  rw [← List.count_pos_iff, h]
  exact Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,rfl⟩⟩

lemma grades_drop {t : List ℕ} (h : grades s r t) {i : ℕ} (hi : i ∈ s) :
    grades (s.erase i) r (t.erase (grade (r i))) := by
  intro g
  rw [filter_erase]
  by_cases he : g = grade (r i)
  · subst g
    rw [List.count_erase_self, h, card_erase_of_mem]
    exact mem_filter.mpr ⟨hi,rfl⟩
  · rw [List.count_erase_of_ne he, h, erase_eq_of_notMem]
    exact fun hm => he (mem_filter.mp hm).2.symm

def buckets : List ℕ → List Tile → List (ℕ × List Tile)
  | [], _ => []
  | x :: xs, cs =>
    (x,cs.filter (fun c => c.row.testBit x)) ::
      buckets xs (cs.filter (fun c => !(c.row.testBit x)))

def walk : List (ℕ × List Tile) → ℕ → List ℕ → List Out
  | [], _, _ => [(0,0,0)]
  | (x,cs)::l, w, t =>
    if w.testBit x then
      cs.flatMap fun c =>
        if (c.row &&& w == c.row) && t.contains c.tag then
          (walk l (w ^^^ c.row) (t.erase c.tag)).map (merge c.out)
        else []
    else walk l w t


def separate (r : Table) (s : Finset ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, j ≠ i → Disjoint (r j) (r i)

lemma take_word (hd : separate r s) {i : ℕ} (hi : i ∈ s) :
    mark (s.biUnion r) ^^^ mark (r i) = mark ((s.erase i).biUnion r) := by
  apply bitwise_eq
  intro x
  rw [Nat.testBit_xor]
  by_cases hx : x ∈ r i
  · have hu := (bit_mark (s.biUnion r) x).mpr (mem_biUnion.mpr ⟨i,hi,hx⟩)
    have hm := (bit_mark _ _).mpr hx
    simp only [hu, hm, Bool.true_xor, Bool.not_true, Bool.false_eq_true, false_iff, bit_mark]
    intro h
    obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (hd i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1) hxj hx
  · have hm : (mark (r i)).testBit x = false := by
      simpa using mt (bit_mark (r i) x).mp hx
    simp only [hm, Bool.xor_false, bit_mark]
    constructor
    · intro h
      obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩,hxj⟩
    · exact fun hy => biUnion_subset_biUnion_of_subset_left r (erase_subset i s) hy

set_option maxHeartbeats 3000000 in
theorem walk_mem (xs : List ℕ) (cs : List Tile) (t : List ℕ)
    (hd : separate r s) (hg : grades s r t)
    (hn : ∀ i ∈ s, (r i).Nonempty)
    (ho : ∀ i ∈ s, ∀ x ∈ r i, x ∈ xs)
    (ht : ∀ i ∈ s, ∃ c ∈ cs, Models d a r p i c) :
    ∃ u ∈ walk (buckets xs cs) (mark (s.biUnion r)) t, View d a r p s u := by
  induction xs generalizing s t cs with
  | nil =>
    have es : s = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨x,hx⟩ := hn i hi
      exact List.not_mem_nil (ho i hi x hx)
    subst s
    exact ⟨_, List.mem_singleton_self _, view_nil⟩
  | cons x xs ih =>
    have sub : ∀ {v : Finset ℕ}, v ⊆ s → x ∉ v.biUnion r → ∀ l, grades v r l →
        ∃ u ∈ walk (buckets xs (cs.filter fun c => !(c.row.testBit x)))
          (mark (v.biUnion r)) l, View d a r p v u := by
      intro v hvs hx l hl
      refine ih _ l (fun i hi j hj => hd i (hvs hi) j (hvs hj))
        hl (fun i hi => hn i (hvs hi)) ?_ ?_
      · intro j hj z hz
        exact (List.mem_cons.mp (ho j (hvs hj) z hz)).resolve_left (by
          rintro rfl
          exact hx (mem_biUnion.mpr ⟨j,hj,hz⟩))
      · intro j hj
        obtain ⟨b,hb,hm⟩ := ht j (hvs hj)
        refine ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,hm⟩
        rw [hm.shape, Bool.not_eq_true']
        simpa using mt (bit_mark _ _).mp (fun hz => hx (mem_biUnion.mpr ⟨j,hj,hz⟩))
    rw [buckets, walk]
    by_cases hx : x ∈ s.biUnion r
    · rw [ite_eq_left ((bit_mark _ _).mpr hx)]
      obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
      obtain ⟨c,hc,hmod⟩ := ht i hi
      have hno : x ∉ (s.erase i).biUnion r := by
        intro he
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp he
        exact disjoint_left.mp (hd i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1) hxj hxi
      obtain ⟨u,hu,hv⟩ := sub (erase_subset i s) hno (t.erase (grade (r i))) (grades_drop hg hi)
      refine ⟨merge c.out u, List.mem_flatMap.mpr ⟨c, List.mem_filter.mpr ⟨hc,?_⟩,?_⟩,
        view_step hi hmod hv⟩
      · rw [hmod.shape, bit_mark]
        exact hxi
      · have le : r i ⊆ s.biUnion r := fun z hz => mem_biUnion.mpr ⟨i,hi,hz⟩
        simp only [hmod.shape, hmod.weight, submark le, beq_self_eq_true,
          List.contains_iff_mem.mpr (grades_mem hg hi), Bool.and_self, ite_true, take_word hd hi]
        exact List.mem_map.mpr ⟨u,hu,rfl⟩
    · rw [ite_eq_right (mt (bit_mark _ _).mp hx)]
      exact sub (Finset.Subset.refl _) hx t hg

end OA09Search
