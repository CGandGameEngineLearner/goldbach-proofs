import Mathlib
import Conjectures.TriangleLogSaving.Oj03.Data

namespace J
open Finset
namespace Block
abbrev fix (j y : ℕ) := j ≠ 175 ∧ (code0 j).testBit y = true
abbrev lo (i x j y : ℕ) := fix j y ∨ (i = j ∧ x = y)
abbrev hi (i x j y : ℕ) := fix j y ∨ (j ∈ G ∧ y ∈ X ∧ (y ≠ x ∨ i = j))
abbrev apart (i x j u v : ℕ) :=
  (hi i x j u ∧ ¬ lo i x j v) ∨ (¬ lo i x j u ∧ hi i x j v)
abbrev same (i x j u v : ℕ) :=
  (hi i x j u ∧ hi i x j v) ∨ (¬ lo i x j u ∧ ¬ lo i x j v)
instance (i x j u v : ℕ) : Decidable (apart i x j u v) := by
  unfold apart hi lo fix
  infer_instance
instance (i x j u v : ℕ) : Decidable (same i x j u v) := by
  unfold same hi lo fix
  infer_instance
def tests : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(30,9,126,6,126,9,171),
  (30,45,169,45,169,81,5),
  (30,51,169,51,169,81,5),
  (30,67,169,67,169,81,5),
  (30,96,169,28,169,96,31),
  (30,124,169,81,169,124,5),
  (37,40,148,40,148,100,6),
  (37,44,55,16,55,44,22),
  (37,51,55,16,55,51,22),
  (37,77,55,13,55,77,22),
  (37,78,55,16,55,78,22),
  (37,124,148,100,148,124,6),
  (37,154,148,74,148,154,36),
  (37,170,148,100,148,170,22),
  (47,44,164,44,164,99,13),
  (47,77,46,8,46,77,19),
  (47,78,99,164,20,78,13),
  (47,79,46,8,46,79,127),
  (47,95,164,95,164,99,13),
  (47,105,164,99,164,105,13),
  (103,10,158,10,158,121,102),
  (103,34,158,34,158,121,102),
  (103,67,158,67,158,121,102),
  (103,78,158,78,158,121,102),
  (103,112,158,3,158,112,17),
  (103,154,158,112,158,154,18),
  (121,34,63,34,63,150,1),
  (121,61,30,43,61,81,139),
  (121,67,63,67,63,150,1),
  (121,95,30,42,30,95,162),
  (173,7,86,7,86,159,132),
  (173,9,12,9,12,19,127),
  (173,10,83,10,83,71,78),
  (173,40,90,140,40,142,140),
  (173,51,12,42,12,51,127),
  (173,77,12,0,12,77,146),
  (173,112,119,111,119,112,100)]
def chk (i x a b c d w : ℕ) := decide (
  i ∈ G ∧ a ∈ D ∧ b ∈ D ∧ c ∈ D ∧ d ∈ D ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
  (a = c ∨ (b ≠ c ∧ d ≠ c)) ∧
  ∀ j ∈ N, apart i x j a b →
    ((a = c ∧ apart i x j a d) ∨ (a ≠ c ∧ same i x j c d)) → j = w)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 65536 in
theorem chk_ok : (tests.all fun ⟨i,x,a,b,c,d,w⟩ => chk i x a b c d w) = true := by
  decide +kernel
end Block

theorem owns (f : ℕ → Finset ℕ) (hf : valid f) (i : ℕ) (hi : i ∈ G)
    (j : ℕ) (hj : j ∈ G) (hne : i ≠ j) : Disjoint (f i) (f j) := by
  have hjoin : f i ∪ (G.erase i).biUnion f = X := by
    rw [← biUnion_insert, insert_erase hi, hf.1]
  have hsmall : ((G.erase i).biUnion f).card ≤ 18 := by
    refine card_biUnion_le.trans ?_
    have ee : ∑ k ∈ G.erase i, (f k).card = ∑ _k ∈ G.erase i, 3 :=
      sum_congr rfl (fun k hk => (hf.2 k (mem_of_mem_erase hk)).1)
    rw [ee, sum_const, card_erase_of_mem hi, show G.card = 7 by decide]
    decide
  have ds : Disjoint (f i) ((G.erase i).biUnion f) := by
    apply card_union_eq_card_add_card.mp
    apply le_antisymm (card_union_le _ _)
    rw [hjoin, (hf.2 i hi).1, show X.card = 21 by decide +kernel]
    omega
  exact ds.mono_right (fun y hy => mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hne.symm,hj⟩,hy⟩)

namespace Block
theorem bounds {f : ℕ → Finset ℕ} {i x : ℕ} (hf : valid f) (hi' : i ∈ G) (hx : x ∈ f i)
    (j y : ℕ) (hy : y ∈ D) :
    (lo i x j y → y ∈ row f j) ∧ (y ∈ row f j → hi i x j y) := by
  have hs : y ∈ src j ↔ fix j y := by
    by_cases h : j = 175 <;> simp [src,fix,h,r,hy]
  rw [row,mem_union,hs]
  constructor
  · rintro (p|⟨rfl,rfl⟩)
    · exact Or.inl p
    · exact Or.inr (by simpa [hi'] using hx)
  · rintro (p|p)
    · exact Or.inl p
    by_cases hj : j ∈ G
    · simp only [hj,ite_true] at p
      refine Or.inr ⟨hj, ?_, ?_⟩
      · rw [← hf.1]
        exact mem_biUnion.mpr ⟨j,hj,p⟩
      · by_cases eq : i = j
        · exact Or.inr eq
        · exact Or.inl (fun ey => disjoint_left.mp (owns f hf i hi' j hj eq) hx (ey ▸ p))
    · simp [hj] at p

theorem exclude (f : ℕ → Finset ℕ) (hf : valid f) (hp : passes N (row f))
    (i x a b c d w : ℕ) (h : chk i x a b c d w) : x ∉ f i := by
  intro hx
  obtain ⟨hi',ha,hb,hc,hd,ab,ad,bd,dis,go⟩ := of_decide_eq_true h
  have sep1 (j u v : ℕ) (hu : u ∈ D) (hv : v ∈ D) (h : sep (row f j) u v) :
      apart i x j u v := by
    have bu := bounds hf hi' hx j u hu
    have bv := bounds hf hi' hx j v hv
    by_cases p : u ∈ row f j
    · exact Or.inl ⟨bu.2 p, mt bv.1 (h.mp p)⟩
    · exact Or.inr ⟨mt bu.1 p,bv.2 (not_not.mp (mt h.mpr p))⟩
  have sep2 (j : ℕ) (h : ¬ sep (row f j) c d) : same i x j c d := by
    have bu := bounds hf hi' hx j c hc
    have bv := bounds hf hi' hx j d hd
    by_cases p : c ∈ row f j
    · have q : d ∈ row f j := by
        by_contra q
        exact h (iff_of_true p q)
      exact Or.inl ⟨bu.2 p,bv.2 q⟩
    · have q : d ∉ row f j := fun q => h (iff_of_false p (not_not.mpr q))
      exact Or.inr ⟨mt bu.1 p, mt bv.1 q⟩
  by_cases ac : a = c
  · have many := (hp a ha b hb d hd ab ad bd).1
    refine (not_lt_of_ge many) (lt_of_le_of_lt ?_ (show 1 < 2 by decide))
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨jn,jb,jd⟩ := mem_filter.mp hj
    obtain ⟨kn,kb,kd⟩ := mem_filter.mp hk
    exact (go j jn (sep1 j a b ha hb jb) (Or.inl ⟨ac,sep1 j a d ha hd jd⟩)).trans
      (go k kn (sep1 k a b ha hb kb) (Or.inl ⟨ac,sep1 k a d ha hd kd⟩)).symm
  · obtain ⟨bc,dc⟩ := dis.resolve_left ac
    have many := (hp a ha b hb c hc ab ac bc).2 d hd ad.symm bd.symm dc
    refine (not_lt_of_ge many) (lt_of_le_of_lt ?_ (show 1 < 2 by decide))
    apply card_le_one.mpr
    intro j hj k hk
    obtain ⟨jn,jb,jd⟩ := mem_filter.mp hj
    obtain ⟨kn,kb,kd⟩ := mem_filter.mp hk
    exact (go j jn (sep1 j a b ha hb jb) (Or.inr ⟨ac,sep2 j jd⟩)).trans
      (go k kn (sep1 k a b ha hb kb) (Or.inr ⟨ac,sep2 k kd⟩)).symm
end Block

def bad : List (ℕ × ℕ) := Block.tests.map fun v => (v.1, v.2.1)

theorem blocked (f : ℕ → Finset ℕ) (hf : valid f) (hp : passes N (row f))
    (i x : ℕ) (h : (i,x) ∈ bad) : x ∉ f i := by
  obtain ⟨⟨i',x',a,b,c,d,w⟩,ht,he⟩ := List.mem_map.mp h
  change (i',x') = (i,x) at he
  cases he
  exact Block.exclude f hf hp _ _ a b c d w (List.all_eq_true.mp Block.chk_ok _ ht)
end J
