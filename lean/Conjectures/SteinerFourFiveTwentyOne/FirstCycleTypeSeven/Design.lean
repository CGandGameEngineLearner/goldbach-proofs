import Mathlib
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSeven.Label

/-! Derivation at the pair of points 19 and 20. -/

namespace Sts19
namespace Bridge

open Finset

abbrev Blocks := Finset Points

def linkEdges (D : Blocks) (T B : Points) :=
  (D.filter (fun C => T ⊆ C ∧ C ≠ B)).image (fun C => C \ T)

def count (X : Points) (E : Blocks) (n : Nat) :=
  ((X.powersetCard n).filter (fun S => ∀ e ∈ E, e ⊆ S ∨ Disjoint e S)).card

def rank (X : Points) (E : Blocks) :=
  let a := count X E 4
  let b := count X E 6
  if 3 ≤ a then 1 else if 2 ≤ a then 2 else
  if 1 ≤ a then (if 1 ≤ b then 3 else 4) else
  if 1 ≤ b then 5 else if 1 ≤ count X E 8 then 6 else 7

def occurs (D : Blocks) (k : Nat) :=
  ∃ B ∈ D, ∃ T ⊆ B, ∃ U ⊆ B, T.card = 3 ∧ U.card = 3 ∧ (T ∩ U).card = 2 ∧
    rank (univ \ B) (linkEdges D T B ∪ linkEdges D U B) = k

def Design (D : Blocks) : Prop :=
  (∀ B ∈ D, B.card = 5) ∧ (∀ Q : Points, Q.card = 4 → ∃! B : Points, B ∈ D ∧ Q ⊆ B)

def Base : Points := {19,20}
def V : Points := univ \ Base
def T (x : P) := insert x Base
def Q (x y : P) := insert y (T x)
def B (x y z : P) := insert z (Q x y)

variable {D : Blocks} {x y z p : P}


theorem base_size : Base.card = 2 := by decide
theorem residual_size : V.card = 19 := by decide +kernel

theorem residual {v : P} : v ∈ V ↔ v ∉ Base := by simp [V]

theorem triple_size (hx : x ∈ V) : (T x).card = 3 := by
  rw [T, card_insert_of_notMem (residual.mp hx),base_size]

theorem quad_size (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) : (Q x y).card = 4 := by
  rw [Q, card_insert_of_notMem, triple_size hx]
  simp [T,hxy.symm,residual.mp hy]

theorem away : z ∉ Q x y ↔ z ∈ V ∧ z ≠ x ∧ z ≠ y := by
  simp only [Q, T, mem_insert, residual]
  grind

theorem complete (h : Design D) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    ∃! v, v ∉ Q x y ∧ B x y v ∈ D := by
  have hc := quad_size hx hy hxy
  obtain ⟨C,⟨hC,hq⟩,hu⟩ := h.2 _ hc
  have h1 : (C \ Q x y).card = 1 := by rw [card_sdiff_of_subset hq, h.1 _ hC, hc]
  obtain ⟨v,hv⟩ := card_eq_one.mp h1
  have hmem : v ∈ C \ Q x y := by rw [hv]; exact mem_singleton_self _
  have he : B x y v = C := by
    rw [B, ← singleton_union, ← hv, sdiff_union_of_subset hq]
  refine ⟨v, ⟨(mem_sdiff.mp hmem).2, he.symm ▸ hC⟩, ?_⟩
  intro w hw
  have h' := hu (B x y w) ⟨hw.2, subset_insert _ _⟩
  have hwc : w ∈ C := by rw [← h']; exact mem_insert_self _ _
  exact mem_singleton.mp (hv ▸ (mem_sdiff.mpr ⟨hwc,hw.1⟩ : w ∈ C \ Q x y))

noncomputable def third (h : Design D) (a b : P) : P :=
  if e : a ∈ V ∧ b ∈ V ∧ a ≠ b then (complete h e.1 e.2.1 e.2.2).exists.choose else a

theorem third_spec (h : Design D) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    (third h x y ∈ V ∧ third h x y ≠ x ∧ third h x y ≠ y) ∧
      B x y (third h x y) ∈ D := by
  rw [← away, third, dite_eq_left (show x ∈ V ∧ y ∈ V ∧ x ≠ y from ⟨hx,hy,hxy⟩)]
  exact (complete h hx hy hxy).exists.choose_spec

theorem third_eq (h : Design D) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y)
    (hz : z ∉ Q x y) (hB : B x y z ∈ D) : third h x y = z := by
  obtain ⟨ha,hb⟩ := third_spec h hx hy hxy
  exact (complete h hx hy hxy).unique ⟨away.mpr ha,hb⟩ ⟨hz,hB⟩

theorem third_comm (h : Design D) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    third h x y = third h y x := by
  obtain ⟨⟨hv,hn,hm⟩,hB⟩ := third_spec h hy hx hxy.symm
  apply third_eq h hx hy hxy (away.mpr ⟨hv,hm,hn⟩)
  simpa only [B,Q,T,insert_comm x y Base] using hB

theorem third_pair (h : Design D) (hx : x ∈ V) (hy : y ∈ V) (hxy : x ≠ y) :
    third h x y ∈ V ∧ third h x y ≠ x ∧ third h x y ≠ y ∧ third h x (third h x y) = y := by
  obtain ⟨⟨hv,hn,hm⟩,hB⟩ := third_spec h hx hy hxy
  refine ⟨hv,hn,hm,third_eq h hx hv hn.symm (away.mpr ⟨hy,hxy.symm,hm.symm⟩) ?_⟩
  simpa only [B,Q,insert_comm y (third h x y) (T x)] using hB


theorem outside_eq (x y z : P) : V \ {x,y,z} = univ \ B x y z := by
  ext v
  simp only [mem_sdiff, mem_insert, mem_singleton, residual, mem_univ, B,Q,T]
  grind

theorem links_closed (h : Design D) (hx : x ∈ V) (R S : Points)
    (hS : ∀ p ∈ S, p ∈ V ∧ p ≠ x ∧ third h x p ∈ S) :
    ∀ e ∈ linkEdges D (T x) R, e ⊆ S ∨ Disjoint e S := by
  intro e he
  obtain ⟨C,hC,rfl⟩ := mem_image.mp he
  obtain ⟨hCD,hTC,_⟩ := mem_filter.mp hC
  by_cases hd : Disjoint (C \ T x) S
  · exact .inr hd
  left
  obtain ⟨p,hp,hpS⟩ := not_disjoint_iff.mp hd
  obtain ⟨hpv,hpx,hq⟩ := hS p hpS
  have hquad : Q x p ⊆ C :=
    insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,hTC⟩
  have hB := (third_spec h hx hpv hpx.symm).2
  have heq : C = B x p (third h x p) :=
    (h.2 _ (quad_size hx hpv hpx.symm)).unique ⟨hCD,hquad⟩ ⟨hB,subset_insert _ _⟩
  intro z hz
  obtain ⟨hzc,hzt⟩ := mem_sdiff.mp hz
  rw [heq,B,Q] at hzc
  rcases mem_insert.mp hzc with rfl | hz'
  · exact hq
  rcases mem_insert.mp hz' with rfl | hz''
  · exact hpS
  · exact (hzt hz'').elim

theorem triple_inter (hxy : x ≠ y) : (T x ∩ T y).card = 2 := by
  have he : T x ∩ T y = Base := by
    ext v
    simp only [T,mem_inter,mem_insert]
    grind
  rw [he,base_size]

theorem rank_barrier {X S : Points} {E : Blocks} (hr : 7 ≤ rank X E)
    (hs : S ⊆ X) (he : ∀ e ∈ E, e ⊆ S ∨ Disjoint e S) :
    S.card ≠ 4 ∧ S.card ≠ 6 ∧ S.card ≠ 8 := by
  have hcount : ∀ n, S.card = n → 1 ≤ count X E n := by
    intro n hn
    exact card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hn⟩,he⟩⟩
  have h4 := hcount 4
  have h6 := hcount 6
  have h8 := hcount 8
  unfold rank at hr
  dsimp only at hr
  repeat' split at hr
  all_goals omega

theorem barrier (h : Design D) (hmin : ∀ j, occurs D j → 7 ≤ j)
    (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y)
    (S : Points) (hs : S ⊆ V \ {x,y,third h x y})
    (hcl : ∀ p ∈ S, third h x p ∈ S ∧ third h y p ∈ S) :
    S.card ≠ 4 ∧ S.card ≠ 6 ∧ S.card ≠ 8 := by
  let R := B x y (third h x y)
  have hR : R ∈ D := (third_spec h hx hy hne).2
  have hxt : T x ⊆ R := (subset_insert _ _).trans (subset_insert _ _)
  have hyt : T y ⊆ R := by
    unfold R B Q T
    rw [insert_comm y x Base]
    exact (subset_insert _ _).trans (subset_insert _ _)
  have hr : 7 ≤ rank (univ \ R) (linkEdges D (T x) R ∪ linkEdges D (T y) R) :=
    hmin _ ⟨R,hR,T x,hxt,T y,hyt,triple_size hx,triple_size hy,triple_inter hne,rfl⟩
  have hv : ∀ p ∈ S, p ∈ V ∧ p ≠ x ∧ p ≠ y := by
    intro p hp
    have hw := hs hp
    simp only [mem_sdiff,mem_insert,mem_singleton] at hw
    grind
  rw [outside_eq] at hs
  apply rank_barrier hr hs
  intro e he
  rcases mem_union.mp he with hl | hl
  · exact links_closed h hx R S (fun p hp =>
      ⟨(hv p hp).1,(hv p hp).2.1,(hcl p hp).1⟩) e hl
  · exact links_closed h hy R S (fun p hp =>
      ⟨(hv p hp).1,(hv p hp).2.2,(hcl p hp).2⟩) e hl


noncomputable def derived (h : Design D) (hmin : ∀ j, occurs D j → 7 ≤ j) : Space where
  V := V
  size := residual_size
  f := third h
  comm := third_comm h
  pair := third_pair h
  barrier := barrier h hmin

theorem build_table (h : Design D) (hmin : ∀ j, occurs D j → 7 ≤ j) :
    ∃ G : Table, Canon G := by
  apply Frame.exists_canon (derived h hmin)
  intro p q hp hq
  change p ∈ V at hp
  change q ∈ V at hq
  change third h p q ∈ V
  by_cases e : p = q
  · subst q
    simpa [third] using hp
  · exact (third_pair h hp hq e).1

end Bridge
end Sts19
