import Mathlib
import Conjectures.SteinerFourFiveTwentyOne.FirstCycleTypeSix.Label

/-! Derivation at the two points common to a witnessing pair of triples. -/

namespace Sts19Six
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

structure Anchor where
  pts : Points
  two : pts.card = 2

def V (A : Anchor) : Points := univ \ A.pts
def T (A : Anchor) (x : P) := insert x A.pts
def Q (A : Anchor) (x y : P) := insert y (T A x)
def B (A : Anchor) (x y z : P) := insert z (Q A x y)

variable {D : Blocks} {x y z p : P} {A : Anchor}

theorem residual_size (A : Anchor) : (V A).card = 19 := by
  rw [V,card_sdiff_of_subset (subset_univ _), A.two, card_univ]
  decide

theorem residual {v : P} : v ∈ V A ↔ v ∉ A.pts := by simp [V]

theorem triple_size (hx : x ∈ V A) : (T A x).card = 3 := by
  rw [T, card_insert_of_notMem (residual.mp hx),A.two]

theorem quad_size (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) : (Q A x y).card = 4 := by
  rw [Q, card_insert_of_notMem, triple_size hx]
  simp [T,hxy.symm,residual.mp hy]

theorem away : z ∉ Q A x y ↔ z ∈ V A ∧ z ≠ x ∧ z ≠ y := by
  simp only [Q, T, mem_insert, residual]
  grind

theorem complete (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    ∃! v, v ∉ Q A x y ∧ B A x y v ∈ D := by
  have hc := quad_size hx hy hxy
  obtain ⟨C,⟨hC,hq⟩,hu⟩ := h.2 _ hc
  have h1 : (C \ Q A x y).card = 1 := by rw [card_sdiff_of_subset hq, h.1 _ hC, hc]
  obtain ⟨v,hv⟩ := card_eq_one.mp h1
  have hmem : v ∈ C \ Q A x y := by rw [hv]; exact mem_singleton_self _
  have he : B A x y v = C := by
    rw [B, ← singleton_union, ← hv, sdiff_union_of_subset hq]
  refine ⟨v, ⟨(mem_sdiff.mp hmem).2, he.symm ▸ hC⟩, ?_⟩
  intro w hw
  have h' := hu (B A x y w) ⟨hw.2, subset_insert _ _⟩
  have hwc : w ∈ C := by rw [← h']; exact mem_insert_self _ _
  exact mem_singleton.mp (hv ▸ (mem_sdiff.mpr ⟨hwc,hw.1⟩ : w ∈ C \ Q A x y))

noncomputable def third (A : Anchor) (h : Design D) (a b : P) : P :=
  if e : a ∈ V A ∧ b ∈ V A ∧ a ≠ b then (complete h e.1 e.2.1 e.2.2).exists.choose else a

theorem third_spec (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    (third A h x y ∈ V A ∧ third A h x y ≠ x ∧ third A h x y ≠ y) ∧
      B A x y (third A h x y) ∈ D := by
  rw [← away, third, dite_eq_left (show x ∈ V A ∧ y ∈ V A ∧ x ≠ y from ⟨hx,hy,hxy⟩)]
  exact (complete h hx hy hxy).exists.choose_spec

theorem third_eq (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y)
    (hz : z ∉ Q A x y) (hB : B A x y z ∈ D) : third A h x y = z := by
  obtain ⟨ha,hb⟩ := third_spec h hx hy hxy
  exact (complete h hx hy hxy).unique ⟨away.mpr ha,hb⟩ ⟨hz,hB⟩

theorem third_comm (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    third A h x y = third A h y x := by
  obtain ⟨⟨hv,hn,hm⟩,hB⟩ := third_spec h hy hx hxy.symm
  apply third_eq h hx hy hxy (away.mpr ⟨hv,hm,hn⟩)
  simpa only [B,Q,T,insert_comm x y A.pts] using hB

theorem third_pair (h : Design D) (hx : x ∈ V A) (hy : y ∈ V A) (hxy : x ≠ y) :
    third A h x y ∈ V A ∧ third A h x y ≠ x ∧ third A h x y ≠ y ∧ third A h x (third A h x y) = y := by
  obtain ⟨⟨hv,hn,hm⟩,hB⟩ := third_spec h hx hy hxy
  refine ⟨hv,hn,hm,third_eq h hx hv hn.symm (away.mpr ⟨hy,hxy.symm,hm.symm⟩) ?_⟩
  simpa only [B,Q,insert_comm y (third A h x y) (T A x)] using hB


theorem outside_eq (x y z : P) : V A \ {x,y,z} = univ \ B A x y z := by
  ext v
  simp only [mem_sdiff, mem_insert, mem_singleton, residual, mem_univ, B,Q,T]
  grind

theorem links_closed (h : Design D) (hx : x ∈ V A) (R S : Points)
    (hS : ∀ p ∈ S, p ∈ V A ∧ p ≠ x ∧ third A h x p ∈ S) :
    ∀ e ∈ linkEdges D (T A x) R, e ⊆ S ∨ Disjoint e S := by
  intro e he
  obtain ⟨C,hC,rfl⟩ := mem_image.mp he
  obtain ⟨hCD,hTC,_⟩ := mem_filter.mp hC
  by_cases hd : Disjoint (C \ T A x) S
  · exact .inr hd
  left
  obtain ⟨p,hp,hpS⟩ := not_disjoint_iff.mp hd
  obtain ⟨hpv,hpx,hq⟩ := hS p hpS
  have hquad : Q A x p ⊆ C :=
    insert_subset_iff.mpr ⟨(mem_sdiff.mp hp).1,hTC⟩
  have hB := (third_spec h hx hpv hpx.symm).2
  have heq : C = B A x p (third A h x p) :=
    (h.2 _ (quad_size hx hpv hpx.symm)).unique ⟨hCD,hquad⟩ ⟨hB,subset_insert _ _⟩
  intro z hz
  obtain ⟨hzc,hzt⟩ := mem_sdiff.mp hz
  rw [heq,B,Q] at hzc
  rcases mem_insert.mp hzc with rfl | hz'
  · exact hq
  rcases mem_insert.mp hz' with rfl | hz''
  · exact hpS
  · exact (hzt hz'').elim

theorem triple_inter (hxy : x ≠ y) : (T A x ∩ T A y).card = 2 := by
  have he : T A x ∩ T A y = A.pts := by
    ext v
    simp only [T,mem_inter,mem_insert]
    grind
  rw [he,A.two]

theorem rank_barrier {X S : Points} {E : Blocks} (hr : 6 ≤ rank X E)
    (hs : S ⊆ X) (he : ∀ e ∈ E, e ⊆ S ∨ Disjoint e S) :
    S.card ≠ 4 ∧ S.card ≠ 6 := by
  have hcount : ∀ n, S.card = n → 1 ≤ count X E n := by
    intro n hn
    exact card_pos.mpr ⟨S,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hn⟩,he⟩⟩
  have h4 := hcount 4
  have h6 := hcount 6
  unfold rank at hr
  dsimp only at hr
  repeat' split at hr
  all_goals omega

theorem barrier (h : Design D) (hmin : ∀ j, occurs D j → 6 ≤ j)
    (hx : x ∈ V A) (hy : y ∈ V A) (hne : x ≠ y)
    (S : Points) (hs : S ⊆ V A \ {x,y,third A h x y})
    (hcl : ∀ p ∈ S, third A h x p ∈ S ∧ third A h y p ∈ S) :
    S.card ≠ 4 ∧ S.card ≠ 6 := by
  let R := B A x y (third A h x y)
  have hR : R ∈ D := (third_spec h hx hy hne).2
  have hxt : T A x ⊆ R := (subset_insert _ _).trans (subset_insert _ _)
  have hyt : T A y ⊆ R := by
    unfold R B Q T
    rw [insert_comm y x A.pts]
    exact (subset_insert _ _).trans (subset_insert _ _)
  have hr : 6 ≤ rank (univ \ R) (linkEdges D (T A x) R ∪ linkEdges D (T A y) R) :=
    hmin _ ⟨R,hR,T A x,hxt,T A y,hyt,triple_size hx,triple_size hy,triple_inter hne,rfl⟩
  have hv : ∀ p ∈ S, p ∈ V A ∧ p ≠ x ∧ p ≠ y := by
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


noncomputable def derived (A : Anchor) (h : Design D) (hmin : ∀ j, occurs D j → 6 ≤ j) : Space where
  V := V A
  size := residual_size A
  f := third A h
  comm := third_comm h
  pair := third_pair h
  barrier := barrier h hmin

theorem whole (A : Anchor) (h : Design D) (hmin : ∀ j, occurs D j → 6 ≤ j) :
    Whole (derived A h hmin) := by
  intro p q hp hq
  change p ∈ V A at hp
  change q ∈ V A at hq
  change third A h p q ∈ V A
  by_cases e : p = q
  · subst q
    simpa [third] using hp
  · exact (third_pair h hp hq e).1

/-- Rank six supplies a closed octet in the outside point set. -/
theorem eight_witness {X : Points} {E : Blocks} (he : rank X E = 6) :
    ∃ S ⊆ X, S.card = 8 ∧ ∀ e ∈ E, e ⊆ S ∨ Disjoint e S := by
  have hc : 1 ≤ count X E 8 := by
    unfold rank at he
    dsimp only at he
    repeat' split at he
    all_goals omega
  obtain ⟨S,hS⟩ := card_pos.mp hc
  obtain ⟨hp,hcl⟩ := mem_filter.mp hS
  exact ⟨S,(mem_powersetCard.mp hp).1,(mem_powersetCard.mp hp).2,hcl⟩

theorem as_triple {W : Points} (h : A.pts ⊆ W) (hW : W.card = 3) :
    ∃ x ∈ V A, W = T A x := by
  have he : (W \ A.pts).card = 1 := by rw [card_sdiff_of_subset h, hW, A.two]
  obtain ⟨x,hx⟩ := card_eq_one.mp he
  have hmem : x ∈ W \ A.pts := by rw [hx]; exact mem_singleton_self _
  refine ⟨x,residual.mpr (mem_sdiff.mp hmem).2,?_⟩
  rw [T, ← singleton_union, ← hx, sdiff_union_of_subset h]

theorem link_invariant (h : Design D) (hx : x ∈ V A) {R S : Points} (hT : T A x ⊆ R)
    (hcl : ∀ e ∈ linkEdges D (T A x) R, e ⊆ S ∨ Disjoint e S)
    (hp : p ∈ S) (hout : p ∉ R) : third A h x p ∈ S := by
  have hpt : p ∉ T A x := fun z => hout (hT z)
  have hpv : p ∈ V A := residual.mpr (fun z => hpt (mem_insert_of_mem z))
  have hne : x ≠ p := fun e => hpt (e ▸ mem_insert_self _ _)
  let C := B A x p (third A h x p)
  obtain ⟨ht,hC⟩ := third_spec h hx hpv hne
  have hpC : p ∈ C := mem_insert_of_mem (mem_insert_self _ _)
  have htC : T A x ⊆ C := (subset_insert _ _).trans (subset_insert _ _)
  have hneq : C ≠ R := fun e => hout (e ▸ hpC)
  have hlink : C \ T A x ∈ linkEdges D (T A x) R :=
    mem_image.mpr ⟨C,mem_filter.mpr ⟨hC,htC,hneq⟩,rfl⟩
  have hsub := (hcl _ hlink).resolve_right
    (not_disjoint_iff.mpr ⟨p,mem_sdiff.mpr ⟨hpC,hpt⟩,hp⟩)
  exact hsub (mem_sdiff.mpr ⟨mem_insert_self _ _,
    fun hc => away.mpr ht (mem_insert_of_mem hc)⟩)

theorem build_table (h : Design D) (h6 : occurs D 6) (hmin : ∀ j, occurs D j → 6 ≤ j) :
    ∃ G : Table, Canon G := by
  obtain ⟨R,hR,T₁,hT,T₂,hU,ht,hu,hcap,hrank⟩ := h6
  let A : Anchor := ⟨T₁ ∩ T₂,hcap⟩
  obtain ⟨x,hx,he⟩ := as_triple (A := A) inter_subset_left ht
  obtain ⟨y,hy,hf⟩ := as_triple (A := A) inter_subset_right hu
  have hxy : x ≠ y := by
    intro eq
    have e : T₁ = T₂ := by rw [he,hf,eq]
    rw [e,inter_self,hu] at hcap
    contradiction
  rw [he] at hT
  rw [hf] at hU
  rw [he,hf] at hrank
  have hq : Q A x y ⊆ R := insert_subset_iff.mpr ⟨hU (mem_insert_self _ _),hT⟩
  have hB : B A x y (third A h x y) = R :=
    (h.2 _ (quad_size hx hy hxy)).unique
      ⟨(third_spec h hx hy hxy).2,subset_insert _ _⟩ ⟨hR,hq⟩
  obtain ⟨S,hS,hc,hE⟩ := eight_witness hrank
  apply Frame.exists_canon (whole A h hmin) (x := x) (y := y) hx hy hxy (S := S)
  refine ⟨?_,hc,?_⟩
  · change S ⊆ V A \ {x,y,third A h x y}
    rw [outside_eq,hB]
    exact hS
  · intro p hp
    have hout := (mem_sdiff.mp (hS hp)).2
    exact ⟨link_invariant h hx hT (fun e hmem => hE e (mem_union_left _ hmem)) hp hout,
      link_invariant h hy hU (fun e hmem => hE e (mem_union_right _ hmem)) hp hout⟩

end Bridge
end Sts19Six
