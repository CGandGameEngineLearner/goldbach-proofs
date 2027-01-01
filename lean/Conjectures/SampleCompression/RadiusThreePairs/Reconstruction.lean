import Mathlib
import Conjectures.SampleCompression.RadiusThreePairs.Shadow
import Conjectures.SampleCompression.RadiusThreePairs.Repairs

namespace PairBall

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {H : Set (Finset X)} {D : Plan H}
  {x y z a b u v : X}

variable {P : Finset X} {N : Set X} {M : X → X → X → Prop}

/-- The mixed rule adds at most one point to its intersection. -/
def decode (D : Plan H) (M : X → X → X → Prop) (p n : Finset X) : Set X :=
  if n = ∅ then ↑(D.pp p)
  else if p = ∅ then {y | ∀ R ∈ H, Disjoint n R → y ∈ R}
  else {y | ∃ x ∈ p, ∃ z ∈ n, Forces H z x y ∨ M z x y}

def Hit (D : Plan H) (M : X → X → X → Prop) (P : Finset X) (N : Set X) : Prop :=
  ∃ p n, Key P N p n ∧ (↑P : Set X) ⊆ decode D M p n ∧ Disjoint N (decode D M p n)

theorem hit_pp (D : Plan H) (M : X → X → X → Prop) (e : Finset X)
    (sub : e ⊆ P) (sz : e.card = 2) (hp : P ⊆ D.pp e)
    (hn : Disjoint N (↑(D.pp e) : Set X)) : Hit D M P N := by
  exact ⟨e, ∅, ⟨sub, by simp, by simp [sz]⟩, by simpa [decode] using hp,
    by simpa [decode] using hn⟩

theorem local_two (l : Local H P N) (hx : x ∈ P) (hz : z ∈ N) (hy : y ∈ N) :
    ∃ R ∈ H, x ∈ R ∧ z ∉ R ∧ y ∉ R := by
  have sz : ({z,y} : Finset X).card ≤ 2 := by
    by_cases h : z = y <;> simp [h]
  obtain ⟨R,mem,sub,dis⟩ := l {x} {z,y} (by simp [hx]) (by simp [Set.insert_subset_iff,hz,hy])
    (by simp only [card_singleton]; omega)
  exact ⟨R,mem,sub (by simp),disjoint_left.mp dis (by simp),disjoint_left.mp dis (by simp)⟩

theorem hit_mixed (D : Plan H) (l : Local H P N) (hx : x ∈ P) (hz : z ∈ N)
    (supply : ∀ y ∈ P, Forces H z x y ∨ M z x y)
    (ok : ∀ y ∈ N, ¬ M z x y) : Hit D M P N := by
  have hmix : decode D M {x} {z} = {y | Forces H z x y ∨ M z x y} := by
    ext w
    simp [decode]
  refine ⟨{x},{z},⟨singleton_subset_iff.mpr hx, by simp [hz], by simp⟩,?_,?_⟩
  · rw [hmix]
    exact fun y hy => supply y hy
  rw [hmix, Set.disjoint_left]
  intro y hy hin
  rcases hin with f | m
  · obtain ⟨R,mem,xR,zR,yR⟩ := local_two l hx hz hy
    exact yR (f R mem zR xR)
  · exact ok y hy m

theorem hit_neg (D : Plan H) (M : X → X → X → Prop) (l : Local H P N)
    (n : Finset X) (sub : (↑n : Set X) ⊆ N) (sz : n.card = 2)
    (force : ∀ R ∈ H, Disjoint n R → P ⊆ R) : Hit D M P N := by
  have hn : n ≠ ∅ := by rintro rfl; simp at sz
  refine ⟨∅, n, ⟨empty_subset _, sub, by simp [sz]⟩, ?_, ?_⟩
  · simp only [decode, hn, ↓reduceIte]
    exact fun y hy R r d => force R r d hy
  rw [Set.disjoint_left]
  simp only [decode, hn, ↓reduceIte, Set.mem_ofPred_eq]
  intro y hy hi
  have hle := card_insert_le y n
  obtain ⟨R,hR,_,dis⟩ := l ∅ (insert y n) (empty_subset _)
    (by simpa [Set.insert_subset_iff] using And.intro hy sub) (by simp only [card_empty]; omega)
  rw [disjoint_insert_left] at dis
  exact dis.1 (hi R hR dis.2)

lemma Local.separate (l : Local H P N) (px : x ∈ P) (nx : x ∈ N) : False := by
  obtain ⟨_,_,p,n,_⟩ := local_two l px nx nx
  exact n p

/-- Two negative observations can force the positive endpoint. -/
theorem via_cover (D : Plan H) (M : X → X → X → Prop) (l : Local H P N)
    (hz : z ∈ N) (hy : y ∈ N) (ne : y ≠ z)
    (c : Cover H z x y) (force : ∀ R ∈ H, z ∉ R → x ∈ R → P ⊆ R) :
    Hit D M P N := by
  apply hit_neg D M l {y,z} (by simp [Set.insert_subset_iff,hy,hz]) (by simp [ne])
  intro R hR dis
  have zR := disjoint_left.mp dis (show z ∈ ({y,z} : Finset X) by simp)
  have yR := disjoint_left.mp dis (show y ∈ ({y,z} : Finset X) by simp)
  exact force R hR zR ((c R hR zR).resolve_right yR)

omit [DecidableEq X] in
lemma forces_self (H : Set (Finset X)) (z x : X) : Forces H z x x :=
  fun _ _ _ hx => hx

/-- A protected endpoint can be displaced only by a cover request. -/
theorem protected_hit (l : Local H {x,y} N) (hz : z ∈ N)
    (e : Edge D z x y) (f : Forces H z x y)
    (r : Repairs D z (M z)) : Hit D M {x,y} N := by
  by_cases h : ∃ w ∈ N, M z x w
  · obtain ⟨w,hw,m⟩ := h
    apply via_cover D M l hz hw (r.sound _ _ m).yz (r.protect _ _ m ⟨y,e,f⟩)
    intro R hR zR hx
    simp [insert_subset_iff,hx,f R hR zR hx]
  apply hit_mixed D l (mem_insert_self x {y}) hz
  · intro w hw
    apply Or.inl
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact forces_self _ _ _
    · exact f
  · exact fun w hw m => h ⟨w,hw,m⟩

theorem assigned_hit (l : Local H {x,y} N) (hz : z ∈ N)
    (r : Repairs D z (M z)) (m : M z x y) :
    Hit D M {x,y} N := by
  apply hit_mixed D l (mem_insert_self x {y}) hz
  · intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Or.inl (forces_self _ _ _)
    · exact Or.inr m
  · intro w hw mw
    obtain rfl := r.unique _ _ _ m mw
    exact l.separate (by simp) hw

theorem edge_hit (l : Local H {x,y} N) (hz : z ∈ N)
    (e : Edge D z x y) (r : Repairs D z (M z)) :
    Hit D M {x,y} N := by
  by_cases f : Forces H z x y
  · exact protected_hit l hz e f r
  by_cases g : Forces H z y x
  · rw [pair_comm]
    exact protected_hit (pair_comm x y ▸ l) hz e.rev g r
  rcases r.complete _ _ ⟨e,f,g⟩ with m | m
  · exact assigned_hit l hz r m
  · rw [pair_comm]
    exact assigned_hit (pair_comm x y ▸ l) hz r m

end PairBall

namespace PairBall

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {H : Set (Finset X)} {D : Plan H}
  {x y z a b u v : X}

variable {P : Finset X} {N : Set X} {M : X → X → X → Prop}

/-- Minimality of the common part of all rows missing x and containing
z prevents an implication error. The common part is finite whenever
such an error is possible, even if the observations are infinite. -/
theorem one_positive (hs : Thin H) (hv : Miss H) (repair : ∀ z, Repairs D z (M z))
    (l : Local H {x} N) (hn : N.Nonempty) : Hit D M {x} N := by
  let V (z : X) := {w | ∀ R ∈ H, x ∉ R → z ∈ R → w ∈ R}
  have hmin : ∃ z ∈ N, ∀ y ∈ N, (V z).ncard ≤ (V y).ncard := by
    obtain ⟨u,hu⟩ := hn
    have ex : ∃ m, ∃ z ∈ N, (V z).ncard = m := ⟨_,u,hu,rfl⟩
    obtain ⟨z,hz,h⟩ := Nat.find_spec ex
    exact ⟨z, hz, fun y hy => h.le.trans (Nat.find_min' ex ⟨y,hy,rfl⟩)⟩
  obtain ⟨z,hz,hmax⟩ := hmin
  by_cases h : ∃ y ∈ N, M z x y
  · obtain ⟨y,hy,m⟩ := h
    have e := (repair z).sound x y m
    rcases e.split hs hv with c | h
    · apply via_cover D M l hz hy e.yz c
      exact fun _ _ _ hxR => singleton_subset_iff.mpr hxR
    · have sub : V y ⊂ V z := by
        constructor
        · intro w hw R hR nx zR
          exact hw R hR nx ((h R hR zR).resolve_left nx)
        · obtain ⟨R,hR,zR,yR,xR⟩ := e.rev.single
          intro incl
          have self : z ∈ V z := fun _ _ _ hz' => hz'
          exact zR (incl self R hR xR yR)
      obtain ⟨U,hU,_,zU,xU⟩ := e.rev.side hs
      have fin : (V z).Finite := U.finite_toSet.subset fun _ h => h U hU xU zU
      exact (not_lt_of_ge (hmax y hy) (Set.ncard_lt_ncard sub fin)).elim
  apply hit_mixed D l (mem_singleton_self x) hz
  · intro y hy
    obtain rfl := mem_singleton.mp hy
    exact Or.inl (forces_self _ _ _)
  · exact fun y hy m => h ⟨y,hy,m⟩

theorem two_positive (hs : Thin H) (repair : ∀ z, Repairs D z (M z))
    (l : Local H P N) (sz : P.card = 2) : Hit D M P N := by
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp sz
  rcases D.predict {x,y} sz with he | ⟨hT,_,incl⟩
  · apply hit_pp D M {x,y} (Subset.refl _) sz
    · rw [he]
    · rw [he]
      exact Set.disjoint_left.mpr fun _ hN hP => l.separate hP hN
  by_cases h : Disjoint N (↑(D.pp {x,y}) : Set X)
  · exact hit_pp D M {x,y} (Subset.refl _) sz incl h
  obtain ⟨z,hz,iz⟩ := Set.not_disjoint_iff.mp h
  obtain ⟨S,hS,hp,dn⟩ := l {x,y} {z} (Subset.refl _) (by simp [hz]) (by simp [xy])
  have hx := hp (mem_insert_self x {y})
  have hy := hp (show y ∈ ({x,y} : Finset X) by simp)
  have zS := disjoint_left.mp dn (mem_singleton_self z)
  have xz : x ≠ z := fun e => zS (e ▸ hx)
  have yz : y ≠ z := fun e => zS (e ▸ hy)
  have he := hs.full hT xy xz yz (incl (by simp)) (incl (by simp)) iz
  exact edge_hit l hz ⟨xy,xz,yz,he,⟨S,hS,zS,hx,hy⟩⟩ (repair z)

/-- No bound on the number of baseline agreements, class size or domain.
The observations need only be plausible on triples. -/
theorem radius_pairs (hs : Thin H) (hv : Miss H) : Covers H := by
  obtain ⟨D⟩ := make_plan hv
  choose M repair using make_repairs D hs hv
  refine ⟨decode D M, ?_⟩
  rintro P N hsmall l ⟨p,n,hp,hn,sz⟩
  change Hit D M P N
  have pc := card_le_card hp
  rcases lt_trichotomy P.card 2 with h | h | h
  · by_cases h0 : P.card = 0
    · apply hit_neg D M l n hn (by omega)
      exact fun _ _ _ => (card_eq_zero.mp h0).symm ▸ empty_subset _
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show P.card = 1 by omega)
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < n.card by omega)
    exact one_positive hs hv repair l ⟨z, hn hz⟩
  · exact two_positive hs repair l h
  obtain ⟨R,hR,sub,_⟩ := l P ∅ (Subset.refl _) (by simp) (by simpa using hsmall)
  have eq := eq_of_subset_of_card_le sub ((hs R hR).trans h)
  subst R
  obtain ⟨e,inc,he,hread⟩ := D.read P hR (by omega)
  apply hit_pp D M e inc he
  · rw [hread]
  · rw [hread]
    exact Set.disjoint_left.mpr fun _ hN hP => l.separate hP hN

end PairBall
