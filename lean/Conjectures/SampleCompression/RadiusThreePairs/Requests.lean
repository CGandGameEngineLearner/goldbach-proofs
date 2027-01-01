import Mathlib
import Conjectures.SampleCompression.RadiusThreePairs.Support

namespace PairBall

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {H : Set (Finset X)} {D : Plan H}
  {x y z a b u v : X}

lemma tri_card (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ({x,y,z} : Finset X).card = 3 := by
  simp [hxy, hxz, hyz]

lemma Thin.full (hs : Thin H) {S : Finset X} (h : S ∈ H)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hx : x ∈ S) (hy : y ∈ S)
    (hz : z ∈ S) : S = {x,y,z} := by
  symm
  refine eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy, hz]) ?_
  exact (hs S h).trans (tri_card hxy hxz hyz).ge

lemma Edge.rev (e : Edge D z x y) : Edge D z y x := by
  refine ⟨e.xy.symm, e.yz, e.xz, ?_, ?_⟩
  · rw [show ({y,x} : Finset X) = {x,y} from pair_comm y x, e.expand, insert_comm]
  · obtain ⟨R, hR, hz, hx, hy⟩ := e.witness
    exact ⟨R, hR, hz, hy, hx⟩

lemma Request.rev (e : Request D z x y) : Request D z y x :=
  ⟨e.toEdge.rev, e.other, e.free⟩

lemma Edge.row (e : Edge D z x y) : ({x,y,z} : Finset X) ∈ H := by
  have hc : ({x,y} : Finset X).card = 2 := by simp [e.xy]
  have h := D.predict {x,y} hc
  rw [e.expand] at h
  rcases h with he | he
  · have hm := congrArg Finset.card he
    rw [tri_card e.xy e.xz e.yz, hc] at hm
    contradiction
  · exact he.1

lemma Edge.side (e : Edge D z x y) (hs : Thin H) :
    ∃ R ∈ H, x ∈ R ∧ z ∈ R ∧ y ∉ R := by
  obtain ⟨R, hR, hz, hx, hy⟩ := e.witness
  have res := D.residual {x,y} (by simp [e.xy])
  rw [e.expand] at res
  have ne : R ≠ {x,y,z} := fun h => hz (by simp [h])
  obtain ⟨S, hS, hsub, hne⟩ := res (tri_card e.xy e.xz e.yz)
    ⟨R,hR,by simp [insert_subset_iff, hx, hy],ne⟩ {x,z} (by simp [insert_subset_iff]) (by simp [e.xz])
  have xS := hsub (show x ∈ ({x,z} : Finset X) by simp)
  have zS := hsub (show z ∈ ({x,z} : Finset X) by simp)
  exact ⟨S,hS,xS,zS,fun yS => hne (hs.full hS e.xy e.xz e.yz xS yS zS)⟩

lemma Request.single (e : Request D z x y) : ∃ R ∈ H, z ∉ R ∧ x ∈ R ∧ y ∉ R := by
  have h := e.free
  unfold Forces at h
  push Not at h
  exact h

private lemma trace3 {R A : Finset X} (ha : A ⊆ {x,y,z})
    (rx : x ∈ R ↔ x ∈ A) (ry : y ∈ R ↔ y ∈ A) (rz : z ∈ R ↔ z ∈ A) :
    R ∩ {x,y,z} = A := by
  ext w
  by_cases hw : w ∈ ({x,y,z} : Finset X)
  · simp only [mem_inter, hw, and_true]
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  · exact iff_of_false (fun h => hw (mem_inter.mp h).2) (fun h => hw (ha h))

/-- Six traces are forced. The omitted one gives a cover on one of the two slices. -/
theorem Request.split (e : Request D z x y) (hs : Thin H) (hv : Miss H) :
    Cover H z x y ∨ Behind H z x y := by
  by_contra! bad
  unfold Cover Behind at bad
  push Not at bad
  obtain ⟨⟨B, hB, zB, xB, yB⟩, ⟨C, hC, zC, xC, yC⟩⟩ := bad
  obtain ⟨A, hA, miss⟩ := hv {x,y,z} (tri_card e.xy e.xz e.yz)
  obtain ⟨I, hI, zI, xI, yI⟩ := e.single
  obtain ⟨J, hJ, zJ, yJ, xJ⟩ := e.rev.single
  obtain ⟨K, hK, xK, zK, yK⟩ := e.side hs
  obtain ⟨L, hL, yL, zL, xL⟩ := e.rev.side hs
  obtain ⟨U, hU, zU, xU, yU⟩ := e.witness
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> by_cases hz : z ∈ A
  · apply miss _ e.row
    exact trace3 hA (by simp [hx]) (by simp [hy]) (by simp [hz])
  · exact miss U hU (trace3 hA (iff_of_true xU hx) (iff_of_true yU hy) (iff_of_false zU hz))
  · exact miss K hK (trace3 hA (iff_of_true xK hx) (iff_of_false yK hy) (iff_of_true zK hz))
  · exact miss I hI (trace3 hA (iff_of_true xI hx) (iff_of_false yI hy) (iff_of_false zI hz))
  · exact miss L hL (trace3 hA (iff_of_false xL hx) (iff_of_true yL hy) (iff_of_true zL hz))
  · exact miss J hJ (trace3 hA (iff_of_false xJ hx) (iff_of_true yJ hy) (iff_of_false zJ hz))
  · exact miss C hC (trace3 hA (iff_of_false xC hx) (iff_of_false yC hy) (iff_of_true zC hz))
  · exact miss B hB (trace3 hA (iff_of_false xB hx) (iff_of_false yB hy) (iff_of_false zB hz))

lemma Behind.meets (h : Behind H z x y) (e : Edge D z u v) (hx : x ≠ z) (hy : y ≠ z) :
    x = u ∨ x = v ∨ y = u ∨ y = v := by
  have hm := h _ e.row (by simp)
  simpa only [mem_insert, mem_singleton, hx, hy, or_false, or_assoc] using hm

end PairBall

/-! Restrictions on triangles and squares coming from the positive messages. -/

namespace PairBall

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] {H : Set (Finset X)} {D : Plan H}
  {x y z u v : X}

private lemma pair_in_three {e : Finset X} (sub : e ⊆ {x,y,u}) (card : e.card = 2) :
    e = {x,y} ∨ e = {x,u} ∨ e = {y,u} := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp card
  have ha := sub (show a ∈ ({a,b} : Finset X) by simp)
  have hb := sub (show b ∈ ({a,b} : Finset X) by simp)
  simp only [mem_insert, mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · contradiction
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (pair_comm _ _)
  · contradiction
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl (pair_comm _ _))
  · exact Or.inr (Or.inr (pair_comm _ _))
  · contradiction

/-- Two of the three possible messages have already been assigned through `z`. -/
private lemma remaining_pair (xy : x ≠ y) (xu : Edge D z x u) (yu : Edge D z y u)
    (row : ({x,y,u} : Finset X) ∈ H) : D.pp {x,y} = {x,y,u} := by
  obtain ⟨e, sub, card, read⟩ := D.read _ row (tri_card xy xu.xy yu.xy)
  have miss : z ∉ D.pp e := by
    rw [read]
    simp [xu.xz.symm, yu.xz.symm, xu.yz.symm]
  rcases pair_in_three sub card with h | h | h
  · exact h ▸ read
  · rw [h, xu.expand] at miss
    exact (miss (by simp)).elim
  · rw [h, yu.expand] at miss
    exact (miss (by simp)).elim

theorem no_triangle (xy : Edge D z x y) (xu : Edge D z x u) (yu : Edge D z y u) :
    ({x,y,u} : Finset X) ∉ H := by
  intro row
  have hz : z ∈ D.pp {x,y} := by rw [xy.expand]; simp
  simp [remaining_pair xy.xy xu yu row, xy.xz.symm, xy.yz.symm, xu.yz.symm] at hz

/-- A witness for edge `xu` has to meet the opposite edge `yv`. Its third
point determines which of the two diagonals must predict the witness. -/
private lemma diagonal_choice (hs : Thin H) (hv : Miss H) (xy : x ≠ y) (uv : u ≠ v)
    (xu : Request D z x u) (xv : Request D z x v)
    (yu : Request D z y u) (yv : Request D z y v) :
    D.pp {x,y} = {x,y,u} ∨ D.pp {u,v} = {u,v,x} := by
  have cover : Cover H z y v := by
    rcases yv.split hs hv with h | h
    · exact h
    have bad := h.meets xu.toEdge yv.xz yv.yz
    simp [xy.symm, yu.xy, xv.xy.symm, uv.symm] at bad
  obtain ⟨S, hS, hz, hx, hu⟩ := xu.witness
  rcases cover _ hS hz with hy | hw
  · have eq := hs.full hS xy xu.xy yu.xy hx hy hu
    exact Or.inl (remaining_pair xy xu.toEdge yu.toEdge (eq ▸ hS))
  · have eq := hs.full hS uv xu.xy.symm xv.xy.symm hu hw hx
    exact Or.inr (remaining_pair uv xu.toEdge.rev xv.toEdge.rev (eq ▸ hS))

/-- The diagonal `xy` cannot supply both distinct third points `u` and `v`. -/
private lemma forced_diagonal (hs : Thin H) (hv : Miss H) (xy : x ≠ y) (uv : u ≠ v)
    (xu : Request D z x u) (xv : Request D z x v)
    (yu : Request D z y u) (yv : Request D z y v) :
    D.pp {u,v} = {u,v,x} := by
  by_contra hn
  have h₁ := (diagonal_choice hs hv xy uv xu xv yu yv).resolve_right hn
  have h₂ := diagonal_choice hs hv xy uv.symm xv xu yv yu
  rw [pair_comm v u, insert_comm v u] at h₂
  have hu : u ∈ ({x,y,v} : Finset X) := by
    rw [← h₂.resolve_right hn, h₁]
    simp
  simp [xu.xy.symm, yu.xy.symm, uv] at hu

theorem no_square (hs : Thin H) (hv : Miss H) (a b c d : X)
    (ac : Request D z a c) (ad : Request D z a d)
    (bc : Request D z b c) (bd : Request D z b d) : a = b ∨ c = d := by
  by_contra! h
  have ha := forced_diagonal hs hv h.1 h.2 ac ad bc bd
  have hb := forced_diagonal hs hv h.1.symm h.2 bc bd ac ad
  have hm : a ∈ ({c,d,b} : Finset X) := by rw [← hb, ha]; simp
  simp [ac.xy, ad.xy, h.1] at hm

end PairBall
