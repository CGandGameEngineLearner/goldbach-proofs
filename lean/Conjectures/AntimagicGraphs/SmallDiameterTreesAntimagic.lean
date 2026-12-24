import Mathlib

import Conjectures.AntimagicGraphs.TreesAtMostOneDegTwo
import Conjectures.AntimagicGraphs.DoubleSpidersStronglyAntimagic
import Conjectures.AntimagicGraphs.LeafDominatedAndCycleSpiderGraphs.Leaf

/-! The internal vertices outside a central edge form disjoint arms.
We keep one small label for each arm and the central edge.
When adjacent insertion slots both fail, a gap of two suffices to swap
the two neighbouring reserved labels. The remaining labels are distributed
in two bands, separating both central scores from all leaf labels. -/

noncomputable section
namespace LowTree
open Finset SimpleGraph

def slot (k i : ℕ) : ℕ := if i < k then i else i + 1

lemma slot_increasing (k : ℕ) : StrictMono (slot k) := by
  intro i j h
  unfold slot
  split_ifs <;> omega

lemma no_consecutive {n : ℕ} (A : Fin n → ℕ) (h : StrictMono A) (B k : ℕ)
    (i j : Fin n) (hi : A i + slot k i.val = B + k)
    (hj : A j + slot (k+1) j.val = B + (k+1)) : False := by
  have ne : i < j := by
    by_contra! e
    have := h.monotone e
    unfold slot at *
    split_ifs at * <;> omega
  have := h ne
  unfold slot at *
  split_ifs at * <;> omega

lemma slot_limit {n k : ℕ} (i : Fin n) (_hk : k ≤ n) :
    slot k i.val ≤ n ∧ slot k i.val ≠ k := by
  unfold slot
  split <;> omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph

variable {n : ℕ}

def Possible (A : Fin n → ℕ) (B C : ℕ) : Prop :=
  ∃ (k : ℕ) (f : Fin n → ℕ), k ≤ n ∧ Function.Injective f ∧
    (∀ i, f i ≤ n ∧ f i ≠ k) ∧ StrictMono (fun i => A i + f i) ∧
    (∀ i, A i + f i ≠ B+k ∧ A i + f i ≠ C+k)

lemma usual (A : Fin n → ℕ) (h : StrictMono A) (B C k : ℕ) (hk : k ≤ n)
    (hb : ∀ i, A i + slot k i.val ≠ B+k) (hc : ∀ i, A i + slot k i.val ≠ C+k) :
    Possible A B C := by
  refine ⟨k, fun i => slot k i.val,hk, ?_, fun i => slot_limit i hk, ?_, fun i => ⟨hb i,hc i⟩⟩
  · exact fun _ _ e => Fin.ext ((slot_increasing k).injective e)
  · exact fun i j hij => Nat.add_lt_add (h hij) (slot_increasing k hij)

lemma adjacent (A : Fin n → ℕ) (h : StrictMono A) (B C k : ℕ) (hk : k < n)
    (hl : ∀ i, A i + slot k i.val ≠ B+k)
    (hr : ∀ i, A i + slot (k+1) i.val ≠ B+(k+1)) : Possible A B C := by
  by_cases hc : ∀ i, A i + slot k i.val ≠ C+k
  · exact usual A h B C k hk.le hl hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  exact usual A h B C (k+1) hk hr fun j hj => no_consecutive A h C k i j hi hj

lemma lower_swap (A : Fin n → ℕ) (h : StrictMono A) (B C j : ℕ) (bc : B < C)
    (hj : j+1 < n) (lo : A ⟨j,Nat.lt_of_succ_lt hj⟩ + 1 = B) (hi : A ⟨j+1,hj⟩ = B+1)
    (hc : ∀ i, A i + slot (j+2) i.val ≠ C+(j+2)) :
    Possible A B C := by
  let f := fun i : Fin n => if i.val = j then j+1 else if i.val = j+1 then j else slot (j+2) i.val
  have l (i : Fin n) (e : i.val < j) : A i < B - 1 := by
    have := h (show i < ⟨j,Nat.lt_of_succ_lt hj⟩ by exact e)
    omega
  have r (i : Fin n) (e : j+1 < i.val) : B+1 < A i := by
    have := h (show (⟨j+1,hj⟩ : Fin n) < i by exact e)
    omega
  refine ⟨j+2,f,by omega,?_,?_,?_,?_⟩
  · intro x y e
    apply Fin.ext
    unfold f slot at e
    split_ifs at e <;> omega
  · intro i
    unfold f slot
    split_ifs <;> omega
  · intro x y xy
    change A x + f x < A y + f y
    have t := h xy
    have hg : x.val = j → y.val = j+1 → A x + 2 = A y := by
      intro ex ey
      rw [show x = ⟨j,Nat.lt_of_succ_lt hj⟩ from Fin.ext ex, show y = ⟨j+1,hj⟩ from Fin.ext ey]
      omega
    unfold f slot
    split_ifs <;> omega
  · intro i
    by_cases e : i.val ≤ j+1
    · have t := h.monotone (show i ≤ (⟨j+1,hj⟩ : Fin n) from e)
      have t' : i.val = j → A i = B-1 := by
        intro ex
        rw [show i = ⟨j,Nat.lt_of_succ_lt hj⟩ from Fin.ext ex]
        omega
      have t'' : i.val < j → A i < B-1 := l i
      unfold f slot
      split_ifs <;> omega
    · have := r i (by omega)
      specialize hc i
      rw [slot, ite_eq_right (show ¬i.val < j+2 by omega)] at hc
      unfold f slot
      split_ifs <;> omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph

variable {n : ℕ}

lemma getCut (A : Fin n → ℕ) (h : StrictMono A) (B : ℕ) :
    ∃ k : ℕ, k ≤ n ∧ ∀ i : Fin n, (A i < B ↔ i.val < k) := by
  classical
  let T := fun k : ℕ => ∀ i : Fin n, k ≤ i.val → B ≤ A i
  have ht : T n := fun i hi => by omega
  have he : ∃ k, T k := ⟨n,ht⟩
  refine ⟨Nat.find he,Nat.find_min' he ht,fun i => ⟨fun a => ?_,fun a => ?_⟩⟩
  · by_contra! e
    exact (Nat.find_spec he i e).not_gt a
  · by_contra! e
    exact Nat.find_min he a fun j hij => e.trans (h.monotone (show i ≤ j from hij))

theorem placePair (A : Fin n → ℕ) (h : StrictMono A) (B C : ℕ) (bc : B < C)
    (low : ∃ i, A i ≤ B) : Possible A B C := by
  obtain ⟨k,hk,cut⟩ := getCut A h B
  have bk (i : Fin n) : A i + slot k i.val ≠ B+k := by
    have := cut i
    unfold slot
    split <;> omega
  by_cases clean : ∀ i, A i + slot k i.val ≠ C+k
  · exact usual A h B C k hk bk clean
  push Not at clean
  obtain ⟨u,hu⟩ := clean
  have kn : k < n := by
    have := cut u
    unfold slot at hu
    split at hu <;> omega
  have cn : ∀ i, A i + slot (k+1) i.val ≠ C+(k+1) :=
    fun i e => no_consecutive A h C k u i hu e
  by_cases clean : ∀ i, A i + slot (k+1) i.val ≠ B+(k+1)
  · exact usual A h B C (k+1) kn clean cn
  push Not at clean
  obtain ⟨v,hv⟩ := clean
  have vx : v.val = k ∧ A v = B+1 := by
    have := cut v
    unfold slot at hv
    split at hv <;> omega
  obtain ⟨z,hz⟩ := low
  have vz : z < v := h.lt_iff_lt.mp (by omega)
  cases k with
  | zero => omega
  | succ j =>
    by_cases clean : ∀ i, A i + slot j i.val ≠ B+j
    · exact adjacent A h B C j (by omega) clean bk
    push Not at clean
    obtain ⟨w,hw⟩ := clean
    have wx : w.val = j ∧ A w + 1 = B := by
      have := cut w
      unfold slot at hw
      split at hw <;> omega
    apply lower_swap A h B C j bc kn _ _ cn
    · exact (show w = ⟨j,Nat.lt_of_succ_lt kn⟩ from Fin.ext wx.1) ▸ wx.2
    · exact (show v = ⟨j+1,kn⟩ from Fin.ext vx.1) ▸ vx.2

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph

variable {I : Type} [Fintype I]

structure Good (A : I → ℕ) (B C k : ℕ) (f : I → ℕ) : Prop where
  kpos : 0 < k
  kmax : k ≤ Fintype.card I + 1
  fpos : ∀ i, 0 < f i
  fmax : ∀ i, f i ≤ Fintype.card I + 1
  finj : Function.Injective f
  unique : ∀ i, f i ≠ k
  mono : Function.Injective (fun i => A i + f i)
  sep : ∀ i, A i + f i ≠ B+k ∧ A i + f i ≠ C+k

lemma pack (A : I → ℕ) (h : Function.Injective A) (B C : ℕ) (ne : B ≠ C)
    (low : ∃ i, A i ≤ B ∧ A i ≤ C) :
    ∃ k f, Good A B C k f := by
  classical
  obtain ⟨e,t⟩ := AntimagicCSE.exists_monotone_equiv A
  have strict := t.strictMono_of_injective (h.comp e.injective)
  obtain ⟨i,hi,gi⟩ := low
  have ex : Possible (A ∘ e) B C := by
    rcases lt_or_gt_of_ne ne with l|l
    · exact placePair (A ∘ e) strict B C l ⟨e.symm i,by simpa using hi⟩
    · obtain ⟨k,f,z,hf,un,s,g⟩ := placePair (A ∘ e) strict C B l ⟨e.symm i,by simpa using gi⟩
      exact ⟨k,f,z,hf,un,s,fun x => (g x).symm⟩
  obtain ⟨k,f,z,hf,un,s,g⟩ := ex
  refine ⟨k+1,fun i => f (e.symm i)+1,⟨by omega,by omega,fun _ => Nat.succ_pos _,
    fun x => Nat.succ_le_succ (un _).1,?_,?_,?_,?_⟩⟩
  · exact fun _ _ eq => e.symm.injective (hf (Nat.succ.inj eq))
  · exact fun x eq => (un _).2 (Nat.succ.inj eq)
  · intro x y eq
    apply e.symm.injective
    apply s.injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact (show A x + f (e.symm x) = A y + f (e.symm y) by
        change A x + (f (e.symm x)+1) = A y + (f (e.symm y)+1) at eq
        omega)
  · intro x
    have g' := g (e.symm x)
    simp only [Function.comp_apply,Equiv.apply_symm_apply] at g'
    omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open AMLTree

lemma next_length (ht : G.IsTree) (a : V) :
    ∀ {x y z : V}, G.Adj x y → G.Adj y z → x ≠ z →
      G.dist x a + 1 = G.dist y a → G.dist y a + 1 = G.dist z a := by
  have parent (x : V) : ∃ y, x ≠ a → G.Adj x y ∧ G.dist y a + 1 = G.dist x a := by
    by_cases hx : x = a
    · exact ⟨a, fun e => (e hx).elim⟩
    obtain ⟨p,hp⟩ := (ht.connected x a).exists_walk_length_eq_dist
    cases p with
    | nil => contradiction
    | @cons x y z h w =>
      refine ⟨y,fun _ => ⟨h,?_⟩⟩
      have hu := dist_le w
      have hl : G.dist x a ≤ G.dist x y + G.dist y a := ht.connected.dist_triangle
      rw [dist_eq_one_iff_adj.mpr h] at hl
      rw [Walk.length_cons] at hp
      omega
  choose p hp using parent
  have cover : (nr a).image (line p) = G.edgeFinset := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨x,hx,rfl⟩ := mem_image.mp he
      exact mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (hp x ((mem_nr x).mp hx)).1)
    · have inc : Set.InjOn (line p) ↑(nr a) := by
        intro x hx y hy eq
        rcases Sym2.eq_iff.mp eq with h|⟨e1,e2⟩
        · exact h.1
        have u := (hp x ((mem_nr x).mp hx)).2
        have v := (hp y ((mem_nr y).mp hy)).2
        rw [e2] at u
        rw [←e1] at v
        omega
      rw [card_image_iff.mpr inc,nr,card_erase_of_mem (mem_univ _),card_univ,← ht.card_edgeFinset]
      omega
  have step {u v} (adj : G.Adj u v) :
      (p u = v ∧ G.dist v a + 1 = G.dist u a) ∨ (p v = u ∧ G.dist u a + 1 = G.dist v a) := by
    have he : s(u,v) ∈ G.edgeFinset := mem_edgeFinset.mpr (G.mem_edgeSet.mpr adj)
    rw [←cover] at he
    obtain ⟨i,hi,e⟩ := mem_image.mp he
    have di := (hp i ((mem_nr i).mp hi)).2
    rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,di⟩
    · exact Or.inr ⟨rfl,di⟩
  intro x y z xy yz ne dl
  rcases step xy with h|h
  · omega
  rcases step yz with g|g
  · exact (ne (h.1.symm.trans g.1)).elim
  exact g.2

lemma nextNeighbor {x y : V} (hx : 2 ≤ G.degree x) : ∃ z, G.Adj x z ∧ z ≠ y := by
  by_contra! h
  have hb : G.neighborFinset x ⊆ {y} := by
    intro z hz
    exact mem_singleton.mpr (h _ ((G.mem_neighborFinset _ _).mp hz))
  have := card_le_card hb
  simp only [card_neighborFinset_eq_degree,card_singleton] at this
  omega

lemma noFour (ht : G.IsTree) (hd : ∀ u v, G.dist u v ≤ 5) {a b c d e : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ac : a ≠ c) (bd : b ≠ d) (ce : c ≠ e)
    (ha : 2 ≤ G.degree a) (he : 2 ≤ G.degree e) : False := by
  obtain ⟨x,ax,xb⟩ := nextNeighbor (y := b) ha
  obtain ⟨y,ey,yd⟩ := nextNeighbor (y := d) he
  have d0 : G.dist x x + 1 = G.dist a x := by rw [dist_self,dist_eq_one_iff_adj.mpr ax]
  have d1 := next_length ht x ax.symm ab xb d0
  have d2 := next_length ht x ab bc ac d1
  have d3 := next_length ht x bc cd bd d2
  have d4 := next_length ht x cd de ce d3
  have d5 := next_length ht x de ey yd.symm d4
  have := hd y x
  omega

lemma triangle_free (ht : G.IsTree) {x y z : V} (xy : G.Adj x y) (yz : G.Adj y z)
    (xz : G.Adj x z) : False := by
  have h1 := dist_eq_one_iff_adj.mpr xy.symm
  have h2 := dist_eq_one_iff_adj.mpr xz.symm
  have := next_length ht x xy yz xz.ne (by rw [dist_self,h1])
  omega

def StarEnd (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop :=
  ∀ z, G.Adj x z → z ≠ y → ∀ t, G.Adj z t → t ≠ x → G.degree t < 2

lemma braced (ht : G.IsTree) (hd : ∀ u v, G.dist u v ≤ 5)
    {x y a : V} (xy : G.Adj x y) (ya : G.Adj y a) (ax : a ≠ x)
    (ha : 2 ≤ G.degree a) : StarEnd G x y := by
  intro z xz zy t zt tx
  by_contra! h
  exact noFour ht hd ya.symm xy.symm xz zt ax zy.symm tx.symm ha h

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma unary {a b c : V} (ha : G.degree a < 2) (ab : G.Adj a b) (ac : G.Adj a c) : b = c := by
  have hc : (G.neighborFinset a).card ≤ 1 := by rw [card_neighborFinset_eq_degree];omega
  exact card_le_one.mp hc b ((G.mem_neighborFinset _ _).mpr ab) c ((G.mem_neighborFinset _ _).mpr ac)

lemma others (ht : G.IsTree) {x y : V} (xy : G.Adj x y)
    (s : StarEnd G x y) (t : StarEnd G y x) {z : V}
    (hz : 2 ≤ G.degree z) : G.Adj x z ∨ G.Adj y z := by
  have aux (v : V) : (G.Adj x v ∨ G.Adj y v) ∨
      G.degree v < 2 ∧ ∃ u, G.Adj v u ∧ (G.Adj x u ∨ G.Adj y u) := by
    have rr := (G.reachable_iff_reflTransGen x v).mp (ht.connected.preconnected x v)
    induction rr with
    | refl => exact .inl (.inr xy.symm)
    | @tail u v _ uv ih =>
      rcases ih with (xu|yu)|⟨d,w,uw,b⟩
      · by_cases e : u = y
        · subst u; exact .inl (.inr uv)
        by_cases a : v = x
        · subst v;exact .inl (.inr xy.symm)
        exact .inr ⟨s u xu e v uv a,u,uv.symm,.inl xu⟩
      · by_cases e : u = x
        · subst u;exact .inl (.inl uv)
        by_cases a : v = y
        · subst v;exact .inl (.inl xy)
        exact .inr ⟨t u yu e v uv a,u,uv.symm,.inr yu⟩
      · exact .inl ((unary d uw uv) ▸ b)
  exact (aux z).resolve_right (fun h => hz.not_gt h.1)

structure Canopy (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : Prop where
  xy : G.Adj x y
  left : StarEnd G x y
  right : StarEnd G y x
  dx : 2 ≤ G.degree x
  dy : 2 ≤ G.degree y
  core : ∀ v, G.Adj x v → 2 ≤ G.degree v
  mode : (∃ a, G.Adj y a ∧ a ≠ x ∧ 2 ≤ G.degree a) ∨
    (3 ≤ G.degree y ∧ ∀ a, G.Adj y a → a ≠ x → G.degree a < 2)

lemma canopy_of_bad (ht : G.IsTree) (hd : ∀ u v, G.dist u v ≤ 5)
    (hubs : 2 < (univ.filter (fun v : V => 3 ≤ G.degree v)).card)
    {x : V} (dx : 2 ≤ G.degree x) (core : ∀ v, G.Adj x v → 2 ≤ G.degree v) :
    ∃ y, Canopy G x y := by
  have make (y : V) (xy : G.Adj x y) (l : StarEnd G x y)
      (hm : (∃ a, G.Adj y a ∧ a ≠ x ∧ 2 ≤ G.degree a) ∨
        (3 ≤ G.degree y ∧ ∀ a, G.Adj y a → a ≠ x → G.degree a < 2)) :
      Canopy G x y := by
    obtain ⟨b,xb,by'⟩ := nextNeighbor (y:=y) dx
    exact ⟨xy,l,braced ht hd xy.symm xb by' (core b xb),dx,core y xy,core,hm⟩
  by_cases fork : ∃ y a, G.Adj x y ∧ G.Adj y a ∧ a ≠ x ∧ 2 ≤ G.degree a
  · obtain ⟨y,a,xy,ya,ax,da⟩ := fork
    exact ⟨y, make y xy (braced ht hd xy ya ax da) (.inl ⟨a,ya,ax,da⟩)⟩
  have small (z : V) (xz : G.Adj x z) (u : V) (zu : G.Adj z u) (ux : u ≠ x) :
      G.degree u < 2 := lt_of_not_ge fun d => fork ⟨z,u,xz,zu,ux,d⟩
  have both (y : V) : StarEnd G x y := fun z xz _ => small z xz
  obtain ⟨y,xy,_⟩ := nextNeighbor (y:=x) dx
  have right : StarEnd G y x := by
    intro z yz zx v zv vy
    exact (vy (unary (small y xy z yz zx) zv yz.symm)).elim
  have hub : ∃ u, G.Adj x u ∧ 3 ≤ G.degree u := by
    by_contra! h
    have su : (univ.filter (fun v => 3 ≤ G.degree v)) ⊆ {x} := by
      intro v hv
      have d := (mem_filter.mp hv).2
      rcases others ht xy (both y) right (z:=v) (by omega) with xv|yv
      · have := h v xv;omega
      apply mem_singleton.mpr
      by_contra vx
      have := small y xy v yv vx
      omega
    have := card_le_card su
    rw [card_singleton] at this
    omega
  obtain ⟨u,xu,du⟩ := hub
  exact ⟨u,make u xu (both u) (.inr ⟨du,small u xu⟩)⟩

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
open AMLTree
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {p : V → V} {S : Finset V}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev D (p : V → V) (x v : V) := kids p (nr x) v
abbrev leftSet (p : V → V) (x y : V) := (D p x x).erase y

lemma dm {i j : V} : i ∈ D p x j ↔ i ≠ x ∧ p i = j := by
  simp [D,kids]

lemma kids_disjoint {i j : V} (ne : i ≠ j) :
    Disjoint (D p x i) (D p x j) :=
  disjoint_left.mpr fun _ hi hj => ne ((dm.mp hi).2.symm.trans (dm.mp hj).2)

structure Shape (p : V → V) (x y : V) (S : Finset V) : Prop where
  top : y ∈ D p x x
  off : ∀ i ∈ S, i ≠ x ∧ i ≠ y
  parent : ∀ i ∈ S, p i = x ∨ p i = y
  branch : ∀ i ∈ S, 1 ≤ (D p x i).card
  leaf : ∀ i, i ≠ x → i ≠ y → i ∉ S → D p x i = ∅
  left : leftSet p x y ⊆ S
  nonempty : (leftSet p x y).Nonempty
  right : (∃ i ∈ D p x y, i ∈ S) ∨
    (Disjoint S (D p x y) ∧ 2 ≤ (D p x y).card ∧ ∃ i ∈ S, 2 ≤ (D p x i).card)
  one : ∃ i ∈ S, (D p x i).card = 1

lemma shape (ht : G.IsTree) (hp : Root G x p) (w : Canopy G x y)
    (hubs : 2 < (univ.filter (fun v : V => 3 ≤ G.degree v)).card)
    (twos : 1 < (univ.filter (fun v : V => G.degree v = 2)).card) :
    ∃ S, Shape p x y S := by
  let S := univ.filter (fun i => i ≠ x ∧ i ≠ y ∧ 2 ≤ G.degree i)
  have ms (i) : i ∈ S ↔ i ≠ x ∧ i ≠ y ∧ 2 ≤ G.degree i := by simp [S]
  have yx := w.xy.ne.symm
  have top : y ∈ D p x x := dm.mpr ⟨yx,hp.near y w.xy.symm⟩
  have cnt (i) (ix : i ≠ x) : 1 + (D p x i).card = G.degree i := by
    simpa only [D,ite_eq_right ix] using hp.count i
  have pc : (D p x x).card = G.degree x := by simpa [D] using hp.count x
  have pc' : (leftSet p x y).card = G.degree x - 1 := by
    rw [leftSet,card_erase_of_mem top,pc]
  have toY (i) (iy : i ≠ y) (yi : G.Adj y i) (ix : i ≠ x) : i ∈ D p x y := by
    have pp := (dm.mp top).2
    exact dm.mpr ⟨ix,hp.back y i yi (by rw [pp];exact ix.symm)⟩
  have par (i) (hi : i ∈ S) : p i = x ∨ p i = y := by
    obtain ⟨ix,iy,di⟩ := (ms i).mp hi
    rcases others ht w.xy w.left w.right di with xi|yi
    · exact .inl (hp.near i xi.symm)
    · exact .inr (dm.mp (toY i iy yi ix)).2
  have ax : 2 ≤ G.degree x := w.dx
  have hb : ∃ i ∈ S, 2 ≤ (D p x i).card := by
    by_contra! q
    have sub : univ.filter (fun v : V => 3 ≤ G.degree v) ⊆ {x,y} := by
      intro i hi
      have d := (mem_filter.mp hi).2
      by_contra ex
      simp at ex
      have a := cnt i ex.1
      have b := q i ((ms i).mpr ⟨ex.1,ex.2,by omega⟩)
      omega
    have := card_le_card sub
    have := card_insert_le x ({y} : Finset V)
    simp only [card_singleton] at *
    omega
  refine ⟨S,top,fun i h => ⟨((ms i).mp h).1,((ms i).mp h).2.1⟩,par,?_,?_,?_,
    card_pos.mp (by omega),?_,?_⟩
  · intro i hi
    obtain ⟨ix,_,di⟩ := (ms i).mp hi
    have := cnt i ix
    omega
  · intro i ix iy notin
    have := cnt i ix
    apply card_eq_zero.mp
    by_contra nz
    exact notin ((ms i).mpr ⟨ix,iy,by omega⟩)
  · intro i hi
    obtain ⟨iy,h⟩ := mem_erase.mp hi
    obtain ⟨ix,e⟩ := dm.mp h
    have g := hp.adj i ix
    rw [e] at g
    exact (ms i).mpr ⟨ix,iy,w.core i g.symm⟩
  · rcases w.mode with ⟨i,yi,ix,di⟩|⟨hy,hy'⟩
    · exact .inl ⟨i,toY i yi.ne.symm yi ix,(ms i).mpr ⟨ix,yi.ne.symm,di⟩⟩
    refine .inr ⟨disjoint_left.mpr ?_,by have := cnt y yx;omega,hb⟩
    intro i hi hi'
    obtain ⟨ix,pi⟩ := dm.mp hi'
    have g := hp.adj i ix
    rw [pi] at g
    exact (hy' i g.symm ix).not_ge ((ms i).mp hi).2.2
  · by_contra! h
    have st (v : V) (hv : G.degree v = 2) : v = x ∨ v = y := by
      by_contra! a
      exact h _ ((ms v).mpr ⟨a.1,a.2,by omega⟩) (by have := cnt v a.1;omega)
    have xt : G.degree x = 2 := by
      by_contra ne
      apply twos.not_ge
      apply card_le_one.mpr
      intro i hi j hj
      exact (st _ (mem_filter.mp hi).2).resolve_left (by rintro rfl;exact ne (mem_filter.mp hi).2)
        |>.trans ((st _ (mem_filter.mp hj).2).resolve_left (by rintro rfl;exact ne (mem_filter.mp hj).2)).symm
    have yt : G.degree y = 2 := by
      by_contra ne
      apply twos.not_ge
      apply card_le_one.mpr
      intro i hi j hj
      exact (st _ (mem_filter.mp hi).2).resolve_right (by rintro rfl;exact ne (mem_filter.mp hi).2)
        |>.trans ((st _ (mem_filter.mp hj).2).resolve_right (by rintro rfl;exact ne (mem_filter.mp hj).2)).symm
    have sub : univ.filter (fun v : V => 3 ≤ G.degree v) ⊆ leftSet p x y ∪ D p x y := by
      intro i hi
      have hd := (mem_filter.mp hi).2
      have ix : i ≠ x := by rintro rfl;omega
      have iy : i ≠ y := by rintro rfl;omega
      rcases par _ ((ms i).mpr ⟨ix,iy,by omega⟩) with e|e
      · exact mem_union_left _ (mem_erase.mpr ⟨iy,dm.mpr ⟨ix,e⟩⟩)
      exact mem_union_right _ (dm.mpr ⟨ix,e⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    have := cnt y yx
    omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
open AMLTree
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {p : V → V} {S : Finset V}
variable {E : Finset V} {r : V → V}

def extra (p : V → V) (x : V) (r : V → V) (i : V) := (D p x i).erase (r i)

structure Layout (p : V → V) (x y : V) (S E : Finset V) (r : V → V) : Prop
    extends Shape p x y S where
  pick : ∀ i ∈ S, r i ∈ D p x i
  rin : Set.InjOn r ↑S
  partition : ∀ v ∈ nr x, v = y ∨ v ∈ S ∨ v ∈ E ∨ v ∈ S.image r
  clean : ∀ v ∈ E, v ≠ y ∧ v ∉ S ∧ v ∉ S.image r
  se : Disjoint S E
  inside : ∀ i ∈ S, extra p x r i ⊆ E
  outside : ∀ i ∈ S, r i ≠ y ∧ r i ∉ S
  rights : D p x y ⊆ S ∪ E
  size : (nr x).card = (S.card + 1 + E.card) + S.card

lemma layout (h : Shape p x y S) : ∃ E r, Layout p x y S E r := by
  classical
  have chooseOne (i : V) : ∃ j, i ∈ S → j ∈ D p x i := by
    by_cases hi : i ∈ S
    · obtain ⟨j,hj⟩ := card_pos.mp (h.branch i hi)
      exact ⟨j,fun _ => hj⟩
    exact ⟨x,fun t => (hi t).elim⟩
  choose r pick using chooseOne
  have rp (i) (hi : i ∈ S) := dm.mp (pick i hi)
  have ri : Set.InjOn r ↑S := by
    intro i hi j hj e
    exact (rp i hi).2.symm.trans ((congrArg p e).trans (rp j hj).2)
  let E := ((nr x).erase y) \ (S ∪ S.image r)
  have me (v) : v ∈ E ↔ v ≠ y ∧ v ≠ x ∧ v ∉ S ∧ v ∉ S.image r := by
    simp [E,and_assoc]
  have top := dm.mp h.top
  have child (i) (hi : i ∈ S) (v) (hv : v ∈ D p x i) : v ≠ y ∧ v ∉ S := by
    obtain ⟨ix,iy⟩ := h.off i hi
    have e := (dm.mp hv).2
    constructor
    · rintro rfl;exact ix (e.symm.trans top.2)
    · intro vv
      rcases h.parent _ vv with tx|ty
      · exact ix (e.symm.trans tx)
      exact iy (e.symm.trans ty)
  have rs : S ∪ S.image r ⊆ (nr x).erase y := by
    intro i hi
    rcases mem_union.mp hi with ih|ir
    · exact mem_erase.mpr ⟨(h.off i ih).2,(mem_nr _).mpr (h.off i ih).1⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ir
    exact mem_erase.mpr ⟨(child u hu _ (pick u hu)).1,(mem_nr _).mpr (rp u hu).1⟩
  have sq : Disjoint S (S.image r) := by
    rw [Finset.disjoint_left]
    intro v hv e
    obtain ⟨u,hu,rfl⟩ := mem_image.mp e
    exact (child u hu _ (pick u hu)).2 hv
  refine ⟨E,r,h,pick,ri,?_,?_,?_,?_,fun i hi => child i hi _ (pick i hi),?_,?_⟩
  · intro v hv
    by_cases e : v = y
    · exact .inl e
    by_cases s : v ∈ S
    · exact .inr (.inl s)
    by_cases q : v ∈ S.image r
    · exact .inr (.inr (.inr q))
    exact .inr (.inr (.inl ((me v).mpr ⟨e,(mem_nr _).mp hv,s,q⟩)))
  · intro v ve
    exact ⟨((me _).mp ve).1,((me _).mp ve).2.2⟩
  · exact disjoint_left.mpr fun i hi ie => ((me i).mp ie).2.2.1 hi
  · intro i hi v vh
    obtain ⟨ne,vh⟩ := mem_erase.mp vh
    obtain ⟨vy,vs⟩ := child i hi v vh
    obtain ⟨vx,pv⟩ := dm.mp vh
    refine (me _).mpr ⟨vy,vx,vs,?_⟩
    intro vr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp vr
    exact ne (congrArg r ((rp _ hj).2.symm.trans pv))
  · intro v vh
    by_cases vs : v ∈ S
    · exact mem_union_left _ vs
    obtain ⟨vx,pv⟩ := dm.mp vh
    refine mem_union_right _ ((me _).mpr ⟨?_,vx,vs,?_⟩)
    · rintro rfl
      exact top.1 (pv.symm.trans top.2)
    · intro vr
      obtain ⟨j,hj,rfl⟩ := mem_image.mp vr
      exact (h.off j hj).2 ((rp j hj).2.symm.trans pv)
  · have e : E.card + (S ∪ S.image r).card = ((nr x).erase y).card :=
      card_sdiff_add_card_eq_card rs
    have yp := card_pos.mpr (show (nr x).Nonempty from ⟨y,(mem_nr _).mpr top.1⟩)
    rw [card_union_of_disjoint sq,card_image_of_injOn ri,card_erase_of_mem ((mem_nr _).mpr top.1)] at e
    omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph

variable {α : Type} [DecidableEq α] {S E X Y : Finset α} {F : α → ℕ}
def base (S E : Finset α) := S.card + 1 + E.card

structure Bands (S E : Finset α) (F : α → ℕ) : Prop where
  si : Set.InjOn F ↑S
  ei : Set.InjOn F ↑E
  high : ∀ i ∈ S, base S E < F i ∧ F i ≤ base S E + S.card
  mid : ∀ i ∈ E, S.card + 1 < F i ∧ F i ≤ base S E

lemma labelRank (S : Finset α) (a : α) :
    ∃ F : α → ℕ, Set.InjOn F ↑S ∧ (∀ i ∈ S, F i < S.card) ∧ (a ∈ S → F a = 0) := by
  classical
  let u := Fintype.equivFin S
  let r (x : α) := if hx : x ∈ S then (u ⟨x,hx⟩).val else 0
  let e := Equiv.swap (r a) 0
  refine ⟨e ∘ r, ?_, ?_, fun _ => Equiv.swap_apply_left _ _⟩
  · intro i hi j hj eq
    have hr : r i = r j := e.injective eq
    simp only [r, dite_eq_left (show i ∈ S from hi), dite_eq_left (show j ∈ S from hj)] at hr
    exact congrArg Subtype.val (u.injective (Fin.ext hr))
  · intro i hi
    have pos := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩)
    have b (j) : r j < S.card := by
      unfold r
      split
      · rename_i hj;simpa using (u ⟨j,hj⟩).isLt
      · exact pos
    simp only [Function.comp_apply,e,Equiv.swap_apply_def]
    split_ifs <;> first | exact pos | apply b

lemma bands_init (ds : Disjoint S E) (a b : α) (ha : a ∈ S) :
    ∃ F, Bands S E F ∧ F a = base S E + 1 ∧ (b ∈ E → F b = base S E) := by
  obtain ⟨s,si,sb,sa⟩ := labelRank S a
  obtain ⟨e,ei,eb,ea⟩ := labelRank E b
  let F (i : α) := if i ∈ S then base S E + 1 + s i else base S E - e i
  have sF (i) (h : i ∈ S) : F i = base S E + 1 + s i := ite_eq_left h
  have eF (i) (h : i ∈ E) : F i = base S E - e i :=
    ite_eq_right (fun g => disjoint_left.mp ds g h)
  refine ⟨F,⟨?_,?_,?_,?_⟩,by rw [sF a ha,sa ha,Nat.add_zero],fun h => by rw [eF b h,ea h,Nat.sub_zero]⟩
  · intro i hi j hj eq
    rw [sF i hi,sF j hj] at eq
    exact si hi hj (Nat.add_left_cancel eq)
  · intro i hi j hj eq
    rw [eF i hi,eF j hj] at eq
    have := eb i hi
    have := eb j hj
    unfold base at eq
    exact ei hi hj (by omega)
  · intro i hi
    rw [sF i hi]
    have := sb i hi
    omega
  · intro i hi
    rw [eF i hi]
    have := eb i hi
    unfold base
    omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
variable {α : Type} [DecidableEq α] {S E X Y : Finset α} {F : α → ℕ} {a b : α}

lemma Bands.pos (u : Bands S E F) {i : α} (hi : i ∈ S ∪ E) :
    S.card + 1 < F i ∧ F i ≤ base S E + S.card := by
  rcases mem_union.mp hi with h|h
  · have := u.high i h; unfold base at *; omega
  · have := u.mid i h; omega

omit [DecidableEq α] in
lemma Bands.permute (u : Bands S E F) (p : Equiv.Perm α)
    (sp : ∀ i ∈ S, p i ∈ S) (ep : ∀ i ∈ E, p i ∈ E) : Bands S E (F ∘ p) where
  si := fun _ hi _ hj e => p.injective (u.si (sp _ hi) (sp _ hj) e)
  ei := fun _ hi _ hj e => p.injective (u.ei (ep _ hi) (ep _ hj) e)
  high := fun i hi => u.high _ (sp i hi)
  mid := fun i hi => u.mid _ (ep i hi)

lemma swapPres {T : Finset α} (e : a ∈ T ↔ b ∈ T) (i : α) (hi : i ∈ T) :
    Equiv.swap a b i ∈ T := by
  by_cases h : i = a
  · subst i;simpa using e.mp hi
  by_cases g : i = b
  · subst i;simpa using e.mpr hi
  rw [Equiv.swap_apply_of_ne_of_ne h g]
  exact hi

lemma Bands.flip (u : Bands S E F) (d : Disjoint S E)
    (h : (a ∈ S ∧ b ∈ S) ∨ (a ∈ E ∧ b ∈ E)) :
    Bands S E (F ∘ Equiv.swap a b) := by
  apply u.permute
  · apply swapPres
    rcases h with p|p
    · exact iff_of_true p.1 p.2
    exact iff_of_false (fun t => disjoint_left.mp d t p.1) (fun t => disjoint_left.mp d t p.2)
  · apply swapPres
    rcases h with p|p
    · exact iff_of_false (fun t => disjoint_left.mp d p.1 t) (fun t => disjoint_left.mp d p.2 t)
    exact iff_of_true p.1 p.2

lemma exchange (F : α → ℕ) (ha : a ∈ X) (hb : b ∉ X) :
    (∑ i ∈ X, (F ∘ Equiv.swap a b) i) + F a = (∑ i ∈ X, F i) + F b := by
  have hh : (∑ i ∈ X.erase a, (F ∘ Equiv.swap a b) i) = ∑ i ∈ X.erase a, F i := by
    refine sum_congr rfl ?_
    intro i hi
    have e := mem_erase.mp hi
    have bne : i ≠ b := fun eq => hb (eq ▸ e.2)
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne e.1 bne]
  rw [← sum_erase_add _ (F ∘ Equiv.swap a b) ha,← sum_erase_add _ F ha,hh]
  simp [Nat.add_right_comm]

lemma twoLarge (u : Bands S E F) (hX : X ⊆ S ∪ E) (ha : a ∈ X)
    (ha' : base S E ≤ F a) (hc : 2 ≤ X.card) :
    base S E + S.card < ∑ i ∈ X, F i := by
  have p : (X.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha];omega)
  obtain ⟨b,hb⟩ := p
  have := u.pos (hX (mem_of_mem_erase hb))
  have := single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) hb
  rw [← sum_erase_add _ F ha]
  omega

omit [DecidableEq α] in
lemma sole (ha : a ∈ X) (hc : ¬ 2 ≤ X.card) (F : α → ℕ) : ∑ i ∈ X, F i = F a := by
  have : X = {a} := by
    ext v
    rw [mem_singleton]
    exact ⟨fun hv => card_le_one.mp (by omega : X.card ≤ 1) _ hv _ ha,fun e => e.symm ▸ ha⟩
  rw [this,sum_singleton]

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
variable {α : Type} [DecidableEq α] {S E X Y : Finset α} {F : α → ℕ} {a b : α}

structure Matched (S E X Y : Finset α) (a : α) (F : α → ℕ) : Prop extends Bands S E F where
  left : F a ≤ ∑ i ∈ X, F i
  right : F a ≤ ∑ i ∈ Y, F i
  sep : (∑ i ∈ X, F i) ≠ ∑ i ∈ Y, F i

lemma mixedBands (ds : Disjoint S E) (dxy : Disjoint X Y)
    (ha : a ∈ S) (hx : X ⊆ S) (hy : Y ⊆ S ∪ E)
    (xx : X.Nonempty) (yy : ∃ v ∈ Y, v ∈ S) :
    ∃ F, Matched S E X Y a F := by
  obtain ⟨p,hp⟩ := xx
  obtain ⟨q,hq,qs⟩ := yy
  have hX : X ⊆ S ∪ E := hx.trans subset_union_left
  have qX : q ∉ X := fun h => disjoint_left.mp dxy h hq
  have pY : p ∉ Y := fun h => disjoint_left.mp dxy hp h
  obtain ⟨F,u,fa,_⟩ := bands_init ds a a ha
  have ps := hx hp
  have pH := u.high _ ps
  have qH := u.high _ qs
  have ne : F p ≠ F q := fun eq => qX ((u.si ps qs eq) ▸ hp)
  by_cases eq : (∑ i ∈ X, F i) = ∑ i ∈ Y, F i
  · have cx : 2 ≤ X.card := by
      by_contra e
      rw [sole hp e] at eq
      by_cases h : 2 ≤ Y.card
      · have := twoLarge u hy hq qH.1.le h; omega
      rw [sole hq h] at eq; contradiction
    have cy : 2 ≤ Y.card := by
      by_contra e
      rw [sole hq e] at eq
      have := twoLarge u hX hp pH.1.le cx; omega
    have w := u.flip ds (.inl ⟨ps,qs⟩)
    refine ⟨_,⟨w,((w.high _ ha).2.trans (twoLarge w hX hp (w.high _ ps).1.le cx).le),
      ((w.high _ ha).2.trans (twoLarge w hy hq (w.high _ qs).1.le cy).le),?_⟩⟩
    have A := exchange F hp qX
    have B := exchange F hq pY
    rw [Equiv.swap_comm q p] at B
    omega
  refine ⟨F,⟨u,?_,?_,eq⟩⟩
  · have := single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) hp
    omega
  · have := single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) hq
    omega

lemma plainBands (ds : Disjoint S E) (ha : a ∈ S) (hx : X ⊆ S)
    (hy : Y ⊆ E) (xx : X.Nonempty) (yy : 2 ≤ Y.card)
    (other : ∃ v ∈ E, v ∉ Y) : ∃ F, Matched S E X Y a F := by
  obtain ⟨p,hp⟩ := xx
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < Y.card)
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (Y.erase b).card by rw [card_erase_of_mem hb];omega)
  obtain ⟨qne,qy⟩ := mem_erase.mp hq
  obtain ⟨z,ze,zy⟩ := other
  have hX : X ⊆ S ∪ E := hx.trans subset_union_left
  have hY : Y ⊆ S ∪ E := hy.trans subset_union_right
  obtain ⟨F,u,fa,fb⟩ := bands_init ds a b ha
  have left := u.high _ (hx hp)
  have r := twoLarge u hY hb (fb (hy hb)).ge yy
  by_cases eq : (∑ i ∈ X, F i) = ∑ i ∈ Y, F i
  · have w := u.flip ds (.inr ⟨hy qy,ze⟩)
    have fix (i) (hi : i ∈ S) : (F ∘ Equiv.swap q z) i = F i := by
      have u1 : i ≠ q := fun e => disjoint_left.mp ds hi (e.symm ▸ hy qy)
      have u2 : i ≠ z := fun e => disjoint_left.mp ds hi (e.symm ▸ ze)
      simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne u1 u2]
    have fX : (∑ i ∈ X, (F ∘ Equiv.swap q z) i) = ∑ i ∈ X, F i :=
      sum_congr rfl fun i h => fix i (hx h)
    have fB : (F ∘ Equiv.swap q z) b = base S E := by
      have bn : b ≠ z := fun e => zy (e ▸ hb)
      simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne qne.symm bn,fb (hy hb)]
    refine ⟨_,⟨w,?_,(w.high _ ha).2.trans (twoLarge w hY hb fB.ge yy).le,?_⟩⟩
    · rw [fX]
      exact (w.high _ ha).2.trans (by omega)
    · have ne : F q ≠ F z := fun e => zy ((u.ei (hy qy) ze e) ▸ qy)
      have := exchange F qy zy
      omega
  refine ⟨_,⟨u,?_,(u.high _ ha).2.trans r.le,eq⟩⟩
  have := single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) hp
  omega

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
variable {α : Type} [DecidableEq α] {S E X Y : Finset α} {F : α → ℕ} {a b : α}

def preSum (F : α → ℕ) (T : α → Finset α) (i : α) : ℕ :=
  F i + ∑ j ∈ T i, F j

omit [DecidableEq α] in
lemma bigpre (T : α → Finset α) (w : Bands S E F)
    (hi : a ∈ S) (h : T a ⊆ E) (full : (T a).Nonempty) :
    base S E + S.card < preSum F T a := by
  obtain ⟨b,hb⟩ := full
  have := w.high _ hi
  have := w.mid _ (h hb)
  have := single_le_sum (f:=F) (fun _ _ => Nat.zero_le _) hb
  unfold preSum; omega

lemma preInject (T : α → Finset α) (w : Bands S E F)
    (sub : ∀ i ∈ S, T i ⊆ E)
    (h : ∀ i ∈ S, ∀ j ∈ S, (T i).Nonempty → (T j).Nonempty →
       preSum F T i = preSum F T j → i = j) :
    Set.InjOn (preSum F T) ↑S := by
  intro i hi j hj e
  by_cases ti : (T i).Nonempty
  · by_cases tj : (T j).Nonempty
    · exact h i hi j hj ti tj e
    have := bigpre T w hi (sub i hi) ti
    have u : preSum F T j = F j := by simp [preSum, not_nonempty_iff_eq_empty.mp tj]
    have := w.high _ hj
    omega
  have u : preSum F T i = F i := by simp [preSum,not_nonempty_iff_eq_empty.mp ti]
  by_cases tj : (T j).Nonempty
  · have := bigpre T w hj (sub j hj) tj
    have := w.high _ hi
    omega
  have v : preSum F T j = F j := by simp [preSum,not_nonempty_iff_eq_empty.mp tj]
  exact w.si hi hj (u.symm.trans (e.trans v))

lemma orderPartial [Fintype α] (T : α → Finset α) (ds : Disjoint S E) (hx : X ⊆ S)
    (sub : ∀ i ∈ S, T i ⊆ E) (avoid : ∀ i ∈ S, Disjoint (T i) Y)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (T i) (T j))
    (ha : a ∈ S) (w : Matched S E X Y a F) :
    ∃ H, Matched S E X Y a H ∧ Set.InjOn (preSum H T) ↑S := by
  classical
  let I := {i : α // i ∈ S ∧ (T i).Nonempty}
  have pick (i : I) : ∃ j, j ∈ T i.val := i.property.2
  choose r hr using pick
  have ri (i j : I) (h : r j ∈ T i.val) : i = j := by
    apply Subtype.ext
    by_contra ne
    exact disjoint_left.mp (apart _ i.property.1 _ j.property.1 ne) h (hr j)
  have rE (i : I) : r i ∈ E := sub _ i.property.1 (hr i)
  have rin : Function.Injective r := fun i j e => ri i j (e ▸ hr i)
  let g := fun i : I => F i.val + ∑ v ∈ (T i.val).erase (r i), F v
  obtain ⟨l,hl⟩ := AntimagicCSE.exists_monotone_equiv g
  obtain ⟨u,hu⟩ := AntimagicCSE.exists_monotone_equiv (F ∘ r)
  let q : Equiv.Perm I := l.symm.trans u
  let emb : I ≃ Set.range r := Equiv.ofInjective r rin
  let p : Equiv.Perm α := q.extendDomain emb
  have pr (i : I) : p (r i) = r (q i) := q.extendDomain_apply_image emb i
  have fix (i : α) (h : i ∉ Set.range r) : p i = i :=
    q.extendDomain_apply_not_subtype emb h
  have fs (i : α) (hi : i ∈ S) : p i = i := by
    apply fix
    rintro ⟨j,rfl⟩
    exact disjoint_left.mp ds hi (rE j)
  have fy (i : α) (hi : i ∈ Y) : p i = i := by
    apply fix
    rintro ⟨j,rfl⟩
    exact disjoint_left.mp (avoid _ j.property.1) (hr j) hi
  have ep (i : α) (hi : i ∈ E) : p i ∈ E := by
    by_cases ir : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := ir
      rw [pr];exact rE _
    rw [fix _ ir];exact hi
  have hB := w.toBands.permute p (fun i hi => by rwa [fs i hi]) ep
  have xeq : (∑ i ∈ X, (F ∘ p) i) = ∑ i ∈ X, F i :=
    sum_congr rfl fun i hi => congrArg F (fs i (hx hi))
  have yeq : (∑ i ∈ Y, (F ∘ p) i) = ∑ i ∈ Y, F i :=
    sum_congr rfl fun i hi => congrArg F (fy i hi)
  have ae : (F ∘ p) a = F a := congrArg F (fs a ha)
  refine ⟨_, ⟨hB,by rw [ae,xeq];exact w.left,by rw [ae,yeq];exact w.right,
      by rw [xeq,yeq];exact w.sep⟩,preInject T hB sub ?_⟩
  have expr (i : I) : preSum (F ∘ p) T i.val = g i + F (r (q i)) := by
    unfold preSum g
    rw [←sum_erase_add _ (F ∘ p) (hr i),←Nat.add_assoc,
      Function.comp_apply,fs i.val i.property.1,Function.comp_apply,pr]
    refine congrArg (fun k => F i.val + k + F (r (q i))) (sum_congr rfl ?_)
    intro v hv
    apply congrArg F
    apply fix
    rintro ⟨j,rfl⟩
    exact (mem_erase.mp hv).1 (congrArg r (ri i j (mem_of_mem_erase hv)).symm)
  have fg : Function.Injective (F ∘ r) := fun i j e => rin (w.ei (rE i) (rE j) e)
  have su := hu.strictMono_of_injective (fg.comp u.injective)
  have sm : StrictMono (fun k => g (l k) + F (r (u k))) := by
    intro i j ij
    exact Nat.add_lt_add_of_le_of_lt (hl ij.le) (su ij)
  have pin : Function.Injective (fun i : I => preSum (F ∘ p) T i.val) := by
    intro i j e
    change preSum (F ∘ p) T i.val = preSum (F ∘ p) T j.val at e
    rw [expr,expr] at e
    apply l.symm.injective
    apply sm.injective
    simpa only [Equiv.apply_symm_apply,q,Equiv.trans_apply] using e
  exact fun i hi j hj ti tj e =>
    congrArg Subtype.val (@pin ⟨i,hi,ti⟩ ⟨j,hj,tj⟩ e)

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
open AMLTree
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {p : V → V} {S : Finset V}
variable {E : Finset V} {r : V → V}

def part (p : V → V) (x : V) (r : V → V) (S : Finset V) (F : V → ℕ) :=
  fun i : S => preSum F (extra p x r) i.val

lemma makePack (h : Layout p x y S E r) :
    ∃ (F : V → ℕ) (k : ℕ) (f : S → ℕ),
      Bands S E F ∧
      (base S E < ∑ i ∈ leftSet p x y, F i) ∧
      (base S E < ∑ i ∈ D p x y, F i) ∧
      (∑ i ∈ leftSet p x y, F i) ≠ (∑ i ∈ D p x y, F i) ∧
      Good (part p x r S F) (∑ i ∈ leftSet p x y, F i) (∑ i ∈ D p x y, F i) k f := by
  obtain ⟨a,ha,ac⟩ := h.one
  have he : extra p x r a = ∅ :=
    card_eq_zero.mp (by rw [extra,card_erase_of_mem (h.pick a ha),ac])
  have tail (i) (hi : i ∈ S) : Disjoint (extra p x r i) (D p x y) :=
    Disjoint.mono_left (erase_subset _ _) (kids_disjoint (h.off i hi).2)
  have sep (i) (_ : i ∈ S) (j) (_ : j ∈ S) (e : i ≠ j) : Disjoint (extra p x r i) (extra p x r j) :=
    Disjoint.mono (erase_subset _ _) (erase_subset _ _) (kids_disjoint e)
  have mat : ∃ F, Matched S E (leftSet p x y) (D p x y) a F := by
    rcases h.right with m|⟨ds,c,i,isin,ci⟩
    · have dxy : Disjoint (leftSet p x y) (D p x y) :=
        Disjoint.mono_left (erase_subset _ _) (kids_disjoint (dm.mp h.top).1.symm)
      exact mixedBands h.se dxy ha h.left h.rights h.nonempty m
    · have mid : D p x y ⊆ E := fun j hj =>
        (mem_union.mp (h.rights hj)).resolve_left (fun e => disjoint_left.mp ds e hj)
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (extra p x r i).card by
        rw [extra,card_erase_of_mem (h.pick i isin)];omega)
      exact plainBands h.se ha h.left mid h.nonempty c ⟨v,h.inside i isin hv,disjoint_left.mp (tail i isin) hv⟩
  obtain ⟨G,w⟩ := mat
  obtain ⟨F,good,inj⟩ := orderPartial _ h.se h.left h.inside tail sep ha w
  have low : ∃ i, part p x r S F i ≤ (∑ v ∈ leftSet p x y, F v) ∧
      part p x r S F i ≤ (∑ v ∈ D p x y, F v) := by
    refine ⟨⟨a,ha⟩,?_⟩
    simpa only [part,preSum,he,sum_empty,Nat.add_zero] using And.intro good.left good.right
  obtain ⟨k,f,hf⟩ := pack _ (show Function.Injective (part p x r S F) from
    fun i j eq => Subtype.ext (inj i.property j.property eq)) _ _ good.sep low
  have l := (good.high _ ha).1
  exact ⟨F,k,f,good.toBands,l.trans_le good.left,l.trans_le good.right,good.sep,hf⟩

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
open AMLTree
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {p : V → V} {S : Finset V}
variable {E : Finset V} {r : V → V}
variable {F L : V → ℕ} {k B C : ℕ} {f : S → ℕ}

structure Filled (p : V → V) (x y : V) (S E : Finset V) (r : V → V) (F L : V → ℕ)
    (k : ℕ) (f : S → ℕ) : Prop where
  anchor : L y = k
  rest : ∀ i ∈ S ∪ E, L i = F i
  saved : ∀ i : S, L (r i.val) = f i
  fits : ∀ i ∈ nr x, 1 ≤ L i ∧ L i ≤ (nr x).card
  low : ∀ i ∈ nr x, i ≠ y → i ∉ S → L i ≤ base S E
  inj : Set.InjOn L ↑(nr x)

lemma fill (h : Layout p x y S E r) (u : Bands S E F)
    (g : Good (part p x r S F) B C k f) : ∃ L, Filled p x y S E r F L k f := by
  classical
  let R (i : S) := r i.val
  have ri : Function.Injective R := fun i j e => Subtype.ext (h.rin i.property j.property e)
  let L (i : V) := if i = y then k else if i ∈ S ∪ E then F i else Function.extend R f (fun _ => 0) i
  have ay : L y = k := by simp [L]
  have rest (i) (hi : i ∈ S ∪ E) : L i = F i := by
    have ne : i ≠ y := (mem_union.mp hi).elim (fun e => (h.off _ e).2) (fun e => (h.clean _ e).1)
    unfold L
    rw [ite_eq_right ne,ite_eq_left hi]
  have saved (i : S) : L (r i.val) = f i := by
    obtain ⟨iy,ins⟩ := h.outside i.val i.property
    have ine : r i.val ∉ E := fun e => (h.clean _ e).2.2 (mem_image_of_mem _ i.property)
    unfold L
    rw [ite_eq_right iy,ite_eq_right (show r i.val ∉ S ∪ E by simp [ins,ine])]
    exact ri.extend_apply f (fun _ => 0) i
  have kc := g.kmax
  have fc := g.fmax
  simp only [Fintype.card_coe] at kc fc
  have nk := g.kpos
  have sz : (nr x).card = base S E + S.card := h.size
  have ub : S.card + 1 ≤ base S E := Nat.le_add_right _ _
  have splitAt (i : V) (hi : i ∈ nr x) :
      (i = y ∧ L i = k) ∨ (i ∈ S ∪ E ∧ S.card + 1 < L i ∧ L i ≤ (nr x).card) ∨
      (∃ j : S, r j.val = i ∧ L i = f j ∧ 0 < L i ∧ L i ≤ S.card+1 ∧ L i ≠ k) := by
    by_cases iy : i = y
    · exact .inl ⟨iy,iy.symm ▸ ay⟩
    by_cases m : i ∈ S ∪ E
    · exact .inr (.inl ⟨m,by rw [rest i m,sz];exact u.pos m⟩)
    have ir := ((h.partition i hi).resolve_left iy).resolve_left (fun e => m (mem_union_left _ e))
    obtain ⟨v,hv,rfl⟩ := mem_image.mp (ir.resolve_left (fun e => m (mem_union_right _ e)))
    let j : S := ⟨v,hv⟩
    refine .inr (.inr ⟨j,rfl,saved j,?_⟩)
    rw [saved ⟨v,hv⟩]
    exact ⟨g.fpos j,fc j,g.unique j⟩
  refine ⟨L,ay,rest,saved,?_,?_,?_⟩
  · intro i hi
    rcases splitAt i hi with a|b|⟨j,_,_,c⟩ <;> omega
  · intro i hi iy ins
    rcases splitAt i hi with a|b|⟨j,_,_,c⟩
    · exact (iy a.1).elim
    · rw [rest i b.1]
      exact (u.mid _ ((mem_union.mp b.1).resolve_left ins)).2
    · omega
  · intro i hi j hj eq
    rcases splitAt i hi with ⟨iy,ik⟩|⟨ie,il,iu⟩|⟨a,ai,ia,ib⟩ <;>
      rcases splitAt j hj with ⟨jy,jk⟩|⟨je,jl,ju⟩|⟨b,bj,jb,jbb⟩
    · exact iy.trans jy.symm
    · omega
    · omega
    · omega
    · rw [rest i ie,rest j je] at eq
      rcases mem_union.mp ie with is'|ie' <;> rcases mem_union.mp je with js|je'
      · exact u.si is' js eq
      · have := u.high _ is';have := u.mid _ je';omega
      · have := u.mid _ ie';have := u.high _ js;omega
      · exact u.ei ie' je' eq
    · omega
    · omega
    · omega
    · have ab := g.finj (ia.symm.trans (eq.trans jb))
      exact ai.symm.trans ((congrArg R ab).trans bj)

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
open AMLTree
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {p : V → V} {S : Finset V}
variable {E : Finset V} {r : V → V}
variable {F L : V → ℕ} {k B C : ℕ} {f : S → ℕ}

lemma distinct (h : Layout p x y S E r) :
    ∃ L, (∀ i ∈ nr x, 1 ≤ L i ∧ L i ≤ (nr x).card) ∧ Set.InjOn L ↑(nr x) ∧
      Function.Injective (score p x L) := by
  obtain ⟨F,k,f,u,lb,lc,bc,g⟩ := makePack h
  obtain ⟨L,w⟩ := fill h u g
  let B := ∑ i ∈ leftSet p x y, F i
  let C := ∑ i ∈ D p x y, F i
  have top := dm.mp h.top
  have rx : score p x L x = B + k := by
    have partX : (∑ i ∈ leftSet p x y, L i) = B :=
      sum_congr rfl fun i hi => w.rest i (mem_union_left _ (h.left hi))
    unfold score
    rw [ite_eq_left rfl,zero_add,← sum_erase_add _ L h.top,w.anchor]
    exact congrArg (· + k) partX
  have ry : score p x L y = C + k := by
    have partY : (∑ i ∈ D p x y, L i) = C :=
      sum_congr rfl fun i hi => w.rest i (h.rights hi)
    unfold score
    rw [ite_eq_right top.1,w.anchor,add_comm]
    exact congrArg (· + k) partY
  have arm (i : S) : score p x L i.val = part p x r S F i + f i := by
    have ins := i.property
    have lt : (∑ j ∈ extra p x r i.val, L j) = ∑ j ∈ extra p x r i.val, F j :=
      sum_congr rfl fun j hj => w.rest j (mem_union_right _ (h.inside _ ins hj))
    unfold score
    rw [ite_eq_right (h.off _ ins).1, w.rest _ (mem_union_left _ ins),
      ←sum_erase_add _ L (h.pick _ ins), w.saved i,←add_assoc]
    exact congrArg (fun m => F i + m + f i) lt
  have high (i : S) : base S E < part p x r S F i + f i := by
    have := (u.high _ i.property).1
    unfold part preSum
    omega
  have spec (v) :
      (v = x ∧ score p x L v = B + k) ∨
      (v = y ∧ score p x L v = C + k) ∨
      (∃ i : S, v = i.val ∧ score p x L v = part p x r S F i + f i) ∨
      (v ∈ nr x ∧ score p x L v = L v ∧ L v ≤ base S E) := by
    by_cases vx : v = x
    · subst v;exact .inl ⟨rfl,rx⟩
    by_cases vy : v = y
    · subst v;exact .inr (.inl ⟨rfl,ry⟩)
    by_cases vs : v ∈ S
    · exact .inr (.inr (.inl ⟨⟨v,vs⟩,rfl,arm ⟨v,vs⟩⟩))
    have vr := (mem_nr v).mpr vx
    refine .inr (.inr (.inr ⟨vr,?_,w.low v vr vy vs⟩))
    change (if v = x then 0 else L v) + (∑ i ∈ D p x v, L i) = L v
    rw [ite_eq_right vx,h.leaf v vx vy vs,sum_empty,add_zero]
  change base S E < B at lb
  change base S E < C at lc
  change B ≠ C at bc
  have z (i : S) : part p x r S F i + f i ≠ B + k ∧ part p x r S F i + f i ≠ C + k := g.sep i
  refine ⟨L,w.fits,w.inj,?_⟩
  intro v t e
  rcases spec v with ⟨rfl,pv⟩|⟨rfl,pv⟩|⟨i,rfl,pv⟩|⟨vr,pv,av⟩ <;>
    rcases spec t with ⟨rfl,pt⟩|⟨rfl,pt⟩|⟨j,rfl,pt⟩|⟨tr,pt,zt⟩
  · rfl
  · omega
  · have := z j;omega
  · omega
  · omega
  · rfl
  · have := z j;omega
  · omega
  · have := z i;omega
  · have := z i;omega
  · exact congrArg Subtype.val (g.mono (pv.symm.trans (e.trans pt)))
  · have := high i;omega
  · omega
  · omega
  · have := high j;omega
  · exact w.inj vr tr (pv.symm.trans (e.trans pt))

end LowTree
end

noncomputable section
namespace LowTree
open Finset SimpleGraph
open AMLTree
variable {V : Type} [Fintype V] [DecidableEq V] {x y : V} {p : V → V} {S : Finset V}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

lemma fromScore {E : Finset V} {r : V → V} (hp : Root G x p) (h : Layout p x y S E r) : Magic G := by
  obtain ⟨L,hb,inj,eq⟩ := distinct h
  let f := Function.extend (line p) L (fun _ => 0)
  have hf : ∀ i, f (line p i) = L i := hp.inj.extend_apply L _
  have hc : G.edgeFinset.card = (nr x).card := by
    rw [← hp.onto,card_image_of_injective _ hp.inj]
  have range : (nr x).image L = Icc 1 G.edgeFinset.card := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      rw [mem_Icc,hc]
      exact hb i hi
    · rw [Nat.card_Icc,hc,card_image_of_injOn inj];omega
  have onto : Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) := by
    have rng := congrArg (fun t : Finset ℕ => (t : Set ℕ)) range
    rw [coe_image,coe_Icc] at rng
    rw [←rng,←coe_edgeFinset,←hp.onto,coe_image]
    constructor
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,hv,(hf v).symm⟩
    constructor
    · rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩ e
      rw [hf,hf] at e
      exact congrArg _ (inj hv hw e)
    · rintro _ ⟨v,hv,rfl⟩
      exact ⟨_,⟨v,hv,rfl⟩,hf v⟩
  refine ⟨f,onto,?_⟩
  intro v w e
  dsimp only at e
  rw [hp.eval f L hf,hp.eval f L hf] at e
  exact eq e

theorem smallTree (ht : G.IsTree) (hn : 3 ≤ Fintype.card V)
    (hd : ∀ u v, G.dist u v ≤ 5) : Magic G := by
  by_cases few : (univ.filter (fun v : V => G.degree v = 2)).card ≤ 1
  · exact AMLTree.result ht hn few
  by_cases little : (univ.filter (fun v : V => 3 ≤ G.degree v)).card ≤ 2
  · obtain ⟨f,hf,hi,_⟩ := Conjectures.AntimagicGraphs.DoubleSpidersStronglyAntimagic V G ht hn little
    exact ⟨f,hf,hi⟩
  by_cases leaf : ∀ v, 2 ≤ G.degree v → ∃ u, G.Adj v u ∧ G.degree u = 1
  · exact LeafCyclePeel.leaf_case G ht.connected hn leaf
  push Not at leaf
  obtain ⟨x,dx,hx⟩ := leaf
  have core (v) (xv : G.Adj x v) : 2 ≤ G.degree v := by
    have := hx v xv
    have pos : 0 < (G.neighborFinset v).card :=
      card_pos.mpr ⟨x,(G.mem_neighborFinset _ _).mpr xv.symm⟩
    rw [card_neighborFinset_eq_degree] at pos
    omega
  obtain ⟨y,can⟩ := canopy_of_bad ht hd (not_le.mp little) dx core
  obtain ⟨p,hp⟩ := AMLTree.rooting ht x
  obtain ⟨S,hs⟩ := shape ht hp can (not_le.mp little) (not_le.mp few)
  obtain ⟨E,r,w⟩ := layout hs
  exact fromScore hp w

end LowTree
end

theorem Conjectures.AntimagicGraphs.SmallDiameterTreesAntimagic : (by
  let IsAntimagic : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Prop :=
    fun {V} _ _ G _ =>
      ∃ f : (Sym2 V → ℕ),
        Set.BijOn f G.edgeSet (Set.Icc 1 G.edgeFinset.card) ∧
        Function.Injective (fun v : V => ∑ e ∈ G.incidenceFinset v, f e)
  exact ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsTree → 3 ≤ Fintype.card V → (∀ u v : V, G.dist u v ≤ 5) → IsAntimagic G) := by
  intro IsAntimagic V _ _ G _ ht hn hd
  exact LowTree.smallTree ht hn hd
