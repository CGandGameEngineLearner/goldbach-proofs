import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book027
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book032
import Mathlib.Algebra.Algebra.ZMod
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section
section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Packing

variable {V U : Type} (E : V → Finset V) (d : V → V → ℕ)

inductive Walk (v : V) : ℕ → V → Prop
  | root : Walk v 0 v
  | edge {i a b} : Walk v i a → b ∈ E a → Walk v (i + 2 * d a b) b

variable (A : U → Finset U) (c : U → U → ℕ) (p : U → V) (v : U) (h : ℕ)

structure Window : Prop where
  edge : ∀ i j, j ∈ A i → p j ∈ E (p i) ∧ c i j = d (p i) (p j)
  full : ∀ i j k, Walk E d (p v) k (p i) → j ∈ E (p i) → k + 2 * d (p i) j < h →
    ∃ t ∈ A i, p t = j

variable {E d A c p v h} {M : V → (i : ℕ) → Cell i → Prop}

private theorem shift {x y : V} {i k : ℕ} (he : y ∈ E x) (hk : k = d x y)
    (j : Cell (i + 2 * k)) (hj : Spread E d M y _ j) :
    Spread E d M x i (ancestor (by omega) j) := by
  subst k
  exact .move he j hj

variable (w : Window E d A c p v h)
include w

private theorem push {u i z} (m : Spread A c (fun a => M (p a)) u i z) :
    Spread E d M (p u) i z := by
  induction m with
  | start m => exact .start m
  | @move x y i e z _ ih =>
    obtain ⟨he, hd⟩ := w.edge _ _ e
    exact shift he hd z ih

private theorem pull (hb : ∀ t i z, M t i z → i < h) {x i z} (m : Spread E d M x i z) :
    ∀ {a k}, p a = x → Walk E d (p v) k x → k ≤ i → Spread A c (fun a => M (p a)) a i z := by
  induction m with
  | start m => rintro a k rfl _ _; exact .start m
  | @move x y i e z hm ih =>
    rintro a k rfl hpath hk
    obtain ⟨b, he, hy⟩ := w.full a y k hpath e (lt_of_le_of_lt (Nat.add_le_add_right hk _) (hm.depth hb))
    have hs := ih hy (hpath.edge e) (Nat.add_le_add_right hk _)
    have hd : d (p a) y = c a b := by rw [← hy, (w.edge a b he).2]
    exact shift he hd z hs

theorem Window.spread (hb : ∀ t i z, M t i z → i < h) :
    Spread A c (fun a => M (p a)) v = Spread E d M (p v) := by
  funext i z
  exact propext ⟨push w, fun m => pull w hb m rfl .root (Nat.zero_le _)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

abbrev Patch (q h b : ℕ) := Format.pair .bit (.pair
  (.vec q (.vec q (.pair .bit .bit))) (.vec q (.vec h (.addr b))))

abbrev Labels (h : ℕ) := Format.vec h (.addr (h + 1))

abbrev Summary (h : ℕ) := Format.pair (.vec h (.addr h)) (.vec h (Labels h))

theorem width_patch (q h b : ℕ) : (Patch q h b).width = 1 + 2 ^ q * (2 ^ q * 2 + 2 ^ h * b) := by
  simp [Patch, mul_add]

theorem width_summary (h : ℕ) : (Summary h).width = 2 ^ h * (h + 2 ^ h * (h + 1)) := by
  simp only [Summary, Labels, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
  rw [Format.width_addr (h + 1), mul_add, mul_add]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring Finset Packing
open scoped Classical

variable {V : Type} {q h b m : ℕ}

def graph (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).1

def core (x : (Patch q h b).obj) (i : B q) : Finset (B q) :=
  univ.filter fun j => (x.2.1 i j).2

def load (f : B b → ℝ) (x : (Patch q h b).obj) (i : B q) (u : Cell h) :=
  f (x.2.2 i (cellIndex h u))

def atLeaf (M : (i : ℕ) → Cell i → Prop) (x : Cell h) : B (h + 1) :=
  intervalCode h ⟨⟨leafDepth M x, Nat.lt_succ_of_le (leafDepth_le M x)⟩,
    ancestor (leafDepth_le M x) x⟩

def summarize (Δ D : ℕ) (f : B b → ℝ) (x : (Patch q h b).obj) : (Summary h).obj :=
  let E := graph x
  let d := delay (core x) Δ D
  let l := load f x
  (fun t => if x.1 then ⟨splits E d l t 0, splits_le E d l t 0⟩ else 0,
   fun t i => atLeaf (marks E d l t 0) (menu h t ((cellIndex h).symm i)))

def winner (x : B m → (Summary h).obj) : B h :=
  elect ⊥ (fun t i => (x i).1 t)

def decideAll (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) :
    B m → (Labels h).obj :=
  let y := summarize Δ D f ∘ x
  fun i => (y i).2 (winner y)

variable (E : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
  (Δ D : ℕ) (f : B b → ℝ) (x : B m → (Patch q h b).obj) (host : V ↪ B m)

structure Represents : Prop where
  live : ∀ i, (x i).1 = true ↔ i ∈ Set.range host
  patch : ∀ v, ∃ p : B q → V, p 0 = v ∧
    Window E d (graph (x (host v))) (delay (core (x (host v))) Δ D) p 0 h ∧
    load f (x (host v)) = l ∘ p

variable {E d l Δ D f x host}
  (H : Represents E d l Δ D f x host) (hb : ∀ v u, l v u ≤ 1)
include H hb

theorem Represents.marks (v : V) (t : B h) :
    Packing.marks (graph (x (host v))) (delay (core (x (host v))) Δ D)
      (load f (x (host v))) t 0 = Packing.marks E d l t v := by
  obtain ⟨p, hp, w, he⟩ := H.patch v
  rw [he]
  let M i := heavy (l i) (menu h t).toEquiv
  have ht := w.spread (M := M) (fun v _ _ z => heavy.lt (hb v) z)
  rw [hp] at ht
  exact ht

theorem Represents.best [Fintype V] : best E d l (winner (summarize Δ D f ∘ x)) := by
  let y := summarize Δ D f ∘ x
  have eq (t : B h) : ∑ i, ((y i).1 t).val = ∑ v, splits E d l t v := by
    rw [← sum_subset (subset_univ (univ.map host))]
    · rw [sum_map]
      apply sum_congr rfl
      intro v _
      have he := (H.live (host v)).mpr ⟨v, rfl⟩
      simp only [y, Function.comp_apply, summarize, he, ↓reduceIte, splits, H.marks hb]
    · intro i _ hi
      have he : (x i).1 ≠ true := fun e => by
        obtain ⟨v, rfl⟩ := (H.live _).mp e
        exact hi (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
      simp [y, summarize, he]
  intro t
  rw [← eq, ← eq]
  exact elect_min (fun t i => (y i).1 t) t

theorem Represents.label (v : V) (u : Cell h) :
    let pick := winner (summarize Δ D f ∘ x)
    decideAll Δ D f x (host v) (cellIndex h u) =
      atLeaf (Packing.marks E d l pick v) (menu h pick u) := by
  simp only [decideAll, Function.comp_apply, summarize, Equiv.symm_apply_apply, H.marks hb]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring
open scoped Classical

def electionCost (m h : ℕ) :=
  2 ^ h * (2 ^ m * (100 + h) ^ 5 + (100 + (h + (h + m))) ^ 42)

abbrev Query (h : ℕ) := Format.pair (.addr h) (Summary h)

def result (h : ℕ) (x : (Query h).obj) : (Labels h).obj := x.2.2 x.1

variable (F : Type) [Field F]

private theorem query_net (m h : ℕ) :
    Circuit F (.vec m (Summary h)) (.vec m (Query h)) (fun x i => (winner x, x i))
      (16 * (2 ^ m * (h + (Summary h).width)) + electionCost m h) := by
  let R := Format.vec m (Summary h)
  let D := Format.vec h (.vec m (.addr h))
  have pr : Circuit F R D (fun x t i => (x i).1 t) (R.width + 2 * D.width) := by
    apply Circuit.project (A := R) (D := D) (fun i => (i.2.1, .inl (i.1, i.2.2)))
    exact fun _ _ => rfl
  have hd : D.width ≤ R.width := by
    simp only [R, D, Format.width_vec, Format.width_addr]
    rw [width_summary h, mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  let A := Format.pair (.addr h) R
  let B := Format.vec m (Query h)
  have post : Circuit F A B (fun y i => (y.1, y.2 i)) (A.width + 2 * B.width) := by
    apply Circuit.project (A := A) (D := B) (fun i => Sum.elim Sum.inl (fun t => Sum.inr (i.1, t)) i.2)
    rintro x ⟨i, t | t⟩ <;> rfl
  have hn := ((pr.comp (election F m h h ⊥)).pair (Circuit.id F R)).comp post
  refine hn.mono ?_
  change 5 * R.width + (R.width + 2 * D.width + electionCost m h) + R.width +
    (A.width + 2 * B.width) ≤ _
  have hpos : h ≤ 2 ^ m * h := Nat.le_mul_of_pos_left _ (by positivity)
  rw [show A.width = h + R.width by simp [A],
    show B.width = 2 ^ m * (h + (Summary h).width) by simp only [B, Query, Format.width_vec,
      Format.width_pair, Format.width_addr]]
  rw [show R.width = 2 ^ m * (Summary h).width from Format.width_vec _ _] at hd ⊢
  rw [mul_add]
  omega

def keys (q h b Δ D : ℕ) (f : B b → ℝ) : Finset (Table F) :=
  {lookup F (Patch q h b) (Summary h) (fun x y => @ite F (summarize Δ D f x = y) (Classical.propDecidable _) 1 0),
   lookup F (Query h) (Labels h) (fun x y => @ite F (result h x = y) (Classical.propDecidable _) 1 0)}

def arity (q h b : ℕ) := (Patch q h b).width + (Summary h).width + h + (Labels h).width

def cost (m q h b : ℕ) := 100 * (2 ^ m * (1 + arity q h b)) + 4 * electionCost m h

variable {q h b Δ D : ℕ} {f : B b → ℝ}

theorem card_keys : (keys F q h b Δ D f).card ≤ 2 := Finset.card_le_two

theorem arity_keys {T : Table F} (ht : T ∈ keys F q h b Δ D f) :
    Processor.arity T ≤ arity q h b := by
  simp only [keys, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;>
    simp only [Processor.arity, lookup, wd_word, arity, Query, Format.width_pair,
      Format.width_addr] <;> omega

theorem compute {u : ℕ} {L : Set (Table F)} (m : ℕ) (hu : 3 ≤ u)
    (hb : arity q h b ≤ u) (hL : (keys F q h b Δ D f : Set _) ⊆ L) :
    Map F u L (.vec m (Patch q h b)) (.vec m (Labels h)) (decideAll Δ D f) (cost m q h b) := by
  have ht : Map F u L (Patch q h b) (Summary h) (summarize Δ D f) (1 + arity q h b) := by
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have hr : Map F u L (Query h) (Labels h) (result h) (1 + arity q h b) := by
    have he : (Query h).width = h + (Summary h).width := by simp only [Query,
      Format.width_pair, Format.width_addr]
    apply Kernel.mono (Kernel.lookup (by unfold arity at hb; omega) (hL (by simp [keys])))
    unfold arity
    omega
  have first := Map.vec (t := m) _ (fun _ => ht)
  have last := Map.vec (t := m) _ (fun _ => hr)
  refine ((first.comp (Map.circuit hu (query_net F m h))).comp last).mono ?_
  unfold cost
  have ha := Nat.mul_le_mul_left (2 ^ m) (show h + (Summary h).width ≤ 1 + arity q h b by
    unfold arity; omega)
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group

open Coloring Packing

variable {V : Type} [Fintype V] {q h b m k Δ D : ℕ} {E C : V → Finset V}
  {l : V → Cell h → ℝ} {B' : ℝ} {f : B b → ℝ} {x : B m → (Patch q h b).obj} {host : V ↪ B m}

theorem Represents.grouping
    (H : Represents E (delay C Δ D) (relative k B' l) Δ D f x host)
    (hΔ : 0 < Δ) (hD : 0 < D) (hk : 1 ≤ k) (hkh : k ≤ h) (hB : 0 < B')
    (eSym : ∀ v u, u ∈ E v → v ∈ E u) (cSym : ∀ v u, u ∈ C v → v ∈ C u)
    (sub : ∀ v, C v ⊆ E v) (eDeg : ∀ v, (E v).card ≤ D) (cDeg : ∀ v, (C v).card ≤ Δ)
    (hl : ∀ v i, 0 ≤ l v i ∧ l v i ≤ B') :
    ∃ g : Grouping E C Δ D k B' l, ∀ v i,
      decideAll Δ D f x (host v) (cellIndex h i) = intervalCode h (g.here v i).2 := by
  have hb (v : V) (i : Cell h) : relative k B' l v i ≤ 1 := by
    apply (div_le_one (mul_pos (by positivity) hB)).mpr
    exact (hl v i).2.trans (le_mul_of_one_le_left hB.le (one_le_pow₀ (by norm_num)))
  let pick := winner (summarize Δ D f ∘ x)
  let g := groupBy E C Δ D hΔ hD eSym cSym sub eDeg cDeg hk hkh B' hB l hl pick (H.best hb)
  exact ⟨g, fun v i => H.label hb v i⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child
open Packing Coloring
open scoped Classical
variable {V : Type} {m h D d : ℕ}

abbrev Interval (h : ℕ) := Σ i : Fin (h + 1), Cell i.val

def host (p : V ↪ B m) (h : ℕ) : Site V h ↪ B (m + (h + 1)) :=
  (p.prodMap (intervalCode h)).trans (Match.rowIndex m (h + 1)).symm.toEmbedding

@[simp] theorem host_parts (p : V ↪ B m) (v : Site V h) :
    Match.rowIndex m (h + 1) (host p h v) = (p v.1, intervalCode h v.2) :=
  (Match.rowIndex m (h + 1)).apply_symm_apply _

def close (D : ℕ) (x : Interval h) : Finset (Site Unit h) :=
  near (fun _ => {()}) D ((), x)

private theorem interval_contains (x : Interval h) : ∃ i, Site.contains ((), x) i := by
  let f (i : Fin h) := if e : i.val < x.1 then x.2 ⟨i.val, e⟩ else 0
  refine ⟨f, funext fun i => ?_⟩
  simp [ancestor, f, show i.val < x.1.val from i.isLt]
  rfl

theorem near_iff [Fintype V] (N : V → Finset V) (D : ℕ) (x y : Site V h) :
    y ∈ near N D x ↔ y = x ∨ y.1 ∈ N x.1 ∧ ((), y.2) ∈ close D x.2 := by
  rw [mem_near, close, mem_near]
  constructor
  · rintro (rfl | ⟨ha, hb, hc, hd⟩)
    · exact .inl rfl
    · exact .inr ⟨ha, .inr ⟨by simp, hb, hc, hd⟩⟩
  · rintro (rfl | ⟨ha, he | ⟨_, hb, hc, hd⟩⟩)
    · exact .inl rfl
    · have hj : y.2 = x.2 := congrArg (fun p : Site Unit h => p.2) he
      rcases x with ⟨v, j⟩
      rcases y with ⟨w, k⟩
      change k = j at hj
      subst k
      obtain ⟨i, hi⟩ := interval_contains j
      exact .inr ⟨ha, ⟨i, hi, hi⟩, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
    · exact .inr ⟨ha, hb, hc, hd⟩

def width (h D : ℕ) := min (h + 1) (Nat.clog 2 ((4 * D) ^ 300))

private theorem close_card (hD : 0 < D) (x : Interval h) :
    (close D x).card ≤ 2 ^ width h D := by
  unfold width
  rcases min_choice (h + 1) (Nat.clog 2 ((4 * D) ^ 300)) with e | e <;> rw [e]
  · refine (Finset.card_le_univ _).trans ?_
    simpa [pow_succ'] using Site.card Unit h
  · exact (near_card _ _ hD (by simp; omega) _).trans (Nat.le_pow_clog (by decide) _)

def seat (h D : ℕ) (x : B (h + 1)) (j : B (width h D)) : Option (B (h + 1)) :=
  if hx : x ∈ Set.range (intervalCode h) then
    let S := close D hx.choose
    if hj : j.val < S.card then some (intervalCode h (S.equivFin.symm ⟨j.val, hj⟩).val.2)
    else none
  else none

private theorem seat_at (x : Interval h) (j : B (width h D)) :
    seat h D (intervalCode h x) j =
      if e : j.val < (close D x).card then
        some (intervalCode h ((close D x).equivFin.symm ⟨j.val, e⟩).val.2) else none := by
  have hx : intervalCode h x ∈ Set.range (intervalCode h) := ⟨x, rfl⟩
  have eq := (intervalCode h).injective hx.choose_spec
  rw [seat, dite_eq_left hx, eq]

theorem hits (hD : 0 < D) (x : Interval h) (y : B (h + 1)) :
    (∃ j, seat h D (intervalCode h x) j = some y) ↔
      ∃ w : Interval h, ((), w) ∈ close D x ∧ intervalCode h w = y := by
  let S := close D x
  constructor
  · rintro ⟨j, hj⟩
    rw [seat_at] at hj
    split at hj
    next h =>
      let p := S.equivFin.symm ⟨j.val, h⟩
      exact ⟨p.val.2, p.property, Option.some.inj hj⟩
    next => contradiction
  · rintro ⟨w, hw, rfl⟩
    let j := S.equivFin ⟨((), w), hw⟩
    refine ⟨Fin.castLE (close_card hD x) j, ?_⟩
    rw [seat_at, dite_eq_left (show (Fin.castLE (close_card hD x) j).val < (close D x).card from j.isLt)]
    change some (intervalCode h (S.equivFin.symm j).val.2) = _
    rw [show S.equivFin.symm j = _ from S.equivFin.symm_apply_apply _]

abbrev Input (m d : ℕ) := Format.vec m (.vec d (.pair .bit (.addr m)))
abbrev nextWidth (h D d : ℕ) := (d + width h D + 1) * 3

def step (h D : ℕ) (x : (Input m d).obj) (i : B (m + (h + 1))) (j : B (d + width h D)) :=
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let r := x p.1 q.1
  if r.1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm (r.2, z)) else i

def neighbors (h D : ℕ) (x : (Input m d).obj) : (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)).obj :=
  Neighborhood.expand 3 (step h D x)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child
open Packing Coloring Neighborhood
open scoped Classical
variable {V : Type} {m d h D : ℕ} {N : V → Finset V} {p : V ↪ B m} {X : (Input m d).obj}

structure Presents (N : V → Finset V) (p : V ↪ B m) (X : (Input m d).obj) : Prop where
  live : ∀ v u, (∃ i, X (p v) i = (true, u)) ↔ ∃ w ∈ N v, p w = u
  idle : ∀ v ∉ Set.range p, ∀ i, (X v i).1 = false

theorem Presents.step_idle (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (d + width h D)) : step h D X x i = x := by
  let y := Match.rowIndex m (h + 1) x
  by_cases hp : y.1 ∈ Set.range p
  · obtain ⟨v, hv⟩ := hp
    have hi : y.2 ∉ Set.range (intervalCode h) := by
      rintro ⟨k, hk⟩
      refine hx ⟨(v, k), (Match.rowIndex m (h + 1)).injective ?_⟩
      rw [host_parts]
      exact Prod.ext hv hk
    have hs (j) : seat h D y.2 j = none := dite_eq_right hi
    unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, hs, Option.elim_none, ite_self]
  · unfold step
    simp only [show (Match.rowIndex m (h + 1)) x = y from rfl, H.idle _ hp, Bool.false_eq_true,
      ↓reduceIte]

theorem Presents.idle_neighbors (H : Presents N p X) {x : B (m + (h + 1))}
    (hx : x ∉ Set.range (host p h)) (i : B (nextWidth h D d)) : neighbors h D X x i = x := by
  have go {k y} (hy : Reach (step h D X) k x y) : y = x := by
    induction k with
    | zero => exact Eq.symm hy
    | succ k ih =>
      obtain ⟨z, hz, he⟩ := hy
      have eq : z = x := hz.elim id (fun ⟨j, hj⟩ => hj.symm.trans (H.step_idle hx j))
      exact ih (eq ▸ he)
  exact go (k := 3) (Neighborhood.mem.mp ⟨i, rfl⟩)

variable [Fintype V] (H : Presents N p X) (hD : 0 < D)
include H hD

theorem Presents.step_mem (v : Site V h) (y : B (m + (h + 1))) :
    (y = host p h v ∨ ∃ i, step h D X (host p h v) i = y) ↔
      ∃ u ∈ near N D v, host p h u = y := by
  have idle : ∃ u ∈ near N D v, host p h u = host p h v := ⟨v, near_self .., rfl⟩
  constructor
  · rintro (rfl | ⟨i, rfl⟩)
    · exact idle
    let t := Match.rowIndex d (width h D) i
    simp only [step, host_parts]
    change ∃ u ∈ _, host p h u = if (X (p v.1) t.1).1 then
      (seat h D (intervalCode h v.2) t.2).elim _ _ else _
    cases he : X (p v.1) t.1 with
    | mk b z =>
      cases b
      · exact idle
      cases hz : seat h D (intervalCode h v.2) t.2 with
      | none => exact idle
      | some w =>
        obtain ⟨a, ha, rfl⟩ := (H.live v.1 z).mp ⟨t.1, he⟩
        obtain ⟨b, hb, rfl⟩ := (hits hD v.2 w).mp ⟨t.2, hz⟩
        exact ⟨(a, b), (near_iff _ _ _ _).mpr (.inr ⟨ha, hb⟩), rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rcases (near_iff _ _ _ _).mp hu with rfl | ⟨ha, hb⟩
    · exact .inl rfl
    obtain ⟨i, hi⟩ := (H.live _ _).mpr ⟨_, ha, rfl⟩
    obtain ⟨j, hj⟩ := (hits hD _ _).mpr ⟨_, hb, rfl⟩
    refine .inr ⟨(Match.rowIndex d (width h D)).symm (i, j), ?_⟩
    simp only [step, host_parts, Equiv.apply_symm_apply, hi, hj, ↓reduceIte, Option.elim_some]
    rfl

theorem Presents.mem (v : Site V h) (y : B (m + (h + 1))) :
    (∃ i, neighbors h D X (host p h v) i = y) ↔ ∃ u ∈ cube (near N D) v, host p h u = y := by
  unfold neighbors
  rw [Neighborhood.mem]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩
    obtain ⟨a, hva, rfl⟩ := (H.step_mem hD _ _).mp ha
    obtain ⟨b, hab, rfl⟩ := (H.step_mem hD _ _).mp hb
    obtain ⟨c, hbc, rfl⟩ := (H.step_mem hD _ _).mp hc
    exact ⟨c, (mem_cube ..).mpr ⟨a, hva, b, hab, hbc⟩, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, he⟩ := (mem_cube ..).mp hu
    exact ⟨_, (H.step_mem hD _ _).mpr ⟨a, ha, rfl⟩, _, (H.step_mem hD _ _).mpr ⟨b, hb, rfl⟩,
      _, (H.step_mem hD _ _).mpr ⟨u, he, rfl⟩, rfl⟩

theorem Presents.reciprocal (hs : ∀ v u, u ∈ N v → v ∈ N u)
    (A : Format) (f : B (m + (h + 1)) → A.obj) :
    Fmt.Reciprocal A (fun i => (neighbors h D X i, f i)) := by
  intro x j hj
  by_cases hx : x ∈ Set.range (host p h)
  · obtain ⟨v, rfl⟩ := hx
    obtain ⟨u, hu, he⟩ := (H.mem hD v _).mp ⟨j, rfl⟩
    obtain ⟨i, hi⟩ := (H.mem hD u _).mpr ⟨v, cube_symm _ (near_symm hs D) _ _ hu, rfl⟩
    rw [he] at hi
    exact ⟨i, hi, fun _ hk => Neighborhood.unique hk hi hj.symm⟩
  · exact (hj (H.idle_neighbors hx j)).elim

omit H hD

def select (test : B d → Bool) : B d :=
  if test 0 then 0 else if h : ∃ i, test i = true then h.choose else 0

theorem select_spec (test : B d → Bool) (h : ∃ i, test i = true) : test (select test) = true := by
  unfold select
  split
  · assumption
  · exact h.choose_spec

def index (g : B m → B d → B m) (x y : B m) : B d :=
  select (fun i => decide (g x i = y))

include H hD in
theorem Presents.nav (x y : Site V h) (hy : y ∈ cube (near N D) x) :
    let g := neighbors h D X
    g (host p h x) (index g (host p h x) (host p h y)) = host p h y := by
  obtain ⟨i, hi⟩ := (H.mem hD x _).mpr ⟨y, hy, rfl⟩
  exact of_decide_eq_true (select_spec (fun i => decide (neighbors h D X (host p h x) i = host p h y)) ⟨i, decide_eq_true hi⟩)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group
open Coloring

abbrev Flags (d : ℕ) := Format.vec d (.pair .bit .bit)
abbrev Parcel (d a h b : ℕ) := Format.pair .bit (.pair (Flags d) (.vec a (.vec h (.addr b))))
abbrev Input (m d a h b : ℕ) := Fmt.bank m d (Parcel d a h b)
abbrev Patches (m d a h b : ℕ) := Format.vec (m + a) (Patch ((d + 1) * h) h b)

variable {m d a h b : ℕ} (X : (Input m d a h b).obj)

def hosts := Neighborhood.expand h (fun j => (X j).1)

def links (y z : B m) : Bool × Bool :=
  (decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).1 = true),
   decide (∃ j, (X y).1 j = z ∧ ((X y).2.2.1 j).2 = true))

def patches : (Patches m d a h b).obj := fun t =>
  let i := Match.rowIndex m a t
  let p := hosts X i.1
  ((X i.1).2.1, fun j k => links X (p j) (p k), fun j => (X (p j)).2.2.2 i.2)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Group

open Coloring Packing Neighborhood
open scoped Classical

variable {V : Type} {m d a h b Δ D : ℕ}

def embed (g : V ↪ B m) (a : ℕ) : V × Cell a ↪ B (m + a) :=
  (g.prodMap (cellIndex a).toEmbedding).trans (Match.rowIndex m a).symm.toEmbedding

@[simp] theorem row_embed (g : V ↪ B m) (x : V × Cell a) :
    Match.rowIndex m a (embed g a x) = (g x.1, cellIndex a x.2) :=
  (Match.rowIndex m a).apply_symm_apply _

private theorem pad_reach {q : B m → B d → B m} {x y : B m} {r t : ℕ}
    (hp : Reach q r x y) (h : r ≤ t) : Reach q t x y := by
  induction t, h using Nat.le_induction with
  | base => exact hp
  | succ _ _ ih => exact ih.tail (.inl rfl)

private theorem delay_pos (C : V → Finset V) (hΔ : 0 < Δ) (hD : 0 < D) (x y : V) :
    0 < delay C Δ D x y := by
  apply Nat.mul_pos (by decide : 0 < 32)
  apply Nat.clog_pos (by decide)
  split_ifs <;> omega

variable (X : (Input m d a h b).obj) (g : V ↪ B m)
  (E C : V → Finset V) (l : V × Cell a → Cell h → ℝ) (f : B b → ℝ)

structure Presents : Prop where
  live : ∀ i, (X i).2.1 = true ↔ i ∈ Set.range g
  closed : ∀ v j, (X (g v)).1 j ∈ Set.range g
  edge : ∀ v y, y ∈ E v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).1 = true
  core : ∀ v y, y ∈ C v ↔ ∃ j, (X (g v)).1 j = g y ∧ ((X (g v)).2.2.1 j).2 = true
  load : ∀ v i j, f ((X (g v)).2.2.2 (cellIndex a i) (cellIndex h j)) = l (v, i) j

variable {X g E C l f} (H : Presents X g E C l f)
include H

private theorem live_reach {k : ℕ} {x y : B m}
    (hw : Reach (fun i => (X i).1) k x y) (hx : x ∈ Set.range g) : y ∈ Set.range g := by
  induction k generalizing x with
  | zero => exact hw ▸ hx
  | succ k ih =>
    obtain ⟨z, hz, hw⟩ := hw
    refine ih hw ?_
    rcases hz with rfl | ⟨i, rfl⟩
    · exact hx
    · obtain ⟨v, rfl⟩ := hx
      exact H.closed v i

private theorem walk_reach (hΔ : 0 < Δ) (hD : 0 < D) {v y : V × Cell a} {k : ℕ}
    (hw : Walk (inGroup a E) (delay (inGroup a C) Δ D) v k y) :
    Reach (fun i => (X i).1) k (g v.1) (g y.1) := by
  induction hw with
  | root => rfl
  | @edge k p q _ he ih =>
    obtain ⟨j, hj, _⟩ := (H.edge _ _).mp ((mem_inGroup ..).mp he).1
    have := delay_pos (inGroup a C) hΔ hD p q
    exact pad_reach (ih.tail (.inr ⟨j, hj⟩)) (by omega)

theorem Presents.represents (hΔ : 0 < Δ) (hD : 0 < D) :
    Represents (inGroup a E) (delay (inGroup a C) Δ D) l Δ D f (patches X) (embed g a) := by
  constructor
  · intro i
    change (X (Match.rowIndex m a i).1).2.1 = true ↔ _
    rw [H.live]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨(v, (cellIndex a).symm (Match.rowIndex m a i).2), (Match.rowIndex m a).injective ?_⟩
      simp [hv]
    · rintro ⟨v, rfl⟩
      exact ⟨v.1, by rw [row_embed]⟩
  intro v
  have hs (i) : hosts X (g v.1) i ∈ Set.range g :=
    live_reach H (Neighborhood.mem.mp ⟨i, rfl⟩) ⟨v.1, rfl⟩
  choose y hy using hs
  let p i := (y i, v.2)
  have hp : p 0 = v := Prod.ext (g.injective ((hy 0).trans Neighborhood.origin)) rfl
  let q := patches X (embed g a v)
  have ha (i j) : j ∈ graph q i ↔ p j ∈ inGroup a E (p i) := by
    simp only [graph, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.edge _ _).symm
  have hc (i j) : j ∈ Group.core q i ↔ p j ∈ inGroup a C (p i) := by
    simp only [Group.core, Finset.mem_filter, Finset.mem_univ, true_and, q, patches, row_embed,
      ← hy, links, decide_eq_true_eq, mem_inGroup, p, and_true]
    exact (H.core _ _).symm
  refine ⟨p, hp, ⟨?_, ?_⟩, ?_⟩
  · intro i j hj
    refine ⟨(ha i j).mp hj, ?_⟩
    change delay (Group.core q) Δ D i j = _
    simp only [delay, hc]
    split <;> rfl
  · intro i j k hw he hk
    have hr := pad_reach (walk_reach H hΔ hD (hw.edge he)) hk.le
    rw [hp] at hr
    obtain ⟨t, ht⟩ := Neighborhood.mem.mpr hr
    have eq : p t = j :=
      Prod.ext (g.injective ((hy t).trans ht)) ((mem_inGroup ..).mp he).2.symm
    exact ⟨t, (ha i t).mpr (eq ▸ he), eq⟩
  · funext i j
    simp only [Group.load, patches, row_embed, ← hy, H.load, Function.comp_apply, p]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Group
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Child

open Coloring Install
open scoped Classical

variable {m d h D : ℕ}

theorem step_depends :
    Depends ((Neighborhood.Rows (m + (h + 1)) (d + width h D)).code ∘
      step h D ∘ (Input m d).code.symm) 2 := by
  rintro ⟨i, j, b⟩
  let p := Match.rowIndex m (h + 1) i
  let q := Match.rowIndex d (width h D) j
  let T := Input m d
  let r (x : T.pins → Bool) := T.code.symm x p.1 q.1
  let flag : T.pins := (p.1, q.1, .inl ())
  obtain ⟨k, hk⟩ := Match.append_pin m (h + 1) b
  let bit : T.pins := k.elim (fun z => (p.1, q.1, .inr z)) (fun _ => flag)
  refine ⟨{flag, bit}, Finset.card_le_two, fun x y he => ?_⟩
  have flags (v : T.pins → Bool) : (r v).1 = v flag :=
    congrFun (T.code.apply_symm_apply v) flag
  have parent (v : T.pins → Bool) (z : slots (word m)) :
      (Format.addr m).code (r v).2 z = v (p.1, q.1, .inr z) :=
    congrFun (T.code.apply_symm_apply v) (p.1, q.1, .inr z)
  have selected : (r x).1 = (r y).1 := by rw [flags, flags, he flag (by simp)]
  let out (v : T.pins → Bool) :=
    if (r v).1 then (seat h D p.2 q.2).elim i (fun z => (Match.rowIndex m (h + 1)).symm ((r v).2, z))
    else i
  change (Format.addr _).code (out x) b = (Format.addr _).code (out y) b
  unfold out
  rw [selected]
  split
  · cases seat h D p.2 q.2 with
    | none => rfl
    | some z =>
      simp only [Option.elim_some, hk]
      have hbit := he bit (by simp)
      cases k with
      | inl k => simpa only [Sum.elim_inl, parent, bit] using hbit
      | inr k => rfl
  · rfl

variable (F : Type) [Field F]

theorem cheap (m d h D : ℕ) :
    Cheap F (m + (h + 1)) (m + (h + 1) + 2 ^ nextWidth h D d)
      (Input m d) (Neighborhood.Rows (m + (h + 1)) (nextWidth h D d)) (neighbors h D) 201 := by
  let M := m + (h + 1)
  let n := d + width h D
  let t := M + 2 ^ nextWidth h D d
  have hn : 2 ^ n ≤ 100 + t := by
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n ≤ nextWidth h D d by unfold n nextWidth; omega)
    unfold t
    omega
  have hd : 2 ^ d ≤ 100 + t :=
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right d _)).trans hn
  have hM : M ≤ 100 + t := (Nat.le_add_right M _).trans (Nat.le_add_left _ _)
  have hm : 1 + m ≤ 100 + t := (show 1 + m ≤ M by unfold M; omega).trans hM
  have hm' : 2 ^ m ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hi : (Input m d).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_pair, Format.width_bit, Format.width_addr,
      pow_two]
    exact Nat.mul_le_mul hm' (Nat.mul_le_mul hd hm)
  have ho : (Neighborhood.Rows M n).width ≤ 2 ^ M * (100 + t) ^ 2 := by
    rw [Format.width_vec, Format.width_vec, Format.width_addr, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hM)
  have stepCheap : Cheap F M t (Input m d) (Neighborhood.Rows M n) (step h D) 3 := by
    refine ⟨_, step_depends.bnet F, ?_⟩
    change (Input m d).width + (Neighborhood.Rows M n).width +
      ((Input m d).width + 68 * (Neighborhood.Rows M n).width) ≤ _
    calc
      _ ≤ 100 * (2 ^ M * (100 + t) ^ 2) := by omega
      _ ≤ _ := by
        rw [mul_comm 100, pow_succ (100 + t) 2, ← mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.le_add_right 100 t)
  exact stepCheap.comp (Neighborhood.cheap F M n 3 (by decide))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Child
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
open Coloring
open scoped Classical

variable {F : Type} [Field F] {u m n k : ℕ} {L : Set (Table F)} {A B C X Z : Format}

private theorem close {f : A.obj → B.obj → F} (h : Kernel F u L A B f m) (hu : 3 ≤ u) :
    Kernel F u L (A.pair B) (.wire .unit) (fun p _ => f p.1 p.2) (m + 4 * B.width) := by
  let a := word A.width
  let b := word B.width
  obtain ⟨s, hs, hf⟩ := h a b (names A) (names B)
  obtain ⟨t, ht, hg⟩ := (Tagged.cap (F := F) b).includeWide (L := L) hu
  have hw := (((hf.par hg).pre (Rewire.assoc a b b)).post (Rewire.swap .unit b)).trace
  refine of_layout (a := .pair a b) (b := .unit) ((names A).sumCongr (names B)) (.refl _)
    ⟨s + t, Nat.add_le_add hs (by simpa [b] using ht), ?_⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hw
  exact hw

theorem contract [Fintype Z.obj]
    {f : (A.pair Z).obj → Z.obj → F}
    {g : (B.pair Z).obj → X.obj → F} {c : C.obj → Z.obj → F}
    (hu : 3 ≤ u) (hf : Kernel F u L (A.pair Z) Z f m)
    (hg : Kernel F u L (B.pair Z) X g n) (hc : Kernel F u L C Z c k) :
    Kernel F u L (((A.pair B).pair C).pair X) (.wire .unit)
      (fun p _ => ∑ z, f (p.1.1.1, z) z * g (p.1.1.2, z) p.2 * c p.1.2 z)
      (m + n + k + 64 * (A.width + B.width + C.width + X.width + Z.width)) := by
  let Y := ((A.pair B).pair C).pair X
  let P := Y.pair Z
  let Q := (((A.pair Z).pair (B.pair Z)).pair C).pair ((Z.pair X).pair Z)
  let gather (p : P.obj) : Q.obj := ((((p.1.1.1.1, p.2), (p.1.1.1.2, p.2)), p.1.1.2), ((p.2, p.1.2), p.2))
  have hp : Circuit F P Q gather (P.width + 2 * Q.width) := by
    let atBit : Q.pins → P.pins
      | .inl (.inl (.inl (.inl i))) => .inl (.inl (.inl (.inl i)))
      | .inl (.inl (.inl (.inr i))) => .inr i
      | .inl (.inl (.inr (.inl i))) => .inl (.inl (.inl (.inr i)))
      | .inl (.inl (.inr (.inr i))) => .inr i
      | .inl (.inr i) => .inl (.inl (.inr i))
      | .inr (.inl (.inl i)) => .inr i
      | .inr (.inl (.inr i)) => .inl (.inr i)
      | .inr (.inr i) => .inr i
    exact Circuit.project atBit (by rintro _ ((((i|i)|(i|i))|i)|((i|i)|i)) <;> rfl)
  have joined := ((hf.par hg).par hc).close hu
  have result := (Map.circuit hu hp).then_kernel joined
  refine (sum_hidden (C := Z) hu result).mono ?_
  simp only [P, Q, Y, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal

open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def Active (v : S.Vtx) := Nonempty (S.LocalPin r v)

abbrev Live := {v // Active S r v}

def position (v : Live S r) := v.val.1

abbrev localLive (i : B S.m) := {v : Live S r // position S r v = i}

def count (i : B S.m) := Fintype.card (localLive S r i)

def localIndex {i : B S.m} (v : localLive S r i) := (Match.rowIndex S.h S.k).symm v.val.val.2

private theorem local_inj {i : B S.m} : Function.Injective (localIndex S r (i := i)) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (Prod.ext (a.2.trans b.2.symm)
    ((Match.rowIndex _ _).symm.injective h)))

def ordinal (i : B S.m) : localLive S r i ≃ Fin (count S r i) :=
  letI : LinearOrder (localLive S r i) := LinearOrder.lift' _ (local_inj S r)
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv.symm

def serial : Live S r ≃ Σ i, Fin (count S r i) :=
  (Equiv.sigmaFiberEquiv (position S r)).symm.trans (Equiv.sigmaCongrRight (ordinal S r))

def height (t : ℕ) := S.h + S.k + (S.e + t)

structure Fits (V t : ℕ) : Prop where
  width : ∀ p, S.width r p ≤ 2 ^ t
  total : 2 ^ S.m + Fintype.card (Live S r) * 2 ^ (S.e + t) ≤ V

variable {V t : ℕ} (h : Fits S r V t)

def bank : Payload S.m V (height S t) where
  length i := count S r i * 2 ^ (S.e + t)
  total := by
    have hc : Fintype.card (Live S r) = ∑ i, count S r i := by
      rw [Fintype.card_congr (serial S r), Fintype.card_sigma]
      simp
    refine le_trans ?_ h.total
    rw [hc, Finset.sum_mul]
    have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      show max 1 (count S r i * 2 ^ (S.e + t)) ≤ 1 + count S r i * 2 ^ (S.e + t) by omega
    simpa [Finset.sum_add_distrib] using this
  longest i := by
    have he := Fintype.card_le_of_injective _ (local_inj S r (i := i))
    rw [Fintype.card_fin] at he
    unfold height
    rw [pow_add 2 (S.h + S.k) (S.e + t)]
    exact Nat.mul_le_mul_right _ he

abbrev Row (S : Scheme F) (t : ℕ) := B S.e × B t
abbrev Data (t : ℕ) := Live S r × Row S t

def index : Data S r t ≃ (bank S r h).Bit :=
  ((serial S r).prodCongr (Match.rowIndex S.e t).symm).trans
    ((Equiv.sigmaProdDistrib _ _).trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv))

def pin : S.Pin r ↪ Data S r t where
  toFun i := (⟨i.1.1, ⟨i.1.2, i.2⟩⟩, i.1.2, i.2.castLE (h.width i.1))
  inj' x y he := by
    have ha : x.1.1 = y.1.1 := congrArg (fun i => i.1.val) he
    have hb : x.1.2 = y.1.2 := congrArg (fun i => i.2.1) he
    have hc : x.2.val = y.2.val := congrArg (fun i => i.2.2.val) he
    have hd : x.1 = y.1 := Prod.ext ha hb
    exact Sigma.ext hd ((Fin.heq_ext_iff (congrArg _ hd)).mpr hc)

def place : S.Pin r ↪ (bank S r h).Bit := (pin S r h).trans (index S r h).toEmbedding

def slot : Data S r t ↪ Fmt.Port S.m V (height S t) :=
  (index S r h).toEmbedding.trans (bank S r h).wire

def wire : S.Pin r ↪ Fmt.Port S.m V (height S t) := (pin S r h).trans (slot S r h)

def store (z : S.Pin r → Bool) : (Fmt.payload S.m V (height S t)).obj :=
  (bank S r h).store (Function.extend (place S r h) z (fun _ => false))

@[simp] theorem read_store (z : S.Pin r → Bool) (i : S.Pin r) :
    store S r h z (wire S r h i) = z i := by
  change (bank S r h).store _ ((bank S r h).wire (place S r h i)) = _
  rw [Payload.read_store, (place S r h).injective.extend_apply]

theorem store_injective : Function.Injective (store S r h) := by
  intro x y he
  funext i
  simpa using congrFun he (wire S r h i)

theorem pin_range (i : Data S r t) : i ∈ Set.range (pin S r h) ↔ i.2.2.val < S.width r (i.1.val, i.2.1) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2.isLt
  · intro hp
    exact ⟨⟨(i.1.val, i.2.1), i.2.2.val, hp⟩, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Finset
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj) (t : ℕ)

def chunk (s : S.Span) : ℕ := if Active S r s.1 then 2 ^ t else 0

def chunkStart (s : S.Span) :=
  ∑ j with j < S.spanIndex s, chunk S r t (S.hostSpan (s.1.1, j))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {v : B S.m}

private abbrev Lane (S : Scheme F) (r : S.format.obj) (v : B S.m) := localLive S r v × B S.e

private def original (p : Lane S r v) := S.spanIndex (p.1.val.val, p.2)

private theorem restore (p : Lane S r v) : S.hostSpan (v, original p) = (p.1.val.val, p.2) :=
  (congrArg (fun j => S.hostSpan (j, original p)) p.1.property.symm).trans
    (S.hostSpan_spanIndex (p.1.val.val, p.2))

private def ordinalLane (S : Scheme F) (r : S.format.obj) (v : B S.m) :
    Lane S r v ≃ Fin (count S r v * 2 ^ S.e) :=
  ((ordinal S r v).prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem sum_lanes (f : B S.spanRows → ℕ) :
    (∑ j, if Active S r (S.hostSpan (v, j)).1 then f j else 0) =
      ∑ p : Lane S r v, f (original p) := by
  rw [←sum_filter]
  symm
  refine sum_bij (fun p _ => original p) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p _
    rw [mem_filter, restore]
    exact ⟨mem_univ _, p.1.val.property⟩
  · intro p _ q _ he
    have h := (restore p).symm.trans ((congrArg (fun j => S.hostSpan (v, j)) he).trans (restore q))
    exact Prod.ext (Subtype.ext (Subtype.ext (Prod.mk.inj h).1)) (Prod.mk.inj h).2
  · intro j hj
    let x := S.hostSpan (v, j)
    exact ⟨(⟨⟨x.1, (mem_filter.mp hj).2⟩, rfl⟩, x.2), mem_univ _, S.spanIndex_hostSpan v j⟩

private theorem pair_lt {n m : ℕ} (i j : Fin n) (p q : Fin m) :
    p.val + m * i.val < q.val + m * j.val ↔ i < j ∨ i = j ∧ p < q := by
  rcases lt_trichotomy i j with h|rfl|h
  · have := Nat.mul_le_mul_left m (show i.val + 1 ≤ j.val from h)
    rw [mul_add, mul_one] at this
    omega
  · simp
  · have := Nat.mul_le_mul_left m (show j.val + 1 ≤ i.val from h)
    rw [mul_add, mul_one] at this
    omega

private theorem lift_lt {I : Type} [Fintype I] {n : ℕ} (f : I → B n)
    (hf : Function.Injective f) (i j : I) :
    letI := LinearOrder.lift' f hf
    let o := (Fintype.orderIsoFinOfCardEq I rfl).symm
    o i < o j ↔ f i < f j := by
  let : LinearOrder I := LinearOrder.lift' f hf
  exact (Fintype.orderIsoFinOfCardEq I rfl).symm.lt_iff_lt

private theorem original_lt (p q : Lane S r v) :
    original p < original q ↔ ordinalLane S r v p < ordinalLane S r v q := by
  have hf : Function.Injective (localIndex S r (i := v)) := by
    intro x y h
    exact Subtype.ext (Subtype.ext (Prod.ext (x.property.trans y.property.symm)
      ((Match.rowIndex _ _).symm.injective h)))
  have h : ordinal S r v p.1 < ordinal S r v q.1 ↔ localIndex S r p.1 < localIndex S r q.1 :=
    lift_lt _ hf p.1 q.1
  change (p.2.val + 2 ^ S.e * (localIndex S r p.1).val < q.2.val + 2 ^ S.e * (localIndex S r q.1).val) ↔
    (p.2.val + 2 ^ S.e * (ordinal S r v p.1).val < q.2.val + 2 ^ S.e * (ordinal S r v q.1).val)
  simp only [pair_lt, h, hf.eq_iff, (ordinal S r v).injective.eq_iff]

variable {V t : ℕ} (h : Fits S r V t)

theorem chunks_sum (i : B S.m) :
    (∑ j, chunk S r t (S.hostSpan (i, j))) = (bank S r h).length i := by
  unfold chunk
  rw [sum_lanes]
  simp [bank, Lane, count, pow_add, mul_assoc]

private theorem chunk_start (p : Lane S r v) :
    chunkStart S r t (p.1.val.val, p.2) = (ordinalLane S r v p).val * 2 ^ t := by
  have he : p.1.val.val.1 = v := p.1.property
  simp only [chunkStart, he, sum_filter, chunk]
  have swap (i : B S.spanRows) :
      (if i < S.spanIndex (p.1.val.val, p.2) then if Active S r (S.hostSpan (v, i)).1 then 2 ^ t else 0 else 0) =
        if Active S r (S.hostSpan (v, i)).1 then if i < original p then 2 ^ t else 0 else 0 := by
    unfold original
    split_ifs <;> rfl
  simp_rw [swap]
  rw [sum_lanes]
  simp_rw [original_lt]
  rw [Equiv.sum_comp (ordinalLane S r v) (fun i => if i < ordinalLane S r v p then 2 ^ t else 0), ←sum_filter]
  rw [show (univ.filter fun i => i < ordinalLane S r v p) = Iio (ordinalLane S r v p) by ext; simp]
  simp

theorem index_val (i : Data S r t) :
    (index S r h i).2.val = chunkStart S r t (i.1.val, i.2.1) + i.2.2.val := by
  let v := position S r i.1
  let p : Lane S r v := (⟨i.1, rfl⟩, i.2.1)
  change (index S r h i).2.val = chunkStart S r t (p.1.val.val, p.2) + i.2.2.val
  rw [chunk_start]
  change i.2.2.val + 2 ^ t * i.2.1.val + 2 ^ (S.e + t) * (ordinal S r v p.1).val =
    (i.2.1.val + 2 ^ S.e * (ordinal S r v p.1).val) * 2 ^ t + i.2.2.val
  rw [pow_add]
  ring

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal

open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {V t : ℕ}
  (h : Fits S r V t)

abbrev Tape (S : Scheme F) (V t : ℕ) := (Fmt.payload S.m V (height S t)).obj

def outerZero (z : Tape S V t) := ∀ i ∉ Set.range (bank S r h).wire, z i = false

def innerZero (z : Tape S V t) :=
  ∀ i : Data S r t, S.width r (i.1.val, i.2.1) ≤ i.2.2.val → z (slot S r h i) = false

theorem padded (z : S.Pin r → Bool) :
    outerZero h (store S r h z) ∧ innerZero h (store S r h z) := by
  refine ⟨(bank S r h).padding _, fun i hi => ?_⟩
  have he : index S r h i ∉ Set.range (place S r h) := by
    rintro ⟨p, he⟩
    exact hi.not_gt ((pin_range S r h i).mp ⟨p, (index S r h).injective he⟩)
  change (bank S r h).store _ ((bank S r h).wire _) = false
  rw [Payload.read_store]
  exact Function.extend_apply' _ _ _ he

theorem unpack (z : Tape S V t) (ho : outerZero h z) (hi : innerZero h z) :
    z = store S r h (z ∘ wire S r h) := by
  apply Payload.store_unique _ _ _ _ ho
  intro j
  by_cases he : j ∈ Set.range (place S r h)
  · obtain ⟨p, rfl⟩ := he
    rw [(place S r h).injective.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ he]
    obtain ⟨i, rfl⟩ := (index S r h).surjective j
    apply hi
    apply le_of_not_gt
    intro hb
    obtain ⟨p, rfl⟩ := (pin_range S r h i).mpr hb
    exact he ⟨p, rfl⟩

variable [Field F]

def Neutral (S : Scheme F) (r : S.format.obj) :=
  ∀ v, ¬Active S r v → ∀ z, S.table r v z = 1

def localValue (z : Tape S V t) : F :=
  if innerZero h z then ∏ v : Live S r, S.table r v.val (z ∘ wire S r h ∘ S.port r v.val) else 0

theorem localValue_store (hn : Neutral S r) (z : S.Pin r → Bool) :
    localValue h (store S r h z) = ∏ v, S.table r v (z ∘ S.port r v) := by
  rw [localValue, ite_eq_left (padded h z).2]
  have he (v : Live S r) : store S r h z ∘ wire S r h ∘ S.port r v.val = z ∘ S.port r v.val :=
    funext (fun i => read_store _ _ _ _ _)
  simp_rw [he]
  rw [← Finset.prod_subtype (Finset.univ.filter (Active S r)) Finset.mem_filter_univ
    (fun v => S.table r v (z ∘ S.port r v))]
  exact Finset.prod_subset (Finset.subset_univ _) fun i _ hi =>
    hn i (fun ha => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha⟩)) _

theorem contract (hn : Neutral S r) (x : S.exposed r → Bool)
    (check : Tape S V t → F) (hmask : ∀ z, check z ≠ 0 → outerZero h z)
    (he : ∀ z, check (store S r h z) = if S.Agrees r x z then 1 else 0) :
    ∑ z, check z * localValue h z = S.eval r x := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (store S r h)))]
  · rw [Finset.sum_image (store_injective S r h).injOn]
    unfold Scheme.eval
    simp only [he, localValue_store h hn, ite_mul, one_mul, zero_mul]
  · intro z _ hout
    by_cases h₀ : check z = 0
    · simp only [h₀, zero_mul]
    by_cases hi : innerZero h z
    · exact (hout (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (unpack h z (hmask z h₀) hi).symm⟩)).elim
    · simp only [localValue, hi, ite_false, mul_zero]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Dictionary

open Coloring Transcript
open scoped Classical
variable {F : Type} (S : Scheme F) (V t : ℕ)

abbrev Seat := Σ s : Slot (2 ^ S.m) V (height S t), Fin (capacity s / 2 ^ (S.e + t))
abbrev header := Format.pair .bit (.pair (.addr S.ℓ) (.addr S.k))
abbrev headers := Fmt.pi (fun _ : Seat S V t => header S)

def port (a : Seat S V t) (i : Row S t) : Fmt.Port S.m V (height S t) :=
  ⟨a.1, (finProdFinEquiv (a.2, (Match.rowIndex S.e t).symm i)).castLE (Nat.div_mul_le_self _ _)⟩

theorem footprint : Fintype.card (Seat S V t) * 2 ^ (S.e + t) ≤
    (Fmt.payload S.m V (height S t)).width := by
  simp only [Seat, Format.width, Fmt.payload, Fmt.Port, Fintype.card_sigma, Fintype.card_fin, Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => Nat.div_mul_le_self _ _

def pad : (header S).obj := (false, 0, 0)

def name (r : S.format.obj) (v : Live S r) : (header S).obj :=
  (true, (r v.val.1).2 v.val.2.1, v.val.2.2)

variable {S V t} {r : S.format.obj} (h : Fits S r V t)

def seat : Live S r ↪ Seat S V t :=
  (serial S r).toEmbedding.trans (Function.Embedding.sigmaMap
    ⟨(bank S r h).seat.write, (bank S r h).seat.injective⟩
    (fun i => Fin.castLEEmb ((Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
      ((bank S r h).fits i))))

theorem seat_port (v : Live S r) (i : Row S t) :
    port S V t (seat h v) i = slot S r h (v, i) := rfl

def encode : (headers S V t).obj :=
  Function.extend (seat h) (name S r) (fun _ => pad S)

@[simp] theorem encode_seat (v : Live S r) : encode h (seat h v) = name S r v :=
  (seat h).injective.extend_apply _ _ _

theorem encode_pad (a : Seat S V t) (ha : a ∉ Set.range (seat h)) :
    encode h a = pad S := Function.extend_apply' _ _ _ ha

variable [Field F] (S V t)

def entry (q : (header S).obj) (x : Row S t → Bool) : F :=
  let p := S.decode q.2.1
  let j := q.2.2
  if q.1 then
    if ∀ i : Row S t, p.width j i.1 ≤ i.2.val → x i = false then
      p.value j (fun s i => x (s, Fin.ofNat _ i.val))
    else 0
  else 1

def weight (q : (headers S V t).obj) (z : Tape S V t) : F :=
  ∏ a, entry S t (q a) (z ∘ port S V t a)

variable {S V t}

private theorem entry_seat (z : Tape S V t) (v : Live S r) :
    entry S t (name S r v) (z ∘ port S V t (seat h v)) =
      if ∀ i : Row S t, S.width r (v.val, i.1) ≤ i.2.val → z (slot S r h (v, i)) = false then
        S.table r v.val (z ∘ wire S r h ∘ S.port r v.val) else 0 := by
  unfold entry name
  simp only [ite_true, Function.comp_apply, seat_port]
  congr 1
  apply congrArg ((S.pattern r v.val).value v.val.2.2)
  funext s i
  have he : Fin.ofNat (2 ^ t) i.val = i.castLE (h.width (v.val, s)) :=
    Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (h.width (v.val, s))))
  rw [he]
  rfl

theorem weight_encode (z : Tape S V t) : weight S V t (encode h) z = localValue h z := by
  unfold weight
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image (seat h)))]
  · rw [Finset.prod_image (seat h).injective.injOn]
    simp_rw [encode_seat, entry_seat]
    unfold localValue
    by_cases hi : innerZero h z
    · rw [ite_eq_left hi]
      exact Finset.prod_congr rfl fun v _ => ite_eq_left (fun i => hi (v, i))
    · rw [ite_eq_right hi]
      obtain ⟨⟨v, i⟩, hv⟩ := not_forall.mp hi
      exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right (fun hh => hv (hh i)))
  · intro a _ ha
    have he : a ∉ Set.range (seat h) := by simpa using ha
    rw [encode_pad h a he]
    rfl

variable (S V t)

abbrev record := Format.pair (header S) ⟨Row S t → Bool, Row S t, Equiv.refl _⟩
def arity := (header S).width + 2 ^ (S.e + t)
def price := 40 * ((headers S V t).width + (Fmt.payload S.m V (height S t)).width)

omit [Field F] in
theorem width_record : (record S t).width = arity S t := by
  rw [Format.width_pair]
  simp [arity, Format.width, Row, pow_add]

private def look (z : (record S t).pins → Bool) : F :=
  let x := (record S t).code.symm z
  entry S t x.1 x.2

def label : Table F :=
  let A := record S t
  ⟨word A.width, .unit, fun x _ => look S t (bits (word A.width) x ∘ names A)⟩

variable {S V t} {u : ℕ} {L : Set (Table F)}

private theorem one (ha : arity S t ≤ u) (hl : label S t ∈ L) :
    WideWeight F u L (look S t) (1 + arity S t) := by
  let A := record S t
  let a := word A.width
  let f := fun (x : Val a) (_ : Val .unit) => look S t (bits a x ∘ names A)
  have he : wd a = arity S t := (wd_word _).trans (width_record S t)
  have hw : Wide F u L a .unit f (1 + wd a) :=
    Wide.table _ _ _ (he.le.trans ha) (.inr hl)
  intro b j
  refine ⟨1 + wd a, by rw [he], ?_⟩
  simpa [f, Function.comp_def] using hw.pre (rewire_reindex ((names A).symm.trans j))

theorem realize (hu : 3 ≤ u) (ha : arity S t ≤ u) (hl : label S t ∈ L) :
    Kernel F u L (headers S V t) (Fmt.payload S.m V (height S t))
      (weight S V t) (price S V t) := by
  let A := headers S V t
  let D := Fmt.payload S.m V (height S t)
  let k := fun _ : Seat S V t => look S t
  let read (i : Seat S V t) : (record S t).pins → (A.pins ⊕ D.pins) ⊕ Empty
    | .inl p => .inl (.inl ⟨i, p⟩)
    | .inr p => .inl (.inr (port S V t i p))
  have hw := Kernel.factors (A := A) (B := D) k read (fun _ => 1 + arity S t) hu
    (fun _ => one ha hl)
  have he (q : A.obj) (z : D.obj) :
      weightedSum k read (Sum.elim (A.code q) (D.code z)) = weight S V t q z := by
    unfold weightedSum weight
    rw [Fintype.sum_unique]
    apply Finset.prod_congr rfl
    intro i _
    change entry S t ((header S).code.symm ((header S).code (q i))) _ = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [he] at hw
  apply hw.mono
  have hb := footprint S V t
  have hc := (Nat.le_mul_of_pos_right (Fintype.card (Seat S V t)) (Nat.two_pow_pos (S.e + t))).trans hb
  simp only [price, A, D, arity, headers, Fmt.width_pi, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, Fintype.card_empty, mul_add, mul_one]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Dictionary
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header

open Coloring Dictionary
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

abbrev n := S.h + S.k
abbrev key := Format.pair (.addr S.ℓ) (.addr S.k)
abbrev line := Format.vec (n S) (header S)
abbrev wordSize (t : ℕ) := S.e + t + 1 + n S

def labels (i : B S.m) (j : B (n S)) : (key S).obj :=
  ((r i).2 (Match.rowIndex S.h S.k j).1, (Match.rowIndex S.h S.k j).2)

def select (x : (key S).obj) : (header S).obj :=
  if Nonempty (Σ s, Fin ((S.decode x.1).width x.2 s)) then (true, x) else pad S

def row (i : B S.m) : (line S).obj := select S ∘ labels S r i

def flag (b : Bool) : B 1 := if b then 0 else 1

def keys (x : (line S).obj) := fun j => flag (x j).1

def pack (x : (line S).obj) := x ∘ Coloring.order (keys S x)

def amount (t : ℕ) (b : Bool) : B (S.e + t + 1) :=
  if b then ⟨2 ^ (S.e + t), Nat.pow_lt_pow_right (by decide) (by omega)⟩ else 0

def length (t : ℕ) (x : (line S).obj) := total (n S) (S.e + t + 1) (fun j => amount S t (x j).1)

variable {S r} {i : B S.m}

private theorem local_inj : Function.Injective (localIndex S r (i := i)) := by
  intro a b h
  exact Subtype.ext (Subtype.ext (Prod.ext (a.2.trans b.2.symm)
    ((Match.rowIndex _ _).symm.injective h)))

private theorem row_live (v : localLive S r i) :
    row S r i (localIndex S r v) = name S r v.val := by
  rcases v with ⟨⟨⟨a, b⟩, hv⟩, rfl⟩
  simp only [row, Function.comp_apply, labels, localIndex, Equiv.apply_symm_apply]
  exact ite_eq_left hv

private theorem row_other (j : B (n S)) (hj : j ∉ Set.range (localIndex S r (i:=i))) :
    row S r i j = pad S := by
  apply ite_eq_right
  intro hv
  exact hj ⟨⟨⟨(i, Match.rowIndex S.h S.k j), hv⟩, rfl⟩, (Match.rowIndex _ _).symm_apply_apply j⟩

private theorem marked (j : B (n S)) :
    keys S (row S r i) j = 0 ↔ j ∈ Set.range (localIndex S r (i:=i)) := by
  by_cases hj : j ∈ Set.range (localIndex S r (i:=i))
  · obtain ⟨v, rfl⟩ := hj
    simp [keys, row_live, name, flag]
  · simp [keys, row_other j hj, pad, flag, hj]

theorem length_row (t : ℕ) (i : B S.m) :
    (length S t (row S r i)).val = count S r i * 2 ^ (S.e + t) := by
  change ∑ j, (amount S t (row S r i j).1).val = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (localIndex S r (i:=i))))]
  · rw [Finset.sum_image local_inj.injOn]
    simp [row_live, name, amount, count]
  · intro j _ hj
    have ho : j ∉ Set.range (localIndex S r (i:=i)) := by simpa using hj
    rw [row_other j ho]
    rfl

private theorem rank_index {I : Type} [Fintype I] {m : ℕ} (f : B m → B 1)
    (index : I → B m) (hindex : Function.Injective index)
    (h : ∀ u, f (index u) = 0) (hc : Control.histogram f 0 none = Fintype.card I) (v : I) :
    letI := LinearOrder.lift' index hindex
    ((Coloring.order f).symm (index v)).val = ((Fintype.orderIsoFinOfCardEq I rfl).symm v).val := by
  let a := f ∘ Coloring.order f
  let j := (Coloring.order f).symm (index v)
  have hj : a j = 0 := by simp [a, j, h]
  have hz : a 0 = a j := le_antisymm (order_mono f (Fin.zero_le _)) (by rw [hj]; exact Fin.zero_le _)
  have hl : leader a j = 0 :=
    le_antisymm ((leader_spec a (order_mono f) j).2 0 hz) (Fin.zero_le _)
  let g (u : I) : Fin (Fintype.card I) := ⟨Control.rank f (index u), by
    simpa only [h, hc] using Control.rank_lt f (index u)⟩
  let _ : LinearOrder I := LinearOrder.lift' _ hindex
  let e := Fintype.orderIsoFinOfCardEq (I) rfl
  have hm : StrictMono (g ∘ e) := fun x y hxy =>
    Control.rank_mono f ((h _).trans (h _).symm) (e.strictMono hxy)
  have he := congrFun hm.eq_id (e.symm v)
  simp only [Function.comp_apply, OrderIso.apply_symm_apply, id_eq] at he
  change j.val = (e.symm v).val
  rw [← he]
  change _ = Control.rank f (index v)
  rw [← groupRank_val]
  change _ = (j - leader a j).val
  rw [hl, sub_zero]

private theorem rank_live (v : localLive S r i) :
    ((Coloring.order (keys S (row S r i))).symm (localIndex S r v)).val =
      (ordinal S r i v).val := by
  let f := keys S (row S r i)
  have h (u : localLive S r i) : f (localIndex S r u) = 0 := (marked _).mpr ⟨u, rfl⟩
  have hc : Control.histogram f 0 none = count S r i := by
    rw [Control.histogram_none]
    have he : Finset.univ.filter (fun j => f j = 0) = Finset.univ.image (localIndex S r (i:=i)) := by
      ext j
      simpa only [Finset.mem_filter_univ, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
        using (marked (S:=S) (r:=r) (i:=i) j)
    rw [he, Finset.card_image_of_injective _ local_inj]
    rfl
  exact rank_index f (localIndex S r) local_inj h hc v

theorem pack_live (v : localLive S r i) (j : B (n S)) (hj : j.val = (ordinal S r i v).val) :
    pack S (row S r i) j = name S r v.val := by
  have he := Fin.ext (hj.trans (rank_live v).symm)
  rw [pack, Function.comp_apply, he, Equiv.apply_symm_apply, row_live]

theorem pack_other (j : B (n S)) (hj : ∀ v : localLive S r i, j.val ≠ (ordinal S r i v).val) :
    pack S (row S r i) j = pad S := by
  apply row_other
  rintro ⟨v, hv⟩
  apply hj v
  rw [← rank_live v, hv, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
open Coloring Transcript Dictionary
open scoped Classical
variable {F : Type} (S : Scheme F) (V t : ℕ)

abbrev source := Redistribute.input S.m (wordSize S t) (line S)
abbrev dest := Redistribute.output S.m V (height S t) (line S)

def paired (r : S.format.obj) : (source S t).obj :=
  (fun i => length S t (row S r i), fun i => pack S (row S r i))

private theorem limit (a : Slot (2 ^ S.m) V (height S t)) :
    capacity a / 2 ^ (S.e + t) ≤ 2 ^ (n S) := by
  have he : capacity a ≤ 2 ^ (n S) * 2 ^ (S.e + t) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ a.1.isLt)
  exact Nat.div_le_of_le_mul (by simpa only [mul_comm] using he)

def pick (a : Seat S V t) : B (n S) := a.2.castLE (limit S V t a.1)

def cut (z : (dest S V t).obj) (a : Seat S V t) := z a.1 (pick S V t a)

def eval (r : S.format.obj) : (headers S V t).obj :=
  cut S V t (Redistribute.eval (line S) (fun _ => pad S) (paired S t r))

theorem width_dest : (dest S V t).width ≤ (height S t + 1) * (2 ^ S.m * (line S).width) := by
  simp only [dest, Redistribute.output, Fmt.width_pi, Finset.sum_const, Finset.card_univ,
    Nat.nsmul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ (Transcript.card_slots _ _ _)

theorem width_headers : (headers S V t).width ≤ (dest S V t).width := by
  simp only [headers, dest, Redistribute.output, Fmt.width_pi, line, Format.width_vec]
  rw [Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro a _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ (limit S V t a)

variable {S V t} {r : S.format.obj} (h : Fits S r V t)

theorem correct : eval S V t r = encode h := by
  unfold eval
  rw [Redistribute.correct (bank S r h) _ _ _ (length_row t)]
  funext a
  simp only [cut]
  by_cases he : a ∈ Set.range (seat h)
  · obtain ⟨v, rfl⟩ := he
    have hs : (bank S r h).seat.read (seat h v).1 = some (position S r v) :=
      ((bank S r h).seat.valid _ _).mpr rfl
    rw [hs, encode_seat]
    exact pack_live (⟨v, rfl⟩ : localLive S r (position S r v)) _ rfl
  · rw [encode_pad h a he]
    cases hs : (bank S r h).seat.read a.1 with
    | none => rfl
    | some i =>
      refine pack_other (S:=S) (r:=r) (i:=i) (pick S V t a) ?_
      rintro ⟨v, rfl⟩ hv
      apply he
      have hf : (seat h v).1 = a.1 := (((bank S r h).seat.valid _ _).mp hs).symm
      exact ⟨v, Sigma.ext hf ((Fin.heq_ext_iff (congrArg (fun s => capacity s / 2 ^ (S.e + t)) hf)).mpr hv.symm)⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Header
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing
open scoped Classical

variable (h a : ℕ) (ha : a ≤ h)

def merge (b : B a) (z : B (h - a)) : Cell h :=
  (splitCell a ha).symm ((cellIndex _).symm b, (cellIndex _).symm z)

def original (i : B h) (b : B a) (z : B (h - a)) :=
  (menu h i).symm (merge h a ha b z)

variable (A : Format) (m : ℕ)

abbrev Data := Format.vec m (.vec h A)
abbrev Groups := Format.vec m (.vec a (.vec (h - a) A))

def regroup (x : (Format.pair (.addr h) (Data h A m)).obj) : (Groups h a A m).obj :=
  fun j b z => x.2 j (cellIndex h (original h a ha x.1 b z))

private def perm (i : B h) (z : B h) :=
  cellIndex h ((menu h i).symm ((cellIndex h).symm z))

private def permCost := h + Install.localCost h * (2 ^ h * h)

variable {F : Type} [Field F]

private theorem perm_net : Circuit F (.addr h) (Coloring.Perm h) (perm h) (permCost h) := by
  let A := Format.addr h
  let D := Coloring.Perm h
  have he : Install.Depends (D.code ∘ perm h ∘ A.code.symm) h :=
    fun i => ⟨Finset.univ, by simp [A], fun x y e => by
      rw [funext (fun j => e j (Finset.mem_univ _))]⟩
  have hc : Circuit F A D (perm h) (A.width + Install.localCost h * D.width) := he.bnet F
  simpa only [A, D, Coloring.Perm, permCost, Format.width_addr, Format.width_vec] using hc

private abbrev LocalRow := Format.pair (.vec h A) (Coloring.Perm h)

def applyCost :=
  let w := (Data h A m).width
  permCost h + w + (Coloring.Perm h).width + w + 2 * (Format.vec m (LocalRow h A)).width +
    2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) + 3 * w

theorem apply_mixer :
    Circuit F (.pair (.addr h) (Data h A m)) (Groups h a A m)
      (regroup h a ha A m) (applyCost h A m) := by
  let C := Format.pair (Coloring.Perm h) (Data h A m)
  let D := Format.vec m (LocalRow h A)
  have broadcast : Circuit F C D (fun x j => (x.2 j, x.1)) (C.width + 2 * D.width) :=
    Circuit.project (fun p => p.2.elim (fun q => .inr (p.1, q)) .inl)
      (by rintro x ⟨i, q|q⟩ <;> rfl)
  have copy : Circuit F (Data h A m) (Groups h a A m)
      (fun x j b z => x j (cellIndex h (merge h a ha b z)))
      ((Data h A m).width + 2 * (Groups h a A m).width) :=
    Circuit.project (fun p => (p.1, cellIndex h (merge h a ha p.2.1 p.2.2.1), p.2.2.2))
      (fun _ _ => rfl)
  obtain ⟨s, hs, hb⟩ := Cheap.lookup F h (h + A.width) A (by omega) (by omega)
  have row := Circuit.map (A := LocalRow h A) (D := .vec h A) _ (fun _ : B m => hs)
  have start := (perm_net (F := F) h).par (Circuit.id F (Data h A m))
  have all := ((start.comp broadcast).comp row).comp copy
  have he : (Groups h a A m).width = (Data h A m).width := by
    simp only [Groups, Data, Format.width_vec]
    rw [← mul_assoc (2 ^ a), ← pow_add, Nat.add_sub_of_le ha]
  have limit : 2 ^ m * s ≤ 2 ^ m * (2 ^ h * (100 + (h + A.width)) ^ 8) := Nat.mul_le_mul_left _ (by omega)
  rw [show C.width = (Coloring.Perm h).width + (Data h A m).width from Format.width_pair _ _,
    he] at all
  convert all.mono (n := applyCost h A m) (by dsimp only [applyCost, D]; omega) using 1
  funext x j b z
  simp only [regroup, original, Function.comp_apply, perm, Prod.map_fst, Prod.map_snd,
    Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Mixer

variable {a : Wire}

private def slot : (h : ℕ) → Cell h → slots a → slots (tree h a)
  | 0, _, i => i
  | h + 1, z, i =>
    if z 0 = 0 then .inl (slot h (Fin.tail z) i) else .inr (slot h (Fin.tail z) i)

private theorem read_bit (h : ℕ) (z : Cell h) (x : Val (tree h a)) (i : slots a) :
    bits a (Mixer.read h x z) i = bits (tree h a) x (slot h z i) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [Mixer.read, slot]
    split_ifs
    · exact ih _ x.1
    · exact ih _ x.2

private def coords (a : Wire) (h : ℕ) : Cell h × slots a ≃ slots (tree h a) :=
  Equiv.ofBijective (Function.uncurry (slot h)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_, by simp [Fintype.card_prod, wd_tree]⟩
    intro p q eq
    let r z := (bits a).symm (fun j => decide (p = (z, j)))
    have test := congrArg (bits (tree h a) (write h r)) eq
    change bits (tree h a) _ (slot h p.1 p.2) = bits (tree h a) _ (slot h q.1 q.2) at test
    simpa only [← read_bit, read_write, r, Equiv.apply_symm_apply, Prod.mk.eta, decide_true,
      eq_comm (a := true), decide_eq_true_eq] using test)

private def layout (a : Wire) (h : ℕ) : (Format.vec h (.wire a)).pins ≃ slots (tree h a) :=
  ((cellIndex h).symm.prodCongr (.refl _)).trans (coords a h)

private theorem layout_read (h : ℕ) (x : Val (tree h a)) :
    Assembly.view _ (layout a h) x = Mixer.read h x ∘ (cellIndex h).symm := by
  apply (Format.vec h (.wire a)).code.injective
  rw [view_apply, Equiv.apply_symm_apply]
  funext ⟨i, j⟩
  exact (read_bit _ _ _ _).symm

def packed (h : ℕ) (f : Val (tree h a) → Val (tree h a)) (x : B h → Val a) :=
  Mixer.read h (f (write h (x ∘ cellIndex h))) ∘ (cellIndex h).symm

theorem packed_map {F : Type} [Field F] {u m h : ℕ} {L : Set (Table F)}
    {f : Val (tree h a) → Val (tree h a)}
    (hf : DWide F u L (tree h a) (tree h a) f m) :
    Map F u L (.vec h (.wire a)) (.vec h (.wire a)) (packed h f) m := by
  apply Map.of_layout (layout a h) (layout a h) hf
  intro x
  have he : write h (Assembly.view _ (layout a h) x ∘ cellIndex h) = x := by
    apply (Assembly.view _ (layout a h)).injective
    rw [layout_read, read_write]
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  exact (layout_read h _).trans (by unfold packed; rw [he])

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Mixer Finset
open scoped Classical

def graph (F : Type) [Field F] (A B : Format) (f : A.obj → B.obj) : Table F :=
  lookup F A B (fun x y => if f x = y then 1 else 0)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem gate {A B : Format} {f : A.obj → B.obj} (hu : A.width + B.width ≤ u)
    (h : graph F A B f ∈ L) : Map F u L A B f (1 + A.width + B.width) :=
  Kernel.lookup hu h

def precision (h d : ℕ) := 2 * (h + d) + 1

def start (d n : ℕ) (q : B d) : Val (word n) := (wordCode n).symm (q.val : ZMod (2 ^ n))

def finish (h n : ℕ) (x : Val (word n)) : B n :=
  ⟨(wordCode n x).val / 2 ^ h, (Nat.div_le_self _ _).trans_lt (ZMod.val_lt _)⟩

def correlate (h d : ℕ) (x : B h → B d) : B h → B (precision h d) :=
  let n := precision h d
  finish h n ∘ packed h (correlation (wordCode n) h) (start d n ∘ x)

theorem correlate_eq (h d : ℕ) (x : B h → B d) (z : Cell h) :
    (correlate h d x (cellIndex h z)).val =
      ∑ i, (x (cellIndex h i)).val * (x (cellIndex h (i + z))).val := by
  let f := fun i => (x (cellIndex h i)).val
  have hb := exact_correlation h d f (fun i => (x _).isLt.le) z
  unfold correlate finish packed
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  change (Mixer.view (wordCode (2 * (h + d) + 1)) h (correlation (wordCode (2 * (h + d) + 1)) h (encode h (2 * (h + d) + 1) f)) z).val / 2 ^ h = _
  rw [hb]
  exact Nat.mul_div_cancel_left _ (by positivity)

def corrKeys (F : Type) [Field F] (h d : ℕ) : Finset (Table F) :=
  let n := precision h d
  insert (graph F (.addr d) (.wire (word n)) (start d n)) <|
    insert (graph F (.wire (word n)) (.addr n) (finish h n)) (dictionary (wordCode n) F)

theorem size_keys (h d : ℕ) : (corrKeys F h d).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (dictionary_size _) 1)) 1)

def corrCost (h d : ℕ) :=
  let n := precision h d
  2 ^ h * ((1 + d + n) + (2 * h + 3) * (1 + 4 * n) + (1 + n + n))

theorem corr_map (h d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (corrKeys F h d : Set _) ⊆ L) :
    Map F u L (.vec h (.addr d)) (.vec h (.addr (precision h d))) (correlate h d) (corrCost h d) := by
  let n := precision h d
  change 4 * n ≤ u at hu
  have hn : 1 ≤ n ∧ d ≤ n := by unfold n precision; omega
  have hw : (Format.wire (word n)).width = n := by simp [Format.width]
  have lead : Map F u L (.addr d) (.wire (word n)) (start d n) (1 + d + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr, hw]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr, hw]
  have last : Map F u L (.wire (word n)) (.addr n) (finish h n) (1 + n + n) := by
    apply Kernel.mono (gate (by rw [Format.width_addr]; omega)
      (hl (by simp [corrKeys, n])))
    rw [Format.width_addr]
  have net := correlation_net (wordCode n) h (F := F) (u := u) (by omega) (by rwa [wd_word])
  have hh : (dictionary (wordCode n) F : Set _) ⊆ L :=
    fun k hk => hl (mem_insert_of_mem (mem_insert_of_mem hk))
  have mid := Kernel.widen (packed_map net) le_rfl hh
  rw [wd_word] at mid
  have before := Map.vec (t := h) _ (fun _ => lead)
  have after := Map.vec (t := h) _ (fun _ => last)
  exact ((before.comp mid).comp after).mono (by unfold corrCost; exact le_of_eq (by ring))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Finset
open scoped Classical

abbrev Num (h d : ℕ) := Format.vec h (.addr d)
abbrev Input (h k d : ℕ) := Format.pair (Num h d) (Num k d)
abbrev Both (n d : ℕ) := Format.pair (.addr n) (.addr d)
abbrev wordLength (h d : ℕ) := precision h d + d

def times (n d : ℕ) (v : (Both n d).obj) : B (n + d) :=
  ⟨v.1.val * v.2.val, by rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_lt v.1.isLt v.2.isLt⟩

def pairs (h k n d : ℕ) (v : ((Num h n).pair (Num k d)).obj)
    (i : B (k + h)) : (Both n d).obj :=
  (v.1 (Match.rowIndex k h i).2, v.2 (Match.rowIndex k h i).1)

def products (h k d : ℕ) (x : (Input h k d).obj) (i : B (k + h)) :=
  times (precision h d) d (pairs h k _ _ (correlate h d x.1, x.2) i)

variable {F : Type} [Field F] {L : Set (Table F)} {u : ℕ}

def keys (F : Type) [Field F] (h d : ℕ) :=
  insert (graph F (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)) (corrKeys F h d)

theorem card_keys (h d : ℕ) : (keys F h d).card ≤ 5 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (size_keys h d) 1)

theorem arity_keys {h d : ℕ} {t : Table F} (ht : t ∈ keys F h d) :
    wd t.1 + wd t.2.1 ≤ 4 * precision h d := by
  have hw : (Format.wire (word (precision h d))).width = precision h d := by
    exact (card_slots _).trans (wd_word _)
  simp only [keys, corrKeys, mem_insert] at ht
  rcases ht with rfl | rfl | rfl | hd
  · simp only [graph, lookup, wd_word, Both, Format.width_pair, Format.width_addr, wordLength]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, Format.width_addr, hw]
    unfold precision
    omega
  · simp only [graph, lookup, wd_word, hw]
    unfold precision
    omega
  · simpa only [wd_word] using Mixer.dictionary_arity _ hd

def pairCost (h k n d : ℕ) := 2 ^ h * n + 2 ^ k * d + 2 * (2 ^ (k + h) * (n + d))

private theorem pairs_net (h k n d : ℕ) :
    Circuit F ((Num h n).pair (Num k d)) (.vec (k + h) (Both n d)) (pairs h k n d)
      (pairCost h k n d) := by
  let A := (Num h n).pair (Num k d)
  let C := Format.vec (k + h) (Both n d)
  have hp : Circuit F A C (pairs h k n d) (A.width + 2 * C.width) :=
    Circuit.project (fun p => Sum.elim
      (fun j => .inl ((Match.rowIndex k h p.1).2, j))
      (fun j => .inr ((Match.rowIndex k h p.1).1, j)) p.2) (by rintro x ⟨i, j|j⟩ <;> rfl)
  simpa only [A, C, pairCost, Num, Both, Format.width_vec, Format.width_pair, Format.width_addr] using hp

def rowCost (h k d : ℕ) := corrCost h d + 4 * (2 ^ k * d) + 4 * pairCost h k (precision h d) d +
  2 ^ (k + h) * (1 + wordLength h d + wordLength h d)

theorem products_map (h k d : ℕ) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Input h k d) (Num (k + h) (wordLength h d)) (products h k d) (rowCost h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have ht : Map F u L (Both (precision h d) d) (.addr (wordLength h d)) (times _ _)
      (1 + wordLength h d + wordLength h d) := by
    apply Kernel.mono (gate ?_ (hl (mem_insert_self _ _)))
    · simp [Both]
    · simp only [Both, Format.width_pair, Format.width_addr, wordLength]
      unfold precision at *
      omega
  have hp := Map.circuit (L := L) h₃ (pairs_net (F := F) h k (precision h d) d)
  have hi := Map.circuit (L := L) h₃ (Circuit.id F (Num k d))
  have hc := corr_map h d hu (fun _ hi => hl (mem_insert_of_mem hi))
  have mult := Map.vec (t := k + h) _ (fun _ => ht)
  refine (((hc.par hi).comp hp).comp mult).mono ?_
  simp only [rowCost, Num, Format.width_vec, Format.width_addr, le_refl]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m k d z : ℕ} (F : Type) [Field F]

abbrev Matrix (m k d : ℕ) := Format.vec m (Num k d)

def collect (x : B m → B k → B d) (i : B k) := total m d (fun j => x j i)

def collectCost (m k d : ℕ) := 2 ^ k * 2 ^ m * (3 * d + (100 + d) ^ 5)

theorem collect_net (m k d : ℕ) :
    Circuit F (Matrix m k d) (Num k (d + m)) collect (collectCost m k d) := by
  let A := Matrix m k d
  let D := Matrix k m d
  have hp : Circuit F A D (fun x i j => x j i) (A.width + 2 * D.width) :=
    Circuit.project (fun t => (t.2.1, t.1, t.2.2)) (fun _ _ => rfl)
  obtain ⟨c, hc, hh⟩ := cheap_total F m d
  have hs := Circuit.map (A := Num m d) (D := .addr (d + m)) (fun _ : B k => total m d)
    (fun _ => hc)
  refine (hp.comp hs).mono ?_
  have ho : c ≤ 2 ^ m * (100 + d) ^ 5 := by omega
  simp only [A, D, Matrix, Num, Format.width_vec, Format.width_addr, collectCost]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ ho) _).trans_eq (by ring)

variable (p : B z → B k → Prop)

def mask (x : B k → B d) (i : B z) (j : B k) : B d := if p i j then x j else 0

def maskCost (k z d : ℕ) := 2 ^ k * d + Install.localCost 1 * (2 ^ z * (2 ^ k * d))

private theorem mask_net (d : ℕ) :
    Circuit F (Num k d) (Matrix z k d) (mask p) (maskCost k z d) := by
  let A := Num k d
  let D := Matrix z k d
  have hm : Install.Depends (D.code ∘ mask p ∘ A.code.symm) 1 := by
    rintro ⟨i, j, t⟩
    refine ⟨{(j, t)}, by simp, fun x y he => ?_⟩
    change (Format.addr d).code (mask p (A.code.symm x) i j) t =
      (Format.addr d).code (mask p (A.code.symm y) i j) t
    unfold mask
    split_ifs
    · change A.code (A.code.symm x) (j, t) = A.code (A.code.symm y) (j, t)
      simpa using he (j, t) (mem_singleton_self _)
    · rfl
  have h : Circuit F A D (mask p) (A.width + Install.localCost 1 * D.width) := hm.bnet F
  simpa only [A, D, Num, Matrix, Format.width_vec, Format.width_addr, maskCost] using h

def minimize (x : B m → B k → B d) := elect ⊥ (mask p (collect x))

def test (x : B m → B k → B d) (i : B z) :=
  ∑ j, if p i j then ∑ v, (x v j).val else 0

theorem minimize_spec (x : B m → B k → B d) (i : B z) :
    test p x (minimize p x) ≤ test p x i := by
  have he q j : (mask p (collect x) q j).val = if p q j then ∑ v, (x v j).val else 0 := by
    unfold mask
    split_ifs <;> rfl
  have hp q : (∑ j, (mask p (collect x) q j).val) = test p x q := sum_congr rfl (fun j _ => he q j)
  rw [← hp, ← hp]
  exact elect_min (mask p (collect x)) i

def testCost (m k d z : ℕ) := collectCost m k d + maskCost k z (d + m) +
  2 ^ z * (2 ^ k * (100 + (d + m)) ^ 5 + (100 + (z + (d + m + k))) ^ 42)

theorem minimize_net (m d : ℕ) :
    Circuit F (Matrix m k d) (.addr z) (minimize p) (testCost m k d z) :=
  ((collect_net F m k d).comp (mask_net F p _)).comp (election F k z (d + m) ⊥)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ}

def location (hk : h < 2 ^ k) : Fin (h + 1) × Cell h ↪ B (k + h) :=
  ((Fin.castLEEmb hk).prodMap (cellIndex h).toEmbedding).trans (Match.rowIndex k h).symm.toEmbedding

def keep (hk : h < 2 ^ k) (i : B h) (u : B (k + h)) : Prop :=
  ∃ z, location hk z = u ∧ ancestor z.1.is_le (menu h i z.2) = 0

abbrev Rows (m h k d : ℕ) := Format.vec m (Input h k d)

def choose (hk : h < 2 ^ k) (x : (Rows m h k d).obj) :=
  minimize (keep hk) (fun j => products h k d (x j))

def coefficients (hk : h < 2 ^ k) (x : (Rows m h k d).obj) : Mixer.Coeff h :=
  fun i z => ∑ j, ((products h k d (x j) (location hk (i, z))).val : ℝ)

theorem product_eq (hk : h < 2 ^ k) (x : (Input h k d).obj) (i : Fin (h + 1)) (z : Cell h) :
    (products h k d x (location hk (i, z))).val = (x.2 (Fin.castLE hk i)).val *
      ∑ j, (x.1 (cellIndex h j)).val * (x.1 (cellIndex h (j + z))).val := by
  have hl : Match.rowIndex k h (location hk (i, z)) = (Fin.castLE hk i, cellIndex h z) :=
    (Match.rowIndex k h).apply_symm_apply _
  simp only [products, pairs, hl, times, correlate_eq, mul_comm]

theorem test_eq (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    (test (keep hk) (fun j => products h k d (x j)) i : ℝ) =
      Mixer.eval (menu h i) (coefficients hk x) := by
  unfold test
  rw [← sum_subset (subset_univ (univ.map (location hk))), sum_map, Fintype.sum_prod_type]
  · have eq (u : Fin (h + 1)) z :
        keep hk i (location hk (u, z)) ↔ ancestor u.is_le (menu h i z) = 0 := by
      simp [keep]
    push_cast
    simp only [eq]
    rfl
  · intro v _ hv
    apply ite_eq_right
    rintro ⟨z, he, _⟩
    exact hv (mem_map.mpr ⟨z, mem_univ _, he⟩)

theorem choose_le (hk : h < 2 ^ k) (x : (Rows m h k d).obj) (i : B h) :
    Mixer.eval (menu h (choose hk x)) (coefficients hk x) ≤
      Mixer.eval (menu h i) (coefficients hk x) := by
  rw [← test_eq, ← test_eq, Nat.cast_le]
  exact minimize_spec _ _ _

def cost (m h k d : ℕ) :=
  2 ^ m * rowCost h k d + 4 * testCost m (k + h) (wordLength h d) h

theorem compute {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}
    (hk : h < 2 ^ k) (hu : 4 * precision h d ≤ u) (hl : (keys F h d : Set _) ⊆ L) :
    Map F u L (Rows m h k d) (.addr h) (choose hk) (cost m h k d) := by
  have h₃ : 3 ≤ u := by unfold precision at hu; omega
  have r := Map.vec (t := m) _ (fun _ => products_map h k d hu hl)
  exact r.comp (Map.circuit h₃ (minimize_net F (keep hk) m (wordLength h d)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

variable {m h k d : ℕ} {V A : Type} [Fintype V] [Fintype A]
  (base : V → ℕ) (q : A → ℕ) (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℝ)

def weight (i : Fin (h + 1)) : V ⊕ A → ℝ
  | .inl v => if base v ≤ i.val then 6 * resetWeight (i.val - base v) else 0
  | .inr c => if i.val = q c then 4 * g ^ 2 else 0

def signal := Sum.elim l y

private theorem contribution (i : Fin (h + 1)) (z : Cell h) :
    Mixer.coefficients base q l y g i z =
      ∑ t, weight base q g i t * Mixer.conv (signal l y t) (signal l y t) z := by
  rw [Fintype.sum_sum_type]
  simp only [Mixer.coefficients, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
    Nat.cast_ofNat, smul_eq_mul, mul_sum, Mixer.atDepth, weight, signal, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · apply sum_congr rfl
    intro v _
    by_cases hi : base v ≤ i.val
    · rw [ite_eq_left hi, sum_eq_single (i.val - base v)]
      · rw [ite_eq_left (by omega)]
        ring
      · intro j _ hj
        rw [ite_eq_right (by omega), mul_zero, mul_zero]
      · have := i.isLt
        simp only [mem_range]
        omega
    · rw [ite_eq_right hi, zero_mul]
      exact sum_eq_zero (fun j _ => by rw [ite_eq_right (by omega), mul_zero, mul_zero])
  · apply sum_congr rfl
    intro c _
    split_ifs <;> ring

structure Encodes (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    (pos : V ⊕ A ↪ B m) (scale : ℝ) : Prop where
  loads : ∀ t z, signal l y t z = scale * ((x (pos t)).1 (cellIndex h z)).val
  weights : ∀ (i : Fin (h + 1)) t,
    weight base q g i t = ((x (pos t)).2 (Fin.castLE hk i)).val
  vacant : ∀ (i : Fin (h + 1)) j, j ∉ Set.range pos → ((x j).2 (Fin.castLE hk i)).val = 0 ∨
    ∀ z, ((x j).1 (cellIndex h z)).val = 0

variable {base q l y g} {hk : h < 2 ^ k} {x : (Rows m h k d).obj}
  {pos : V ⊕ A ↪ B m} {scale : ℝ}

theorem Encodes.coefficients_eq (e : Encodes base q l y g hk x pos scale) :
    Mixer.coefficients base q l y g = scale ^ 2 • coefficients hk x := by
  funext i z
  rw [contribution]
  simp only [coefficients, Pi.smul_apply, smul_eq_mul]
  rw [← sum_subset (subset_univ (univ.map pos)), sum_map, mul_sum]
  · refine sum_congr rfl (fun t _ => ?_)
    rw [product_eq, e.weights]
    simp only [Mixer.conv, e.loads, Nat.cast_mul, Nat.cast_sum, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  · intro j _ hj
    rw [product_eq]
    rcases e.vacant i j (by simpa using hj) with h | h <;> simp [h]

theorem Encodes.optimal (e : Encodes base q l y g hk x pos scale)
    (hq : ∀ c, q c ≤ h) (t : ℕ) (i : B h) :
    score base q l y g (menu h (choose hk x)).toEquiv t ≤
      score base q l y g (menu h i).toEquiv t := by
  apply sub_nonpos.mp
  rw [Mixer.score_diff _ _ _ _ _ _ _ hq, e.coefficients_eq,
    map_smul, smul_eq_mul, LinearMap.sub_apply]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg scale) (sub_nonpos.mpr (choose_le hk x i))

theorem Encodes.bad (e : Encodes base q l y g hk x pos scale)
    (E : V → Finset V) (delay : V → V → ℕ)
    (ends : (Σ c, Cell (q c)) → Bool → Σ v, Cell (base v)) (t : ℕ)
    (drop : ∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u)
    (budget : ∀ u, ∑ v, (if u ∈ E v then 1 / (2 : ℝ) ^ (delay v u) else 0) ≤ 1 / 2)
    (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (hy : ∀ c z, 0 ≤ y c z ∧ y c z ≤ 1 / (2 : ℝ) ^ t)
    (hb : ∀ v, ∑ z, l v z ≤ (2 : ℝ) ^ (base v))
    (hq : ∀ c, q c ≤ h) (hg : 0 < g) :
    badLoad E delay base q ends l y g (menu h (choose hk x)).toEquiv ≤
      144 * resetWeight t / (2 : ℝ) ^ t * (∑ v, ∑ z, l v z) +
        4 * g ^ 2 / (2 : ℝ) ^ t * (∑ c, ∑ z, y c z) := by
  obtain ⟨i, hi⟩ := exists_score base q l y g hl hy hb hq
  exact (bad_le_score E delay base q ends l y g _ drop budget hl hb hg).trans
    ((e.optimal hq t i).trans hi)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset Packing
open scoped Classical

abbrev Header (k : ℕ) := Format.pair .bit (.pair .bit (.addr k))
abbrev Local (e h k s : ℕ) := Format.pair (.vec e (Header k)) (Num h s)
abbrev Records (m e h k s : ℕ) := Format.vec m (Local e h k s)

variable {m e h k s d : ℕ}

def multiplier (g d : ℕ) (r : (Header k).obj) (j : B k) : B d :=
  let i := r.2.2.val
  Fin.ofNat _ (if r.1 then
    if r.2.1 then if j.val = i then 4 * g ^ 2 else 0
    else if i ≤ j.val then 6 * 2 ^ ((j.val - i + 7) / 8) else 0
  else 0)

def header (x : (Records m e h k s).obj) (t : B (m + e)) :=
  (x (Match.rowIndex m e t).1).1 (Match.rowIndex m e t).2

def digit (get : B s → B e → B d) (x : (Records m e h k s).obj) (t : B (m + e)) (z : B h) :=
  get ((x (Match.rowIndex m e t).1).2 z) (Match.rowIndex m e t).2

def rows (g : ℕ) (get : B s → B e → B d) (x : (Records m e h k s).obj) : (Rows (m + e) h k d).obj :=
  fun t => (digit get x t, multiplier g d (header x t))

variable {V A : Type} [Fintype V] [Fintype A] (base : V → ℕ) (q : A → ℕ)
  (l : V → Cell h → ℝ) (y : A → Cell h → ℝ) (g : ℕ) (hk : h < 2 ^ k)
  (get : B s → B e → B d) (x : (Records m e h k s).obj) (pos : V ⊕ A ↪ B (m + e)) (scale : ℝ)

omit [Fintype V] [Fintype A] in
theorem encodes (hb : ∀ v, base v ≤ h) (hq : ∀ c, q c ≤ h)
    (hg : 4 * g ^ 2 < 2 ^ d) (hw : 6 * 2 ^ h < 2 ^ d)
    (heads : ∀ v, header x (pos (.inl v)) = (true, false, ⟨base v, (hb v).trans_lt hk⟩))
    (edges : ∀ c, header x (pos (.inr c)) = (true, true, ⟨q c, (hq c).trans_lt hk⟩))
    (idle : ∀ j, j ∉ Set.range pos → (header x j).1 = false ∨
      ∀ z, (digit get x j (cellIndex h z)).val = 0)
    (loads : ∀ t z, signal l y t z = scale * (digit get x (pos t) (cellIndex h z)).val) :
    Encodes base q l y g hk (rows g get x) pos scale := by
  refine ⟨loads, ?_, ?_⟩
  · intro i t
    rcases t with v | c
    · have ht : 6 * 2 ^ ((i.val - base v + 7) / 8) < 2 ^ d :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (show (i.val - base v + 7) / 8 ≤ h by have := i.isLt; omega))).trans_lt hw
      by_cases hi : base v ≤ i.val <;> simp [rows, multiplier, heads, weight, hi, resetWeight, Nat.mod_eq_of_lt ht]
    · by_cases hi : i.val = q c <;> simp [rows, multiplier, edges, weight, hi, Nat.mod_eq_of_lt hg]
  · intro i j hj
    rcases idle j hj with h | h
    · left; simp [rows, multiplier, h]
    · exact .inr h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing

open Coloring Finset
open scoped Classical

variable {m e h k s d : ℕ} (g : ℕ) (get : B s → B e → B d)

private abbrev Temp (e h k d : ℕ) := Format.pair (Matrix e k d) (Matrix h e d)

private def transpose (x : (Format.vec m (Temp e h k d)).obj) : (Rows (m + e) h k d).obj :=
  fun i => let z := Match.rowIndex m e i
    (fun u => (x z.1).2 u z.2, (x z.1).1 z.2)

def rowKeys (F : Type) [Field F] (h k : ℕ) :=
  insert (graph F (.addr s) (Num e d) get)
    (insert (graph F (Header k) (Num k d) (multiplier g d)) (keys F h d))

theorem rowKeys_size (F : Type) [Field F] (h k : ℕ) : (rowKeys g get F h k).card ≤ 7 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right
    ((card_insert_le _ _).trans (Nat.add_le_add_right (card_keys h d) 1)) 1)

def arity (e h k s d : ℕ) := max (4 * precision h d) (max (s + 2 ^ e * d) (2 + k + 2 ^ k * d))

def extractionCost (m e h k s d : ℕ) :=
  2 ^ m * ((2 ^ e + 2 ^ h) * (1 + arity e h k s d)) +
    4 * ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width)

variable {F : Type} [Field F] {u : ℕ} {L : Set (Table F)}

theorem rowKeys_arity {T : Table F} (ht : T ∈ rowKeys g get F h k) :
    wd T.1 + wd T.2.1 ≤ arity e h k s d := by
  unfold arity
  simp only [rowKeys, mem_insert] at ht
  rcases ht with rfl | rfl | ht
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr]
    omega
  · simp only [graph, lookup, wd_word, Num, Format.width_vec, Format.width_addr, Header, Format.width_pair]
    rw [Format.width_bit]
    omega
  · exact (arity_keys ht).trans (le_max_left _ _)

private theorem transpose_net :
    Circuit F (.vec m (Temp e h k d)) (Rows (m + e) h k d) transpose
      ((Format.vec m (Temp e h k d)).width + 2 * (Rows (m + e) h k d).width) := by
  refine Circuit.project (fun p =>
    ((Match.rowIndex m e p.1).1, p.2.elim
      (fun t => .inr (t.1, (Match.rowIndex m e p.1).2, t.2))
      (fun t => .inl ((Match.rowIndex m e p.1).2, t)))) ?_
  rintro x ⟨i, t|t⟩ <;> rfl

theorem extract (ha : arity e h k s d ≤ u) (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (Rows (m + e) h k d) (rows g get) (extractionCost m e h k s d) := by
  let a := arity e h k s d
  have hu : 3 ≤ u := by unfold arity precision at ha; omega
  have ht (A D : Format) (f : A.obj → D.obj) (hf : graph F A D f ∈ rowKeys g get F h k) :
      Map F u L A D f (1 + a) := by
    have hb : A.width + D.width ≤ a := by
      simpa only [graph, lookup, wd_word] using rowKeys_arity g get hf
    exact (gate (hb.trans ha) (hl hf)).mono (by omega)
  have hd := Map.vec (t := h) _
    (fun _ => ht (.addr s) (Num e d) get (by simp [rowKeys]))
  have hw := Map.vec (t := e) _
    (fun _ => ht (Header k) (Num k d) (multiplier g d) (by simp [rowKeys]))
  have ht' := Map.vec (t := m) _ (fun _ => hw.par hd)
  exact (ht'.comp (Map.circuit hu transpose_net)).mono (by unfold extractionCost; rw [add_mul])

theorem elect_records (hk : h < 2 ^ k) (ha : arity e h k s d ≤ u)
    (hl : (rowKeys g get F h k : Set _) ⊆ L) :
    Map F u L (Records m e h k s) (.addr h) (choose hk ∘ rows g get)
      (extractionCost m e h k s d + cost (m + e) h k d) :=
  (extract g get ha hl).comp (compute hk ((le_max_left _ _).trans ha)
    (fun _ ht => hl (mem_insert_of_mem (mem_insert_of_mem ht))))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
open Coloring Packing Finset
open scoped Classical

variable {V A U : Type} [Fintype V] [Fintype A] [Fintype U] {h : ℕ}

def depths (E : V → Finset V) (delay : V → V → ℕ) (a k : ℕ) (l : V → Cell h → ℝ) :=
  baseDepths E delay a (h - k) (fun v => ∑ x, l v x)

theorem depths_spec {E : V → Finset V} {delay : V → V → ℕ} {a t : ℕ}
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (l : V → Cell h → ℝ) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t) :
    let base := depths E delay a t l
    (∀ v, a ≤ base v ∧ base v ≤ h - t ∧ (∑ x, l v x) ≤ (2 : ℝ) ^ (base v)) ∧
    (∀ v u, u ∈ E v → base u ≤ base v + 8 * delay v u) ∧
    (∑ v, (2 : ℝ) ^ (base v)) ≤ 2 * Fintype.card V * (2 : ℝ) ^ a + 4 * (∑ v, ∑ x, l v x) := by
  apply baseDepths_spec E delay budget a (h - t) (by omega)
  intro v
  refine ⟨sum_nonneg (fun x _ => (hl v x).1), ?_⟩
  calc
    _ ≤ ∑ _x : Cell h, 1 / (2 : ℝ) ^ t := sum_le_sum (fun x _ => (hl v x).2)
    _ = _ := by simp only [sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_one_div, div_eq_iff (by positivity : (2 : ℝ) ^ t ≠ 0), ← pow_add, Nat.sub_add_cancel (by omega : t ≤ h)]

def schedule (T : Demands V A U h) (E : V → Finset V) (delay : V → V → ℕ)
    (a t : ℕ) (l : V → Cell h → ℝ) (u g ε : ℝ)
    {m k d : ℕ} (hk : h < 2 ^ k) (x : (Rows m h k d).obj)
    {pos : V ⊕ A ↪ B m} {scale : ℝ}
    (correct : Encodes (depths E delay a t l) (contactDepth (depths E delay a t l) T.ends)
      l (T.amounts u) g hk x pos scale)
    (budget : ∀ w, ∑ v, (if w ∈ E v then 1 / (2 : ℝ) ^ (delay v w) else 0) ≤ 1 / 2)
    (gap : a + t ≤ h) (hl : ∀ v z, 0 ≤ l v z ∧ l v z ≤ 1 / (2 : ℝ) ^ t)
    (inc : ∀ v z, T.incident u v z ≤ l v z) (hu : 0 < u) (hg : 0 < g)
    (small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * g ^ 2 / (2 : ℝ) ^ t ≤ ε) :
    Schedule T E delay a t l u g ε := by
  let base := depths E delay a t l
  have props := depths_spec budget gap l hl
  refine ⟨base, menu h (choose hk x), fun v => (props.1 v).1, fun v => (props.1 v).2.1,
    fun v => (props.1 v).2.2, props.2.1, props.2.2, ?_, hl, inc, gap, hu, hg⟩
  have hy c z : 0 ≤ T.amounts u c z ∧ T.amounts u c z ≤ 1 / (2 : ℝ) ^ t :=
    ⟨push_nonneg _ _ (fun _ => hu.le) _,
      ((T.amount_le u hu.le c false z).trans (inc _ z)).trans (hl _ z).2⟩
  have hq := T.contact_le base (fun v => ((props.1 v).2.1).trans (Nat.sub_le _ _))
  refine (correct.bad E delay (contactEnd base T.ends) t props.2.1 budget hl hy
    (fun v => (props.1 v).2.2) hq hg).trans ?_
  have mass : 0 ≤ ∑ v, ∑ z, l v z := sum_nonneg (fun v _ => sum_nonneg fun z _ => (hl v z).1)
  have hs : (∑ c, ∑ z, T.amounts u c z) ≤ ∑ v, ∑ z, l v z := by
    refine le_trans ?_ (sum_le_sum fun v _ => sum_le_sum fun z _ => inc v z)
    unfold Demands.amounts Demands.incident
    rw [← Fintype.sum_prod_type (push T.edge _), ← Fintype.sum_prod_type (push _ _),
      sum_push, sum_push]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
    gcongr
    omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right small mass)
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hs (by positivity)) _

end OAI.LinearAlgebra.MatrixExponent.Assembly.Mixing
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle
open Filter

variable {F K : Type*} [Field F] [Field K] {a b c s : ℝ}

theorem RankLE.cut {i j k i' j' k' r : ℕ} (h : RankLE F i j k r)
    (hi : i' ≤ i) (hj : j' ≤ j) (hk : k' ≤ k) : RankLE F i' j' k' r := by
  obtain ⟨A, B, C, h⟩ := h
  let e {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) (x : Pos i' j') : Pos i j :=
    (Fin.castLE hi x.1, Fin.castLE hj x.2)
  refine ⟨fun l x => A l (e hi hk x), fun l y => B l (e hk hj y),
    fun l z => C l (e hi hj z), ?_⟩
  intro x y z
  simpa [e, Fin.ext_iff] using h (e hi hk x) (e hk hj y) (e hi hj z)

theorem exponent_le_of_rank {n i j k r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hn : 2 ≤ n) (hi : side n a ≤ i) (hj : side n b ≤ j) (hk : side n c ≤ k)
    (hr : RankLE F i j k r) (hs : (r : ℝ) ≤ (n : ℝ) ^ s) : exponent F a b c ≤ s :=
  csInf_le ⟨_, fun _ h => areas_le_admissible h⟩ (admissible_of_rank hn ha hb hc hi hj hk hr hs)

private theorem rank_pos {n r : ℕ} (hn : 2 ≤ n)
    (hr : RankLE F (side n a) (side n b) (side n c) r) : 0 < (r : ℝ) := by
  have h : 0 < n := by omega
  exact_mod_cast (Nat.mul_pos (side_pos h a) (side_pos h b)).trans_le (hr.area (side_pos h c))

theorem exponent_lt_of_rank {n r : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hn : 2 ≤ n)
    (hr : RankLE F (side n a) (side n b) (side n c) r)
    (hs : (r : ℝ) < (n : ℝ) ^ s) : exponent F a b c < s := by
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn
  let t := Real.log (r : ℝ) / Real.log (n : ℝ)
  have ht : (n : ℝ) ^ t = r := by
    rw [Real.rpow_def_of_pos (by linarith), show Real.log (n : ℝ) * t = Real.log (r : ℝ) by
      dsimp [t]; exact mul_div_cancel₀ _ (Real.log_pos hn1).ne', Real.exp_log (rank_pos hn hr)]
  exact (exponent_le_of_rank ha hb hc hn le_rfl le_rfl le_rfl hr ht.ge).trans_lt
    ((Real.rpow_lt_rpow_left_iff hn1).mp (ht.trans_lt hs))

theorem absorb_overhead {n r D : ℕ} (hn : 2 ≤ n) (hr : 0 < (r : ℝ))
    (hs : (r : ℝ) < (n : ℝ) ^ s) :
    ∃ k : ℕ, 2 ≤ n ^ k ∧ ((r ^ k * D : ℕ) : ℝ) < ((n ^ k : ℕ) : ℝ) ^ s := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hr).mpr hs)
  obtain ⟨k, hk, hbig⟩ :=
    ((eventually_ge_atTop 1).and (ht.eventually_gt_atTop (D : ℝ))).exists
  refine ⟨k, hn.trans ?_, ?_⟩
  · simpa using pow_le_pow_right₀ (show 1 ≤ n by omega) hk
  · rw [div_pow, lt_div_iff₀ (pow_pos hr k)] at hbig
    rw [Nat.cast_mul, Nat.cast_pow r, Nat.cast_pow n, mul_comm]
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg n), mul_comm (k : ℝ),
      Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    exact hbig

private theorem descend_saving [Algebra F K] {n r : ℕ} (hn : 2 ≤ n)
    (hr : RankLE K (side n a) (side n b) (side n c) r) (hs : (r : ℝ) < (n : ℝ) ^ s) :
    ∃ N R : ℕ, 2 ≤ N ∧ RankLE F (side N a) (side N b) (side N c) R ∧
      (R : ℝ) < (N : ℝ) ^ s := by
  obtain ⟨L, _, _, _, hL⟩ := finiteExtensionRank (F := F) hr
  obtain ⟨k, hk, hbig⟩ := absorb_overhead (D := Module.finrank F L ^ 2) hn (rank_pos hn hr) hs
  have h := descendRank (F := F) (hL.pow k)
  exact ⟨_, _, hk, h.cut (side_pow le_rfl k) (side_pow le_rfl k) (side_pow le_rfl k), hbig⟩

theorem exponent_lt_iff_rank (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    exponent F a b c < s ↔
    ∃ n r : ℕ, 2 ≤ n ∧ RankLE F (side n a) (side n b) (side n c) r ∧
      (r : ℝ) < (n : ℝ) ^ s := by
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt ⟨_, volume_admissible F ha hb hc⟩ h
    by_contra! hn
    apply hts.not_ge (le_admissible_of_cost ht ?_)
    intro n m hn' hm
    by_contra! hm'
    obtain ⟨N, R, hN, hR, hsave⟩ :=
      descend_saving (F := F) (s := s) hn' (bilinearize hm) (by exact_mod_cast hm')
    exact hsave.not_ge (hn N R hN hR)
  · rintro ⟨n, r, hn, hr, hs⟩
    exact exponent_lt_of_rank ha hb hc hn hr hs

theorem exponent_extension (F K : Type*) [Field F] [Field K] [Algebra F K]
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : exponent K a b c = exponent F a b c := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
    exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hn (hr.map (algebraMap F K)) hs)
  · by_contra! h
    obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
    exact lt_irrefl _ ((exponent_lt_iff_rank ha hb hc).mpr (descend_saving (F := F) hn hr hs))

theorem cycle (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    exponent F a b c = exponent F b c a := by
  apply le_antisymm <;> by_contra! h
  · obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank hb hc ha).mp h
    exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hn hr.cycle.cycle hs)
  · obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
    exact lt_irrefl _ (exponent_lt_of_rank hb hc ha hn hr.cycle hs)

theorem transpose (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    exponent F a b c = exponent F b a c := by
  apply le_antisymm <;> by_contra! h
  · obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank hb ha hc).mp h
    exact lt_irrefl _ (exponent_lt_of_rank ha hb hc hn hr.transpose hs)
  · obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
    exact lt_irrefl _ (exponent_lt_of_rank hb ha hc hn hr.transpose hs)

end OAI.LinearAlgebra.MatrixExponent.Rectangle

namespace OAI.LinearAlgebra.MatrixExponent

theorem omega_lt_iff_rank {F : Type*} [Field F] {s : ℝ} : omega F < s ↔
    ∃ n r : ℕ, 2 ≤ n ∧ RankLE F n r ∧ (r : ℝ) < (n : ℝ) ^ s := by
  rw [← Rectangle.square, Rectangle.exponent_lt_iff_rank zero_le_one zero_le_one zero_le_one]
  simp only [Rectangle.side_one]
  rfl

theorem omega_extension (F K : Type*) [Field F] [Field K] [Algebra F K] :
    omega K = omega F := by
  simpa only [Rectangle.square] using
    Rectangle.exponent_extension F K zero_le_one zero_le_one zero_le_one

end OAI.LinearAlgebra.MatrixExponent
end

section

namespace OAI.LinearAlgebra.MatrixExponent

theorem prime_specialization {F : Type*} [Field F] {s : ℝ} (h : omega F < s) :
    ∃ (p : ℕ) (_ : Fact p.Prime), omega (ZMod p) < s := by
  obtain ⟨k, _, _, hk⟩ := finite_specialization h
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : Algebra (ZMod p) k := ZMod.algebra k p
  exact ⟨p, inferInstance, (omega_extension (ZMod p) k) ▸ hk⟩

theorem upper_of_small {s : ℝ} (h : ∀ (k : Type) [Field k], omega k ≤ s)
    (F : Type*) [Field F] : omega F ≤ s := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with hprime | rfl
  · have : Fact p.Prime := ⟨hprime⟩
    let : Algebra (ZMod p) F := ZMod.algebra F p
    rw [omega_extension (ZMod p) F]
    exact h _
  · let : CharZero F := CharP.charP_to_charZero F
    rw [omega_extension ℚ F]
    exact h _

theorem rank_threshold (n r : ℕ) :
    (r : ℝ) < (n : ℝ) ^ (9 / 4 : ℝ) ↔ r ^ 4 < n ^ 9 := by
  have he : ((n : ℝ) ^ (9 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (9 : ℕ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  rw [← pow_lt_pow_iff_left₀ (Nat.cast_nonneg (α := ℝ) r)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (9 / 4)) (by decide : (4 : ℕ) ≠ 0), he]
  norm_cast

end OAI.LinearAlgebra.MatrixExponent
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h d : ℕ} {X A : Type} [Fintype X] [Fintype A]

private def packOffset (hs : Fintype.card A * d ≤ 2 ^ h) : A × Fin d ↪ B h :=
  (((Fintype.equivFin A).prodCongr (.refl _)).trans finProdFinEquiv).toEmbedding.trans
    (Fin.castLEEmb hs)

private def offset (hs : Fintype.card A * d ≤ 2 ^ h) (hd : 0 < d) : A ↪ B h :=
  ⟨fun i => packOffset hs (i, ⟨0, hd⟩), fun _ _ he => congrArg Prod.fst ((packOffset hs).injective he)⟩

private theorem offset_add (hs : Fintype.card A * d ≤ 2 ^ h) (hd : 0 < d)
    (i : A) (j : B h) (hj : j.val < d) :
    offset hs hd i + j = packOffset hs (i, ⟨j.val, hj⟩) := by
  apply Fin.ext
  change ((finProdFinEquiv (Fintype.equivFin A i, ⟨0, hd⟩)).val + j.val) % 2 ^ h =
    (finProdFinEquiv (Fintype.equivFin A i, ⟨j.val, hj⟩)).val
  have hl := (finProdFinEquiv (Fintype.equivFin A i, ⟨j.val, hj⟩)).isLt.trans_le hs
  simp only [finProdFinEquiv_apply_val, zero_add] at hl ⊢
  rw [Nat.add_comm, Nat.mod_eq_of_lt hl]

private theorem degree_packed (t : X ≃ A × Fin d) (e : X ↪ B h) (o : A ↪ B h)
    (mask : B h → Bool) (hm : ∀ i, mask i = true ↔ ∃ z, e z = i)
    (f : B h → B h) (hf : ∀ i, f (e i) = o (t i).1) (j : B h) :
    degree f mask j = if j ∈ Finset.univ.image o then d else 0 := by
  classical
  unfold degree
  by_cases hi : j ∈ Finset.univ.image o
  · rw [ite_eq_left hi]
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hi
    let z (a : Fin d) := e (t.symm (u, a))
    have hz : Function.Injective z := fun _ _ hh =>
      congrArg Prod.snd (t.symm.injective (e.injective hh))
    have he : (Finset.univ.filter (fun i => mask i = true ∧ f i = o u)) = Finset.univ.image z := by
      ext i
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hm]
      constructor
      · rintro ⟨⟨v, rfl⟩, hv⟩
        rw [hf] at hv
        refine ⟨(t v).2, ?_⟩
        simp [z, ← o.injective hv]
      · rintro ⟨a, rfl⟩
        exact ⟨⟨t.symm (u, a), rfl⟩, by simp [z, hf]⟩
    rw [he, Finset.card_image_of_injective _ hz, Finset.card_fin]
  · rw [ite_eq_right hi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro i hit
    obtain ⟨⟨v, rfl⟩, hv⟩ := And.imp_left (hm i).mp (Finset.mem_filter.mp hit).2
    exact hi (Finset.mem_image.mpr ⟨(t v).1, Finset.mem_univ _, (hf v).symm.trans hv⟩)

omit [Fintype X] in
private theorem inverse_agrees (e : X ↪ B h) (v : Equiv.Perm X) (f : B h → B h)
    (hf : ∀ i, f (e i) = e (v i)) (hout : ∀ i, (¬∃ z, e z = i) → f i = i)
    (inv : (B h → B h) → (B h → B h)) (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∀ i, inv f (e (v i)) = e i := by
  have surj : Function.Surjective f := by
    intro j
    by_cases hh : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hh
      exact ⟨e (v.symm i), by simp [hf]⟩
    · exact ⟨j, hout _ hh⟩
  let g := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp surj)
  intro i
  rw [← hf]
  change inv g (g (e i)) = e i
  rw [hi, Equiv.symm_apply_apply]

private theorem product_routes [Nonempty X] (t : X ≃ A × Fin d) (e : X ↪ B h)
    (inv : (B h → B h) → (B h → B h)) (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∃ p : Chart h, ∀ (g : Equiv.Perm X) (y : B h → B h), (∀ i, y (e i) = e (g i)) →
      ∃ w v : Equiv.Perm X, (∀ i, (t (w i)).1 = (t i).1 ∧
        (t (v i)).1 = (t (g i)).1 ∧ (t (w i)).2 = (t (v i)).2) ∧
        (∀ i, (p.run inv y).1 (e (v i)) = e (g i)) ∧
        (∀ i, (p.run inv y).2.1 (e (w i)) = e (v i)) ∧
        (∀ i, (p.run inv y).2.2 (e i) = e (w i)) := by
  classical
  let z := t (Classical.arbitrary X)
  let _ : Nonempty (A × Fin d) := ⟨z⟩
  have hd : 0 < d := Nat.zero_lt_of_lt z.2.isLt
  have hs : Fintype.card A * d ≤ 2 ^ h := by
    simpa [Fintype.card_congr t] using Fintype.card_le_of_injective _ e.injective
  have hd' : d ≤ 2 ^ h :=
    (Nat.le_mul_of_pos_left _ (Fintype.card_pos_iff.mpr ⟨z.1⟩)).trans hs
  let o := offset hs hd
  let p : Chart h :=
    { base := fun i => o (t (Function.invFun e i)).1
      location := fun i => e (t.symm (Function.invFun (packOffset hs) i))
      support := Finset.univ.image o
      mask := fun i => decide (∃ j, e j = i)
      degree := d }
  have hmask (i) : p.mask i = true ↔ ∃ j, e j = i := decide_eq_true_iff
  have live (i) : p.mask (e i) = true := (hmask _).mpr ⟨i, rfl⟩
  have base (i) : p.base (e i) = o (t i).1 := by
    simp only [p, Function.leftInverse_invFun e.injective i]
  have loc (a : A) (i : B h) (hi : i.val < d) :
      p.location (o a + i) = e (t.symm (a, ⟨i.val, hi⟩)) := by
    rw [offset_add hs hd a i hi]
    exact congrArg (e ∘ t.symm) (Function.leftInverse_invFun (packOffset hs).injective _)
  refine ⟨p, fun g y hy => ?_⟩
  have target (i) : (p.base ∘ y) (e i) = o (t (g i)).1 := by simp only [Function.comp_apply, hy, base]
  have reg : Regular p.support d p.base (p.base ∘ y) p.mask :=
    ⟨degree_packed t e o p.mask hmask _ base,
     degree_packed (g.trans t) e o p.mask hmask _ target⟩
  have bound : p.support.card * d ≤ 2 ^ h := by
    simpa only [p, Finset.card_image_of_injective _ o.injective, Finset.card_univ] using hs
  have col := edge_coloring p.support d hd' bound p.base (p.base ∘ y) p.mask reg
  let c (i : X) : Fin d := ⟨(p.label y (e i)).val, (col _ (live i)).1⟩
  have route (f : B h → B h) (u : X → A) (hu : ∀ i, f (e i) = o (u i))
      (hf : f = p.base ∨ f = p.base ∘ y) :
      ∃ v : Equiv.Perm X, (∀ i, t (v i) = (u i, c i)) ∧
        (∀ i, p.route f (p.label y) (e i) = e (v i)) ∧
        (∀ i, inv (p.route f (p.label y)) (e (v i)) = e i) := by
    let move i := t.symm (u i, c i)
    have inject : Function.Injective move := by
      intro i j he
      obtain ⟨hl, hr⟩ := Prod.mk.inj (t.symm.injective he)
      have ends : f (e i) = f (e j) := by rw [hu, hu, hl]
      apply e.injective
      apply (col _ (live i)).2 _ (live j) (Fin.ext (congrArg (fun z : Fin d => z.val) hr))
      rcases hf with rfl | rfl
      · exact .inl ends
      · exact .inr ends
    let v := Equiv.ofBijective move inject.bijective_of_finite
    have hv (i) : p.route f (p.label y) (e i) = e (v i) := by
      rw [Chart.route, ite_eq_left (live i), hu, loc _ _ (c i).isLt]
      rfl
    exact ⟨v, fun _ => t.apply_symm_apply _, hv,
      inverse_agrees e v _ hv (fun i h => ite_eq_right (mt (hmask i).mp h)) inv hi⟩
  obtain ⟨w, hw, hl, hil⟩ := route _ (fun i => (t i).1) base (.inl rfl)
  obtain ⟨v, hv, hr, hir⟩ := route _ (fun i => (t (g i)).1) target (.inr rfl)
  refine ⟨w, v, fun i => by simp only [hw, hv, and_self], ?_, ?_, hl⟩
  · intro i
    exact (congrArg y (hir i)).trans (hy i)
  · intro i
    exact (congrArg (p.right y) (hil i)).trans (hr i)

theorem chart_exists (h : ℕ) (X C A D : Type) [Fintype X] [Fintype C] [Fintype A] [Fintype D]
    (s : X ≃ C × (A × D)) (e : X ↪ B h) (inv : (B h → B h) → (B h → B h))
    (hi : ∀ g : Equiv.Perm (B h), inv g = ⇑g.symm) :
    ∃ p : Chart h, ∀ (g : Equiv.Perm X), (∀ i, (s (g i)).1 = (s i).1) →
      ∀ y : (Perm h).obj, (∀ i, y (e i) = e (g i)) →
      ∃ u v w : Equiv.Perm X, g = u * v * w ∧
        (∀ i, (s (u i)).1 = (s i).1 ∧ (s (u i)).2.1 = (s i).2.1) ∧
        (∀ i, (s (v i)).1 = (s i).1 ∧ (s (v i)).2.2 = (s i).2.2) ∧
        (∀ i, (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1) ∧
        (∀ i, (p.run inv y).1 (e i) = e (u i)) ∧ (∀ i, (p.run inv y).2.1 (e i) = e (v i)) ∧
        (∀ i, (p.run inv y).2.2 (e i) = e (w i)) := by
  classical
  rcases isEmpty_or_nonempty X with _ | _
  · refine ⟨⟨id, id, fun _ => false, ∅, 0⟩, fun g _ _ _ => ⟨g, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp
    all_goals exact fun i => isEmptyElim i
  let t := (s.trans (Equiv.prodAssoc C A D).symm).trans
    ((Equiv.refl (C × A)).prodCongr (Fintype.equivFin D))
  obtain ⟨p, hp⟩ := product_routes t e inv hi
  refine ⟨p, fun g hg y hy => ?_⟩
  obtain ⟨w, z, hz, hu, hv, hw⟩ := hp g y hy
  have first (i) : (s (w i)).1 = (s i).1 ∧ (s (w i)).2.1 = (s i).2.1 :=
    Prod.mk.inj (hz i).1
  have last (i) : (s (g i)).1 = (s (z i)).1 ∧ (s (g i)).2.1 = (s (z i)).2.1 :=
    Prod.mk.inj (hz i).2.1.symm
  have middle (i) : (s (z i)).1 = (s (w i)).1 ∧ (s (z i)).2.2 = (s (w i)).2.2 :=
    ⟨(last i).1.symm.trans ((hg i).trans (first i).1.symm),
      (Fintype.equivFin D).injective (hz i).2.2.symm⟩
  refine ⟨g * z⁻¹, z * w⁻¹, w, by simp [mul_assoc], ?_, ?_, first, ?_, ?_, hw⟩
  · intro i
    simpa using last (z.symm i)
  · intro i
    simpa using middle (w.symm i)
  · intro i
    simpa using hu (z.symm i)
  · intro i
    simpa using hv (w.symm i)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end
