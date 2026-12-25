import Mathlib

/-!
Verbatim non-tactic base layer for Conjectures.Bsd.ClosureShaAvArenaV2:
  - OAI.NumberTheory.RankCircuits.Trop.Defs (Growth)
  - OAI.NumberTheory.RankCircuits.NSA.Shelf (ShelfModel, Plane)
  - OAI.NumberTheory.RankCircuits.NSA.Fresh (Source, Fresh)
  - OAI.NumberTheory.RankCircuits.NSA.RootCount (horizonCount, rootCount)
  - OAI.NumberTheory.RankCircuits.NSA.Hull (World, uf, full, Sample, Stage, trim)

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvArenaV2

namespace Growth

variable {K : Type*} [Field K] [LinearOrder K]

/-- Comparison up to arbitrary polynomial in parameter g. -/
def Grow (g x y : K) : Prop := ∃ n : ℕ, |x| ≤ max 2 |g| ^ n * |y|

/-- Strict comparison: smaller even after multiplying by any polynomial in g. -/
def Much (g x y : K) : Prop := ¬ Grow g y x

/-- Order up to a negligible additive error. -/
def AlmostLE (g x y : K) : Prop := Much g (max (x - y) 0) 1

/-- Equality up to a negligible additive error. -/
def AlmostEq (g x y : K) : Prop := Much g (x - y) 1

end Growth

namespace ShelfModel

open Filter Cardinal

def Alphabet : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (Alphabet n)

/-- A large constant type (for practical use via encodings). -/
def Letter := Σ n, Alphabet n

abbrev Scroll := List Letter

namespace Plane

/-- Sample index. Only functions of the truncated tape (and other fields)
used in the ultrapower. -/
structure Sample where
  outer : ℕ
  budget : ℕ
  idx : ℕ
  tape : List (List Scroll)

/-- Stage (or horizon), for diagonalization over outer. -/
def Stage := ℕ → ℕ

def Stage.at (s : Stage) : ℕ → ℕ := s

def trim (s : Stage) (i : Sample) : Sample :=
  { i with tape := i.tape.take (s.at i.outer) }

theorem trim_trim {s t : Stage} {i : Sample} (h : s.at i.outer ≤ t.at i.outer) :
    trim s (trim t i) = trim s i := by
  simp only [trim, List.take_take, min_eq_left h]

/-- Finitely many requests, each a function from history to scroll.
Build a tape of length the requested horizon. -/
def tapeAux (a b c : ℕ) (l : List (Sample → Scroll)) : ℕ → List (List Scroll)
  | 0 => []
  | n + 1 =>
    let t := tapeAux a b c l n
    t ++ [l.map fun f => f ⟨a, b, c, t⟩]

private theorem tapeAux_length {a b c l} (n : ℕ) :
    (tapeAux a b c l n).length = n := by
  induction n <;> simp [tapeAux, *]

private theorem tapeAux_take {a b c l} {n m : ℕ} (h : m ≤ n) :
    (tapeAux a b c l n).take m = tapeAux a b c l m := by
  induction n, h using Nat.le_induction with
  | base => simp [List.take_of_length_le, tapeAux_length]
  | succ n h ih =>
    rw [tapeAux, List.take_append_of_le_length (by simpa [tapeAux_length]), ih]

abbrev Input := ℕ × (ℕ → ℕ) × Finset (Sample → Scroll) × (ℕ → ℕ)

def sample (x : Input) : Sample :=
  let a := x.1
  let n := x.2.1 a
  let l := x.2.2.1.toList
  let b := max n (n * l.length)
  let c := x.2.2.2 b
  ⟨a, b, c, tapeAux a b c l n⟩

def uf : Ultrafilter Sample := by
  classical
  exact Ultrafilter.map sample (Ultrafilter.of atTop)

abbrev full : Filter Sample := ↑uf

private theorem often {P : Sample → Prop} (y : Input)
    (h : ∀ x, y ≤ x → P (sample x)) : ∀ᶠ i in full, P i := by
  classical
  exact ((eventually_ge_atTop y).mono h).filter_mono (Ultrafilter.of_le _)

theorem outer_ge (n : ℕ) : ∀ᶠ i in full, n ≤ i.outer :=
  often (n, id, ∅, id) fun _ h => h.1

theorem budget_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.outer ≤ i.budget :=
  often (0, f, ∅, id) fun _ h => le_trans (h.2.1 _) (le_max_left ..)

theorem idx_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.budget ≤ i.idx :=
  often (0, id, ∅, f) fun _ h => h.2.2.2 _

instance : Preorder Stage where
  le s t := ∀ᶠ i in full, s.at i.outer ≤ t.at i.outer
  le_refl _ := Filter.Eventually.of_forall fun _ => le_rfl
  le_trans := by
    intro s t u h g
    exact (h.and g).mono fun _ ⟨a, b⟩ => le_trans a b

namespace Stage

theorem le_iff {s t : Stage} :
    s ≤ t ↔ ∀ᶠ i in full, s.at i.outer ≤ t.at i.outer := Iff.rfl

def first : Stage := fun _ => 0

theorem sequence_bound (s : ℕ → Stage) : ∃ t, ∀ m, s m ≤ t := by
  refine ⟨fun n => (Finset.range (n + 1)).sup fun m => (s m).at n, fun m => ?_⟩
  exact (outer_ge m).mono fun i h => Finset.le_sup (f := fun m => (s m).at i.outer)
     (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

end Stage
end Plane

structure Source (K : Type) where
  Coord : Type
  order : LinearOrder Coord
  nonempty : Nonempty Coord
  after (f : K → Coord) : ∃ i, ∀ k, f k < i
  uf : Ultrafilter (Coord → Finset K)
  fresh (i : Coord) (p : Finset K → (Coord → Finset K) → Prop)
    (hp : ∀ a x y, (∀ j < i, x j = y j) → (p a x ↔ p a y))
    (s : Finset K)
    (win : ∀ a ≥ s, ∀ᶠ x in uf, p a x) : ∀ᶠ x in uf, p (x i) x

namespace Fresh

variable {K C : Type} [LinearOrder C] [WellFoundedLT C]

abbrev U (C K : Type) := Ultrafilter (C → Finset K)

open Classical

omit [WellFoundedLT C] in
def addCoord (i : C) (u : U C K) : U C K :=
  (Ultrafilter.of (atTop : Filter (Finset K))).bind fun a =>
    u.map fun x => Function.update x i a

def combine {I : Type} [LinearOrder I] (f : I → U C K) : U C K :=
  if _h : Nonempty I then (Ultrafilter.of atTop).bind f else (pure (fun _ => ∅) : Ultrafilter _)

def before (j : C) : U C K :=
  WellFounded.fix wellFounded_lt (C := fun _ => U C K) (fun j prev =>
    combine (fun i : {i // i < j} => addCoord i.1 (prev i.1 i.2))) j

def through (i : C) : U C K := addCoord i (before i)

omit [LinearOrder C] [WellFoundedLT C] in
theorem combine_ok {I : Type} [LinearOrder I] (p : (C → Finset K) → Prop)
    (f : I → U C K) (g : U C K) (i : I)
    (h : ∀ j ≥ i, (∀ᶠ x in f j, p x) ↔ (∀ᶠ x in g, p x)) :
    (∀ᶠ x in combine f, p x) ↔ (∀ᶠ x in g, p x) := by
  have : Nonempty I := ⟨i⟩
  rw [combine, dif_pos this]
  change (∀ᶠ j in Ultrafilter.of (atTop (α := I)), ∀ᶠ x in f j, p x) ↔ _
  rw [eventually_congr ((eventually_atTop.mpr ⟨i, h⟩).filter_mono (Ultrafilter.of_le _)),
    eventually_const]

theorem before_eq (j : C) : (before j : U C K) = combine (fun i : {i // i < j} => through i.1) :=
  WellFounded.fix_eq ..

theorem through_same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k < i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (through i : U C K), p x) ↔ (∀ᶠ x in (before i : U C K), p x) := by
  change (∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
    ∀ᶠ x in (before i : U C K), p (Function.update x i a)) ↔ _
  simp only [show ∀ x a, p (Function.update x i a) ↔ p x from
    fun _ _ => hp _ _ fun _ h => Function.update_of_ne h.ne _ _, eventually_const]

theorem same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k ≤ i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (combine through : U C K), p x) ↔ (∀ᶠ x in (through i : U C K), p x) := by
  apply combine_ok _ _ _ i
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro h
    rcases h.eq_or_lt with rfl | h
    · rfl
    rw [through_same _ _ (fun x y e => hp x y fun _ g => e _ (g.trans_lt h)), before_eq]
    exact combine_ok _ _ _ ⟨i, h⟩ fun k => ih k k.2

def source [Nonempty C] (after : ∀ f : K → C, ∃ i, ∀ k, f k < i) : Source K where
  Coord := C
  order := inferInstance
  nonempty := inferInstance
  after := after
  uf := combine through
  fresh i p hp s win := by
    apply (same i _ (fun x y e => by
      rw [e i le_rfl]
      exact hp _ x y (fun j h => e j h.le))).mpr
    change ∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
      ∀ᶠ x in (before i : U C K), p (Function.update x i a i) (Function.update x i a)
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    refine eventually_atTop.mpr ⟨s, fun a g => ?_⟩
    specialize win a g
    rw [same i _ (fun x y e => hp _ x y (fun j h => e j h.le)), through_same _ _ (hp _)] at win
    simpa only [Function.update_self] using win.mono (fun x hx =>
      (hp a (Function.update x i a) x (fun j h => Function.update_of_ne h.ne ..)).mpr hx)

end Fresh

theorem Source.exists (K : Type) [Infinite K] : Nonempty (Source K) := by
  let C := ((2 : Cardinal) ^ #K).ord.ToType
  have h : #K < Order.cof C := by
    rw [Ordinal.cof_toType]
    exact Cardinal.lt_cof_ord_power (aleph0_le_mk K) one_lt_two
  have : Nonempty C := not_isEmpty_iff.mp
    (mt Order.cof_eq_zero_iff.mpr (ne_of_gt (bot_le.trans_lt h)))
  refine ⟨Fresh.source (C := C) fun f => ?_⟩
  by_contra! e
  exact h.not_ge ((Order.cof_le (s := Set.range f) fun i => by
    obtain ⟨k, hk⟩ := e i; exact ⟨_, ⟨k, rfl⟩, hk⟩).trans mk_range_le)

def horizonCount (n : ℕ) : ℕ :=
  let d : ℕ := 2 ^ (2 ^ (n ^ (510000000 + 1)))
  Nat.ceil (Real.exp (Real.exp ((57 / 100000) * Real.log d)))

theorem horizonCount_pos (n : ℕ) : 0 < horizonCount n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

def rootCount (n : ℕ) :=
  Nat.findGreatest (fun d => d ^ (n + 1) ≤ max n (horizonCount n)) (max n (horizonCount n))

theorem le_rootCount {n d : ℕ} (h : d ^ (n + 1) ≤ max n (horizonCount n)) :
    d ≤ rootCount n := by
  have : d ≤ d ^ (n + 1) := Nat.le_self_pow (by omega) _
  exact Nat.le_findGreatest (this.trans h) h

theorem rootCount_pos (n : ℕ) : 0 < rootCount n := le_rootCount (d := 1) (by
  rw [one_pow]
  exact le_trans (horizonCount_pos _) (le_max_right ..))

theorem root_pow (n : ℕ) : rootCount n ^ (n + 1) ≤ max n (horizonCount n) :=
  Nat.findGreatest_spec (P := fun d => d ^ (n + 1) ≤ max n (horizonCount n)) (Nat.zero_le _) (by simp)

/-- The index set, also the type of old stages. -/
abbrev Requests := ℕ → ℕ

def source : Source Requests := Classical.choice (Source.exists Requests)

abbrev Coor := source.Coord
local instance : LinearOrder Coor := source.order
local instance : Nonempty Coor := source.nonempty
abbrev Outer := Coor → Finset Requests

structure World where
  head : Plane.Sample
  outer : Outer

def World.idx (w : World) := w.head.idx

def uf : Ultrafilter World := source.uf.bind fun out => Plane.uf.map fun head => ⟨head, out⟩
abbrev full : Filter World := ↑uf

theorem plane {p : Plane.Sample → Prop} (h : ∀ᶠ i in Plane.full, p i) :
    ∀ᶠ w in full, p w.head :=
  show ∀ᶠ _ in (source.uf : Filter Outer), ∀ᶠ i in Plane.full, p i from eventually_const.mpr h

theorem idx_ge (f : ℕ → ℕ) : ∀ᶠ w in full, f w.head.budget ≤ w.idx :=
  plane (Plane.idx_ge f)

structure Sample where
  head : Plane.Sample
  z : ℕ

def Sample.idx (s : Sample) := s.head.idx

structure Stage where
  horizon : Plane.Stage
  z : World → ℕ
  coord : Coor
  exponent : ℕ → ℕ
  size (w : World) : z w < rootCount w.idx ^ exponent w.head.outer
  depends (s : Plane.Sample) (a b : Outer) : (∀ i ≤ coord, a i = b i) → z ⟨s, a⟩ = z ⟨s, b⟩

/-- Visible information. -/
def trim (j : Stage) (w : World) : Sample :=
  ⟨Plane.trim j.horizon w.head, j.z w⟩

namespace Stage

instance : Preorder Stage where
  le i j := ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i
  le_refl _ := ⟨id, .rfl⟩
  le_trans i j k h g := by
    obtain ⟨r, e⟩ := h
    obtain ⟨s, d⟩ := g
    exact ⟨r ∘ s, (e.and d).mono fun _ p => (congrArg r p.2).trans p.1⟩

theorem le_iff {i j : Stage} : i ≤ j ↔ ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i := Iff.rfl

def bare (s : Plane.Stage) : Stage :=
  ⟨s, fun _ => 0, Classical.ofNonempty, fun _ => 0, by simp, by simp⟩

def first := bare .first

private theorem coding (m b : ℕ) (e : Fin m → ℕ) :
    ∃ (enc : (Fin m → ℕ) → ℕ) (dec : ℕ → ℕ → ℕ), ∀ a, (∀ i, a i < b ^ (e i)) →
      enc a < b ^ (∑ i, e i) ∧ ∀ i : Fin m, dec (enc a) i.val = a i := by
  classical
  have : Fintype.card (∀ i, Fin (b ^ (e i))) = b ^ (∑ i, e i) := by
    simp [Finset.prod_pow_eq_pow_sum]
  let f := Fintype.equivFinOfCardEq this
  refine ⟨fun a => if h : ∀ i, a i < _ then (f fun i => ⟨_, h i⟩).val else 0,
    fun z i => if h : z < _ ∧ i < m then (f.symm ⟨z, h.1⟩ ⟨i, h.2⟩).val else 0, ?_⟩
  intro a h; simp [h]

theorem sequence_bound (js : ℕ → Stage) : ∃ t, ∀ n, js n ≤ t := by
  obtain ⟨s, hs⟩ := Plane.Stage.sequence_bound fun n => (js n).horizon
  obtain ⟨c, hc⟩ := source.after fun f => (js (f 0)).coord
  let e (m : ℕ) (i : Fin m) := (js i.val).exponent m
  choose enc dec spec using fun m n => coding m (rootCount n) (e m)
  let zs (w : World) (i : Fin w.head.outer) := (js i.val).z w
  have good (w : World) (i) : zs w i < rootCount w.idx ^ e w.head.outer i := Stage.size ..
  let t : Stage := {
    horizon := s
    coord := c
    exponent := fun m => ∑ i, e m i
    z := fun w => enc _ w.idx (zs w)
    size := fun w => (spec _ _ _ (good w)).1
    depends := fun s a b h => congrArg _ (funext fun i =>
      (js i.val).depends _ a b fun _ g => h _ (g.trans (hc fun _ => i.val).le)) }
  refine ⟨t, fun n => ⟨fun x => ⟨Plane.trim (js n).horizon x.head,
    dec x.head.outer x.idx x.z n⟩, ?_⟩⟩
  filter_upwards [plane (Plane.Stage.le_iff.mp (hs n)), plane (Plane.outer_ge (n + 1))] with w h k
  exact congrArg₂ Sample.mk (Plane.trim_trim h)
    ((spec _ _ _ (good w)).2 ⟨n, k⟩)

theorem joint_exists (s t : Stage) : ∃ u, s ≤ u ∧ t ≤ u :=
  let ⟨_, h⟩ := sequence_bound fun | 0 => s | _ => t
  ⟨_, h 0, h 1⟩

def joint (s t : Stage) := (joint_exists s t).choose

theorem le_joint_left (s t : Stage) : s ≤ s.joint t :=
  (joint_exists s t).choose_spec.1

theorem le_joint_right (s t : Stage) : t ≤ s.joint t :=
  (joint_exists s t).choose_spec.2

end Stage
end ShelfModel

end Conjectures.Bsd.ShaAvArenaV2
