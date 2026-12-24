import Mathlib

/-!
Pure zero-sugar, transparent bounded-history small-saturated NSA base
adapted from OAI/NumberTheory/RankCircuits/NSA/{Fresh,Shelf,RootCount,Hull,Boot}.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA.NSA

universe u v w

open Filter Classical

def horizonCount (n : ℕ) : ℕ :=
  let d : ℕ := 2 ^ (2 ^ (n ^ (510000000 + 1)))
  ⌈Real.exp (Real.exp ((57 / 100000 : ℝ) * Real.log d))⌉₊

lemma horizonCount_pos (n : ℕ) : 0 < horizonCount n :=
  Nat.ceil_pos.mpr (Real.exp_pos _)

namespace ShelfModel

def rootCount (n : ℕ) : ℕ :=
  Nat.findGreatest (fun d => d ^ (n + 1) ≤ max n (horizonCount n)) (max n (horizonCount n))

lemma le_rootCount {n d : ℕ} (h : d ^ (n + 1) ≤ max n (horizonCount n)) :
    d ≤ rootCount n := by
  have hd : d ≤ d ^ (n + 1) := Nat.le_self_pow (by omega) _
  exact Nat.le_findGreatest (hd.trans h) h

lemma rootCount_pos (n : ℕ) : 0 < rootCount n :=
  le_rootCount (d := 1) (by
    rw [one_pow]
    exact le_trans (horizonCount_pos _) (le_max_right ..))

lemma root_pow (n : ℕ) : rootCount n ^ (n + 1) ≤ max n (horizonCount n) :=
  Nat.findGreatest_spec (P := fun d => d ^ (n + 1) ≤ max n (horizonCount n))
    (Nat.zero_le _) (by simp)

structure Source (K : Type) where
  Coord : Type
  ord : LinearOrder Coord
  ne : Nonempty Coord
  after (f : K → Coord) : ∃ i, ∀ k, f k < i
  uf : Ultrafilter (Coord → Finset K)
  fresh (i : Coord) (p : Finset K → (Coord → Finset K) → Prop)
    (hp : ∀ a x y, (∀ j < i, x j = y j) → (p a x ↔ p a y))
    (s : Finset K)
    (win : ∀ a ≥ s, ∀ᶠ x in uf, p a x) : ∀ᶠ x in uf, p (x i) x

namespace Fresh

variable {K C : Type} [LinearOrder C] [WellFoundedLT C]

abbrev U (C K : Type) := Ultrafilter (C → Finset K)

def addCoord (i : C) (u : U C K) : U C K :=
  (Ultrafilter.of (atTop : Filter (Finset K))).bind fun a =>
    u.map fun x => Function.update x i a

def combine {I : Type} [LinearOrder I] (f : I → U C K) : U C K :=
  if _h : Nonempty I then (Ultrafilter.of atTop).bind f
  else (pure (fun _ => ∅) : Ultrafilter _)

def before (j : C) : U C K :=
  WellFounded.fix wellFounded_lt (C := fun _ => U C K) (fun j prev =>
    combine (fun i : {i // i < j} => addCoord i.1 (prev i.1 i.2))) j

def through (i : C) : U C K := addCoord i (before i)

lemma combine_ok {I : Type} [LinearOrder I] (p : (C → Finset K) → Prop)
    (f : I → U C K) (g : U C K) (i : I)
    (h : ∀ j ≥ i, (∀ᶠ x in f j, p x) ↔ (∀ᶠ x in g, p x)) :
    (∀ᶠ x in combine f, p x) ↔ (∀ᶠ x in g, p x) := by
  have hne : Nonempty I := ⟨i⟩
  rw [combine, dif_pos hne]
  change (∀ᶠ j in Ultrafilter.of (atTop (α := I)), ∀ᶠ x in f j, p x) ↔ _
  rw [eventually_congr ((eventually_atTop.mpr ⟨i, h⟩).filter_mono (Ultrafilter.of_le _)),
    eventually_const]

lemma before_eq (j : C) :
    (before j : U C K) = combine (fun i : {i // i < j} => through i.1) :=
  WellFounded.fix_eq ..

lemma through_same (i : C) (p : (C → Finset K) → Prop)
    (hp : ∀ x y, (∀ k < i, x k = y k) → (p x ↔ p y)) :
    (∀ᶠ x in (through i : U C K), p x) ↔ (∀ᶠ x in (before i : U C K), p x) := by
  change (∀ᶠ a in Ultrafilter.of (atTop (α := Finset K)),
    ∀ᶠ x in (before i : U C K), p (Function.update x i a)) ↔ _
  simp only [show ∀ x a, p (Function.update x i a) ↔ p x from
    fun _ _ => hp _ _ fun _ h => Function.update_of_ne h.ne _ _, eventually_const]

lemma same (i : C) (p : (C → Finset K) → Prop)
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

def mkSource [Nonempty C] (after : ∀ f : K → C, ∃ i, ∀ k, f k < i) : Source K where
  Coord := C
  ord := inferInstance
  ne := inferInstance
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

lemma source_exists (K : Type) [Infinite K] : Nonempty (Source K) := by
  let C := ((2 : Cardinal) ^ Cardinal.mk K).ord.ToType
  have h : Cardinal.mk K < Order.cof C := by
    rw [Ordinal.cof_toType]
    exact Cardinal.lt_cof_ord_power (Cardinal.aleph0_le_mk K) (by norm_cast : (1 : Cardinal) < 2)
  haveI : Nonempty C := not_isEmpty_iff.mp
    (mt Order.cof_eq_zero_iff.mpr (ne_of_gt (bot_le.trans_lt h)))
  refine ⟨Fresh.mkSource (C := C) fun f => ?_⟩
  by_contra! e
  exact h.not_ge ((Order.cof_le (s := Set.range f) fun i => by
    obtain ⟨k, hk⟩ := e i; exact ⟨_, ⟨k, rfl⟩, hk⟩).trans Cardinal.mk_range_le)

def Alphabet : ℕ → Type
  | 0 => ℕ
  | n + 1 => Set (Alphabet n)

def Letter := Σ n, Alphabet n
abbrev Scroll := List Letter

namespace Plane

structure Sample where
  outer : ℕ
  budget : ℕ
  idx : ℕ
  tape : List (List Scroll)

def Stage := ℕ → ℕ
def Stage.at (s : Stage) : ℕ → ℕ := s
def Stage.first : Stage := fun _ => 0

def trim (s : Stage) (i : Sample) : Sample :=
  { i with tape := i.tape.take (s.at i.outer) }

lemma trim_trim {s t : Stage} {i : Sample} (h : s.at i.outer ≤ t.at i.outer) :
    trim s (trim t i) = trim s i := by
  simp only [trim, List.take_take, min_eq_left h]

def tapeAux (a b c : ℕ) (l : List (Sample → Scroll)) : ℕ → List (List Scroll)
  | 0 => []
  | n + 1 =>
    let t := tapeAux a b c l n
    t ++ [l.map fun f => f ⟨a, b, c, t⟩]

private lemma tapeAux_length {a b c l} (n : ℕ) :
    (tapeAux a b c l n).length = n := by
  induction n <;> simp [tapeAux, *]

private lemma tapeAux_take {a b c l} {n m : ℕ} (h : m ≤ n) :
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

def uf : Ultrafilter Sample :=
  Ultrafilter.map sample (Ultrafilter.of atTop)

abbrev full : Filter Sample := ↑uf

private lemma often {P : Sample → Prop} (y : Input)
    (h : ∀ x, y ≤ x → P (sample x)) : ∀ᶠ i in full, P i :=
  ((eventually_ge_atTop y).mono h).filter_mono (Ultrafilter.of_le _)

lemma outer_ge (n : ℕ) : ∀ᶠ i in full, n ≤ i.outer :=
  often (n, id, ∅, id) fun _ h => h.1

lemma budget_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.outer ≤ i.budget :=
  often (0, f, ∅, id) fun _ h => le_trans (h.2.1 _) (le_max_left ..)

lemma idx_ge (f : ℕ → ℕ) : ∀ᶠ i in full, f i.budget ≤ i.idx :=
  often (0, id, ∅, f) fun _ h => h.2.2.2 _

instance : Preorder Stage where
  le s t := ∀ n, s.at n ≤ t.at n
  le_refl _ _ := le_rfl
  le_trans _ _ _ h g n := (h n).trans (g n)

end Plane

abbrev Requests := ℕ → ℕ

def source : Source Requests := Classical.choice (source_exists Requests)

abbrev Coor := source.Coord
abbrev Outer := Coor → Finset Requests

structure World where
  head : Plane.Sample
  outer : Outer

def World.idx (w : World) : ℕ := w.head.idx

def uf : Ultrafilter World :=
  source.uf.bind fun out => Plane.uf.map fun head => ⟨head, out⟩

abbrev full : Filter World := ↑uf

lemma plane_ev {p : Plane.Sample → Prop} (h : ∀ᶠ i in Plane.full, p i) :
    ∀ᶠ w in full, p w.head :=
  show ∀ᶠ _ in (source.uf : Filter Outer), ∀ᶠ i in Plane.full, p i from
    eventually_const.mpr h

lemma idx_ge (f : ℕ → ℕ) : ∀ᶠ w in full, f w.head.budget ≤ w.idx :=
  plane_ev (Plane.idx_ge f)

structure Sample where
  head : Plane.Sample
  z : ℕ

def Sample.idx (s : Sample) : ℕ := s.head.idx

structure Stage where
  horizon : Plane.Stage
  z : World → ℕ
  coord : Coor
  exponent : ℕ → ℕ
  size (w : World) : z w < rootCount w.idx ^ exponent w.head.outer
  depends (s : Plane.Sample) (a b : Outer) :
    (letI := source.ord; ∀ i ≤ coord, a i = b i) → z ⟨s, a⟩ = z ⟨s, b⟩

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

lemma le_iff {i j : Stage} : i ≤ j ↔ ∃ r : Sample → Sample, r ∘ trim j =ᶠ[full] trim i :=
  Iff.rfl

def bare (s : Plane.Stage) : Stage :=
  ⟨s, fun _ => 0, Classical.choice source.ne, fun _ => 0, by simp, by simp⟩

def first : Stage := bare Plane.Stage.first

private lemma coding (m b : ℕ) (e : Fin m → ℕ) :
    ∃ (enc : (Fin m → ℕ) → ℕ) (dec : ℕ → ℕ → ℕ), ∀ a, (∀ i, a i < b ^ (e i)) →
      enc a < b ^ (∑ i, e i) ∧ ∀ i : Fin m, dec (enc a) i.val = a i := by
  have hcard : Fintype.card (∀ i, Fin (b ^ (e i))) = b ^ (∑ i, e i) := by
    simp [Finset.prod_pow_eq_pow_sum]
  let f := Fintype.equivFinOfCardEq hcard
  refine ⟨fun a => if h : ∀ i, a i < _ then (f fun i => ⟨_, h i⟩).val else 0,
    fun z i => if h : z < _ ∧ i < m then (f.symm ⟨z, h.1⟩ ⟨i, h.2⟩).val else 0, ?_⟩
  intro a h; simp [h]

lemma sequence_bound (js : ℕ → Stage) : ∃ t : Stage, ∀ n, js n ≤ t := by
  letI : LinearOrder Coor := source.ord
  let s : Plane.Stage := fun k => (Finset.range (k + 1)).sup (fun n => (js n).horizon.at k)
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
    depends := fun sp a b h => congrArg _ (funext fun i =>
      (js i.val).depends _ a b fun j g => h j (g.trans (hc fun _ => i.val).le)) }
  refine ⟨t, fun n => ⟨fun x => ⟨Plane.trim (js n).horizon x.head,
    dec x.head.outer x.idx x.z n⟩, ?_⟩⟩
  filter_upwards [plane_ev (Plane.outer_ge (n + 1))] with w k
  have hs_le : (js n).horizon.at w.head.outer ≤ s.at w.head.outer :=
    Finset.le_sup (f := fun m => (js m).horizon.at w.head.outer)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_succ_le k)))
  exact congrArg₂ Sample.mk (Plane.trim_trim hs_le)
    ((spec _ _ _ (good w)).2 ⟨n, k⟩)

lemma joint_exists (s t : Stage) : ∃ u, s ≤ u ∧ t ≤ u :=
  let ⟨u, h⟩ := sequence_bound fun | 0 => s | _ => t
  ⟨u, h 0, h 1⟩

def joint (s t : Stage) : Stage := (joint_exists s t).choose
lemma le_joint_left (s t : Stage) : s ≤ s.joint t := (joint_exists s t).choose_spec.1
lemma le_joint_right (s t : Stage) : t ≤ s.joint t := (joint_exists s t).choose_spec.2

end Stage
end ShelfModel

open ShelfModel

abbrev base (j : Stage) : Filter Sample := ↑(uf.map (trim j))

structure Reidx (j : Stage) where
  stage : Stage
  run : Sample → Sample
  le : j ≤ stage
  eqv : (run ∘ trim stage) =ᶠ[full] trim j

instance (j : Stage) : CoeFun (Reidx j) (fun _ => Sample → Sample) := ⟨Reidx.run⟩

def Reidx.grow {j k : Stage} (h : j ≤ k) : Reidx j :=
  ⟨k, (Stage.le_iff.mp h).choose, h, (Stage.le_iff.mp h).choose_spec⟩

def Reidx.comp {j : Stage} (p : Reidx j) (q : Reidx p.stage) : Reidx j :=
  ⟨q.stage, fun i => p (q i), p.le.trans q.le,
   (p.eqv.and q.eqv).mono fun _ h => (congrArg p h.2).trans h.1⟩

lemma reindex_of_eventually {j : Stage} {p : Sample → Prop} (h : ∀ᶠ i in base j, p i) :
    ∃ r : Reidx j, r.stage = j ∧ ∀ i, p (r i) := by
  obtain ⟨k, hk⟩ := h.exists
  change ∀ᶠ i in full, p (trim j i) at h
  refine ⟨⟨j, fun i => if p i then i else k, le_rfl,
    h.mono fun _ hi => ite_eq_left hi⟩, rfl, fun i => ?_⟩
  change p (if p i then i else k)
  split_ifs with hp
  · exact hp
  · exact hk

namespace GermKit

def G (α : Type u) :=
  {d : Germ full α // ∃ (j : Stage) (x : Sample → α), (↑(x ∘ trim j) : Germ full α) = d}

def g (j : Stage) {α : Type u} (x : Sample → α) : G α :=
  ⟨↑(x ∘ trim j), j, x, rfl⟩

lemma geq {j : Stage} {α : Type u} {x y : Sample → α} :
    g j x = g j y ↔ x =ᶠ[base j] y :=
  Subtype.val_injective.eq_iff.symm.trans Germ.coe_eq

lemma g_surj (α : Type u) (d : G α) : ∃ j x, g j x = d :=
  let ⟨_, _, h⟩ := d.property
  ⟨_, _, Subtype.ext h⟩

lemma g_reidx {j : Stage} {α : Type u} (r : Reidx j) (x : Sample → α) :
    g r.stage (fun i => x (r i)) = g j x :=
  Subtype.ext (Germ.coe_eq.mpr (r.eqv.mono fun _ => congrArg x))

def support {α : Type u} (d : G α) : Stage := (g_surj _ d).choose

lemma support_le {j : Stage} {α : Type u} {d : G α} (h : support d ≤ j) :
    ∃ x, g j x = d :=
  let ⟨x, e⟩ := (g_surj _ d).choose_spec
  ⟨_, (g_reidx (.grow h) x).trans e⟩

lemma pair_surj {α : Type u} {β : Type v} (a : G α) (b : G β) :
    ∃ j x y, g j x = a ∧ g j y = b :=
  let ⟨_, h⟩ := support_le (Stage.le_joint_left (support a) (support b))
  let ⟨_, h'⟩ := support_le (Stage.le_joint_right (support a) (support b))
  ⟨_, _, _, h, h'⟩

def G.map {α : Type u} {β : Type v} (f : α → β) (a : G α) : G β :=
  ⟨Germ.map f a.1, by obtain ⟨k, x, rfl⟩ := g_surj _ a; exact ⟨k, f ∘ x, rfl⟩⟩

def G.map₂ {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ)
    (a : G α) (b : G β) : G γ :=
  ⟨Germ.map₂ f a.1 b.1, by
    obtain ⟨k, x, y, rfl, rfl⟩ := pair_surj a b
    exact ⟨k, fun i => f (x i) (y i), rfl⟩⟩

def gc (α : Type u) (x : α) : G α := g Stage.first fun _ => x

lemma gc_inj (α : Type u) : Function.Injective (gc α) :=
  fun _ _ h => (geq.mp h).exists.choose_spec

structure D where
  type : Type u
  val : type

lemma dyn_inj {α : Type u} : Function.Injective (D.mk α) :=
  fun _ _ h => eq_of_heq (D.mk.inj h).2

def tok (d : G D) : G (Type u) := G.map D.type d

def pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) : G D :=
  g j fun i => ⟨_, x i⟩

lemma pay_eq {j : Stage} {α : Sample → Type u} {x y : ∀ i, α i} :
    pay j x = pay j y ↔ ∀ᶠ i in base j, x i = y i :=
  geq.trans ⟨fun h => h.mono fun _ h => dyn_inj h, fun h => h.mono fun _ => congrArg _⟩

lemma tok_pay (j : Stage) {α : Sample → Type u} (x : ∀ i, α i) :
    tok (pay j x) = g j α := rfl

lemma exists_pay_here {j : Stage} {α : Sample → Type u} {d : G D} (h : tok d = g j α)
    (hs : support d ≤ j) :
    ∃ r : Reidx j, r.stage = j ∧ ∃ x : ∀ i, α (r i), pay r.stage x = d := by
  obtain ⟨d, rfl⟩ := support_le hs
  have h' : (fun i => (d i).type) =ᶠ[base j] α := geq.mp h
  obtain ⟨r, hj, hr⟩ := reindex_of_eventually h'
  refine ⟨r, hj, fun i => cast (hr i) (d (r i)).val, Eq.trans ?_ (g_reidx r d)⟩
  apply geq.mpr
  apply Filter.Eventually.of_forall
  intro i
  exact (D.mk.injEq ..).mpr ⟨(hr i).symm, cast_heq ..⟩

lemma exists_pay {j : Stage} {α : Sample → Type u} {d : G D} (h : tok d = g j α) :
    ∃ r : Reidx j, ∃ x : ∀ i, α (r i), pay r.stage x = d := by
  let p := Reidx.grow (Stage.le_joint_left j (support d))
  obtain ⟨r, _, x, e⟩ := exists_pay_here (h.trans (g_reidx p α).symm) (Stage.le_joint_right ..)
  exact ⟨p.comp r, x, e⟩

def Fiber (A : G (Type u)) := {d : G D // tok d = A}

instance (A : G (Type u)) : Small.{u} (Fiber A) := by
  obtain ⟨j, α, rfl⟩ := g_surj _ A
  let f : (Σ r : Reidx j, ∀ i, α (r i)) → Fiber (g j α) :=
    fun p => ⟨pay p.1.stage p.2, (tok_pay p.1.stage p.2).trans (g_reidx p.1 α)⟩
  apply small_of_surjective (f := f)
  rintro ⟨d, hd⟩
  obtain ⟨r, x, hx⟩ := exists_pay hd
  exact ⟨⟨r, x⟩, Subtype.ext hx⟩

def payC (α : Type u) (x : G α) : G D := G.map (D.mk α) x

lemma payC_tok (α : Type u) (x : G α) : tok (payC α x) = gc _ α := by
  obtain ⟨_, _, rfl⟩ := g_surj _ x; rfl

def payCEquiv (α : Type u) : G α ≃ Fiber (gc _ α) :=
  Equiv.ofBijective (fun x => ⟨payC α x, payC_tok α x⟩) (by
    constructor
    · intro x y h
      obtain ⟨_, x, y, rfl, rfl⟩ := pair_surj x y
      exact geq.mpr (pay_eq.mp (congrArg Subtype.val h))
    · rintro ⟨d, hd⟩
      obtain ⟨r, x, hx⟩ := exists_pay hd
      exact ⟨g r.stage x, Subtype.ext hx⟩)

inductive U (α : Type u)
  | standard (x : α)
  | exotic (d : G α) (new : ∀ x, d ≠ gc α x)

def image {α : Type u} : U α → G α
  | .standard x => gc α x
  | .exotic x _ => x

lemma image_bijective (α : Type u) : Function.Bijective (@image α) := by
  constructor
  · rintro (x | ⟨x, hx⟩) (y | ⟨y, hy⟩) h
    · exact congrArg U.standard (gc_inj _ h)
    · exact (hy x h.symm).elim
    · exact (hx y h).elim
    · exact (U.exotic.injEq ..).mpr h
  · intro d
    by_cases h : ∃ x, d = gc α x
    · obtain ⟨x, rfl⟩ := h; exact ⟨.standard x, rfl⟩
    · exact ⟨.exotic d (fun x he => h ⟨x, he⟩), rfl⟩

def imageEquiv (α : Type u) : U α ≃ G α := Equiv.ofBijective image (image_bijective α)

def Carrier : U (Type u) → Type u
  | .standard α => U α
  | .exotic d _ => Shrink.{u} (Fiber d)

def fiberEquiv : (I : U (Type u)) → Carrier I ≃ Fiber (image I)
  | .standard α => (imageEquiv α).trans (payCEquiv α)
  | .exotic d _ => (equivShrink (Fiber d)).symm

end GermKit

end Conjectures.Bsd.ErUpperMegaA.NSA
