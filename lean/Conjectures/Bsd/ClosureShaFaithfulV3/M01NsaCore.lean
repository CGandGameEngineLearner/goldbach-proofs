import Mathlib

/-!
Pure no-sugar, transparent bounded-history small-saturated NSA core
(faithful port of OAI.NumberTheory.RankCircuits.NSA.{Fresh,Shelf,RootCount,Hull,Boot,Internal,Cast,Algebra,Analytic}
and Grid.{Index,Array,Matrix}).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaFaithfulV3.NSA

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
    Finset.le_sup (f := fun m => (js m).horizon.at w.head.outer) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_succ_le k)))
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

abbrev Obj.{i} := GermKit.U (Type i)
abbrev Obj.El (I : Obj.{u}) : Type u := GermKit.Carrier I
instance : CoeSort Obj.{u} (Type u) := ⟨Obj.El⟩

abbrev fixed (α : Type u) : Obj.{u} := GermKit.U.standard α
abbrev Hy (α : Type u) := (fixed α).El

def std {α : Type u} (x : α) : Hy α := GermKit.U.standard x
def germ (j : Stage) {α : Type u} (x : Sample → α) : Hy α :=
  (GermKit.imageEquiv α).symm (GermKit.g j x)

def hyEquivG (α : Type u) : Hy α ≃ GermKit.G α := GermKit.imageEquiv α

def hyVal {α : Type u} (x : Hy α) : Germ full α := (hyEquivG α x).1

lemma hyVal_injective {α : Type u} : Function.Injective (@hyVal α) :=
  fun _ _ h => (hyEquivG α).injective (Subtype.ext h)

def hyLift1 {α : Type u} {β : Type v} (f : α → β) (x : Hy α) : Hy β :=
  (hyEquivG β).symm (GermKit.G.map f (hyEquivG α x))

def hyLift2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (x : Hy α) (y : Hy β) : Hy γ :=
  (hyEquivG γ).symm (GermKit.G.map₂ f (hyEquivG α x) (hyEquivG β y))

lemma hyVal_lift1 {α : Type u} {β : Type v} (f : α → β) (x : Hy α) :
    hyVal (hyLift1 f x) = Germ.map f (hyVal x) := by
  change ((hyEquivG β) ((hyEquivG β).symm (GermKit.G.map f (hyEquivG α x)))).1 = _
  rw [(hyEquivG β).apply_symm_apply]; rfl

lemma hyVal_lift2 {α : Type u} {β : Type v} {γ : Type w} (f : α → β → γ) (x : Hy α) (y : Hy β) :
    hyVal (hyLift2 f x y) = Germ.map₂ f (hyVal x) (hyVal y) := by
  change ((hyEquivG γ) ((hyEquivG γ).symm (GermKit.G.map₂ f (hyEquivG α x) (hyEquivG β y)))).1 = _
  rw [(hyEquivG γ).apply_symm_apply]; rfl

lemma hyVal_std {α : Type u} (x : α) : hyVal (std x) = (x : Germ full α) := rfl

def hyAll1 {α : Type u} (p : α → Prop) (x : Hy α) : Prop :=
  Germ.map p (hyVal x) = (True : Germ full Prop)

def hyRel2 {α : Type u} {β : Type v} (r : α → β → Prop) (x : Hy α) (y : Hy β) : Prop :=
  Germ.map₂ r (hyVal x) (hyVal y) = (True : Germ full Prop)

lemma hyRel2_iff {α : Type u} {β : Type v} (r : α → β → Prop) (x : Hy α) (y : Hy β) :
    hyRel2 r x y ↔ Filter.Germ.LiftRel r (hyVal x) (hyVal y) := by
  change Germ.map₂ r (hyVal x) (hyVal y) = (↑(fun _ : World => True) : Germ full Prop) ↔ _
  obtain ⟨jx, xx, hx⟩ := GermKit.g_surj α (hyEquivG α x)
  obtain ⟨jy, yy, hy⟩ := GermKit.g_surj β (hyEquivG β y)
  have hvx : hyVal x = (xx ∘ trim jx : Germ full α) := congrArg Subtype.val hx.symm
  have hvy : hyVal y = (yy ∘ trim jy : Germ full β) := congrArg Subtype.val hy.symm
  rw [hvx, hvy, Germ.map₂_coe, Germ.coe_eq, Germ.liftRel_coe]
  exact ⟨fun h => h.mono fun _ hx => by simpa [Function.comp_apply] using hx,
    fun h => h.mono fun _ hx => by simpa [Function.comp_apply] using hx⟩

abbrev HNat := Hy ℕ
abbrev HInt := Hy ℤ
abbrev HRat := Hy ℚ
abbrev HReal := Hy ℝ
abbrev HComplex := Hy ℂ

def objOfSeq (j : Stage) (α : Sample → Type u) : Obj.{u} :=
  (GermKit.imageEquiv (Type u)).symm (GermKit.g j α)

def repStage (I : Obj.{u}) : Stage := (GermKit.g_surj _ (GermKit.image I)).choose
def repSeq (I : Obj.{u}) : Sample → Type u :=
  (GermKit.g_surj _ (GermKit.image I)).choose_spec.choose

def Arr (A : Obj.{u}) (B : Obj.{v}) : Obj.{max u v} :=
  let j := (repStage A).joint (repStage B)
  let α := (GermKit.support_le (Stage.le_joint_left (repStage A) (repStage B))).choose
  let β := (GermKit.support_le (Stage.le_joint_right (repStage A) (repStage B))).choose
  objOfSeq j fun i => α i → β i

def ProdObj (A : Obj.{u}) (B : Obj.{v}) : Obj.{max u v} :=
  let j := (repStage A).joint (repStage B)
  let α := (GermKit.support_le (Stage.le_joint_left (repStage A) (repStage B))).choose
  let β := (GermKit.support_le (Stage.le_joint_right (repStage A) (repStage B))).choose
  objOfSeq j fun i => α i × β i

def HFin (d : HNat) : Obj.{0} :=
  let j := (GermKit.g_surj _ (hyEquivG ℕ d)).choose
  let x := (GermKit.g_surj _ (hyEquivG ℕ d)).choose_spec.choose
  objOfSeq j fun i => Fin (x i)

def IPred (A : Obj.{u}) : Obj.{u} := Arr A (fixed Prop)

def HMatrix (I : Obj.{u}) (J : Obj.{v}) (R : Type w) : Obj.{max u v w} :=
  let j := (repStage I).joint (repStage J)
  let α := (GermKit.support_le (Stage.le_joint_left (repStage I) (repStage J))).choose
  let β := (GermKit.support_le (Stage.le_joint_right (repStage I) (repStage J))).choose
  objOfSeq j fun i => Matrix (α i) (β i) R

def Truth (p : Hy Prop) : Prop :=
  hyVal p = (True : Germ full Prop)

def IsHFinite (A : Obj.{u}) : Prop :=
  Germ.map (fun α : Type u => Finite α) (GermKit.image A).1 = (True : Germ full Prop)

abbrev HFinite (A : Obj.{u}) : Prop := IsHFinite A

def hcard (A : Obj.{u}) : HNat :=
  (hyEquivG ℕ).symm (GermKit.G.map Nat.card (GermKit.image A))

def PowTwo (n : HNat) : Prop :=
  hyAll1 (fun m : ℕ => ∃ l : ℕ, m = 2 ^ l) n

def SmallPort (A : Obj.{0}) (n : HNat) : Prop :=
  PowTwo (hcard A) ∧ ∃ k : ℕ, hyRel2 (· ≤ ·) (hcard A) (hyLift1 (fun m : ℕ => m ^ k) n)

class HIdx (I : Obj.{u}) where
  idxFin : (objOfSeq (repStage I) (fun i => Fintype (repSeq I i))).El
  idxDec : (objOfSeq (repStage I) (fun i => DecidableEq (repSeq I i))).El

def hnatToReal (n : HNat) : HReal := hyLift1 (Nat.cast : ℕ → ℝ) n
def hintToReal (z : HInt) : HReal := hyLift1 (Int.cast : ℤ → ℝ) z
def hnatToInt (n : HNat) : HInt := hyLift1 (Nat.cast : ℕ → ℤ) n
def hrealToComplex (x : HReal) : HComplex := hyLift1 (Complex.ofReal : ℝ → ℂ) x
def hpowInt (K : Type) [Field K] (x : Hy K) (k : HInt) : Hy K := hyLift2 (fun a b => a ^ b) x k
def hlog (x : HReal) : HReal := hyLift1 Real.log x
def hexp (x : HReal) : HReal := hyLift1 Real.exp x

private lemma hy_op3 {α : Type u} {a b c : Hy α} {f : α → α → α}
    (h : ∀ x y z, f (f x y) z = f x (f y z)) :
    hyLift2 f (hyLift2 f a b) c = hyLift2 f a (hyLift2 f b c) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y =>
      induction hyVal c using Germ.inductionOn with
      | _ z => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w) (z w))

private lemma hy_comm {α : Type u} {a b : Hy α} {f : α → α → α}
    (h : ∀ x y, f x y = f y x) :
    hyLift2 f a b = hyLift2 f b a := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w))

private lemma hy_std_l {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f c x = x) : hyLift2 f (std c) a = a := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_std_r {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f x c = x) : hyLift2 f a (std c) = a := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_zero_l {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f c x = c) : hyLift2 f (std c) a = std c := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_zero_r {α : Type u} {c : α} {a : Hy α} {f : α → α → α}
    (h : ∀ x, f x c = c) : hyLift2 f a (std c) = std c := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_distrib_l {α : Type u} {a b c : Hy α} {m add : α → α → α}
    (h : ∀ x y z, m x (add y z) = add (m x y) (m x z)) :
    hyLift2 m a (hyLift2 add b c) = hyLift2 add (hyLift2 m a b) (hyLift2 m a c) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y =>
      induction hyVal c using Germ.inductionOn with
      | _ z => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w) (z w))

private lemma hy_distrib_r {α : Type u} {a b c : Hy α} {m add : α → α → α}
    (h : ∀ x y z, m (add x y) z = add (m x z) (m y z)) :
    hyLift2 m (hyLift2 add a b) c = hyLift2 add (hyLift2 m a c) (hyLift2 m b c) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2, hyVal_lift2]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y =>
      induction hyVal c using Germ.inductionOn with
      | _ z => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w) (z w))

private lemma hy_inv_r {α : Type u} {c : α} {a : Hy α} {f : α → α → α} {inv : α → α}
    (h : ∀ x, f (inv x) x = c) : hyLift2 f (hyLift1 inv a) a = std c := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift1, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_1_eq_2 {α : Type u} {a : Hy α} {f : α → α} {g : α → α → α} {h1 : α → α}
    (h : ∀ x, f x = g (h1 x) x) : hyLift1 f a = hyLift2 g (hyLift1 h1 a) a := by
  apply hyVal_injective
  rw [hyVal_lift1, hyVal_lift2, hyVal_lift1]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_1_eq_c {α : Type u} {c : α} {a : Hy α} {f : α → α}
    (h : ∀ x, f x = c) : hyLift1 f a = std c := by
  apply hyVal_injective
  rw [hyVal_lift1, hyVal_std]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_1_eq_11 {α : Type u} {a : Hy α} {f g h1 : α → α}
    (h : ∀ x, f x = g (h1 x)) : hyLift1 f a = hyLift1 g (hyLift1 h1 a) := by
  apply hyVal_injective
  rw [hyVal_lift1, hyVal_lift1, hyVal_lift1]
  induction hyVal a using Germ.inductionOn with
  | _ x => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w))

private lemma hy_2_eq_21 {α : Type u} {a b : Hy α} {f g : α → α → α} {h1 : α → α}
    (h : ∀ x y, f x y = g x (h1 y)) : hyLift2 f a b = hyLift2 g a (hyLift1 h1 b) := by
  apply hyVal_injective
  rw [hyVal_lift2, hyVal_lift2, hyVal_lift1]
  induction hyVal a using Germ.inductionOn with
  | _ x =>
    induction hyVal b using Germ.inductionOn with
    | _ y => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => h (x w) (y w))

private lemma hy_std_ne {α : Type u} {a b : α} (h : a ≠ b) : std a ≠ std b := fun eq =>
  h (Germ.coe_eq.mp (congrArg hyVal eq)).exists.choose_spec

instance instFieldHReal : Field HReal where
  add := hyLift2 (· + ·)
  zero := std 0
  neg := hyLift1 Neg.neg
  sub := hyLift2 (· - ·)
  mul := hyLift2 (· * ·)
  one := std 1
  inv := hyLift1 Inv.inv
  div := hyLift2 (· / ·)
  nsmul := fun n a => hyLift1 (fun x : ℝ => n • x) a
  zsmul := fun n a => hyLift1 (fun x : ℝ => n • x) a
  npow := fun n a => hyLift1 (fun x : ℝ => x ^ n) a
  zpow := fun n a => hyLift1 (fun x : ℝ => x ^ n) a
  natCast := fun n => std (n : ℝ)
  intCast := fun z => std (z : ℝ)
  nnratCast := fun q => std (q : ℝ)
  ratCast := fun q => std (q : ℝ)
  nnqsmul := fun q a => hyLift1 (fun x : ℝ => q • x) a
  qsmul := fun q a => hyLift1 (fun x : ℝ => q • x) a; add_assoc := fun _ _ _ => hy_op3 add_assoc
  zero_add := fun _ => hy_std_l zero_add; add_zero := fun _ => hy_std_r add_zero
  nsmul_zero := fun _ => hy_1_eq_c zero_nsmul
  nsmul_succ := fun n _ => hy_1_eq_2 (fun x => by rw [add_smul, one_smul])
  sub_eq_add_neg := fun _ _ => hy_2_eq_21 sub_eq_add_neg
  zsmul_zero' := fun _ => hy_1_eq_c zero_zsmul
  zsmul_succ' := fun n _ => hy_1_eq_2 (SubNegMonoid.zsmul_succ' n)
  zsmul_neg' := fun n _ => hy_1_eq_11 (SubNegMonoid.zsmul_neg' n)
  neg_add_cancel := fun _ => hy_inv_r neg_add_cancel; add_comm := fun _ _ => hy_comm add_comm
  left_distrib := fun _ _ _ => hy_distrib_l left_distrib
  right_distrib := fun _ _ _ => hy_distrib_r right_distrib
  zero_mul := fun _ => hy_zero_l zero_mul
  mul_zero := fun _ => hy_zero_r mul_zero
  mul_assoc := fun _ _ _ => hy_op3 mul_assoc
  one_mul := fun _ => hy_std_l one_mul
  mul_one := fun _ => hy_std_r mul_one
  npow_zero := fun _ => hy_1_eq_c pow_zero
  npow_succ := fun n _ => hy_1_eq_2 (fun x => pow_succ x n)
  mul_comm := fun _ _ => hy_comm mul_comm
  natCast_zero := rfl
  natCast_succ := fun n => hyVal_injective (by
    change hyVal (std ((n + 1 : ℕ) : ℝ)) = hyVal (hyLift2 (· + ·) (std (n : ℝ)) (std (1 : ℝ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Nat.cast_succ n))
  intCast_ofNat := fun n => by
    change std ((Int.ofNat n : ℤ) : ℝ) = std (n : ℝ)
    simp
  intCast_negSucc := fun n => hyVal_injective (by
    change hyVal (std ((Int.negSucc n : ℤ) : ℝ)) = hyVal (hyLift1 Neg.neg (std ((n + 1 : ℕ) : ℝ)))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Int.cast_negSucc n))
  exists_pair_ne := ⟨std 0, std 1, hy_std_ne (by norm_num)⟩
  mul_inv_cancel := fun a ha => by
    apply hyVal_injective
    change hyVal (hyLift2 (· * ·) a (hyLift1 Inv.inv a)) = hyVal (std (1 : ℝ))
    rw [hyVal_lift2, hyVal_lift1, hyVal_std]
    induction h : hyVal a using Germ.inductionOn with
    | _ f =>
      have hne : ∀ᶠ w in full, f w ≠ 0 := by
        have hnot : ¬ (∀ᶠ w in full, f w = 0) :=
          fun he => ha (hyVal_injective (h.trans (Germ.coe_eq.mpr he)))
        exact (uf.mem_or_compl_mem {w | f w = 0}).resolve_left hnot
      exact Germ.coe_eq.mpr (hne.mono fun w hw => mul_inv_cancel₀ hw)
  inv_zero := hyVal_injective (by
    change hyVal (hyLift1 Inv.inv (std (0 : ℝ))) = hyVal (std (0 : ℝ))
    rw [hyVal_lift1, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => inv_zero))
  div_eq_mul_inv := fun _ _ => hy_2_eq_21 div_eq_mul_inv
  zpow_zero' := fun _ => hy_1_eq_c zpow_zero
  zpow_succ' := fun n _ => hy_1_eq_2 (DivInvMonoid.zpow_succ' n)
  zpow_neg' := fun n _ => hy_1_eq_11 (DivInvMonoid.zpow_neg' n)
  nnratCast_def := fun q => hyVal_injective (by
    change hyVal (std (q : ℝ)) = hyVal (hyLift2 (· / ·) (std (q.num : ℝ)) (std (q.den : ℝ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => NNRat.cast_def q))
  ratCast_def := fun q => hyVal_injective (by
    change hyVal (std (q : ℝ)) = hyVal (hyLift2 (· / ·) (std (q.num : ℝ)) (std (q.den : ℝ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Rat.cast_def q))
  nnqsmul_def := fun q a => by
    apply hyVal_injective
    change hyVal (hyLift1 (fun x : ℝ => q • x) a) = hyVal (hyLift2 (· * ·) (std (q : ℝ)) a)
    rw [hyVal_lift1, hyVal_lift2, hyVal_std]
    induction hyVal a using Germ.inductionOn with
    | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => NNRat.smul_def q (f w))
  qsmul_def := fun q a => by
    apply hyVal_injective
    change hyVal (hyLift1 (fun x : ℝ => q • x) a) = hyVal (hyLift2 (· * ·) (std (q : ℝ)) a)
    rw [hyVal_lift1, hyVal_lift2, hyVal_std]
    induction hyVal a using Germ.inductionOn with
    | _ f => exact Germ.coe_eq.mpr (Eventually.of_forall fun w => Rat.smul_def q (f w))

instance instLinearOrderHReal : LinearOrder HReal := by
  letI : LinearOrder (Germ full ℝ) :=
    { (inferInstance : PartialOrder (Germ full ℝ)) with
      le_total := fun a b => by
        induction a using Germ.inductionOn with
        | _ f =>
          induction b using Germ.inductionOn with
          | _ g =>
            rcases uf.mem_or_compl_mem {w | f w ≤ g w} with h | h
            · exact Or.inl (Germ.coe_le.mpr h)
            · exact Or.inr (Germ.coe_le.mpr (show ∀ᶠ w in full, g w ≤ f w from
                Filter.mem_of_superset h (fun w hw => le_of_not_ge (by exact hw : ¬ f w ≤ g w))))
      toDecidableLE := Classical.decRel _
      min := fun a b => if a ≤ b then a else b
      max := fun a b => if a ≤ b then b else a
      min_def := fun _ _ => rfl
      max_def := fun _ _ => rfl }
  exact LinearOrder.lift' hyVal hyVal_injective

instance instIsStrictOrderedRingHReal : IsStrictOrderedRing HReal :=
  { zero_le_one := by
      change hyVal (std (0 : ℝ)) ≤ hyVal (std (1 : ℝ))
      exact Germ.coe_le.mpr (Eventually.of_forall fun _ => zero_le_one), add_le_add_left := fun a b hab c => by
      have hab' : hyVal a ≤ hyVal b := hab
      exact show hyVal (hyLift2 (· + ·) a c) ≤ hyVal (hyLift2 (· + ·) b c) from by
        rw [hyVal_lift2, hyVal_lift2]
        revert hab'
        induction hyVal a using Germ.inductionOn with
        | _ fa =>
          induction hyVal b using Germ.inductionOn with
          | _ fb =>
            induction hyVal c using Germ.inductionOn with
            | _ fc =>
              intro h
              exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun _ hw => by dsimp only; linarith)
    le_of_add_le_add_left := fun a b c hab => by
      have hab' : hyVal (hyLift2 (· + ·) a b) ≤ hyVal (hyLift2 (· + ·) a c) := hab
      rw [hyVal_lift2, hyVal_lift2] at hab'
      exact show hyVal b ≤ hyVal c from by
        revert hab'
        induction hyVal a using Germ.inductionOn with
        | _ fa =>
          induction hyVal b using Germ.inductionOn with
          | _ fb =>
            induction hyVal c using Germ.inductionOn with
            | _ fc =>
              intro h
              exact Germ.coe_le.mpr ((Germ.coe_le.mp h).mono fun _ hw => le_of_add_le_add_left hw)
    mul_lt_mul_of_pos_left := fun a ha b c hbc => by
      change hyVal (hyLift2 (· * ·) a b) < hyVal (hyLift2 (· * ·) a c)
      rw [hyVal_lift2, hyVal_lift2]
      induction h_a : hyVal a using Germ.inductionOn with
      | _ fa =>
        induction h_b : hyVal b using Germ.inductionOn with
        | _ fb =>
          induction h_c : hyVal c using Germ.inductionOn with
          | _ fc =>
            have hfa : ∀ᶠ w in full, 0 < fa w := by
              have hle : ∀ᶠ w in full, 0 ≤ fa w := Germ.coe_le.mp (h_a ▸ le_of_lt ha)
              have hne : ∀ᶠ w in full, fa w ≠ 0 := by
                have hnot : ¬ (∀ᶠ w in full, fa w = 0) :=
                  fun he => (ne_of_gt ha) (hyVal_injective (h_a.trans (Germ.coe_eq.mpr he)))
                exact (uf.mem_or_compl_mem {w | fa w = 0}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2.symm
            have hbc' : ∀ᶠ w in full, fb w < fc w := by
              have hle : ∀ᶠ w in full, fb w ≤ fc w := Germ.coe_le.mp (h_b ▸ h_c ▸ le_of_lt hbc)
              have hne : ∀ᶠ w in full, fb w ≠ fc w := by
                have hnot : ¬ (∀ᶠ w in full, fb w = fc w) :=
                  fun he => (ne_of_lt hbc) (hyVal_injective (h_b.trans ((Germ.coe_eq.mpr he).trans h_c.symm)))
                exact (uf.mem_or_compl_mem {w | fb w = fc w}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2
            have hle_m : (↑(fun w => fa w * fb w) : Germ full ℝ) ≤ ↑(fun w => fa w * fc w) :=
              Germ.coe_le.mpr ((hfa.and hbc').mono fun _ h => (mul_lt_mul_of_pos_left h.2 h.1).le)
            have hne_m : (↑(fun w => fa w * fb w) : Germ full ℝ) ≠ ↑(fun w => fa w * fc w) := by
              intro eq
              obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := ((hfa.and hbc').and (Germ.coe_eq.mp eq)).exists
              exact (mul_lt_mul_of_pos_left hw2 hw1).ne hw3
            exact lt_of_le_of_ne hle_m hne_m
    mul_lt_mul_of_pos_right := fun a ha b c hbc => by
      change hyVal (hyLift2 (· * ·) b a) < hyVal (hyLift2 (· * ·) c a)
      rw [hyVal_lift2, hyVal_lift2]
      induction h_a : hyVal a using Germ.inductionOn with
      | _ fa =>
        induction h_b : hyVal b using Germ.inductionOn with
        | _ fb =>
          induction h_c : hyVal c using Germ.inductionOn with
          | _ fc =>
            have hfa : ∀ᶠ w in full, 0 < fa w := by
              have hle : ∀ᶠ w in full, 0 ≤ fa w := Germ.coe_le.mp (h_a ▸ le_of_lt ha)
              have hne : ∀ᶠ w in full, fa w ≠ 0 := by
                have hnot : ¬ (∀ᶠ w in full, fa w = 0) :=
                  fun he => (ne_of_gt ha) (hyVal_injective (h_a.trans (Germ.coe_eq.mpr he)))
                exact (uf.mem_or_compl_mem {w | fa w = 0}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2.symm
            have hbc' : ∀ᶠ w in full, fb w < fc w := by
              have hle : ∀ᶠ w in full, fb w ≤ fc w := Germ.coe_le.mp (h_b ▸ h_c ▸ le_of_lt hbc)
              have hne : ∀ᶠ w in full, fb w ≠ fc w := by
                have hnot : ¬ (∀ᶠ w in full, fb w = fc w) :=
                  fun he => (ne_of_lt hbc) (hyVal_injective (h_b.trans ((Germ.coe_eq.mpr he).trans h_c.symm)))
                exact (uf.mem_or_compl_mem {w | fb w = fc w}).resolve_left hnot
              exact (hle.and hne).mono fun _ h => lt_of_le_of_ne h.1 h.2
            have hle_m : (↑(fun w => fb w * fa w) : Germ full ℝ) ≤ ↑(fun w => fc w * fa w) :=
              Germ.coe_le.mpr ((hfa.and hbc').mono fun _ h => (mul_lt_mul_of_pos_right h.2 h.1).le)
            have hne_m : (↑(fun w => fb w * fa w) : Germ full ℝ) ≠ ↑(fun w => fc w * fa w) := by
              intro eq
              obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ := ((hfa.and hbc').and (Germ.coe_eq.mp eq)).exists
              exact (mul_lt_mul_of_pos_right hw2 hw1).ne hw3
            exact lt_of_le_of_ne hle_m hne_m }

instance instCommSemiringHNat : CommSemiring HNat where
  add := hyLift2 (· + ·)
  zero := std 0
  mul := hyLift2 (· * ·)
  one := std 1
  nsmul := fun n a => hyLift1 (fun x : ℕ => n • x) a
  npow := fun n a => hyLift1 (fun x : ℕ => x ^ n) a
  natCast := std; add_assoc := fun _ _ _ => hy_op3 add_assoc
  zero_add := fun _ => hy_std_l zero_add; add_zero := fun _ => hy_std_r add_zero
  nsmul_zero := fun _ => hy_1_eq_c zero_nsmul
  nsmul_succ := fun n _ => hy_1_eq_2 (fun x => by rw [add_smul, one_smul]); add_comm := fun _ _ => hy_comm add_comm
  left_distrib := fun _ _ _ => hy_distrib_l left_distrib
  right_distrib := fun _ _ _ => hy_distrib_r right_distrib
  zero_mul := fun _ => hy_zero_l zero_mul
  mul_zero := fun _ => hy_zero_r mul_zero
  mul_assoc := fun _ _ _ => hy_op3 mul_assoc
  one_mul := fun _ => hy_std_l one_mul
  mul_one := fun _ => hy_std_r mul_one
  npow_zero := fun _ => hy_1_eq_c pow_zero
  npow_succ := fun n _ => hy_1_eq_2 (fun x => pow_succ x n)
  mul_comm := fun _ _ => hy_comm mul_comm
  natCast_zero := rfl
  natCast_succ := fun n => hyVal_injective (by
    change hyVal (std (n + 1)) = hyVal (hyLift2 (· + ·) (std n) (std 1))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => rfl))

instance instCommRingHInt : CommRing HInt where
  add := hyLift2 (· + ·)
  zero := std 0
  neg := hyLift1 Neg.neg
  sub := hyLift2 (· - ·)
  mul := hyLift2 (· * ·)
  one := std 1
  nsmul := fun n a => hyLift1 (fun x : ℤ => n • x) a
  zsmul := fun n a => hyLift1 (fun x : ℤ => n • x) a
  npow := fun n a => hyLift1 (fun x : ℤ => x ^ n) a
  natCast := fun n => std (n : ℤ)
  intCast := std; add_assoc := fun _ _ _ => hy_op3 add_assoc
  zero_add := fun _ => hy_std_l zero_add; add_zero := fun _ => hy_std_r add_zero
  nsmul_zero := fun _ => hy_1_eq_c zero_nsmul
  nsmul_succ := fun n _ => hy_1_eq_2 (fun x => by rw [add_smul, one_smul])
  sub_eq_add_neg := fun _ _ => hy_2_eq_21 sub_eq_add_neg
  zsmul_zero' := fun _ => hy_1_eq_c zero_zsmul
  zsmul_succ' := fun n _ => hy_1_eq_2 (SubNegMonoid.zsmul_succ' n)
  zsmul_neg' := fun n _ => hy_1_eq_11 (SubNegMonoid.zsmul_neg' n)
  neg_add_cancel := fun _ => hy_inv_r neg_add_cancel; add_comm := fun _ _ => hy_comm add_comm
  left_distrib := fun _ _ _ => hy_distrib_l left_distrib
  right_distrib := fun _ _ _ => hy_distrib_r right_distrib
  zero_mul := fun _ => hy_zero_l zero_mul
  mul_zero := fun _ => hy_zero_r mul_zero
  mul_assoc := fun _ _ _ => hy_op3 mul_assoc
  one_mul := fun _ => hy_std_l one_mul
  mul_one := fun _ => hy_std_r mul_one
  npow_zero := fun _ => hy_1_eq_c pow_zero
  npow_succ := fun n _ => hy_1_eq_2 (fun x => pow_succ x n)
  mul_comm := fun _ _ => hy_comm mul_comm
  natCast_zero := rfl
  natCast_succ := fun n => hyVal_injective (by
    change hyVal (std ((n + 1 : ℕ) : ℤ)) = hyVal (hyLift2 (· + ·) (std (n : ℤ)) (std (1 : ℤ)))
    rw [hyVal_lift2, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => by simp))
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun n => hyVal_injective (by
    change hyVal (std (Int.negSucc n)) = hyVal (hyLift1 Neg.neg (std ((n + 1 : ℕ) : ℤ)))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Int.negSucc_eq n))

def hnatToIntHom : HNat →+* HInt where
  toFun := hnatToInt
  map_one' := hyVal_injective (by
    change hyVal (hyLift1 (Nat.cast : ℕ → ℤ) (std 1)) = hyVal (std (1 : ℤ))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Nat.cast_one))
  map_mul' a b := hyVal_injective (by
    change hyVal (hyLift1 (Nat.cast : ℕ → ℤ) (hyLift2 (· * ·) a b)) =
      hyVal (hyLift2 (· * ·) (hyLift1 (Nat.cast : ℕ → ℤ) a) (hyLift1 (Nat.cast : ℕ → ℤ) b))
    rw [hyVal_lift1, hyVal_lift2, hyVal_lift2, hyVal_lift1, hyVal_lift1]
    exact Germ.inductionOn (hyVal a) fun fa => Germ.inductionOn (hyVal b) fun fb =>
      Germ.coe_eq.mpr (Eventually.of_forall fun w => Nat.cast_mul (fa w) (fb w)))
  map_zero' := hyVal_injective (by
    change hyVal (hyLift1 (Nat.cast : ℕ → ℤ) (std 0)) = hyVal (std (0 : ℤ))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Nat.cast_zero))
  map_add' a b := hyVal_injective (by
    change hyVal (hyLift1 (Nat.cast : ℕ → ℤ) (hyLift2 (· + ·) a b)) =
      hyVal (hyLift2 (· + ·) (hyLift1 (Nat.cast : ℕ → ℤ) a) (hyLift1 (Nat.cast : ℕ → ℤ) b))
    rw [hyVal_lift1, hyVal_lift2, hyVal_lift2, hyVal_lift1, hyVal_lift1]
    exact Germ.inductionOn (hyVal a) fun fa => Germ.inductionOn (hyVal b) fun fb =>
      Germ.coe_eq.mpr (Eventually.of_forall fun w => Nat.cast_add (fa w) (fb w)))

def hintToRealHom : HInt →+* HReal where
  toFun := hintToReal
  map_one' := hyVal_injective (by
    change hyVal (hyLift1 (Int.cast : ℤ → ℝ) (std 1)) = hyVal (std (1 : ℝ))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Int.cast_one))
  map_mul' a b := hyVal_injective (by
    change hyVal (hyLift1 (Int.cast : ℤ → ℝ) (hyLift2 (· * ·) a b)) =
      hyVal (hyLift2 (· * ·) (hyLift1 (Int.cast : ℤ → ℝ) a) (hyLift1 (Int.cast : ℤ → ℝ) b))
    rw [hyVal_lift1, hyVal_lift2, hyVal_lift2, hyVal_lift1, hyVal_lift1]
    exact Germ.inductionOn (hyVal a) fun fa => Germ.inductionOn (hyVal b) fun fb =>
      Germ.coe_eq.mpr (Eventually.of_forall fun w => Int.cast_mul (fa w) (fb w)))
  map_zero' := hyVal_injective (by
    change hyVal (hyLift1 (Int.cast : ℤ → ℝ) (std 0)) = hyVal (std (0 : ℝ))
    rw [hyVal_lift1, hyVal_std, hyVal_std]
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => Int.cast_zero))
  map_add' a b := hyVal_injective (by
    change hyVal (hyLift1 (Int.cast : ℤ → ℝ) (hyLift2 (· + ·) a b)) =
      hyVal (hyLift2 (· + ·) (hyLift1 (Int.cast : ℤ → ℝ) a) (hyLift1 (Int.cast : ℤ → ℝ) b))
    rw [hyVal_lift1, hyVal_lift2, hyVal_lift2, hyVal_lift1, hyVal_lift1]
    exact Germ.inductionOn (hyVal a) fun fa => Germ.inductionOn (hyVal b) fun fb =>
      Germ.coe_eq.mpr (Eventually.of_forall fun w => Int.cast_add (fa w) (fb w)))

def hnatToRealHom : HNat →+* HReal := hintToRealHom.comp hnatToIntHom

end Conjectures.Bsd.ShaFaithfulV3.NSA
