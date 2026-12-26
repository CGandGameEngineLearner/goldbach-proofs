import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Pricing

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Print.Center -/
noncomputable section FromC02PrintCenter

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Stamp Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Filter Printer
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] [CharZero K] {S : Setup K I}
variable {r : ℝ}

theorem near_of_close_left {R : I → Type} {x y : ∀ i, Gen K (R i)}
    (h : SeqClose S x y r) : Near S.u x :=
  .centered ((h _ (lt_add_one _)).mono fun _ hi => hi.fwd.left)

theorem near_of_close_right {R : I → Type} {x y : ∀ i, Gen K (R i)}
    (h : SeqClose S x y r) : Near S.u y :=
  .centered ((h _ (lt_add_one _)).mono fun _ hi => hi.fwd.right)

local instance (U : Setup K I) (i) : (U.C i).Full := na_full U i

namespace Table
variable (T : Table S) {A B : Rows I} {x y : Slip K A}

theorem le_lift_of_gets (h : ∀ c : ℝ, r < c →
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 c (x a.1) (y a.1)) :
    T.deck A x ≤ (T.X A).lift (T.deck A y) r := by
  have hb : Before S (fun i => (x i).shift 0) (fun i => (y i).shift r) := by
    refine .of_pouch fun ε hε => ?_
    filter_upwards [h (r + ε) (lt_add_of_pos_right _ hε)] with _ hi
    exact (hi.shift ..).mono (by linarith)
  have hx : Near S.u x := hb.near_out
  have hy : Near S.u y := hb.near_in
  have hh := T.le_of_before hb
  rwa [T.deck_shift hx, T.deck_shift hy, Moment.Plate.lift_zero] at hh

theorem le_lift_of_pushes
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, Gen.Pushes (S.C i) (y i) (x i) c) :
    T.deck A x ≤ (T.X A).lift (T.deck A y) r :=
  T.le_lift_of_gets fun c hc => (pouch_lift (h c hc)).mono fun _ hi =>
    (hi.gets (S.na _)).weaken (Finset.empty_subset _)

theorem close_deck (h : SeqClose S x y r) :
    T.deck A x ≤ (T.X A).lift (T.deck A y) r ∧ T.deck A y ≤ (T.X A).lift (T.deck A x) r :=
  ⟨T.le_lift_of_pushes (fun c hc => (h c hc).mono fun _ hi => hi.rev),
   T.le_lift_of_pushes (fun c hc => (h c hc).mono fun _ hi => hi.fwd)⟩

theorem push_o_le {m : RowsMat K A B} (h : ∀ c : ℝ, r < c →
    ∀ᶠ i in S.u, ∀ b a, (S.C i).scalar (m i b a) ≤ ↑c) :
    T.push m (T.X A).o ≤ (T.X B).lift (T.X B).o r := by
  rw [← T.deck_wire, T.push_deck _ .wire, ← T.deck_wire]
  refine T.le_lift_of_pushes fun c hc => ?_
  filter_upwards [h c hc] with i hi
  refine ⟨Gen.in_wire (Finset.mem_insert_self ..),
    (Gen.in_wire (Finset.mem_insert_self ..)).left _, (m i).transpose, ?_, ?_⟩
  · intro a b
    simpa [Gen.left, Gen.wire] using! hi b a
  · simp [Gen.left, Gen.wire, Matrix.one_apply, finsum_eq_sum_of_fintype]

theorem push_o {m : RowsMat K A B} (h : ∀ c : ℝ, 0 < c →
    ∀ᶠ i in S.u, ∀ b a, (S.C i).scalar (m i b a) ≤ ↑c) :
    T.push m (T.X A).o ≤ (T.X B).o :=
  (T.push_o_le h).trans (Moment.Plate.lift_zero ..).le

theorem deck_scale (hx : Near S.u x) {a : I → K}
    (h : ∀ c : ℝ, r < c → ∀ᶠ i in S.u, (S.C i).scalar (a i) ≤ ↑c) :
    T.deck A (fun i => (x i).set (a i • (x i).T)) ≤
      (T.X A).lift (T.deck A x) r := by
  refine T.le_lift_of_gets fun c hc => ?_
  filter_upwards [hx.in_pouch, pouch_lift (h c hc)] with _ h1 h2 using .scale h1 _ h2

theorem push_rat (q : ℚ) (x : T.X A) : T.push (fun _ => (q : K) • 1) x ≤ x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx]
  simpa [Gen.left, Gen.set, Moment.Plate.lift_zero] using
    (T.deck_scale hx (a := fun _ => q) (S.rat q))

end Table

def Copy {K R : Type} [Zero K] (g h : Gen K R) : Prop :=
  ∃ (Z : Type) (x : Z → g.X) (y : Z → h.X),
    (∀ p i j, g.view.rel p (x i) (x j) ↔ h.view.rel p (y i) (y j)) ∧
    (∀ i, g.s (x i) = h.s (y i)) ∧ (∀ r i, g.T r (x i) = h.T r (y i)) ∧
    (∀ r i, g.T r i ≠ 0 → i ∈ Set.range x) ∧ (∀ r i, h.T r i ≠ 0 → i ∈ Set.range y)

theorem Copy.symm {K R : Type} [Zero K] {g h : Gen K R} (e : Copy g h) : Copy h g := by
  obtain ⟨Z, x, y, v, s, t, cg, ch⟩ := e
  exact ⟨Z, y, x, fun _ _ _ => (v ..).symm, fun _ => (s _).symm,
    fun _ _ => (t ..).symm, ch, cg⟩

variable {A : Rows I} {x y : Slip K A}

theorem Printer.Before.copy (hx : Near S.u x) (hy : Near S.u y)
    (h : ∀ᶠ i in S.u, Copy (x i) (y i)) : Before S x y := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [hx.in_pouch, hy.in_pouch, pouch_lift h] with a ix iy ⟨_, p, q, v, s, t, cx, cy⟩
  refine .piece ix iy p q 1 v ?_ (by simpa using t) cx (fun r i hi _ => cy r i hi)
  intro i
  rw [Tariff.scalar_one, s, zero_add]
  exact WithBot.coe_le_coe.mpr (le_add_of_nonneg_right hε.le)

theorem Table.deck_copy (T : Table S) (hx : Near S.u x) (hy : Near S.u y)
    (h : ∀ᶠ i in S.u, Copy (x i) (y i)) : T.deck A x = T.deck A y :=
  le_antisymm (T.le_of_before (.copy hx hy h))
    (T.le_of_before (.copy hy hx (h.mono fun _ hi => hi.symm)))

end Conjectures.Bsd.BookModel.Print

alias Conjectures.Bsd.BookModel.Stamp.SeqClose.near_left := Conjectures.Bsd.BookModel.Print.near_of_close_left

alias Conjectures.Bsd.BookModel.Stamp.SeqClose.near_right := Conjectures.Bsd.BookModel.Print.near_of_close_right

end
end
end FromC02PrintCenter

/- C02.Print.Stack -/
noncomputable section FromC02PrintStack

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G Stamp Filter Printer
open scoped Classical Kronecker

variable {I : Type 1} (K : Type) [Field K] (P : Slots) (A : Rows I)

def slotMat (j : P) : RowsMat K A (copies P A) :=
  sendMat K fun _ a => (j, a)

theorem slotMat_mul (j : P) (i) {X : Type} (m : Matrix (A i) X K) (b : P × A i) (x : X) :
    (slotMat K P A j i * m) b x = if b.1 = j then m b.2 x else 0 := by
  rcases b with ⟨k, a⟩
  by_cases h : k = j <;> simp [slotMat, sendMat, Matrix.mul_apply, h]

def glBlock (g : P.GLQ) : Matrix P P K :=
  Matrix.of fun i j => (entry P g i j : K)

def mixMat (g : P.GLQ) : RowsMat K (copies P A) (copies P A) :=
  RowsMat.prod (A := Rows.copy I P) (fun _ => glBlock K P g) (fun _ => 1)

theorem mixMat_mul (g : P.GLQ) (i) {X : Type} (m : Matrix (P × A i) X K)
    (b : P × A i) (x : X) :
    (mixMat K P A g i * m) b x = ∑ j, (entry P g b.1 j : K) * m (j, b.2) x := by
  simp [mixMat, RowsMat.prod, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, glBlock]

theorem stackGen_eq (x : P → Slip K A) :
    (fun i => stackGen P (fun j => x j i)) =
      fun i => Gen.concat ∅ (fun j => (x j i).left (slotMat K P A j i)) := by
  funext i
  let l := stackGen P (fun j => x j i)
  let r := Gen.concat ∅ (fun j => (x j i).left (slotMat K P A j i))
  change l.set l.T = l.set r.T
  apply congrArg l.set
  ext a b
  exact (slotMat_mul ..).symm

theorem mixGen_eq (g : P.GLQ) (x : Slip K (copies P A)) :
    (fun i => mixGen P g (x i)) = fun i => (x i).left (mixMat K P A g i) := by
  funext i
  unfold mixGen Gen.left
  congr 1
  ext a b
  exact (mixMat_mul ..).symm

variable [CharZero K]

theorem glBlock_eq (g : P.GLQ) :
    glBlock K P g = (Rat.castHom K).mapMatrix (LinearMap.toMatrix' g.toLinearMap) := by
  ext
  simp [glBlock, entry, LinearMap.toMatrix'_apply]

theorem glBlock_inv (g : P.GLQ) : glBlock K P g.symm * glBlock K P g = 1 := by
  have e : g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id :=
    LinearMap.ext (g.symm_apply_apply)
  rw [glBlock_eq, glBlock_eq, ← map_mul, ← LinearMap.toMatrix'_comp, e,
    LinearMap.toMatrix'_id, map_one]

theorem mixMat_inv (g : P.GLQ) (i) : mixMat K P A g.symm i * mixMat K P A g i = 1 := by
  simp [mixMat, RowsMat.prod, ← Matrix.mul_kronecker_mul, glBlock_inv]

variable {K P A} {S : Setup K I}
namespace Table
variable (T : Table S)

theorem stk_eq (P : Slots) (x : P → T.X A) :
    T.stk P x = Finset.univ.sup' Finset.univ_nonempty
      (fun j => T.push (slotMat K P A j) (x j)) := by
  have h := (T.deck_stack P (fun j => T.back (x j)) (fun j => T.near_back _)).symm
  simp only [T.deck_back] at h
  rw [h, stackGen_eq K P A]
  exact T.deck_concat_sup'
    (fun j i => (T.back (x j) i).left (slotMat K P A j i))
    (fun j => (T.near_back _).left _) .empty

theorem mix_eq (P : Slots) (g : P.GLQ) (x : T.X (copies P A)) :
    T.mix P g x = T.push (mixMat K P A g) x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_mix P g hx, T.push_deck _ hx, mixGen_eq K P A]

theorem mix_mono (P : Slots) (g : P.GLQ) : Monotone (T.mix P (A := A) g) := by
  intro x y h
  rw [T.mix_eq, T.mix_eq]
  exact T.push_mono _ h

theorem mix_cancel (P : Slots) (g : P.GLQ) (x : T.X (copies P A)) :
    T.mix P g.symm (T.mix P g x) = x := by
  rw [T.mix_eq, T.mix_eq, ← T.push_comp, funext (mixMat_inv K P A g)]
  refine Eq.trans (b := _) ?_ (T.push_id x)
  congr 1
  funext i
  ext
  simp [Matrix.one_apply]

theorem mix_o (P : Slots) (g : P.GLQ) :
    T.mix P g (T.X (copies P A)).o = (T.X (copies P A)).o := by
  have h (f : P.GLQ) : T.mix P f (T.X (copies P A)).o ≤ (T.X (copies P A)).o := by
    rw [T.mix_eq]
    refine T.push_o fun ε hε => ?_
    filter_upwards [eventually_all.mpr (fun a =>
      eventually_all.mpr (fun b => S.rat (entry P f a b) _ hε))] with i hi
    rintro ⟨a, x⟩ ⟨b, y⟩
    by_cases h : x = y
    · simpa [mixMat, RowsMat.prod, glBlock, h] using hi a b
    · simp [mixMat, RowsMat.prod, h]
  exact le_antisymm (h g) ((T.mix_cancel P g.symm _).ge.trans (T.mix_mono P g (h _)))

theorem stk_o (P : Slots) :
    T.stk P (fun _ => (T.X A).o) = (T.X (copies P A)).o := by
  rw [← T.deck_wire, ← T.deck_wire,
    ← T.deck_stack P (fun _ _ => Gen.wire K _ 0) (fun _ => .wire)]
  refine T.deck_iso (.stack (fun _ => .wire)) (.of_forall fun i => ?_)
  refine ⟨⟨fun ⟨a, x⟩ => (a, x), fun (a, x) => ⟨a, x⟩, fun _ => rfl, fun _ => rfl⟩,
    ?_, fun _ => rfl, ?_⟩

  · rintro p ⟨a, x⟩ ⟨b, y⟩
    change (p ∈ Gen.tags ∅ (fun _ : P => Gen.wire K (A i) 0) → ∃ e : b = a, _) ↔
      (p = 0 → (a, x) = (b, y))
    rw [Gen.tags_eq (fun _ => Gen.in_wire (Finset.mem_insert_self ..))]
    simp only [Finset.coe_empty, Set.mem_insert_iff, Set.notMem_empty, or_false, Prod.mk.injEq]
    refine imp_congr_right fun hp => ⟨?_, ?_⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h hp⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ => rfl⟩
  · rintro ⟨a, x⟩ ⟨b, y⟩
    simp [stackGen, Gen.wire, Matrix.one_apply]
    change (if (a : P) = b then if x = (y : A i) then (1 : K) else 0 else 0) =
      (if ((a : P), x) = (b, (y : A i)) then 1 else 0)
    rw [← ite_and]
    by_cases e : (a : P) = b ∧ x = (y : A i)
    · rw [if_pos e]
      exact (if_pos (Prod.ext e.1 e.2)).symm
    · rw [if_neg e]
      exact (if_neg (fun h => e (Prod.mk.inj h))).symm

variable {B : Rows I}

theorem slot_prod (P : Slots) (j : P) (x : T.X A) (y : T.X B) :
    T.perm (.assoc _ _ _) (T.prod (T.push (slotMat K P A j) x) y) =
      T.push (slotMat K P (A.prod B) j) (T.prod x y) := by
  rw [T.push_prod]
  refine (T.perm_push (.refl _) _ _ (slotMat K P (A.prod B) j) ?_ _).trans ?_
  · rintro i ⟨⟨k, a⟩, b⟩ ⟨a', b'⟩
    simp [RowsMat.prod, slotMat, sendMat, Rows.Gate.refl, Rows.Gate.assoc, Matrix.one_apply]
    split_ifs <;> simp_all
  · rw [T.perm_refl]

theorem stk_prod (P : Slots) (x : P → T.X A) (y : T.X B) :
    T.perm (.assoc _ _ _) (T.prod (T.stk P x) y) =
      T.stk P (fun j => T.prod (x j) y) := by
  let f : T.X (copies P A) → T.X (copies P (A.prod B)) :=
    fun z => T.perm (.assoc _ _ _) (T.prod z y)
  have h (a b) : f (a ⊔ b) = f a ⊔ f b := by simp only [f, T.sup_prod, T.perm_sup]
  rw [T.stk_eq, T.stk_eq]
  change f _ = _
  rw [Finset.apply_sup'_eq_sup'_comp _ _ h]
  simp only [f, Function.comp_def, T.slot_prod]

theorem mix_prod (P : Slots) (g : P.GLQ) (x : T.X (copies P A)) (y : T.X B) :
    T.perm (.assoc _ _ _) (T.prod (T.mix P g x) y) =
      T.mix P g (T.perm (.assoc _ _ _) (T.prod x y)) := by
  rw [T.mix_eq, T.mix_eq, T.push_prod]
  apply T.perm_push
  rintro i ⟨⟨j, a⟩, b⟩ ⟨⟨k, a'⟩, b'⟩
  simp [mixMat, RowsMat.prod, Matrix.one_apply, Rows.Gate.assoc]
  split_ifs <;> simp_all

end Table

namespace Printer.Before

theorem mix (g : P.GLQ) {x y : Slip K (copies P A)} (h : Before S x y) :
    Before S (A := copies P A)
      (fun i => mixGen P g (x i)) (fun i => mixGen P g (y i)) := by
  rw [mixGen_eq K P A, mixGen_eq K P A]
  exact h.left _

theorem stack {x y : P → Slip K A} (h : ∀ j, Before S (x j) (y j)) :
    Before S (A := copies P A)
      (fun i => stackGen P (fun j => x j i)) (fun i => stackGen P (fun j => y j i)) := by
  rw [stackGen_eq K P A, stackGen_eq K P A]
  have hy (j : P) := (h j).near_in.left (slotMat K P A j)
  exact .concat (.concat hy .empty) (fun j =>
    ((h j).left _).trans (.branch hy .empty j)) .empty

end Printer.Before
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintStack

/- C02.Print.Concrete -/
noncomputable section FromC02PrintConcrete

noncomputable section
namespace Conjectures.Bsd.BookModel.Print
open Stamp Printer Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G Moment
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] [CharZero K]

namespace Concrete

variable (S : Setup K I)

def ideal {A : Rows I} (x : Slip K A) : Set (Slip K A) := {y | Before S y x}

structure Q (A : Rows I) where
  carrier : Set (Slip K A)
  repr : ∃ x, Near S.u x ∧ ideal S x = carrier

def deck (A) (x : Slip K A) : Q S A :=
  if h : Near S.u x then
    ⟨ideal S x, x, h, rfl⟩
  else
    ⟨ideal S (fun _ => Gen.wire K _ 0), _, .wire, rfl⟩

variable {S} {A B : Rows I} {x y : Slip K A}

theorem Q.ext {a b : Q S A} (h : a.carrier = b.carrier) : a = b := by
  cases a
  cases b
  cases h
  rfl

instance : PartialOrder (Q S A) :=
  PartialOrder.lift Q.carrier fun _ _ => Q.ext

lemma carrier (hx : Near S.u x) : (deck S A x).carrier = ideal S x := by simp [deck, hx]

lemma le_iff (hx : Near S.u x) (hy : Near S.u y) :
    deck S A x ≤ deck S A y ↔ Before S x y := by
  change Set.Subset (deck S A x).carrier (deck S A y).carrier ↔ _
  rw [carrier hx, carrier hy]
  exact ⟨fun h => h (Before.refl hx), fun h _ hi => Before.trans hi h⟩

lemma le (h : Before S x y) : deck S A x ≤ deck S A y :=
  (le_iff h.near_out h.near_in).mpr h

lemma eq (h : Before S x y) (k : Before S y x) : deck S A x = deck S A y :=
  le_antisymm (le h) (le k)

def repr (a : Q S A) : Slip K A := a.repr.choose

lemma near_repr (a : Q S A) : Near S.u (repr a) := a.repr.choose_spec.1

lemma deck_repr (a : Q S A) : deck S A (repr a) = a :=
  Q.ext ((carrier (near_repr a)).trans a.repr.choose_spec.2)

lemma reps (a : Q S A) : ∃ x, Near S.u x ∧ deck S A x = a := ⟨_, near_repr a, deck_repr a⟩

lemma fwd (hx : Near S.u x) : Before S x (repr (deck S A x)) :=
  (le_iff hx (near_repr _)).mp (deck_repr _).ge

lemma rev (hx : Near S.u x) : Before S (repr (deck S A x)) x :=
  (le_iff (near_repr _) hx).mp (deck_repr _).le

lemma lub (x : Bool → Slip K A) (hx : ∀ j, Near S.u (x j)) (b : Q S A) :
    deck S A (fun i => Gen.concat ∅ (fun j => x j i)) ≤ b ↔
      deck S A (x false) ≤ b ∧ deck S A (x true) ≤ b := by
  rw [← Bool.forall_bool (p := fun j => deck S A (x j) ≤ b)]
  refine ⟨fun h j => (le (.branch hx .empty j)).trans h, ?_⟩
  obtain ⟨y, hy, rfl⟩ := reps b
  exact fun h => le (.concat hy (fun j => (le_iff (hx j) hy).mp (h j)) .empty)

def join (a b : Q S A) : Q S A :=
  deck S A (fun i => Gen.concat ∅ (fun j : Bool => repr (if j then b else a) i))

lemma join_le (a b c : Q S A) : join a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  rw [join, lub (fun j => repr (if j then b else a)) (fun _ => near_repr _),
    deck_repr, deck_repr]
  rfl

instance : SemilatticeSup (Q S A) where
  sup := join
  le_sup_left _ _ := ((join_le ..).mp le_rfl).1
  le_sup_right _ _ := ((join_le ..).mp le_rfl).2
  sup_le _ _ _ ha hb := (join_le ..).mpr ⟨ha, hb⟩

def lift (a : Q S A) (r : ℝ) : Q S A :=
  deck S A (fun i => (repr a i).shift r)

lemma deck_shift (hx : Near S.u x) (r) :
    deck S A (fun i => (x i).shift r) = lift (deck S A x) r :=
  eq ((fwd hx).shift _) ((rev hx).shift _)

lemma lift_zero (a : Q S A) : lift a 0 = a := by
  simp [lift, Gen.shift]
  exact deck_repr a

lemma lift_lift (a : Q S A) (r t) : lift (lift a r) t = lift a (r+t) := by
  change lift (deck S A (fun i => (repr a i).shift r)) t = _
  rw [← deck_shift ((near_repr a).shift _), lift]
  simp [Gen.shift, add_assoc]

lemma mono (r : ℝ) : Monotone (fun a : Q S A => lift a r) := by
  intro a b h
  exact le (((le_iff (near_repr a) (near_repr b)).mp
    ((deck_repr a).le.trans (h.trans (deck_repr b).ge))).shift _)

lemma adj (r : ℝ) : GaloisConnection (fun a : Q S A => lift a r) (fun b => lift b (-r)) := by
  intro a b
  constructor
  · intro h; simpa [lift_lift, lift_zero] using mono (-r) h
  · intro h; simpa [lift_lift, lift_zero] using mono r h

variable (S)

abbrev plate (A : Rows I) : Plate where
  carrier := Q S A
  o := deck S A (fun _ => Gen.wire K _ 0)
  lift := lift
  lift_zero := lift_zero
  lift_lift := lift_lift
  lift_mono a := fun _ _ h => le ((Before.refl (near_repr a)).shift_le
    fun _ hδ => .of_forall fun _ => h.trans (le_add_of_nonneg_right hδ.le))
  lift_sup _ _ r := (adj r).l_sup

def table : Table S where
  X := plate S
  deck := deck S
  perm g a := deck S _ (fun i => (repr a i).rows (g i).symm)
  prod a b := deck S _ (fun i => (repr a i).prod (repr b i))
  stk P _ a := deck S _ (fun i => stackGen P fun j => repr (a j) i)
  mix P _ g a := deck S _ (fun i => mixGen P g (repr a i))
  repr := reps
  deck_le_iff := le_iff
  deck_wire _ := rfl
  deck_shift := deck_shift
  deck_concat x hx := eq_of_forall_ge_iff fun _ => (lub x hx _).trans sup_le_iff.symm
  deck_perm _ _ hx := eq ((fwd hx).rows _) ((rev hx).rows _)
  deck_prod hx hy := eq ((fwd hx).prod (fwd hy)) ((rev hx).prod (rev hy))
  deck_stack _ _ _ hx := eq (.stack (fun j => fwd (hx j))) (.stack (fun j => rev (hx j)))
  deck_mix _ _ g _ hx := eq ((fwd hx).mix g) ((rev hx).mix g)

end Concrete

theorem table_exists (S : Setup K I) : Nonempty (Table S) :=
  ⟨Concrete.table S⟩

end Conjectures.Bsd.BookModel.Print

end
end FromC02PrintConcrete
