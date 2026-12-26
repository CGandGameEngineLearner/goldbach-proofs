import Mathlib
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Comparison2
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Plates
import Conjectures.Cuts.Refute8d60be312f37557b2278a8c9.Sample

/-
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0.
HW refers to OAI/NumberTheory/HeckeWeil and C02 to OAI/NumberTheory/BSD/RADCOM/C02.
Uses the verified desk exports, explicit operations and a restricted set of interfaces.
-/

/- C02.Print.Printer -/
noncomputable section FromC02PrintPrinter

namespace Conjectures.Bsd.BookModel.Stamp.Decor
open scoped Classical
variable {I : Type 1} {τ : Type}
abbrev rows (D : Decor τ) (A : Rows I) (L : Layout τ) : Rows I :=
  A.prod (.const _ (D.Let L))
end Conjectures.Bsd.BookModel.Stamp.Decor

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print

open Conjectures.Bsd.SeedC03.HeckeWeil.G Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T
open Filter Layout Stamp Mark Moment
open scoped Classical

variable {I : Type 1} {τ K : Type}

def Near (u : Ultrafilter I) {A : I → Type} (x : ∀ i, Gen K (A i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in u, ∀ p ∈ (x i).supp, ‖p‖ ≤ ε

abbrev copies (P : Slots) (A : Rows I) : Rows I := (Rows.copy I P).prod A

variable [Field K] {R : Type}

abbrev stackGen (P : Slots) (x : P → Gen K R) : Gen K (P × R) :=
  { Gen.concat ∅ x with T := Matrix.of fun a b =>
      if a.1 = b.1 then (x b.1).T a.2 b.2 else 0 }

abbrev stackGenY (P : Slots) {E : Type} (y : P → Gen K (R × E)) :
    Gen K ((P × R) × E) :=
  (stackGen P y).rows (Equiv.prodAssoc ..)

def entry (P : Slots) (g : P.GLQ) (i j : P) : ℚ := g (Pi.single j 1) i

abbrev mixGen (P : Slots) (g : P.GLQ) (x : Gen K (P × R)) :
    Gen K (P × R) :=
  { x with T := Matrix.of fun a b => ∑ j, (entry P g a.1 j : K) * x.T (j, a.2) b }

abbrev mixGenY (P : Slots) (g : P.GLQ) {E : Type} (y : Gen K ((P × R) × E)) :
    Gen K ((P × R) × E) :=
  { y with T := Matrix.of fun a b =>
      ∑ j, (entry P g a.1.1 j : K) * y.T ((j, a.1.2), a.2) b }

variable [CharZero K] [Nonempty I]

abbrev book (I : Type 1) [Nonempty I] (τ : Type) := Mark.frame (Rows.frame I) τ
abbrev shelf (A : Rows I) (L : Layout τ) : book I τ := (A, L)

def zip (D : Decor τ) (A B : Rows I) (L M : Layout τ) :
    ((D.rows A L).prod (D.rows B M)).Gate (D.rows (A.prod B) ((Layout.append L M))) :=
  fun _ => (Equiv.prodProdProdComm ..).trans (.prodCongr (.refl _) (Layout.pack ..))

abbrev shuffle (D : Decor τ) (P : Slots) (A : Rows I) (L : Layout τ) :
    (copies P (D.rows A L)).Gate (D.rows (copies P A) L) :=
  fun _ => (Equiv.prodAssoc ..).symm

structure Printer (S : Setup K I) (D : Decor τ) where

  X : Rows I → Plate
  deck (A : Rows I) : (∀ i, Gen K (A i)) → X A
  perm {A B : Rows I} : A.Gate B → X A → X B
  prod {A B : Rows I} : X A → X B → X (A.prod B)
  stk (P : Slots) {A : Rows I} : (P → X A) → X (copies P A)
  mix (P : Slots) {A : Rows I} : P.GLQ → X (copies P A) → X (copies P A)

  desk (A : Rows I) (L : Layout τ) : Desk (X A) (X (D.rows A L))
  W : Web (book I τ)
  [lat : Lat W]
  [loose : Loose W]
  [tight : AllTight W]
  [pure : TrivialCenter W]

  pt (A : Rows I) (L : Layout τ) : X (D.rows A L) → W (shelf A L)

instance printerLat {S : Setup K I} {D : Decor τ} (F : Printer S D) : Lat F.W := F.lat
instance printerLoose {S : Setup K I} {D : Decor τ} (F : Printer S D) : Loose F.W := F.loose
instance printerTight {S : Setup K I} {D : Decor τ} (F : Printer S D) : AllTight F.W := F.tight
instance printerPure {S : Setup K I} {D : Decor τ} (F : Printer S D) : TrivialCenter F.W := F.pure

namespace Printer

variable {S : Setup K I} {D : Decor τ} (F : Printer S D)
section
variable {A B : Rows I} {L M : Layout τ}

abbrev Y (A : Rows I) (L : Layout τ) := F.X (D.rows A L)

abbrev Hot (y : F.Y A L) := (F.desk A L).rev.Gen y

def permY (g : A.Gate B) (h : Hom L M) : F.Y A L → F.Y B M :=
  F.perm (fun i => (g i).prodCongr (h.relabel _))

def prodY (y : F.Y A L) (z : F.Y B M) : F.Y (A.prod B) ((Layout.append L M)) :=
  F.perm (zip D A B L M) (F.prod y z)

def stkY (P : Slots) (y : P → F.Y A L) : F.Y (copies P A) L :=
  F.perm (shuffle D P A L) (F.stk P y)

def mixY (P : Slots) (g : P.GLQ) (y : F.Y (copies P A) L) : F.Y (copies P A) L :=
  F.perm (shuffle D P A L) (F.mix P g (F.perm (shuffle D P A L).symm y))

def pad (L : Layout τ) (x : F.X A) : F.Y A L :=
  F.prod x (F.X _).o

def point {A : Rows I} (x : F.X A) : Mark.base F.W A :=
  F.pt A empty (F.pad empty x)

def bare (A : Rows I) : Desk (F.X A) (F.X A) :=
  ⟨fun x y => (F.desk A empty).Q x (F.pad empty y)⟩

end

def Before (S : Setup K I) {A : Rows I} (x y : ∀ i, Gen K (A i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in S.u,
    ∃ s, (∀ p ∈ s, ‖p‖ ≤ ε) ∧ Gen.Gets (S.C i) 1 s ε (x i) (y i)

class Ink (F : Printer S D) : Prop where
  repr {A} (x : F.X A) : ∃ y, Near S.u y ∧ F.deck A y = x
  deck_le_iff {A} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    F.deck A x ≤ F.deck A y ↔ Before (A := A) S x y
  deck_wire (A) : F.deck A (fun _ => Gen.wire K _ 0) = (F.X A).o
  deck_shift {A} {x} (hx : Near S.u x) (r) :
    F.deck A (fun i => (x i).shift r) = (F.X A).lift (F.deck A x) r
  deck_concat {A : Rows I} (x : Bool → ∀ i, Gen K (A i)) (hx : ∀ b, Near S.u (x b)) :
    F.deck A (fun i => Gen.concat ∅ (fun b => x b i)) =
      F.deck A (x false) ⊔ F.deck A (x true)
  deck_perm {A B : Rows I} (g : A.Gate B) {x} (hx : Near S.u x) :
    F.deck B (fun i => (x i).rows (g i).symm) = F.perm g (F.deck A x)
  deck_prod {A B} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    F.deck (Rows.prod A B) (fun i => (x i).prod (y i)) = F.prod (F.deck A x) (F.deck B y)
  deck_stack (P : Slots) {A : Rows I} (x : P → ∀ i, Gen K (A i)) (hx : ∀ j, Near S.u (x j)) :
    F.deck (copies P A) (fun i => stackGen P fun j => x j i) =
      F.stk P (fun j => F.deck A (x j))
  deck_mix (P : Slots) {A} (g : P.GLQ) {x} (hx : Near S.u x) :
    F.deck (copies P A) (fun i => mixGen P g (x i)) = F.mix P g (F.deck _ x)

class Core (F : Printer S D) : Prop where
  deskLaws (A L) : (F.desk A L).Laws
  Q_pad {A} (x y : F.X A) (L) (J) :
    (F.desk A L).Q x (F.pad L y) J = (F.bare A).Q x y J
  moments (A L) : (F.desk A L).rev.Match (F.pt A L)
  cubeLimit : CubeLimit (F := book I τ)
    (X := fun a => F.Y a.1 a.2) (Y := fun a => F.X a.1)
    (fun _ => (F.desk _ _).rev) (fun _ => F.prodY) (fun _ => F.pt _ _)
  len_pt {A L} {y : F.Y A L} (hy : F.Hot y) : len (F.pt A L y) = (F.desk A L).rev.v y
  call_pt {A L} {y z : F.Y A L} (hy : F.Hot y) (hz : F.Hot z) (r) :
    Conjectures.Bsd.SeedC03.HeckeWeil.AR.call (F.pt A L y) (F.pt A L z) r ≤ (F.desk A L).rev.rawCall y z r
  pt_mono {A L} {y z : F.Y A L} (hy : F.Hot y) (hz : F.Hot z) (h : y ≤ z) :
    F.pt A L y ≤ F.pt A L z
  pt_o (A L) : F.pt A L (F.Y A L).o = 0
  pt_shift {A L} {y : F.Y A L} (hy : F.Hot y) (r) :
    F.pt A L ((F.Y A L).lift y r) = Conjectures.Bsd.SeedC03.HeckeWeil.AR.shift (F.pt A L y) r
  pt_perm {A B : Rows I} {L M} (g : A.Gate B) (h : Hom L M) {y : F.Y A L} (hy : F.Hot y) :
    F.pt B M (F.permY g h y) = F.W.act (A := (A, L)) (B := (B, M)) (g, h) (F.pt A L y)
  pt_prod {A B L M} {y : F.Y A L} {z : F.Y B M} (hy : F.Hot y) (hz : F.Hot z) :
    F.pt _ _ (F.prodY y z) = (Web.ten _ (F.pt A L y) (F.pt B M z))
  pt_stk (P : Slots) {A L} (y : P → F.Y A L) (hy : ∀ j, F.Hot (y j)) :
    F.pt _ _ (F.stkY P y) = lstk P fun j => F.pt A L (y j)
  pt_mix (P : Slots) (g : P.GLQ) {A L} {y : F.Y (copies P A) L} (hy : F.Hot y) :
    F.pt _ _ (F.mixY P g y) = lmix P (A := shelf A L) g (F.pt _ _ y)

  hot_perm {A B : Rows I} {L M} (g : A.Gate B) (h : Hom L M) {y : F.Y A L} (hy : F.Hot y) :
    F.Hot (F.permY g h y)
  hot_prod {A B L M} {y : F.Y A L} {z : F.Y B M} (hy : F.Hot y) (hz : F.Hot z) :
    F.Hot (F.prodY y z)
  hot_stk (P : Slots) {A L} (y : P → F.Y A L) (hy : ∀ j, F.Hot (y j)) :
    F.Hot (F.stkY P y)
  hot_mix (P : Slots) (g : P.GLQ) {A L} {y : F.Y (copies P A) L} (hy : F.Hot y) :
    F.Hot (F.mixY P g y)

  align_perm {A B : Rows I} {L M} (g : A.Gate B) (h : Hom L M)
      {x y} (p : (F.desk A L).Align x y) :
    (F.desk B M).Align (F.perm g x) (F.permY g h y)
  align_prod {A B L M} {x y a b} (p : (F.desk A L).Align x y) (p' : (F.desk B M).Align a b) :
    (F.desk _ _).Align (F.prod x a) (F.prodY y b)
  align_stk (P : Slots) {A L} (x : P → F.X A) (y : P → F.Y A L)
      (p : ∀ j, (F.desk A L).Align (x j) (y j)) :
    (F.desk _ L).Align (F.stk P x) (F.stkY P y)

instance deskRules [h : F.Core] (A L) : (F.desk A L).Laws := h.deskLaws A L

class Warm (F : Printer S D) : Prop where
  hot {A L b} {y} : SeqClose S y (fun _ => Gen.wire K _ 0) b →
    F.Hot (F.deck (D.rows A L) y)

end Printer
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintPrinter

/- C02.Print.Near -/
noncomputable section FromC02PrintNear

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Stamp Filter
open ErhDzBsd.NumberTheory.Transcendence.Tensor (Plane)
open scoped Topology Classical

variable {I : Type 1}
abbrev Sites := Finset Plane

def Small (r : ℝ) (s : Sites) : Prop :=
  ∀ p ∈ s, ‖p‖ ≤ r

variable {r R : ℝ} {s t : Sites}

theorem Small.mono (h : Small r s) (h' : r ≤ R) : Small R s :=
  fun _ hi => (h _ hi).trans h'

theorem Small.empty : Small r ∅ :=
  fun _ hi => (Finset.notMem_empty _ hi).elim

theorem Small.union (hs : Small r s) (ht : Small r t) : Small r (s ∪ t) :=
  fun _ hi => (Finset.mem_union.mp hi).elim (hs _) (ht _)

theorem Small.insert (hs : Small r s) (hr : 0 ≤ r) : Small r (insert 0 s) := by
  intro p hp
  rcases Finset.mem_insert.mp hp with rfl | h
  · rwa [norm_zero]
  · exact hs _ h

def pouch (u : Ultrafilter I) : Filter (I × Sites) where
  sets := {p | ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ i in u, ∃ s : Sites, Small δ s ∧ ∀ t : Sites, s ⊆ t → Small r t → (i, t) ∈ p}
  univ_sets := ⟨1, one_pos, fun _ _ =>
    .of_forall fun _ => ⟨∅, .empty, fun _ _ _ => Set.mem_univ _⟩⟩
  sets_of_superset := by
    rintro _ _ ⟨r, hr, h⟩ sub
    refine ⟨r, hr, fun δ hδ => ?_⟩
    filter_upwards [h δ hδ] with i ⟨s, hs, hp⟩
    exact ⟨s, hs, fun a b c => sub (hp a b c)⟩
  inter_sets := by
    rintro _ _ ⟨r, hr, h⟩ ⟨r', hr', h'⟩
    refine ⟨min r r', lt_min hr hr', fun δ hδ => ?_⟩
    filter_upwards [h δ hδ, h' δ hδ] with i ⟨s, hs, hp⟩ ⟨s', hs', hp'⟩
    exact ⟨s ∪ s', hs.union hs', fun _ sub small =>
      ⟨hp _ (Finset.subset_union_left.trans sub) (small.mono (min_le_left ..)),
       hp' _ (Finset.subset_union_right.trans sub) (small.mono (min_le_right ..))⟩⟩

variable {u : Ultrafilter I}

theorem pouch_lift {p : I → Prop} (h : ∀ᶠ i in u, p i) : ∀ᶠ a in pouch u, p a.1 := by
  exact ⟨1, one_pos, fun _ _ => h.mono fun _ hp => ⟨∅, .empty, fun _ _ _ => hp⟩⟩

theorem pouch_lower {p : I × Sites → Prop} (h : ∀ᶠ a in pouch u, p a) :
    ∀ᶠ i in u, ∃ s, p (i, s) := by
  obtain ⟨r, hr, h⟩ := h
  filter_upwards [h r hr] with i ⟨s, hs, hp⟩
  exact ⟨s, hp _ (by exact Finset.Subset.refl _) hs⟩

theorem pouch_small (u : Ultrafilter I) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in pouch u, Small δ a.2 :=
  ⟨δ, hδ, fun _ _ => .of_forall fun _ => ⟨∅, .empty, fun _ _ hs => hs⟩⟩

def CloseSites (u : Ultrafilter I) (s : I → Sites) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in u, Small δ (s i)

theorem CloseSites.in_pouch {s : I → Sites} (h : CloseSites u s) :
    ∀ᶠ a in pouch u, s a.1 ⊆ a.2 :=
  ⟨1, one_pos, fun δ hδ => (h δ hδ).mono fun _ hs => ⟨_, hs, fun _ sub _ => sub⟩⟩

theorem CloseSites.empty : CloseSites u (fun _ => ∅) :=
  fun _ _ => .of_forall fun _ => .empty

theorem CloseSites.union {s t : I → Sites} (hs : CloseSites u s) (ht : CloseSites u t) :
    CloseSites u (fun i => s i ∪ t i) := by
  intro δ hδ
  filter_upwards [hs _ hδ, ht _ hδ] with i hi hi' using hi.union hi'

variable {K : Type}
section
variable {A B : I → Type} {x : ∀ i, Gen K (A i)}

def uses {R : Type} (g : Gen K R) : Sites := g.view.finite_supp.toFinset

theorem in_uses {R : Type} (g : Gen K R) : g.In (uses g) :=
  fun _ hp => .inr (g.view.finite_supp.mem_toFinset.mpr hp)

theorem Near.uses_close (hx : Near u x) : CloseSites u (fun i => uses (x i)) := by
  intro ε hε
  filter_upwards [hx ε hε] with i hi p hp
  exact hi _ ((x i).view.finite_supp.mem_toFinset.mp hp)

theorem Near.of_pouch (h : ∀ᶠ a in pouch u, (x a.1).In a.2) : Near u x := by
  intro δ hδ
  filter_upwards [pouch_lower (h.and (pouch_small u hδ))] with i ⟨s, hx, hs⟩ p hp
  rcases hx hp with rfl | h
  · simpa using hδ.le
  · exact hs _ h

theorem Near.in_pouch (hx : Near u x) : ∀ᶠ a in pouch u, (x a.1).In a.2 :=
  hx.uses_close.in_pouch.mono fun _ hs _ hp =>
    .inr (hs ((x _).view.finite_supp.mem_toFinset.mpr hp))

theorem Near.caged (hx : Near u x) : Caged u x :=
  ⟨1, hx 1 one_pos⟩

namespace Near

theorem supp_subset {y : ∀ i, Gen K (B i)} (hx : Near u x)
    (h : ∀ᶠ i in u, (y i).supp ⊆ (x i).supp) : Near u y := by
  intro ε hε
  filter_upwards [hx ε hε, h] with i hi sub p hp using hi p (sub hp)

theorem rows (hx : Near u x) (f : ∀ i, B i → A i) :
    Near u (fun i => (x i).rows (f i)) := hx

theorem shift (hx : Near u x) (f : I → ℝ) :
    Near u (fun i => (x i).shift (f i)) := hx

variable [Field K]

theorem left [∀ i, Fintype (A i)] (hx : Near u x) (m : ∀ i, Matrix (B i) (A i) K) :
    Near u (fun i => (x i).left (m i)) := hx

theorem prod {y : ∀ i, Gen K (B i)} (hx : Near u x) (hy : Near u y) :
    Near u (fun i => (x i).prod (y i)) :=
  .of_pouch ((hx.in_pouch.and hy.in_pouch).mono fun _ h => h.1.prod h.2)

theorem wire [∀ i, Finite (A i)] : Near u (fun i => Gen.wire K (A i) 0) :=
  .of_pouch (.of_forall fun _ => Gen.in_wire (Finset.mem_insert_self ..))

theorem iso {y : ∀ i, Gen K (A i)} (hx : Near u x)
    (h : ∀ᶠ i in u, ∃ e, (x i).Iso (y i) e) : Near u y := by
  refine .of_pouch ?_
  filter_upwards [hx.in_pouch, pouch_lift h] with a ha ⟨_, e⟩ using ha.iso e

theorem concat {J : Type} [Finite J] {x : J → ∀ i, Gen K (A i)}
    (hx : ∀ j, Near u (x j)) {s : I → Sites} (hs : CloseSites u s) :
    Near u (fun i => Gen.concat (s i) (fun j => x j i)) := by
  refine .of_pouch ?_
  filter_upwards [eventually_all.mpr (fun j => (hx j).in_pouch), hs.in_pouch] with a h h'
  exact Gen.in_concat h h'

theorem stack {P : Conjectures.Bsd.SeedC03.HeckeWeil.G.Slots} {x : P → ∀ i, Gen K (A i)} (hx : ∀ j, Near u (x j)) :
    Near u (fun i => stackGen P (fun j => x j i)) :=
  concat hx .empty

theorem mix {P : Conjectures.Bsd.SeedC03.HeckeWeil.G.Slots} (g : P.GLQ)
    {x : ∀ i, Gen K (P × A i)} (hx : Near u x) :
    Near u (fun i => mixGen P g (x i)) := hx

theorem centered (h : ∀ᶠ i in u, (x i).Centered) : Near u x :=
  .of_pouch ((pouch_lift h).mono fun _ hi => Gen.In.mono hi (Finset.empty_subset _))

end Near
end

variable [Field K] [CharZero K] {S : Setup K I}

theorem na_full (S : Setup K I) (i) : (S.C i).Full := ⟨fun h => (S.na i h).elim⟩

local instance (U : Setup K I) (i) : (U.C i).Full := na_full U i

theorem unit_pouch (S : Setup K I) :
    Tendsto (fun a => (S.C a.1).unit 1 a.2) (pouch S.u) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : 0 < ε / 11 := by positivity
  filter_upwards [pouch_small S.u hp] with a ha
  rw [Real.dist_eq, sub_zero, Tariff.unit, tariffUnit, Tariff.c, ite_eq_right (S.na _),
    mul_zero, add_zero, ← width_cloud, abs_of_nonneg (width_nonneg _)]
  refine lt_of_le_of_lt (width_ball hp.le ?_) (by linarith)
  intro p hp'
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp'
  have e : cloud 1 0 = 0 := by simp [cloud]
  rw [← dist_zero_right, ← e, isometry_cloud_one.dist_eq, dist_zero_right]
  exact ha.insert hp.le q hq

private theorem loss_pouch (S : Setup K I) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in pouch S.u, ε / 2 + 2 * (S.C a.1).unit 1 a.2 * c ≤ ε :=
  (((unit_pouch S).const_mul 2).mul_const c).const_add (ε / 2) |>.eventually
    (ge_mem_nhds (by linarith))

abbrev Slip (K : Type) (A : Rows I) := ∀ i, Gen K (A i)

namespace Printer.Before

variable {A B : Rows I} {x y z : Slip K A}

theorem in_pouch (h : Before S x y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 ε (x a.1) (y a.1) := by
  refine ⟨1, one_pos, fun δ hδ => ?_⟩
  filter_upwards [h _ (lt_min hδ hε)] with i ⟨s, hs, hg⟩
  exact ⟨s, Small.mono hs (min_le_left ..), fun _ sub _ =>
    (hg.weaken sub).mono (min_le_right ..)⟩

theorem of_pouch (h : ∀ ε : ℝ, 0 < ε →
    ∀ᶠ a in pouch S.u, Gen.Gets (S.C a.1) 1 a.2 ε (x a.1) (y a.1)) : Before S x y := by
  intro ε hε
  exact pouch_lower ((pouch_small _ hε).and (h ε hε))

theorem near_out (h : Before S x y) : Near S.u x :=
  .of_pouch ((h.in_pouch one_pos).mono fun _ hg => hg.outIn)

theorem near_in (h : Before S x y) : Near S.u y :=
  .of_pouch ((h.in_pouch one_pos).mono fun _ hg => hg.inIn)

theorem refl (hx : Near S.u x) : Before S x x :=
  .of_pouch fun _ hε => hx.in_pouch.mono fun _ hg => (Gen.Gets.refl hg).mono hε.le

theorem trans (h : Before S x y) (h' : Before S y z) : Before S x z := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [h.in_pouch (half_pos hε), h'.in_pouch (half_pos hε)] with _ hg hg'
  exact (hg.trans hg').mono (add_halves ε).le

theorem prod (h : Before S x y) {x' y' : Slip K B} (h' : Before S x' y') :
    Before S (A := A.prod B) (fun i => (x i).prod (x' i)) (fun i => (y i).prod (y' i)) := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [h.in_pouch (half_pos hε), h'.in_pouch (half_pos hε)] with _ hg hg'
  exact (hg.prod hg').mono (add_halves ε).le

theorem left (h : Before S x y) (m : ∀ i, Matrix (B i) (A i) K) :
    Before S (fun i => (x i).left (m i)) (fun i => (y i).left (m i)) :=
  .of_pouch fun _ hε => (h.in_pouch hε).mono fun _ hg => hg.left _

theorem rows (h : Before S x y) (f : ∀ i, B i → A i) :
    Before S (fun i => (x i).rows (f i)) (fun i => (y i).rows (f i)) :=
  .of_pouch fun _ hε => (h.in_pouch hε).mono fun _ hg => hg.rows _

theorem shift_le (h : Before S x y) {a b : I → ℝ}
    (le : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in S.u, a i ≤ b i + δ) :
    Before S (fun i => (x i).shift (a i)) (fun i => (y i).shift (b i)) := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [h.in_pouch (half_pos hε), pouch_lift (le _ (half_pos hε))] with _ hg hi
  exact (hg.shift ..).mono (by linarith)

theorem shift (h : Before S x y) (a : I → ℝ) :
    Before S (fun i => (x i).shift (a i)) (fun i => (y i).shift (a i)) :=
  h.shift_le fun _ hδ => .of_forall fun _ => le_add_of_nonneg_right hδ.le

theorem iso (hx : Near S.u x) (h : ∀ᶠ i in S.u, ∃ e, (x i).Iso (y i) e) :
    Before S x y := by
  refine .of_pouch fun _ hε => ?_
  filter_upwards [hx.in_pouch, pouch_lift h] with _ hg ⟨_, he⟩
  exact (Gen.Gets.iso hg he).mono hε.le

theorem zero (hx : Near S.u x) (hy : Near S.u y) (h : ∀ᶠ i in S.u, (x i).T = 0) :
    Before S x y := by
  refine .of_pouch fun _ _ => ?_
  filter_upwards [hx.in_pouch, hy.in_pouch, pouch_lift h] with _ a b c
  exact .zero a b c _

variable {J : Type} [Finite J]

theorem branch {g : J → Slip K A} (hg : ∀ j, Near S.u (g j))
    {s : I → Sites} (hs : CloseSites S.u s) (j : J) :
    Before S (g j) (fun i => Gen.concat (s i) (fun k => g k i)) := by
  refine .of_pouch fun _ hε => ?_
  filter_upwards [eventually_all.mpr (fun j => (hg j).in_pouch), hs.in_pouch] with _ h sub
  exact (Gen.Gets.of_branch h j sub).mono hε.le

theorem concat {g : J → Slip K A} (hy : Near S.u y) (h : ∀ j, Before S (g j) y)
    {s : I → Sites} (hs : CloseSites S.u s) :
    Before S (fun i => Gen.concat (s i) (fun j => g j i)) y := by
  refine .of_pouch fun ε hε => ?_
  filter_upwards [hy.in_pouch, eventually_all.mpr (fun j => (h j).in_pouch (half_pos hε)),
    hs.in_pouch, loss_pouch S (Real.log (Nat.card J)) hε] with _ a b c d
  exact (Gen.Gets.fork a b c).mono d

omit [Finite J] in
theorem of_sum [Fintype J] (hx : Near S.u x) (hy : Near S.u y)
    (m : J → ∀ i, Matrix (A i) (x i).X K) (he : ∀ᶠ i in S.u, (x i).T = ∑ j, m j i)
    (h : ∀ j, Before S (fun i => (x i).set (m j i)) y) : Before S x y := by
  refine .of_pouch fun ε hε => ?_

  filter_upwards [hx.in_pouch, hy.in_pouch, pouch_lift he,
    eventually_all.mpr (fun j => (h j).in_pouch (half_pos hε)),
    loss_pouch S (Real.log (Nat.card J)) hε] with _ a b c d e
  exact (Gen.Gets.of_sum a b _ c d).mono e

end Printer.Before
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintNear

/- C02.Print.Table -/
noncomputable section FromC02PrintTable

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G Stamp Filter Printer Moment
open scoped Classical

variable {I : Type 1} {K : Type} [Field K] [CharZero K]

structure Table (S : Setup K I) where

  X : Rows I → Plate
  deck (A : Rows I) : (∀ i, Gen K (A i)) → X A
  perm {A B : Rows I} : A.Gate B → X A → X B
  prod {A B : Rows I} : X A → X B → X (A.prod B)
  stk (P : Slots) {A : Rows I} : (P → X A) → X (copies P A)
  mix (P : Slots) {A : Rows I} : P.GLQ → X (copies P A) → X (copies P A)

  repr {A} (x : X A) : ∃ y, Near S.u y ∧ deck A y = x
  deck_le_iff {A} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    deck A x ≤ deck A y ↔ Before (A := A) S x y
  deck_wire (A) : deck A (fun _ => Gen.wire K _ 0) = (X A).o
  deck_shift {A} {x} (hx : Near S.u x) (r) :
    deck A (fun i => (x i).shift r) = (X A).lift (deck A x) r
  deck_concat {A : Rows I} (x : Bool → ∀ i, Gen K (A i)) (hx : ∀ b, Near S.u (x b)) :
    deck A (fun i => Gen.concat ∅ (fun b => x b i)) =
      deck A (x false) ⊔ deck A (x true)
  deck_perm {A B : Rows I} (g : A.Gate B) {x} (hx : Near S.u x) :
    deck B (fun i => (x i).rows (g i).symm) = perm g (deck A x)
  deck_prod {A B} {x y} (hx : Near S.u x) (hy : Near S.u y) :
    deck (Rows.prod A B) (fun i => (x i).prod (y i)) = prod (deck A x) (deck B y)
  deck_stack (P : Slots) {A : Rows I} (x : P → ∀ i, Gen K (A i)) (hx : ∀ j, Near S.u (x j)) :
    deck (copies P A) (fun i => stackGen P fun j => x j i) =
      stk P (fun j => deck A (x j))
  deck_mix (P : Slots) {A} (g : P.GLQ) {x} (hx : Near S.u x) :
    deck (copies P A) (fun i => mixGen P g (x i)) = mix P g (deck _ x)

variable {S : Setup K I}

abbrev Printer.table [Nonempty I] {τ : Type} {D : Decor τ}
    (F : Printer S D) [F.Ink] : Table S :=
  ⟨F.X, F.deck, F.perm, F.prod, F.stk, F.mix,
    Ink.repr, Ink.deck_le_iff, Ink.deck_wire, Ink.deck_shift, Ink.deck_concat,
    Ink.deck_perm, Ink.deck_prod, Ink.deck_stack, Ink.deck_mix⟩

namespace Table

variable (T : Table S) {A B C : Rows I}

theorem le_of_before {x y : Slip K A} (h : Before S x y) : T.deck A x ≤ T.deck A y :=
  (T.deck_le_iff h.near_out h.near_in).mpr h

theorem deck_iso {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, ∃ e, (x i).Iso (y i) e) :
    T.deck A x = T.deck A y := by
  refine le_antisymm (T.le_of_before (.iso hx h)) (T.le_of_before (.iso (hx.iso h) ?_))
  filter_upwards [h] with i ⟨e, he⟩ using ⟨_, he.symm⟩

theorem deck_eq_of_eventually {x y : Slip K A} (hx : Near S.u x)
    (h : ∀ᶠ i in S.u, x i = y i) : T.deck A x = T.deck A y := by
  refine T.deck_iso hx ?_
  filter_upwards [h] with _ he
  rw [he]
  exact ⟨Equiv.refl _, fun _ _ _ => .rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem deck_concat_le_iff {J : Type} [Finite J] (x : J → Slip K A)
    (hx : ∀ j, Near S.u (x j)) {s : I → Sites} (hs : CloseSites S.u s) (y : T.X A) :
    T.deck A (fun i => Gen.concat (s i) (fun j => x j i)) ≤ y ↔ ∀ j, T.deck A (x j) ≤ y := by
  refine ⟨fun h j => (T.le_of_before (.branch hx hs j)).trans h, ?_⟩

  obtain ⟨z, hz, rfl⟩ := T.repr y
  exact fun h => T.le_of_before (.concat hz (fun j => (T.deck_le_iff (hx j) hz).mp (h j)) hs)

theorem deck_concat_sup' {J : Type} [Fintype J] [Nonempty J] (x : J → Slip K A)
    (hx : ∀ j, Near S.u (x j)) {s : I → Sites} (hs : CloseSites S.u s) :
    T.deck A (fun i => Gen.concat (s i) (fun j => x j i)) =
      Finset.univ.sup' Finset.univ_nonempty (fun j => T.deck A (x j)) := by
  apply eq_of_forall_ge_iff
  intro y
  rw [T.deck_concat_le_iff x hx hs, Finset.sup'_le_iff]
  simp

theorem deck_concat_bool (x : Bool → Slip K A)
    (hx : ∀ j, Near S.u (x j)) {s : I → Sites} (hs : CloseSites S.u s) :
    T.deck A (fun i => Gen.concat (s i) (fun j => x j i)) =
      T.deck A (x false) ⊔ T.deck A (x true) := by
  apply eq_of_forall_ge_iff
  intro y
  rw [T.deck_concat_le_iff x hx hs, Bool.forall_bool, sup_le_iff]

theorem zero_le {x : Slip K A} (hx : Near S.u x) (zero : ∀ᶠ i in S.u, (x i).T = 0)
    (y : T.X A) : T.deck A x ≤ y := by
  obtain ⟨z, hz, rfl⟩ := T.repr y
  exact T.le_of_before (.zero hx hz zero)

def back (x : T.X A) : Slip K A := (T.repr x).choose

theorem near_back (x : T.X A) : Near S.u (T.back x) := (T.repr x).choose_spec.1
theorem deck_back (x : T.X A) : T.deck A (T.back x) = x := (T.repr x).choose_spec.2

end Table

abbrev RowsMat (K : Type) (A B : Rows I) := ∀ i, Matrix (B i) (A i) K

namespace Table
variable (T : Table S) {A B C : Rows I}

def push (m : RowsMat K A B) (x : T.X A) : T.X B :=
  T.deck B (fun i => (T.back x i).left (m i))

theorem push_deck (m : RowsMat K A B) {x} (hx : Near S.u x) :
    T.push m (T.deck A x) = T.deck B (fun i => (x i).left (m i)) := by
  exact le_antisymm
    (T.le_of_before (((T.deck_le_iff (T.near_back _) hx).mp (T.deck_back _).le).left m))
    (T.le_of_before (((T.deck_le_iff hx (T.near_back _)).mp (T.deck_back _).ge).left m))

theorem push_comp (n : RowsMat K B C) (m : RowsMat K A B) (x : T.X A) :
    T.push (fun i => n i * m i) x = T.push n (T.push m x) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx, T.push_deck m hx, T.push_deck n (hx.left m)]
  congr 1
  funext i
  simp [Gen.left, Matrix.mul_assoc]
  rfl

theorem push_id (x : T.X A) : T.push (fun _ => 1) x = x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx]
  simp [Gen.left]

theorem push_zero (x : T.X A) (y : T.X B) : T.push 0 x ≤ y := by
  exact T.zero_le ((T.near_back x).left (0 : RowsMat K A B)) (.of_forall fun i => Matrix.zero_mul _) y

theorem push_lift (m : RowsMat K A B) (x : T.X A) (r : ℝ) :
    T.push m ((T.X A).lift x r) = (T.X B).lift (T.push m x) r := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_shift hx, T.push_deck _ (hx.shift _), T.push_deck m hx,
    ← T.deck_shift (hx.left m)]
  rfl

theorem push_mono (m : RowsMat K A B) : Monotone (T.push m) := by
  intro x y
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [T.push_deck m hx, T.push_deck m hy, T.deck_le_iff hx hy]
  exact fun h => T.le_of_before (h.left m)

theorem push_add (m n : RowsMat K A B) (x : T.X A) :
    T.push (m + n) x ≤ T.push m x ⊔ T.push n x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx, T.push_deck m hx, T.push_deck n hx]
  have aux (a b : T.X B) : (∀ y, b ≤ y → a ≤ y) → a ≤ b := fun h => h _ le_rfl
  apply aux
  intro y
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [sup_le_iff, T.deck_le_iff (hx.left m) hy, T.deck_le_iff (hx.left n) hy]
  rintro ⟨hm, hn⟩
  refine T.le_of_before (.of_sum (hx.left (m + n)) hy
    (fun (b : Bool) i => (if b then n else m) i * (x i).T) ?_ ?_)
  · refine .of_forall fun i => ?_
    erw [Fintype.sum_bool, add_comm]
    exact Matrix.add_mul ..
  · rintro (_ | _)
    · exact hm
    · exact hn

theorem repr_two (x y : T.X A) :
    ∃ z : Bool → Slip K A, (∀ b, Near S.u (z b)) ∧ T.deck A (z false) = x ∧
      T.deck A (z true) = y :=
  ⟨fun b => T.back (if b then y else x), fun _ => T.near_back _, T.deck_back _, T.deck_back _⟩

theorem push_sup (m : RowsMat K A B) (x y : T.X A) :
    T.push m (x ⊔ y) = T.push m x ⊔ T.push m y := by
  obtain ⟨x, hx, rfl, rfl⟩ := T.repr_two x y
  rw [← T.deck_concat x hx, T.push_deck m (.concat hx .empty),
    T.push_deck m (hx false), T.push_deck m (hx true),
    ← T.deck_concat (fun b i => (x b i).left (m i)) (fun b => (hx b).left m)]
  rfl

end Table

def sendMat (K : Type) [Zero K] [One K] {A B : Rows I} (f : ∀ i, A i → B i) : RowsMat K A B :=
  fun i => Matrix.of fun b a => if b = f i a then 1 else 0

def gateMat (K : Type) [Zero K] [One K] {A B : Rows I} (g : A.Gate B) : RowsMat K A B :=
  sendMat K fun i => g i

variable {A B C D : Rows I}

omit [CharZero K] in
theorem gateMat_mul (g : A.Gate B) (i) {X : Type} (m : Matrix (A i) X K) (b x) :
    (gateMat K g i * m) b x = m ((g i).symm b) x := by
  simp [gateMat, sendMat, Matrix.mul_apply, ← Equiv.symm_apply_eq, ite_mul]

omit [CharZero K] in
theorem mul_gateMat (g : A.Gate B) (i) {X : Type} (m : Matrix X (B i) K) (x a) :
    (m * gateMat K g i) x a = m x (g i a) := by
  simp [gateMat, sendMat, Matrix.mul_apply, mul_ite]

namespace Table
variable (T : Table S)

theorem push_gate (g : A.Gate B) (x : T.X A) :
    T.push (gateMat K g) x = T.perm g x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [T.push_deck _ hx, ← T.deck_perm g hx]
  congr 1
  funext i
  unfold Gen.left Gen.rows
  congr 1
  ext b a
  exact gateMat_mul ..

theorem perm_push (g : A.Gate B) (h : C.Gate D) (m : RowsMat K A C) (n : RowsMat K B D)
    (e : ∀ i c a, m i c a = n i (h i c) (g i a)) (x : T.X A) :
    T.perm h (T.push m x) = T.push n (T.perm g x) := by
  rw [← T.push_gate, ← T.push_gate, ← T.push_comp, ← T.push_comp]
  congr 1
  funext i
  ext d a
  rw [gateMat_mul, mul_gateMat, e, Equiv.apply_symm_apply]

theorem perm_refl (x : T.X A) : T.perm (.refl A) x = x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_perm _ hx]
  rfl

theorem perm_trans (g : A.Gate B) (h : B.Gate C) (x : T.X A) :
    T.perm (g.trans h) x = T.perm h (T.perm g x) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_perm _ hx, ← T.deck_perm g hx,
    ← T.deck_perm h (hx.rows (fun i => (g i).symm))]
  rfl

theorem perm_cancel (g : A.Gate B) (x : T.X A) :
    T.perm g.symm (T.perm g x) = x := by
  have he : g.trans g.symm = .refl _ := funext fun i => (g i).self_trans_symm
  rw [← T.perm_trans, he, T.perm_refl]

theorem perm_cancel' (g : A.Gate B) (x : T.X B) :
    T.perm g (T.perm g.symm x) = x :=
  T.perm_cancel g.symm x

theorem perm_injective (g : A.Gate B) : Function.Injective (T.perm g) :=
  Function.LeftInverse.injective (T.perm_cancel g)

theorem perm_of_eventually {g h : A.Gate B} (he : ∀ᶠ i in S.u, g i = h i) (x : T.X A) :
    T.perm g x = T.perm h x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_perm g hx, ← T.deck_perm h hx]
  refine T.deck_eq_of_eventually (hx.rows _) ?_
  filter_upwards [he] with i e
  rw [e]

theorem perm_o (g : A.Gate B) : T.perm g (T.X A).o = (T.X B).o := by
  rw [← T.deck_wire, ← T.deck_perm g .wire, ← T.deck_wire]
  symm
  refine T.deck_iso .wire (.of_forall fun i => ⟨(g i).symm, ?_, fun _ => rfl, ?_⟩)
  · intro p x y
    exact imp_congr_right fun _ => (g i).symm.injective.eq_iff.symm
  · intro b x
    change B i at x
    change (1 : Matrix _ _ K) b x = (1 : Matrix _ _ K) ((g i).symm b) ((g i).symm x)
    simp [Matrix.one_apply]

theorem perm_lift (g : A.Gate B) (x : T.X A) (r : ℝ) :
    T.perm g ((T.X A).lift x r) = (T.X B).lift (T.perm g x) r := by
  rw [← T.push_gate, ← T.push_gate, T.push_lift]

theorem perm_sup (g : A.Gate B) (x y : T.X A) :
    T.perm g (x ⊔ y) = T.perm g x ⊔ T.perm g y := by
  simp only [← T.push_gate, T.push_sup]

theorem perm_sup' {J : Type} {s : Finset J} (hs : s.Nonempty) (g : A.Gate B) (x : J → T.X A) :
    T.perm g (s.sup' hs x) = s.sup' hs (fun j => T.perm g (x j)) :=
  Finset.apply_sup'_eq_sup'_comp hs _ (T.perm_sup g)

theorem perm_mono (g : A.Gate B) : Monotone (T.perm g) := by
  intro x y h
  rw [← T.push_gate, ← T.push_gate]
  exact T.push_mono _ h

end Table
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintTable

/- C02.Print.Tensor -/
noncomputable section FromC02PrintTensor

section
noncomputable section

namespace Conjectures.Bsd.BookModel.Print
open Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T Conjectures.Bsd.SeedC03.HeckeWeil.G Stamp Filter
open scoped Classical

section
variable {K : Type} [Field K] {R S I : Type}

lemma concat_prod_iso [Finite I] (x : I → Gen K R)
    {z : Gen K S} {s} (iz : z.In s) :
    Gen.Iso ((Gen.concat s x).prod z) (Gen.concat s (fun i => (x i).prod z))
      (Equiv.sigmaProdDistrib ..) := by
  refine ⟨?_, fun _ => rfl, fun _ _ => rfl⟩
  rintro a ⟨⟨i, b⟩, u⟩ ⟨⟨j, c⟩, w⟩
  let v := u
  have pour : z.supp ⊆ Gen.tags s x := fun _ h => (iz h).imp_right Or.inl
  let y i := (x i).prod z
  have t : Gen.tags s y = Gen.tags s x := by
    apply Set.Subset.antisymm
    · unfold Gen.tags
      refine Set.insert_subset (.inl rfl) (Set.union_subset (fun _ h => .inr (.inl h))
        (Set.iUnion_subset (fun i => ?_)))
      rintro a ⟨b, c, h⟩
      rcases not_and_or.mp h with e | e
      · exact .inr (.inr (Set.mem_iUnion.mpr ⟨i, _, _, e⟩))
      · exact pour ⟨_, _, e⟩
    · exact Set.insert_subset_insert (Set.union_subset_union (le_refl _) (Set.iUnion_mono (by
        rintro i a ⟨b, c, h⟩; exact ⟨(b, v), (c, v), fun k => h k.1⟩)))
  change ((a ∈ Gen.tags s x → ∃ he : j = i, _) ∧ z.view.rel a u w) ↔
    (a ∈ Gen.tags s y → ∃ he : j = i, _)
  rw [t]
  by_cases ja : j = i
  · subst j
    simp only [exists_prop_of_true]
    constructor
    · rintro ⟨h, k⟩ ha
      exact ⟨h ha, k⟩
    · intro h
      refine ⟨fun ha => (h ha).1, ?_⟩
      by_contra k
      exact k (h (pour ⟨_, _, k⟩)).2
  · suffices (a ∉ Gen.tags s x → z.view.rel a u w) by simpa [ja] using this
    exact fun h => Classical.byContradiction fun k => h (pour ⟨_, _, k⟩)

end

lemma prod_wire_iso (K R S : Type) [Field K] [Finite R] [Finite S] (a) :
    Gen.Iso ((Gen.wire K R a).prod (Gen.wire K S a)) (Gen.wire K (R × S) a) (.refl _) where
  rel := by
    rintro t ⟨x, y⟩ ⟨u, v⟩
    change ((t = a → x = u) ∧ (t = a → y = v)) ↔ (t = a → (x, y) = (u, v))
    simp [imp_and]
  s _ := add_zero _
  tensor := by
    classical
    change ∀ i j : R × S, (Gen.wire K R a).T i.1 j.1 * (Gen.wire K S a).T i.2 j.2 =
      (Gen.wire K (R × S) a).T i j
    rintro ⟨x, y⟩ ⟨u, v⟩
    simp [Gen.wire, Matrix.one_apply, ite_and]
    split_ifs <;> rfl

variable {I : Type 1} {K : Type} [Field K] [CharZero K] {S : Setup K I}

open scoped Kronecker
section
variable {A B C D : Rows I}
def RowsMat.prod (m : RowsMat K A C) (n : RowsMat K B D) :
    RowsMat K (A.prod B) (C.prod D) := fun i => m i ⊗ₖ n i
end

namespace Table
variable (T : Table S) {A B C D : Rows I}

theorem prod_o :
    T.prod (T.X A).o (T.X B).o = (T.X (A.prod B)).o := by
  rw [← T.deck_wire, ← T.deck_wire, ← T.deck_prod .wire .wire, ← T.deck_wire]
  exact T.deck_iso (.prod .wire .wire) (.of_forall fun _ => ⟨_, prod_wire_iso ..⟩)

theorem prod_perm (g : A.Gate C) (h : B.Gate D) (x : T.X A) (y : T.X B) :
    T.prod (T.perm g x) (T.perm h y) = T.perm (g.prod h) (T.prod x y) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_perm g hx, ← T.deck_perm h hy, ← T.deck_prod (hx.rows _) (hy.rows _),
    ← T.deck_prod hx hy, ← T.deck_perm _ (hx.prod hy)]
  rfl

theorem prod_swap (x : T.X A) (y : T.X B) :
    T.perm (.swap A B) (T.prod x y) = T.prod y x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_prod hx hy, ← T.deck_prod hy hx, ← T.deck_perm _ (hx.prod hy)]
  exact T.deck_iso ((hx.prod hy).rows _) (.of_forall fun _ =>
    ⟨Equiv.prodComm .., fun _ _ _ => and_comm, fun _ => add_comm .., fun _ _ => mul_comm ..⟩)

theorem prod_assoc (x : T.X A) (y : T.X B) (z : T.X C) :
    T.perm (.assoc A B C) (T.prod (T.prod x y) z) = T.prod x (T.prod y z) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  obtain ⟨z, hz, rfl⟩ := T.repr z
  rw [← T.deck_prod hx hy, ← T.deck_prod (hx.prod hy) hz, ← T.deck_prod hy hz,
    ← T.deck_prod hx (hy.prod hz), ← T.deck_perm _ ((hx.prod hy).prod hz)]
  exact T.deck_iso (((hx.prod hy).prod hz).rows _) (.of_forall fun _ =>
    ⟨Equiv.prodAssoc .., fun _ _ _ => and_assoc, fun _ => add_assoc .., fun _ _ => mul_assoc ..⟩)

theorem prod_runit (x : T.X A) : T.perm (.runit A) (T.prod x (T.X _).o) = x := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  rw [← T.deck_wire, ← T.deck_prod hx .wire, ← T.deck_perm _ (hx.prod .wire)]
  refine T.deck_iso ((hx.prod .wire).rows _) (.of_forall fun i =>
    ⟨Equiv.prodPUnit _, ?_, fun _ => add_zero _, ?_⟩)
  · exact fun _ _ _ => and_iff_left (fun _ => rfl)
  · intro r a
    change (x i).T r a.1 * (Gen.wire K Unit 0).T () () = (x i).T r a.1
    simp [Gen.wire]

theorem prod_exchange (x : T.X A) (y : T.X B) (z : T.X C) (w : T.X D) :
    T.perm (fun _ => Equiv.prodProdProdComm ..) (T.prod (T.prod x y) (T.prod z w)) =
      T.prod (T.prod x z) (T.prod y w) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  obtain ⟨z, hz, rfl⟩ := T.repr z
  obtain ⟨w, hw, rfl⟩ := T.repr w
  rw [← T.deck_prod hx hy, ← T.deck_prod hz hw, ← T.deck_prod hx hz, ← T.deck_prod hy hw,
    ← T.deck_prod (hx.prod hy) (hz.prod hw), ← T.deck_prod (hx.prod hz) (hy.prod hw),
    ← T.deck_perm _ ((hx.prod hy).prod (hz.prod hw))]
  exact T.deck_iso (((hx.prod hy).prod (hz.prod hw)).rows _) (.of_forall fun _ =>
    ⟨Equiv.prodProdProdComm .., fun _ _ _ => and_and_and_comm,
      fun _ => add_add_add_comm .., fun _ _ => mul_mul_mul_comm ..⟩)

theorem lift_prod (x : T.X A) (y : T.X B) (r : ℝ) :
    T.prod ((T.X A).lift x r) y = (T.X _).lift (T.prod x y) r := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_shift hx, ← T.deck_prod (hx.shift _) hy,
    ← T.deck_prod hx hy, ← T.deck_shift (hx.prod hy)]
  exact T.deck_iso ((hx.shift _).prod hy) (.of_forall fun _ =>
    ⟨Equiv.refl _, fun _ _ _ => .rfl, fun _ => add_right_comm .., fun _ _ => rfl⟩)

theorem prod_lift (x : T.X A) (y : T.X B) (r : ℝ) :
    T.prod x ((T.X B).lift y r) = (T.X _).lift (T.prod x y) r := by
  apply T.perm_injective (.swap A B)
  rw [T.prod_swap, T.perm_lift, T.prod_swap, T.lift_prod]

theorem sup_prod (x x' : T.X A) (y : T.X B) :
    T.prod (x ⊔ x') y = T.prod x y ⊔ T.prod x' y := by
  obtain ⟨x, hx, rfl, rfl⟩ := T.repr_two x x'
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [← T.deck_concat_bool x hx hy.uses_close,
    ← T.deck_prod (.concat hx hy.uses_close) hy,
    ← T.deck_prod (hx _) hy, ← T.deck_prod (hx _) hy,
    ← T.deck_concat_bool (A := A.prod B) (fun j i => (x j i).prod (y i))
      (fun j => (hx j).prod hy) hy.uses_close]
  exact T.deck_iso ((Near.concat hx hy.uses_close).prod hy)
    (.of_forall fun _ => ⟨_, concat_prod_iso _ (in_uses _)⟩)

theorem prod_sup (x : T.X A) (y y' : T.X B) :
    T.prod x (y ⊔ y') = T.prod x y ⊔ T.prod x y' := by
  apply T.perm_injective (.swap A B)
  rw [T.prod_swap, T.perm_sup, T.prod_swap, T.prod_swap, T.sup_prod]

theorem prod_mono {x x' : T.X A} {y y' : T.X B} (hx : x ≤ x') (hy : y ≤ y') :
    T.prod x y ≤ T.prod x' y' := by
  refine le_trans (b := T.prod x y') ?_ ?_
  · rw [← sup_eq_right, ← T.prod_sup, sup_eq_right.mpr hy]
  · rw [← sup_eq_right, ← T.sup_prod, sup_eq_right.mpr hx]

open scoped Kronecker

theorem prod_push (m : RowsMat K A C) (n : RowsMat K B D) (x : T.X A) (y : T.X B) :
    T.prod (T.push m x) (T.push n y) = T.push (m.prod n) (T.prod x y) := by
  obtain ⟨x, hx, rfl⟩ := T.repr x
  obtain ⟨y, hy, rfl⟩ := T.repr y
  rw [T.push_deck m hx, T.push_deck n hy, ← T.deck_prod hx hy,
    ← T.deck_prod (hx.left m) (hy.left n), T.push_deck _ (hx.prod hy)]
  congr 1
  funext i
  simp [Gen.prod, Gen.left, RowsMat.prod, Matrix.mul_kronecker_mul]
  rfl

theorem push_prod (m : RowsMat K A C) (x : T.X A) (y : T.X B) :
    T.prod (T.push m x) y = T.push (m.prod (fun _ => 1)) (T.prod x y) := by
  rw [← T.prod_push, T.push_id]

end Table
end Conjectures.Bsd.BookModel.Print

end
end
end FromC02PrintTensor

/- C02.Stamp.PushesGets -/
noncomputable section FromC02StampPushesGets

namespace Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

open scoped Classical

variable {K R : Type} [Field K] [Finite R] {C : Tariff K}
variable {g h : Gen K R} {b r : ℝ}

theorem Pushes.gets [GetsRules] [WidthRules] (p : Pushes C h g b) (hc : ¬ C.arch) :
    Gets C r ∅ b g h := by
  have : C.Full := C.full_of_nonarch hc
  obtain ⟨hh, hg, M, cost, acts⟩ := p
  let := Fintype.ofFinite g.X
  let := Fintype.ofFinite h.X
  have hunit : C.unit r ∅ = 0 := by
    simp [Tariff.unit, tariffUnit, width_singleton, C.c_nonarch hc]
  let T (i : g.X × h.X) : Matrix R g.X K :=
    Matrix.of fun a x => if x = i.1 then M i.1 i.2 * h.T a i.2 else 0
  have he : g.T = ∑ i, T i := by
    ext a x
    simp [← acts, T, Matrix.sum_apply, Fintype.sum_prod_type,
      finsum_eq_sum_of_fintype]
  suffices ∀ i, Gets C r ∅ b (g.set (T i)) h by
    simpa [hunit] using Gets.of_sum hg hh T he this
  rintro ⟨x,y⟩
  refine Gets.piece (g := g.set (T (x,y))) hg hh (fun _ : Unit => x) (fun _ => y)
    (M x y) ?_ ?_ ?_ ?_ ?_
  · exact fun t _ _ => iff_of_true (g.view.refl t x) (h.view.refl t y)
  · intro _
    have c : C.scalar (M x y) + ↑(g.s x) ≤ (↑(b - g.s x + h.s y) : WithBot ℝ) + ↑(g.s x) := add_le_add_left (cost x y) _
    rwa [← WithBot.coe_add, show b - g.s x + h.s y + g.s x = h.s y + b by ring] at c
  · intro a _
    simp [set, T]
  · rintro a z hz
    change (if z = x then M x y * h.T a y else 0) ≠ 0 at hz
    simp at hz
    exact ⟨(), hz.1.symm⟩
  · intro a z _ hz
    exact ⟨(), (h.sep fun t => (hz t).choose_spec).symm⟩

end Conjectures.Bsd.UpperFlatsBarrierOfEucV1.HW.T.Gen

end FromC02StampPushesGets
