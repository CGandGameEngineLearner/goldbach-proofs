import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SchanuelCube

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Lane, Net, Pattern, Stencil, Fee, Technique, Facts.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1

section

/-! Lane spaces over F₂, dyadic packet combinatorics. -/

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

/-- Binary vectors. -/
abbrev Vec (n : ℕ) := Fin n → ZMod 2

/-- High × low lane bits. -/
abbrev Lane (h l : ℕ) := Vec h × Vec l

variable {k h l : ℕ}

@[simp] lemma card_vec : Fintype.card (Vec k) = 2 ^ k := by simp [Vec, ZMod.card]

lemma vec_sq (x : Vec k) : x + x = 0 := by
  ext i; exact CharTwo.add_self_eq_zero _

lemma lane_sq (x : Lane h l) : x + x = 0 := Prod.ext (vec_sq _) (vec_sq _)

/-- Basis vector. -/
def Vec.e (i : Fin k) : Vec k := fun j => if i = j then 1 else 0

/-- Clear bits below `u`, i.e. project onto packet heads. -/
def top (u : ℕ) (x : Vec k) : Vec k := fun j ↦ if u ≤ j.val then x j else 0

variable (u : ℕ)

@[simp] lemma top_zero : top u (0 : Vec k) = 0 := by ext; simp [top]

lemma top_add (x y : Vec k) : top u (x + y) = top u x + top u y := by
  ext i; simp [top]; split <;> simp

@[simp] lemma top_full (x : Vec k) : top 0 x = x := by ext; simp [top]

@[simp] lemma top_end (x : Vec k) : top k x = 0 := by ext i; simp [top, i.isLt.not_ge]

lemma top_top {u v : ℕ} (h : u ≤ v) (x : Vec k) : top v (top u x) = top v x := by
  ext i; simp only [top]; split_ifs <;> first | rfl | omega

lemma top_minor {u v : ℕ} (h : u ≤ v) (x : Vec k) : top u (top v x) = top v x := by
  ext i; simp only [top]; split_ifs <;> first | rfl | omega

/-- Valid packet heads. -/
def heads (k u : ℕ) : Finset (Vec k) := {r | top u r = r}

/-- A packet at level `u ≤ k` consists of `2^u` indices varying in their first `u` bits;
indexed here by head `r` (empty if `r` invalid). -/
def packet (u : ℕ) (r : Vec k) : Finset (Vec k) := {x | top u x = r}

variable {u : ℕ} {x r : Vec k}

@[simp] lemma mem_packet : x ∈ packet u r ↔ top u x = r := by simp [packet]

lemma mem_heads : r ∈ heads k u ↔ top u r = r := by simp [heads]

@[simp] lemma top_mem : top u x ∈ heads k u := mem_heads.mpr (top_top le_rfl _)

@[simp] lemma zero_mem_heads : (0 : Vec k) ∈ heads k u := mem_heads.mpr (top_zero _)

variable {A : Type} [AddCommMonoid A]

lemma sum_packets (u : ℕ) (f : Vec k → A) :
    ∑ r ∈ heads k u, ∑ x ∈ packet u r, f x = ∑ x, f x :=
  sum_fiberwise_of_maps_to (fun _ _ => top_mem) _

lemma sum_packet_translate (x : Vec k) (f : Vec k → A) :
    ∑ y ∈ packet u (top u x), f y = ∑ z ∈ packet u 0, f (z + x) :=
  (sum_equiv (Equiv.addRight x) (fun z => by simp [top_add]) (fun _ _ => rfl)).symm

@[simp] lemma packet_zero : packet 0 x = {x} := by ext; simp

lemma bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

lemma packet_low (i : Fin k) :
    x ∈ packet i.val 0 ↔ x ∈ packet (i.val + 1) 0 ∧ x i = 0 := by
  simp only [mem_packet]
  constructor
  · intro h
    exact ⟨by rw [← top_top (Nat.le_succ i.val), h, top_zero],
      by simpa [top] using congrFun h i⟩
  · rintro ⟨h, g⟩; ext j
    rcases lt_trichotomy j i with l | rfl | l
    · simp [top, (Fin.mk_lt_mk.mp l).not_ge]
    · simpa [top]
    · have e : i.val + 1 ≤ j.val := l
      simpa [top, e, Nat.le_of_succ_le e] using congrFun h j

lemma sum_packet_succ (i : Fin k) (f : Vec k → A) :
    ∑ x ∈ packet (i.val + 1) 0, f x =
      ∑ x ∈ packet i.val 0, f x + ∑ x ∈ packet i.val 0, f (x + Vec.e i) := by
  rw [← sum_filter_add_sum_filter_not _ (fun x => x i = 0)]
  congr 1
  · exact sum_congr (by ext; rw [packet_low]; exact mem_filter) (fun _ _ => rfl)
  symm
  apply sum_equiv (Equiv.addRight (Vec.e i)) _ (fun _ _ => rfl)
  intro x
  have h : top (i.val + 1) (Vec.e i) = 0 := by
    ext; simp only [top, Vec.e, Pi.zero_apply]; split_ifs <;> first | rfl | omega
  rw [packet_low, mem_filter]; simp only [mem_packet, Equiv.coe_addRight, top_add, h, add_zero,
    Pi.add_apply]
  have e : Vec.e i i = 1 := by simp [Vec.e]
  rcases bit_cases (x i) with g | g <;> simp [e, g, CharTwo.add_self_eq_zero]

lemma card_zero_packet (h : u ≤ k) : (packet u (0 : Vec k)).card = 2 ^ u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have := sum_packet_succ (k := k) ⟨u, h⟩ (fun _ => 1 : _ → ℕ)
    simpa [ih (by omega), pow_succ, mul_two] using this

lemma card_packet (h : u ≤ k) (hr : r ∈ heads k u) : (packet u r).card = 2 ^ u := by
  simpa [mem_heads.mp hr, card_zero_packet h] using
    sum_packet_translate (u := u) r (fun _ => 1 : _ → ℕ)

lemma card_heads (h : u ≤ k) : (heads k u).card * 2 ^ u = 2 ^ k := calc
  _ = ∑ _ ∈ heads k u, 2 ^ u := by rw [sum_const, smul_eq_mul]
  _ = _ := by
    simpa using (show
      (∑ _ ∈ heads k u, (2 ^ u : ℕ)) = ∑ _ : Vec k, 1 by
        rw [← sum_packets u]
        exact sum_congr rfl fun x hx => by simp [card_packet h hx])

/-- Split off `k` pack bits by a linear change preserving the low subspace pointwise. -/
structure Mix (n h k l : ℕ) where
  get : Lane h l × Vec k ≃+ Lane n l
  stripe (s : Vec l) : get ((0, s), 0) = (0, s)

lemma Mix.nonempty {n : ℕ} (eq : n = h + k) : Nonempty (Mix n h k l) := by
  subst n
  let e : Fin (h + k) ≃ Fin h ⊕ Fin k := Fintype.equivOfCardEq (by simp)
  let a : Vec (h + k) ≃+ Vec h × Vec k :=
    { toEquiv := (Equiv.arrowCongr e (Equiv.refl _)).trans
        (Equiv.sumArrowEquivProdArrow ..)
      map_add' := fun _ _ => rfl }
  let b : Lane h l × Vec k ≃+ (Vec h × Vec k) × Vec l :=
    { toFun := fun ((i, j), s) => ((i, s), j)
      invFun := fun ((i, j), s) => ((i, s), j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  refine ⟨b.trans (a.symm.prodCongr (AddEquiv.refl _)), fun s => ?_⟩
  exact Prod.ext (show a.symm 0 = 0 from map_zero _) rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

/-- Bundled finite type for indexing. -/
structure Alphabet where
  ty : Type
  [fin : Fintype ty]

instance (a : Alphabet) : Fintype a.ty := a.fin

instance : CoeSort Alphabet Type := ⟨Alphabet.ty⟩

/-- Bundle an index type. -/
abbrev alphabet (α : Type) [Fintype α] : Alphabet := ⟨α⟩

/-- Signed direction at a position: `false` outgoing. -/
abbrev Port (D : Type) := D × Bool

/-- Opposite port. -/
def rev {D : Type} (p : Port D) : Port D := (p.1, !p.2)

@[simp] theorem rev_rev {D : Type} (p : Port D) : rev (rev p) = p := by simp [rev]

/-- Raw public graph. Image base plus **left** translation of lane.
 Type parameter order directions, bases, lanes. -/
structure Frame (D B X : Type) where
  dart : B → Port D → B × X

/-- Graph plus cable widths in bits (marked on both ends). -/
structure Fabric (D B X : Type) where
  graph : Frame D B X
  w : B × X → Port D → ℕ

variable {D B X Y : Type}

namespace Frame

variable (g : Frame D B X) [AddCommGroup X]

/-- Position at far end of cable. -/
def send (p : Port D) (z : B × X) : B × X :=
  ((g.dart z.1 p).1, (g.dart z.1 p).2 + z.2)

/-- Opposite ports lead back. -/
def Good : Prop := ∀ p z, g.send (rev p) (g.send p z) = z

/-- Follow ports in order. -/
def walk : List (Port D) → B × X → B × X
  | [] => id
  | p :: ps => walk ps ∘ g.send p

end Frame

/-- Potential coefficients. -/
structure Weight where
  a : ℝ
  b : ℝ
  a_ge : 1 ≤ a
  b_nn : 0 ≤ b

namespace Fabric

variable (f : Fabric D B X)

/-- Consistency of marked cable ends. -/
def Good [AddCommGroup X] : Prop :=
  f.graph.Good ∧ ∀ z p, f.w z p = f.w (f.graph.send p z) (rev p)

variable [Fintype D] [Fintype B] [Fintype X]

/-- Total width at position (count both ends on loops). -/
def load (z : B × X) := ∑ p, f.w z p

/-- Total internal cable width. -/
def W : ℕ := ∑ z, ∑ d, f.w z (d, false)

/-- Total width on port over lanes. -/
def total (b : B) (p : Port D) : ℕ := ∑ x, f.w (b, x) p

/-- Mean width on port over lanes. -/
def mean (b : B) (p : Port D) : ℝ := f.total b p / Fintype.card X

/-- Positive load somewhere on the base. -/
def live (b : B) := 0 < ∑ p, f.total b p

/-- Position count over live bases. -/
def n : ℕ := #{b | f.live b} * Fintype.card X

/-- Global flag rounding up the mean live load. -/
def level : ℕ := (∑ b, ∑ p, f.total b p) / f.n + 1

/-- Sum of squared loads. -/
def energy : ℝ := ∑ z, (f.load z : ℝ) ^ 2

/-- Load-spread term: √n times ℓ² norm of loads (by Cauchy would dominate the load sum). -/
def V : ℝ := Real.sqrt (f.n * f.energy)

/-- Potential for contraction estimates. -/
def potential (w : Weight) : ℝ := w.a * f.W + w.b * f.V

/-- Role 0 (none): total load; others components. -/
def vol (z : B × X) : Option (Port D) → ℕ
  | none => f.load z
  | some p => f.w z p

/-- Volume per lane on average (for forecasting). -/
def rate (b : B) : Option (Port D) → ℝ
  | none => ∑ p, f.mean b p
  | some p => f.mean b p

variable {k : ℕ} (s : Fabric D B (Y × Vec k)) [Fintype Y]

/-- Error in forecasting packet volume by base mean. -/
def err (b : B) (p : Option (Port D)) (u : ℕ) (y : Y) (r : Vec k) : ℝ :=
  ∑ i ∈ packet u r, ((s.vol (b, y, i) p : ℝ) - s.rate b p)

/-- Total squared packet error. -/
def loss : ℝ :=
  ∑ b, ∑ p, ∑ u ∈ range (k + 1), ∑ y, ∑ r ∈ heads k u, (s.err b p u y r) ^ 2

/-- Mixer target: total forecast square error controlled by energy. -/
def Mixed : Prop := s.loss ≤ 8 * (k + 1) * s.energy

end Fabric

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

/-- Sites `S`, supplies `A` for a stamp transaction. -/
structure Market where
  S : Alphabet
  A : Alphabet
  endpt : A → Bool → S
  cost : A → ℚ
  pos : ∀ a, 0 < cost a
  size : 2 ≤ Fintype.card S.ty
  connected (x : S) (P : S → Prop) : P x → (∀ a, P (endpt a false) → P (endpt a true)) → ∀ y, P y
  ε : ℚ
  εpos : 0 < ε

/-- Market and index sets for a layer. -/
structure Shape where
  market : Market
  R : Alphabet  -- box bases per old base (i.e. boxes per pack)
  L : Alphabet  -- new bases per old
  C : Alphabet  -- nodes per cell
  T : Alphabet  -- cable labels (tags)

/-- Sites. -/
abbrev Shape.S (g : Shape) := g.market.S

/-- Supplies. -/
abbrev Shape.A (g : Shape) := g.market.A

/-- Layout at a box: which of the pack's positions is the box taking, and which site gets
each body (old gate) and exit (old cable pin)? -/
structure Layout (g : Shape) (k : ℕ) (D : Type) where
  active : Vec k → Bool
  body : Vec k → g.S
  exit : Vec k → Port D → g.S

/-- How to route a cable: stay internal to a cell (`none`), or emit (along indicated
direction); also mark with tag. -/
abbrev Trace (g : Shape) (D' : Type) := Option D' × g.T

/-- Routing indicated locally at box; for old pins, meaningful at active positions. -/
structure Routes (g : Shape) (k : ℕ) (D D' : Type) where
  old : Vec k → Port D → Trace g D'
  supply : g.A → Trace g D'

/-- Base for new-lane family of boxes. -/
abbrev BoxBase (g : Shape) (B : Type) := B × g.R

/-- Base for new-lane family of cells. -/
abbrev CellBase (g : Shape) (B : Type) := B × g.L

/-- House one market transaction. -/
abbrev Box (g : Shape) (B Y : Type) := BoxBase g B × Y

/-- New position. -/
abbrev Cell (g : Shape) (B Y : Type) := CellBase g B × Y

/-- A regrouping and route plan (one per mode); each cell pulls a fixed family of nodes (box
× site). -/
structure Plan (g : Shape) (k : ℕ) (D D' B Y : Type) where
  graph : Frame D' (CellBase g B) Y
  pull : CellBase g B → g.C → BoxBase g B × Y × g.S
  routes : BoxBase g B → Routes g k D D'

/-- Layout partitioning positions among boxes; plans for two modes. -/
structure Pattern (g : Shape) (k : ℕ) (D D' B Y : Type) where
  layout : BoxBase g B → Layout g k D
  owner : B → Vec k → g.R
  plan : Bool → Plan g k D D' B Y

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

/-- Which node a cell pulls (for a given index). -/
def Plan.pullNode [AddCommGroup Y] (a : Plan g k D D' B Y)
    (z : Cell g B Y × g.C) : Box g B Y × g.S :=
  let t := a.pull z.1.1 z.2
  ((t.1, t.2.1 + z.1.2), t.2.2)

/-- Which box owns a position. -/
def Pattern.box (p : Pattern g k D D' B Y) (z : B × Y × Vec k) : Box g B Y :=
  ((z.1, p.owner z.1 z.2.2), z.2.1)

/-- A cable address. -/
abbrev At (g : Shape) (D' B Y : Type) := Cell g B Y × Trace g D'

/-- Where opposite pin would be from here (`t` false here at source). -/
def shift [AddCommGroup Y] (f : Frame D' (CellBase g B) Y) (t : Bool)
    (v : At g D' B Y) : At g D' B Y :=
  (v.2.1.elim v.1 (fun d => f.send (d, t) v.1), v.2)

namespace Pattern

variable (p : Pattern g k D D' B Y) (m : Bool) (host : Box g B Y → g.S → Cell g B Y)

/-- Address of old pin in routing. -/
def oldAt (z : B × Y × Vec k) (d : Port D) : At g D' B Y :=
  (host (p.box z) ((p.layout (p.box z).1).exit z.2.2 d),
   ((p.plan m).routes (p.box z).1).old z.2.2 d)

/-- Address of supply pin in routing. -/
def supplyAt (b : Box g B Y) (a : g.A) (t : Bool) : At g D' B Y :=
  (host b (g.market.endpt a t), ((p.plan m).routes b.1).supply a)

/-- Source addresses for old and supply cables. -/
def srcBoth : ((B × Y × Vec k) × D) ⊕ (Box g B Y × g.A) → At g D' B Y
  | .inl (z, d) => p.oldAt m host z (d, false)
  | .inr (b, a) => p.supplyAt m host b a false

/-- Given `host` assigning nodes to cells: pulls respect hosts; addresses at both cable ends
agree up to shift (`old` for old cables and `supply` for supplies); source address
identifies cable. -/
structure Hosted [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  place (u) : let x := (p.plan m).pullNode u; host x.1 x.2 = u.1
  old (z d) :
    p.oldAt m host (f.send (d, false) z) (d, true) =
      shift (p.plan m).graph false (p.oldAt m host z (d, false))
  supply (b a) :
    p.supplyAt m host b a true = shift (p.plan m).graph false (p.supplyAt m host b a false)
  inject : Function.Injective (p.srcBoth m host)

/-- Layout partitions positions (each active at its owner box only). Both plans arrange a
good frame on cells, a bijective pull of nodes and consistent routing of cables. -/
structure Valid [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  partition (b r i) : (p.layout (b, r)).active i ↔ r = p.owner b i
  graph (m : Bool) : (p.plan m).graph.Good
  bij (m : Bool) : Function.Bijective (p.plan m).pullNode
  hosted (m : Bool) : ∃ h, p.Hosted m h f

end Pattern

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

/-! How to specify a pattern with public locality. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

/-- Window of data: cable means and pack shifts on an indexed neighborhood,
plus one global level. -/
structure Window (k : ℕ) (D H : Type) where
  μ : H → Port D → ℝ
  shift : H → Port D → Vec k
  level : ℕ

/-- Pattern data at a base, with neighborhood indices in lieu of addresses. -/
structure Local (g : Shape) (k : ℕ) (D D' H : Type) where
  layout : g.R → Layout g k D
  owner : Vec k → g.R
  dart : Bool → g.L → Port D' → H × g.L
  pull : Bool → g.L → g.C → H × g.R × g.S
  routes : Bool → g.R → Routes g k D D'

/-- Rule for obtaining local pattern data from window. Neighborhood specified by a (fixed
finite) family of paths. -/
structure Stencil (g : Shape) (k : ℕ) (D D' : Type) where
  H : Alphabet
  path : H → List (Port D)
  rule : Window k D H → Local g k D D' H

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

namespace Stencil

variable (s : Stencil g k D D') [AddCommGroup Y]

/-- At each path, endpoint base and associated lane shift (pack bits discarded). -/
def loc (f : Frame D B (Y × Vec k)) (b : B) (h : s.H) : B × Y :=
  let t := f.walk (s.path h) (b, 0)
  (t.1, t.2.1)

/-- Assemble from local data and neighborhood addresses. -/
def assemble (loc : B → s.H → B × Y) (rule : B → Local g k D D' s.H) :
    Pattern g k D D' B Y where
  layout b := (rule b.1).layout b.2
  owner b := (rule b).owner
  plan m := {
    graph.dart v d :=
      let t := (rule v.1).dart m v.2 d
      let z := loc v.1 t.1
      ((z.1, t.2), z.2)
    pull v c :=
      let t := (rule v.1).pull m v.2 c
      let z := loc v.1 t.1
      ((z.1, t.2.1), z.2, t.2.2)
    routes b := (rule b.1).routes m b.2
  }

variable [Fintype D] [Fintype B] [Fintype Y]
  (f : Fabric D B (Y × Vec k))

/-- Read the window from the fabric. -/
def window (b : B) : Window k D s.H where
  μ h := f.mean (s.loc f.graph b h).1
  shift h d := (f.graph.dart (s.loc f.graph b h).1 d).2.2
  level := f.level

/-- Assembled pattern: window determines local data; path indices routed into actual
locations. -/
def pattern : Pattern g k D D' B Y := s.assemble (s.loc f.graph) (s.rule ∘ s.window f)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Stencil

end

section

/-! Stamp fees and effect on load. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

/-- Demand widths at a box (or just the type for holding old pin values on a pack). -/
abbrev Request (k : ℕ) (D : Type) := Vec k → Port D → ℕ

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

/-- Demand: one wire per old pin to connect body to exit (width zero on inactive positions). -/
def Pattern.ask (p : Pattern g k D D' B Y) (f : Fabric D B (Y × Vec k))
    (b : Box g B Y) : Request k D :=
  fun i d => if (p.layout b.1).active i then f.w (b.1.1, b.2, i) d else 0

variable [Fintype D]

/-- Total demand width at box. -/
def mass (w : Request k D) := ∑ i, ∑ d, w i d

/-- Widths acquired from supplies and combined counter, for one transaction branch. -/
structure Fee (g : Shape) where
  width : g.A → ℕ
  counter : ℕ

/-- Width emitted (count old cables at source). -/
def Routes.kept (r : Routes g k D D') (w : Request k D) (fee : Fee g) : ℕ :=
  (∑ i, ∑ d, if (r.old i (d, false)).1.isSome then w i (d, false) else 0) +
  ∑ a, if (r.supply a).1.isSome then fee.width a else 0

namespace Pattern

variable [Fintype B] [Fintype Y]
  (p : Pattern g k D D' B Y) (f : Fabric D B (Y × Vec k))
  (fee : Box g B Y → Fee g)

/-- Total emitted width in mode. -/
def kept (m : Bool) : ℕ :=
  ∑ b, ((p.plan m).routes b.1).kept (p.ask f b) (fee b)

/-- Selected mode, minimizing total emitted width. -/
def best : Bool := decide (p.kept f fee true < p.kept f fee false)

/-- Pin width pile including old and supply cables, counting each incident end. -/
def pile (b : Box g B Y) : ℕ :=
  mass (p.ask f b) + 2 * ∑ a, (fee b).width a

/-- Coarse bounds sufficient for geometry. -/
structure Outcome [Fintype D'] [AddCommGroup Y]
    (f' : Fabric D' (CellBase g B) Y) : Prop where
  load (z) : f'.load z ≤ ∑ c : g.C, p.pile f fee
      ((p.plan (p.best f fee)).pullNode (z, c)).1
  W (m) : f'.W ≤ p.kept f fee m

end Pattern

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

section

variable {g : Shape} {k : ℕ} {D : Type} [Fintype D]

/-- Upper bound for demand price when supplies respect caps. -/
def Quote (l : Layout g k D) (w : Request k D) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ p : Price ℚ g.S,
    (∀ a, p.d (g.market.endpt a false) (g.market.endpt a true) ≤ g.market.cost a) →
    (∑ i, ∑ d, w i d * p.d (l.body i) (l.exit i d)) ≤ x

/-- Fee estimates expected from stamp; `A` is structural constant, `B` the (possibly huge)
fixed tax per box. -/
structure Fair (A B : ℕ) (l : Layout g k D) (w : Request k D)
    (t : Fee g) : Prop where
  width : (∑ a, t.width a) ≤ A * mass w
  cost (x) : Quote l w x →
    (∑ a, t.width a * (g.market.cost a : ℝ)) ≤
      x + (g.market.ε : ℝ) * mass w + (A : ℝ) * t.counter + B

end

/-- Shape and local rule specifying a pattern. -/
structure Move (k : ℕ) (D D' : Type) where
  shape : Shape
  stencil : Stencil shape k D D'

/-- Produces a valid pattern; controls potential under mixer hypothesis on current fabric,
fee estimates for transactions and `Outcome` bounds for the new fabric. -/
structure Sound {k : ℕ} {D D' : Type} [Fintype D] [Fintype D']
    (const : Market → ℕ) (before after : Weight) (factor : ℝ)
    (move : Move k D D') : Prop where
  valid {B Y : Type} [Fintype B] [Fintype Y] [AddCommGroup Y]
    (f : Fabric D B (Y × Vec k)) : f.Good →
      (move.stencil.pattern f).Valid f.graph
  bound : ∃ C : ℕ, ∀ (B Y : Type) [Fintype B] [Fintype Y] [AddCommGroup Y]
    (f : Fabric D B (Y × Vec k)) (fee : Box move.shape B Y → Fee move.shape)
    (f' : Fabric D' (CellBase move.shape B) Y) (tax : ℕ), f.Good → f.Mixed →
      let p := move.stencil.pattern f
      (∀ b, Fair (const move.shape.market) tax (p.layout b.1) (p.ask f b) (fee b)) →
      p.Outcome f fee f' →
      f'.potential after ≤ factor * f.potential before +
        C * (∑ b, ((fee b).counter : ℝ)) +
        C * (tax + 1 : ℝ) * Fintype.card (B × (Y × Vec k))

/-- Phase index `i` runs from 0 to `last`. -/
def ratio {last : ℕ} (i : Fin (last + 1)) : ℝ := if i.val = last then 1 / 4 else 1

/-- Phase successor (wrapping). -/
def nextPhase {last : ℕ} (i : Fin (last + 1)) : Fin (last + 1) :=
  if h : i.val = last then 0 else ⟨i.val + 1, by omega⟩

/-- Packing dimension `k` and fixed cycle of moves, returning to same direction set with
factor `1/4` (up to additive errors). -/
structure Strategy (const : Market → ℕ) where
  k : ℕ
  last : ℕ
  D : Fin (last + 1) → Alphabet
  size : 6 ≤ Fintype.card (D 0).ty
  weight : Fin (last + 1) → Weight
  move (i) : Move k (D i) (D (nextPhase i))
  sound (i) : Sound const (weight i) (weight (nextPhase i)) (ratio i) (move i)

/-- Geometric contraction strategy available under dimension failure. -/
class Technique : Prop where
  exists_strategy {n : ℕ} (npos : 0 < n) (fail : ¬ EucFlatOAI n) (const : Market → ℕ) :
    Nonempty (Strategy const)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

/-! Basic fabric identities. -/

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {D B X : Type}

/-- Permutation of positions following a signed direction. -/
def Frame.Good.perm [AddCommGroup X] {g : Frame D B X} (h : g.Good) (p : Port D) :
    Equiv.Perm (B × X) where
  toFun := g.send p
  invFun := g.send (rev p)
  left_inv := h p
  right_inv z := by simpa only [rev_rev] using h (rev p) z

lemma sum_port [Fintype D] {M : Type} [AddCommMonoid M] (f : Port D → M) :
    ∑ p, f p = ∑ d, f (d, false) + ∑ d, f (d, true) := by
  rw [Fintype.sum_prod_type]
  simp [sum_add_distrib, add_comm]

namespace Fabric

variable (f : Fabric D B X)

lemma load_one [Fintype D] (z p) : f.w z p ≤ f.load z :=
  single_le_sum (f := f.w z) (fun _ _ => Nat.zero_le _) (mem_univ p)

variable [Fintype D] [Fintype X]

lemma total_load (b) : ∑ p, f.total b p = ∑ x, f.load (b, x) := sum_comm

lemma rate_eq (b p) : f.rate b p =
    ((∑ x, f.vol (b, x) p : ℕ) : ℝ) / Fintype.card X := by
  cases p with
  | some => rfl
  | none => simp only [rate, vol, mean, ← total_load, Nat.cast_sum, div_eq_mul_inv, sum_mul]

variable [Fintype B]

lemma Good.sum_load [AddCommGroup X] {f : Fabric D B X} (h : f.Good) :
    ∑ z, f.load z = 2 * f.W := by
  simp_rw [load, sum_port, sum_add_distrib, W, two_mul]
  congr 1
  rw [sum_comm, sum_comm (f := fun z d => f.w z (d, false))]
  exact sum_congr rfl fun d _ => Fintype.sum_equiv (h.1.perm (d, true)) _ _ (fun z => h.2 z _)

lemma potential_ge (w) : (f.W : ℝ) ≤ f.potential w :=
  (le_mul_of_one_le_left (Nat.cast_nonneg _) w.a_ge).trans
    (le_add_of_nonneg_right (mul_nonneg w.b_nn (Real.sqrt_nonneg _)))

lemma n_le : f.n ≤ Fintype.card (B × X) := by
  rw [Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (card_le_univ _)

/-- Useful global scale encoding bound. -/
lemma level_le (c : ℕ) (h : ∀ z, f.load z ≤ c) : f.level ≤ c + 1 := by
  have : (∑ b, ∑ p, f.total b p) ≤ f.n * c := calc
    _ ≤ ∑ b : B, if f.live b then Fintype.card X * c else 0 := by
      refine sum_le_sum fun b _ => ?_
      split
      · rw [total_load]
        simpa using sum_le_sum (s := univ) fun x _ => h (b, x)
      next hb => exact Nat.le_of_not_gt hb
    _ = _ := by rw [← sum_filter, sum_const]; simp [n, mul_assoc]
  exact Nat.succ_le_succ ((Nat.div_le_div_right this).trans (by
    rcases Nat.eq_zero_or_pos f.n with z | z
    · simp [z]
    · rw [Nat.mul_div_cancel_left _ z]))

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Fabric

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Euc/Tools.lean and Press/
Geo/Bill, Geo/Energy, Geo/Rates, Geo/Motion, Geo/Shrink, Geo/ShrinkRoutes, Geo/Discount, Geo/ShrinkMove, Geo/Probe, Geo/Diffuse, Geo/Bundle, Geo/Refresh, Geo/RefreshRoutes, Geo/RefreshMove, Geo/Strategy.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- Payment per unit of outgoing volume (strict discount). -/
def rate : ℝ := 99999 / 100000

def epsilon : ℚ := 1 / 1000000
def eps : ℝ := epsilon

lemma rate0 : 0 ≤ rate := by unfold rate; norm_num

lemma epsPos : 0 < epsilon := by unfold epsilon; norm_num

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
  (f : Fabric D B (Y × Vec k)) (p : Pattern g k D D' B Y)

/-- Full pack size × level. -/
def xscale : ℝ := 2 ^ k * (f.level : ℝ)

/-- Load and all error signals indexed by one representative slot.
Choose representative the packet head itself. -/
def power (b : B) (y : Y) (i : Vec k) : ℝ :=
  (f.load (b, y, i) : ℝ) ^ 2 +
    ∑ role, ∑ u ∈ range (k + 1),
      if i ∈ heads k u then (f.err b role u y i) ^ 2 else 0

def slots (b : BoxBase g B) : Finset (Vec k) := {i | (p.layout b).active i}

/-- Drift, enough to pay deviations from forecast. -/
def drift (z : Box g B Y) : ℝ :=
  √(∑ i ∈ slots p z.1, power f z.1.1 z.2 i)

/-- Occupancy (independent of lane in `Y`). -/
def Busy (b : BoxBase g B) : Prop :=
  f.live b.1 ∧ (slots p b).Nonempty

def occ (z : Box g B Y) : ℝ := if Busy f p z.1 then 1 else 0

/-- Occupied box count. -/
def N : ℝ := ∑ z, occ f p z

-- Box mass / outgoing volume.
def wt (z : Box g B Y) : ℝ := mass (p.ask f z)
def ow (z : Box g B Y) : ℝ :=
  ∑ i, ∑ d, (p.ask f z i (d, false) : ℝ)

/-- Does a supply count toward retention? -/
def routed (r : Routes g k D D') (a : g.A) : ℝ :=
  if (r.supply a).1.isSome then 1 else 0

/-- Certificate; flag `refresh` is 0 for shrink and 1 for refresh. -/
structure Bill (refresh surcharge : ℝ) : Prop where
  casesR : refresh = 0 ∨ refresh = 1
  g0 : 0 ≤ surcharge
  market : g.market.ε = epsilon
  valid : p.Valid f.graph
  count : N f p * 2 ^ k ≤ 8 * (f.n : ℝ)
  quoted (z : Box g B Y) (busy : Busy f p z.1) :
    Quote (p.layout z.1) (p.ask f z)
      (rate * ow f p z + surcharge * drift f p z + 100 * refresh * xscale f)
  cap (hr : refresh = 1) (z : Box g B Y) (busy : Busy f p z.1) :
    wt f p z ≤ xscale f + drift f p z
  old (hr : refresh = 0) (m b i d) : (((p.plan m).routes b).old i (d, false)).1 = none
  cost (b a) :
    routed ((p.plan false).routes b) a + routed ((p.plan true).routes b) a ≤
      2 * (g.market.cost a : ℝ)

/-! ## Local estimates -/

section
omit [Fintype B] [Fintype Y] [AddCommGroup Y]

lemma wt0 z : 0 ≤ wt f p z := by unfold wt; positivity

lemma ow0 z : 0 ≤ ow f p z := by unfold ow; positivity

lemma sum_ask z (c : Vec k → Port D → ℝ) :
    (∑ i, ∑ d, (p.ask f z i d : ℝ) * c i d) =
      ∑ i ∈ slots p z.1, ∑ d, (f.w (z.1.1, z.2, i) d : ℝ) * c i d := by
  rw [slots, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (p.layout z.1).active i <;> simp [Pattern.ask, h]

lemma wt_eq z : wt f p z = ∑ i ∈ slots p z.1, (f.load (z.1.1, z.2, i) : ℝ) := by
  simpa [wt, mass, Fabric.load] using sum_ask f p z (fun _ _ => 1)

lemma ow_eq z : ow f p z =
    ∑ i ∈ slots p z.1, ∑ d, (f.w (z.1.1, z.2, i) (d, false) : ℝ) := by
  rw [ow, slots, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : (p.layout z.1).active i <;> simp [Pattern.ask, h]

lemma live_iff {X : Type} [Fintype X] (f : Fabric D B X) (b : B) :
    f.live b ↔ ∃ x, 0 < f.load (b, x) := by
  rw [Fabric.live, f.total_load]
  simp [sum_pos_iff_of_nonneg]

end

section
omit [Fintype B] [AddCommGroup Y]

lemma occ0 z : 0 ≤ occ f p z := by unfold occ; split <;> norm_num

lemma occ_sq z : occ f p z ^ 2 = occ f p z := by unfold occ; split <;> norm_num

lemma wt_dead z (h : ¬ Busy f p z.1) : wt f p z = 0 := by
  rw [wt_eq]
  refine sum_eq_zero fun i hi => ?_
  norm_cast
  by_contra! ha
  exact h ⟨(live_iff ..).mpr ⟨_, Nat.pos_of_ne_zero ha⟩, i, hi⟩

lemma power_load b y i : (f.load (b, y, i) : ℝ) ^ 2 ≤ power f b y i := by
  unfold power
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
    split <;> positivity)

lemma power0 b y i : 0 ≤ power f b y i :=
  (sq_nonneg _).trans (power_load f b y i)

lemma power_err b role u y i (hu : u ≤ k) (hi : i ∈ heads k u) :
    (f.err b role u y i) ^ 2 ≤ power f b y i := by
  unfold power
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  refine le_trans ?_ (single_le_sum ?_ (mem_univ role))
  · refine le_trans ?_ (single_le_sum ?_ (mem_range.mpr (Nat.lt_succ_of_le hu)))
    · rw [ite_eq_left hi]
    · intro _ _; split <;> positivity
  · intros; exact sum_nonneg fun _ _ => by split <;> positivity

lemma drift0 z : 0 ≤ drift f p z := Real.sqrt_nonneg _

lemma drift_sq z :
    drift f p z ^ 2 = ∑ i ∈ slots p z.1, power f z.1.1 z.2 i :=
  Real.sq_sqrt (sum_nonneg fun i _ => power0 f z.1.1 z.2 i)

lemma drift_power z {i} (hi : i ∈ slots p z.1) :
    power f z.1.1 z.2 i ≤ drift f p z ^ 2 := by
  rw [drift_sq]
  exact single_le_sum (fun i _ => power0 f z.1.1 z.2 i) hi

lemma drift_load z {i} (hi : i ∈ slots p z.1) :
    (f.load (z.1.1, z.2, i) : ℝ) ≤ drift f p z :=
  le_of_sq_le_sq ((power_load ..).trans (drift_power f p z hi)) (drift0 ..)

/-- Drift covers forecast error for any packet with head in this box. -/
lemma packet_vol z role u i (hu : u ≤ k) (hi : i ∈ heads k u) (ha : i ∈ slots p z.1) :
    |(∑ j ∈ packet u i, (f.vol (z.1.1, z.2, j) role : ℝ)) - 2 ^ u * f.rate z.1.1 role|
      ≤ drift f p z := by
  have h := (power_err f z.1.1 role u z.2 i hu hi).trans (drift_power f p z ha)
  rw [Fabric.err, sum_sub_distrib, sum_const, nsmul_eq_mul, card_packet hu hi] at h
  push_cast at h
  exact le_of_sq_le_sq (by rwa [sq_abs]) (drift0 ..)

end

/-! ## Global estimates -/

section
omit [AddCommGroup Y]

lemma xscale0 : 0 ≤ xscale f := by unfold xscale; positivity

lemma N0 : 0 ≤ N f p := sum_nonneg fun z _ => occ0 f p z

lemma energy0 {X : Type} [Fintype X] (f : Fabric D B X) :
    0 ≤ f.energy := by unfold Fabric.energy; positivity

lemma V0 {X : Type} [Fintype X] (f : Fabric D B X) :
    0 ≤ f.V := Real.sqrt_nonneg _

lemma V_sq {X : Type} [Fintype X] (f : Fabric D B X) :
    f.V ^ 2 = f.n * f.energy :=
  Real.sq_sqrt (mul_nonneg (by positivity) (energy0 f))

lemma sum_power : (∑ z : B × Y × Vec k, power f z.1 z.2.1 z.2.2) =
    f.energy + f.loss := by
  unfold power Fabric.energy Fabric.loss
  rw [sum_add_distrib]
  congr 1
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [sum_comm (γ := Vec k) (α := Option (Port D))]
  rw [sum_comm]
  refine sum_congr rfl fun role _ => ?_
  simp_rw [sum_comm (γ := Vec k) (α := ℕ)]
  rw [sum_comm]
  simp

end

omit [Fintype D] in
lemma sum_slots (ok : p.Valid f.graph) (c : B × Y × Vec k → ℝ) :
    (∑ z : Box g B Y, ∑ i ∈ slots p z.1, c (z.1.1, z.2, i)) = ∑ z, c z := by
  simp only [Fintype.sum_prod_type, slots, sum_filter]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp [ok.partition]

lemma sum_wt (ok : p.Valid f.graph) (good : f.Good) :
    ∑ z, wt f p z = 2 * (f.W : ℝ) := by
  simp_rw [wt_eq]
  rw [sum_slots f p ok (fun z => (f.load z : ℝ))]
  exact_mod_cast good.sum_load

lemma sum_ow (ok : p.Valid f.graph) : ∑ z, ow f p z = f.W := by
  simp_rw [ow_eq]
  rw [sum_slots f p ok (fun z => ∑ d, (f.w z (d, false) : ℝ))]
  simp [Fabric.W]

/-- Crucial L² control. -/
lemma drift_sum (ok : p.Valid f.graph) (mix : f.Mixed) :
    ∑ z, drift f p z ^ 2 ≤ 9 * (k + 1 : ℝ) * f.energy := by
  simp_rw [drift_sq]
  rw [sum_slots f p ok (fun z => power f z.1 z.2.1 z.2.2), sum_power]
  unfold Fabric.Mixed at mix
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (energy0 f)]

lemma level_sum (good : f.Good) :
    (f.n : ℝ) * f.level ≤ 2 * f.W + f.n := by
  norm_cast
  unfold Fabric.level
  simp_rw [f.total_load, ← Fintype.sum_prod_type, good.sum_load]
  rw [mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le ..) _

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

end

section

/-! # Energy: bounding new V via occupancy and box squared mass -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

/-- Deviation scale, going to zero. -/
def delta (k : ℕ) : ℝ := √(8 * (9 * ((k : ℝ) + 1)) / 2 ^ k)

lemma delta0 k : 0 ≤ delta k := Real.sqrt_nonneg _

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype D'] [Fintype B] [Fintype Y] [AddCommGroup Y]
  {f : Fabric D B (Y × Vec k)} {p : Pattern g k D D' B Y}
  {r G : ℝ} (bill : Bill f p r G) (good : f.Good) (mix : f.Mixed)
  {fee : Box g B Y → Fee g} {A tax : ℕ}
  (fair : ∀ z, Fair A tax (p.layout z.1) (p.ask f z) (fee z))
  {f' : Fabric D' (CellBase g B) Y} (outcome : p.Outcome f fee f')

lemma sq_sum {α : Type} (s : Finset α) (x : α → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) x

section
omit [Fintype D']

include bill good in
lemma total_scale : N f p * xscale f ≤ 8 * (2 * f.W + f.n) := by
  rw [xscale, ← mul_assoc]
  calc
    _ ≤ (8 * (f.n : ℝ)) * f.level := by gcongr 1; exact bill.count
    _ ≤ _ := by rw [mul_assoc]; gcongr; exact level_sum f good

include bill mix in
/-- Thus linear errors charging drift over occupied boxes are negligible. -/
lemma deviation : N f p * (∑ z, drift f p z ^ 2) ≤ (delta k * f.V) ^ 2 := by
  calc
    _ ≤ (8 * f.n / 2 ^ k) * (9 * (k + 1) * f.energy) := by
      gcongr
      · exact (le_div_iff₀ (by positivity)).mpr bill.count
      · exact drift_sum f p bill.valid mix
    _ = _ := by
      rw [mul_pow, V_sq, delta, Real.sq_sqrt (by positivity)]
      ring

include bill in
lemma raw_sq :
    ∑ z, wt f p z ^ 2 ≤ 2 ^ k * f.energy := by
  unfold Fabric.energy
  rw [← sum_slots f p bill.valid, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [wt_eq]
  refine (sq_sum ..).trans ?_
  gcongr
  exact_mod_cast (card_le_univ _).trans_eq card_vec

include bill good mix in
/-- Depth cost (`√N` times L² mass norm). -/
lemma depth :
    √(N f p * ∑ z, wt f p z ^ 2) ≤
      r * (16 * (2 * f.W + f.n) + 2 * delta k * f.V) + (1 - r) * (3 * f.V) := by
  have := V0 f
  have := delta0 k
  rcases bill.casesR with hr | hr
  · simp only [hr, zero_mul, sub_zero, one_mul, zero_add]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    refine (mul_le_mul_of_nonneg_left (raw_sq bill) (N0 ..)).trans ?_
    rw [← mul_assoc, mul_pow, V_sq, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (bill.count.trans ?_) (energy0 f)
    gcongr; norm_num
  · simp only [hr, one_mul, sub_self, zero_mul, add_zero]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    -- On refresh, improve the raw bound via the per-box mass cap.
    have h : ∑ z, wt f p z ^ 2 ≤
        N f p * (xscale f ^ 2 * 2) + (∑ z, drift f p z ^ 2) * 2 := by
      rw [N, sum_mul, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      unfold occ
      split
      · rename_i hb
        refine (pow_le_pow_left₀ (wt0 ..) (bill.cap hr z hb) 2).trans ?_
        linarith only [sq_nonneg (xscale f - drift f p z)]
      · rename_i hb
        rw [wt_dead _ _ _ hb, zero_mul, zero_add]
        norm_num
        positivity
    refine (mul_le_mul_of_nonneg_left h (N0 ..)).trans ?_
    have s2 := pow_le_pow_left₀ (mul_nonneg (N0 ..) (xscale0 ..)) (total_scale bill good) 2
    have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        2 * x ^ 2 + 2 * y ^ 2 ≤ (2 * x + 2 * y) ^ 2 := by nlinarith only [mul_nonneg hx hy]
    linarith only [s2, deviation bill mix,
      aux (8 * (2 * f.W + f.n)) (delta k * f.V) (by positivity) (by positivity)]

omit [Fintype B] [Fintype Y] [AddCommGroup Y] in
include fair in
lemma pile_le z : (p.pile f fee z : ℝ) ≤ (1 + 2 * A) * wt f p z := by
  rw [Pattern.pile, wt]
  norm_cast
  rw [add_mul, one_mul, mul_assoc]
  gcongr
  exact (fair z).width

include bill in
lemma sum_pull (m) (cost : Box g B Y → ℝ) :
    (∑ z, ∑ c, cost ((p.plan m).pullNode (z, c)).1) =
    Fintype.card g.S.ty * ∑ b, cost b := by
  rw [← Fintype.sum_prod_type']
  have h := Equiv.sum_comp (Equiv.ofBijective _ (bill.valid.bij m)) (fun z => cost z.1)
  refine h.trans ?_
  simp [Fintype.sum_prod_type, mul_sum]

end

include fair outcome in
/-- A cell at a live new base pulls from an occupied box. -/
lemma live_pay (z : Cell g B Y) (h : f'.live z.1) :
    1 ≤ ∑ c, occ f p ((p.plan (p.best f fee)).pullNode (z, c)).1 := by
  obtain ⟨y, hy⟩ := (live_iff ..).mp h
  obtain ⟨c, _, hc⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
    (hy.trans_le (outcome.load _))
  refine le_trans ?_ (single_le_sum (fun _ _ => occ0 f p _) (mem_univ c))
  -- Lane change `z.2` to `y` doesn't matter for occupancy.
  change 1 ≤ occ f p ((p.plan (p.best f fee)).pullNode ((z.1, y), c)).1
  unfold occ
  split
  · exact le_rfl
  · rename_i hb
    have h' := lt_of_lt_of_le (Nat.cast_pos.mpr hc) (pile_le fair _)
    rw [wt_dead _ _ _ hb, mul_zero] at h'
    exact (lt_irrefl _ h').elim

lemma n_eq {X : Type} [Fintype X] (f : Fabric D B X) :
    (f.n : ℝ) = ∑ z : B × X, if f.live z.1 then (1 : ℝ) else 0 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp [Fabric.n, mul_comm]

include bill fair outcome

lemma count' : (f'.n : ℝ) ≤ Fintype.card g.S.ty * N f p := by
  rw [N, ← sum_pull bill (p.best f fee), n_eq]
  refine sum_le_sum fun z _ => ?_
  split
  · exact live_pay fair outcome z ‹_›
  · exact sum_nonneg fun _ _ => occ0 ..

lemma energy' : f'.energy ≤ Fintype.card g.C.ty *
    (Fintype.card g.S.ty * ((1 + 2 * A) ^ 2 * ∑ z, wt f p z ^ 2)) := by
  rw [mul_sum, ← sum_pull bill (p.best f fee), mul_sum]
  refine sum_le_sum fun z _ => ?_
  have h := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α := ℝ) |>.mpr (outcome.load z)) 2
  push_cast at h
  refine h.trans ((sq_sum ..).trans ?_)
  rw [card_univ]
  gcongr with c
  rw [← mul_pow]
  gcongr
  exact pile_le fair _

omit bill fair outcome

/-- Amplification factor. Need bounded independently of `k`. -/
def amp (g : Shape) (A : ℕ) : ℝ :=
  √(Fintype.card g.C.ty * Fintype.card g.S.ty ^ 2 * (1 + 2 * (A : ℝ)) ^ 2)

lemma amp0 : 0 ≤ amp g A := Real.sqrt_nonneg _

include bill good mix fair outcome in
/-- Thus V control with gain on refresh. -/
lemma V' :
    f'.V ≤ amp g A *
      (r * (16 * (2 * f.W + f.n) + 2 * delta k * f.V) + (1 - r) * (3 * f.V)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (depth bill good mix) amp0)
  rw [Fabric.V, amp, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  refine (mul_le_mul (count' bill fair outcome) (energy' bill fair outcome) (energy0 _)
    (mul_nonneg (by positivity) (N0 ..))).trans ?_
  exact le_of_eq (by ring)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

end

section

/-! # Convert price certificates to retention bounds -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype D'] [Fintype B] [Fintype Y] [AddCommGroup Y]
  {f : Fabric D B (Y × Vec k)} {p : Pattern g k D D' B Y}
  {r G : ℝ} (bill : Bill f p r G) (good : f.Good) (mix : f.Mixed)
  {fee : Box g B Y → Fee g} {A tax : ℕ}
  (fair : ∀ z, Fair A tax (p.layout z.1) (p.ask f z) (fee z))
  {f' : Fabric D' (CellBase g B) Y} (outcome : p.Outcome f fee f')

include bill

section
omit [Fintype D']

lemma r0 : 0 ≤ r := by rcases bill.casesR with h | h <;> simp [h]

lemma retention (m z) :
    ((((p.plan m).routes z.1).kept (p.ask f z) (fee z) : ℕ) : ℝ)
    ≤ r * ow f p z + ∑ a, (fee z).width a * routed ((p.plan m).routes z.1) a := by
  unfold Routes.kept
  push_cast
  apply add_le_add
  · rw [ow, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    rcases bill.casesR with h | h
    · simp [bill.old h, h]
    · rw [h, one_mul]; split
      · exact le_rfl
      · positivity
  · refine sum_le_sum fun a _ => ?_
    unfold routed; split <;> simp

lemma quote_all z : Quote (p.layout z.1) (p.ask f z)
    (rate * ow f p z + G * (occ f p z * drift f p z) + occ f p z * (100 * r * xscale f)) := by
  unfold occ
  split
  · simpa using bill.quoted z ‹_›
  · rename_i hb
    simp only [zero_mul, mul_zero, add_zero]
    have nn := mul_nonneg rate0 (ow0 f p z)
    refine ⟨nn, fun _ _ => ?_⟩
    have h := wt_dead _ _ z hb
    unfold wt mass at h
    norm_cast at h
    simp at h
    simpa [sum_port, h] using nn

include fair in
/--
Average over modes: supply retention covered by market cost,
which in turn is covered by the quote plus fees.
-/
lemma retention_pair z :
    ((((p.plan false).routes z.1).kept (p.ask f z) (fee z) : ℝ) +
     (((p.plan true).routes z.1).kept (p.ask f z) (fee z) : ℝ)) ≤
    2 * ((rate + r) * ow f p z + G * (occ f p z * drift f p z) +
      occ f p z * (100 * r * xscale f) + eps * wt f p z + A * (fee z).counter + tax) := by
  have h := (fair z).cost _ (quote_all bill z)
  rw [bill.market] at h
  rw [← eps, ← wt] at h
  refine (add_le_add (retention bill false z) (retention bill true z)).trans ?_
  rw [add_add_add_comm, ← sum_add_distrib]
  have u :
      (∑ a, ((fee z).width a * routed ((p.plan false).routes z.1) a +
        (fee z).width a * routed ((p.plan true).routes z.1) a))
      ≤ 2 * ∑ a, (fee z).width a * (g.market.cost a : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_add, mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (bill.cost _ _) (by positivity)
  linarith only [h, u]

end

include good mix fair outcome

lemma W' :
    (f'.W : ℝ) ≤
      (rate + r) * f.W + G * (delta k * f.V) + 100 * r * (8 * (2 * f.W + f.n)) +
      eps * (2 * f.W) + A * (∑ z, ((fee z).counter : ℝ)) +
      Fintype.card (Box g B Y) * (tax : ℝ) := by
  have start : 2 * (f'.W : ℝ) ≤ (p.kept f fee false : ℝ) + p.kept f fee true := by
    rw [two_mul]; exact_mod_cast add_le_add (outcome.W false) (outcome.W true)
  rw [Pattern.kept, Pattern.kept, Nat.cast_sum, Nat.cast_sum, ← sum_add_distrib] at start
  have h := start.trans (sum_le_sum fun z _ => retention_pair bill fair z)
  rw [← mul_sum] at h
  refine (le_of_mul_le_mul_left h (by norm_num)).trans ?_
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sum_wt _ _ bill.valid good,
    sum_ow _ _ bill.valid, sum_const, card_univ, nsmul_eq_mul]
  rw [← N, mul_left_comm (N f p)]
  have := r0 bill
  have := bill.g0
  gcongr 5
  -- Bound occupied drift sum and scale sum.
  · apply mul_le_mul_of_nonneg_left _ bill.g0
    refine le_of_sq_le_sq ?_ (mul_nonneg (delta0 _) (V0 _))
    refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
    simp_rw [occ_sq]
    exact deviation bill mix
  · exact total_scale bill good

omit bill good mix fair outcome

/-! ## New potential as function of old W, V and costs -/

def wRate (r amp : ℝ) (w : Weight) : ℝ :=
  w.a * (rate + r + 1600 * r + eps * 2) + w.b * amp * 32 * r

def vRate (r amp G δ : ℝ) (w : Weight) : ℝ :=
  w.a * G * δ + w.b * amp * (r * 2 * δ + (1 - r) * 3)

def nRate (r amp : ℝ) (w : Weight) : ℝ := w.a * 800 * r + w.b * amp * r * 16

lemma a0 (w : Weight) : 0 ≤ w.a := zero_le_one.trans w.a_ge

include bill good mix fair outcome in
lemma weighted (w : Weight) :
    f'.potential w ≤
      wRate r (amp g A) w * f.W + vRate r (amp g A) G (delta k) w * f.V +
      w.a * A * (∑ z, ((fee z).counter : ℝ)) +
      (nRate r (amp g A) w * f.n + w.a * Fintype.card (Box g B Y) * (tax : ℝ)) := by
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (W' bill good mix fair outcome) (a0 w))
    (mul_le_mul_of_nonneg_left (V' bill good mix fair outcome) w.b_nn)).trans ?_
  apply le_of_eq
  unfold wRate vRate nRate
  ring

structure Quality (cost : Market → ℕ) (r G ampBound : ℝ)
    (m : Move k D D') : Prop where
  amp : amp m.shape (cost m.shape.market) = ampBound
  bill {B Y : Type} [Fintype B] [Fintype Y] [AddCommGroup Y]
    (f : Fabric D B (Y × Vec k)) :
      f.Good → Bill f (m.stencil.pattern f) r G

lemma Quality.sound {cost : Market → ℕ} {before after : Weight} {fac C : ℝ}
    {m : Move k D D'} (h : Quality cost r G C m)
    (wok : wRate r C after ≤ fac * before.a)
    (vok : vRate r C G (delta k) after ≤ fac * before.b) :
    Sound cost before after fac m := by
  refine ⟨fun f good => (h.bill f good).valid, ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_ge (max (after.a * cost m.shape.market)
    (max (nRate r C after) (after.a * Fintype.card m.shape.R.ty)))
  rw [max_le_iff, max_le_iff] at hK
  refine ⟨K, ?_⟩
  intro B Y _ _ _ f fee f' tax good mix _ fair outcome
  refine (weighted (h.bill f good) good mix fair outcome after).trans ?_
  rw [h.amp, Fabric.potential, mul_add, ← mul_assoc, ← mul_assoc]
  refine add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right wok (by positivity))
      (mul_le_mul_of_nonneg_right vok (V0 _)))
    (mul_le_mul_of_nonneg_right hK.1 (by positivity))) ?_
  rw [add_comm (tax : ℝ), mul_add, mul_one, add_mul]
  refine add_le_add
    (mul_le_mul hK.2.1 (by exact_mod_cast f.n_le) (by positivity) (by positivity)) ?_
  calc
    _ = (after.a * Fintype.card m.shape.R.ty) * tax * (Fintype.card B * (Fintype.card Y : ℝ)) := by
      simp only [Fintype.card_prod, Nat.cast_mul]
      ring
    _ ≤ _ := by
      simp only [Fintype.card_prod, card_vec]
      push_cast
      gcongr
      · exact hK.2.2
      · exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

lemma delta_tends : Tendsto delta atTop (nhds 0) := by
  have h := fun k => tendsto_pow_const_div_const_pow_of_one_lt k (r := 2) (by norm_num)
  unfold delta
  simpa only [pow_zero, pow_one, zero_add, mul_zero, Real.sqrt_zero, ← add_div,
    ← mul_div_assoc] using
    ((((h 1).add (h 0)).const_mul 9).const_mul 8).sqrt

/-- Moves available as `k` grows with fixed surcharge and amplification. -/
structure Series (cost : Market → ℕ) (r : ℝ) (D D' : Type) [Fintype D] where
  G : ℝ
  amp : ℝ
  amp0 : 0 ≤ amp
  quality : ∀ᶠ k in atTop, ∃ m : Move k D D', Quality cost r G amp m

/-- Given rate bounds at δ = 0 (strict for V), moves are sound for large `k`. -/
lemma Series.eventually_sound {cost : Market → ℕ} {before after : Weight} {fac : ℝ}
    (s : Series cost r D D')
    (wok : wRate r s.amp after ≤ fac * before.a)
    (vok : after.b * s.amp * ((1 - r) * 3) < fac * before.b) :
    ∀ᶠ k in atTop, ∃ m : Move k D D', Sound cost before after fac m := by
  have hv : Tendsto (fun k => vRate r s.amp s.G (delta k) after)
      atTop (nhds (vRate r s.amp s.G 0 after)) :=
    (delta_tends.const_mul _).add
      (((delta_tends.const_mul _).add_const _).const_mul _)
  filter_upwards [s.quality, hv.eventually_le_const (by simpa [vRate] using vok)]
    with k hm ht
  obtain ⟨m, hm⟩ := hm
  exact ⟨m, hm.sound wok ht⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

end

section

/-! # Allocate motion classes in shrinking, then prove savings -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

variable {I D : Type} [Fintype D]

def moved (d : Option D) : ℝ := d.elim 0 fun _ => 1

/--
At most a quarter marked for motion; at least an eighth times
each direction's share marked with that direction (if total forecast positive).
-/
structure FairMotion (s : Finset I) (μ : D → ℝ) (m : I → Option D) : Prop where
  few : (∑ i ∈ s, moved (m i)) ≤ s.card / 4
  enough (w : Option D → ℝ) (wn : ∀ a, 0 ≤ w a) (wnone : w none = 0) :
    (s.card : ℝ) / 8 * (∑ d, μ d * w (some d)) ≤
      (∑ d, μ d) * ∑ i ∈ s, w (m i)

lemma realization (s : Finset I) (n : D → ℕ) (h : (∑ d, n d) ≤ s.card) :
    ∃ m : I → Option D, ∀ w : Option D → ℝ, w none = 0 →
      (∑ i ∈ s, w (m i)) = ∑ d, n d * w (some d) := by
  let e : s ≃ (Σ d, Fin (n d)) ⊕ Fin (s.card - ∑ d, n d) :=
    Fintype.equivOfCardEq (by simp; omega)
  let read : (Σ d, Fin (n d)) ⊕ Fin (s.card - ∑ d, n d) → Option D :=
    Sum.elim (fun d => some (Sigma.fst d)) (fun _ => none)
  refine ⟨fun i => if h : i ∈ s then read (e ⟨i, h⟩) else none, ?_⟩
  intro w hw
  rw [← sum_attach]
  simpa [read, hw, Fintype.sum_sigma] using Equiv.sum_comp e (w ∘ read)

lemma exists_motion (s : Finset I) (μ : D → ℝ)
    (size : 8 * Fintype.card D ≤ s.card) (μn : ∀ d, 0 ≤ μ d) :
    ∃ m, FairMotion s μ m := by
  rcases (sum_nonneg (s := univ) (fun d _ => μn d)).eq_or_lt with h | h
  · have hz := (sum_eq_zero_iff_of_nonneg (fun d _ => μn d)).mp h.symm
    simp only [mem_univ, true_implies] at hz
    refine ⟨fun _ => none, ?_, ?_⟩
    · simp [moved]; exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    · simp [hz]
  let n (d) := ⌈s.card / 8 * μ d / (∑ d, μ d)⌉₊
  have few : (∑ d, (n d : ℝ)) ≤ s.card / 4 := by
    calc
      _ ≤ ∑ d, (s.card / 8 * μ d / (∑ d, μ d) + 1) :=
        sum_le_sum fun d _ => (Nat.ceil_lt_add_one (by have := μn d; positivity)).le
      _ ≤ _ := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, mul_div_cancel_right₀ _ h.ne',
          sum_const, card_univ, nsmul_eq_mul]
        have : (8 : ℝ) * Fintype.card D ≤ s.card := by exact_mod_cast size
        linarith
  obtain ⟨m, eq⟩ := realization s n (by
    exact_mod_cast few.trans (div_le_self (by positivity) (by norm_num)))
  refine ⟨m, ?_, ?_⟩
  · rw [eq _ rfl]
    simpa [moved] using few
  · intro w wn w0
    rw [eq w w0, mul_sum, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (wn _)
    rw [← div_le_iff₀' h]
    exact Nat.le_ceil _

/-- Choose motion labels from local forecasts. -/
def paint (s : Finset I) (μ : D → ℝ) : I → Option D :=
  Classical.epsilon (FairMotion s μ)

lemma painted {s : Finset I} {μ : D → ℝ}
    (size : 8 * Fintype.card D ≤ s.card) (μn : ∀ d, 0 ≤ μ d) :
    FairMotion s μ (paint s μ) :=
  Classical.epsilon_spec (exists_motion s μ size μn)

/--
Cost per outgoing direction and motion labels of both ends. `w x`
is a universal discount when source has label `x`. And if labeling by
`d` doesn't get much discount, stationary-to-stationary along `d` does.
-/
structure Cost (D : Type) where
  c : D → Option D → Option D → ℝ
  w : Option D → ℝ
  interval d x y : c d x y ∈ Set.Icc 0 1
  wn x : 0 ≤ w x
  wnone : w none = 0
  bonus d x y : c d x y + w x ≤ 1
  stationary d : c d none none ≤ 1 - 8 * (1 - rate) + w (some d)

variable (C : Cost D)

omit [Fintype D] in
/-- Per direction, savings from `w` and from stationary-to-stationary. -/
lemma Cost.segment (s : Finset I) (d : D) (x y : I → Option D)
    (fx : (∑ i ∈ s, moved (x i)) ≤ s.card / 4)
    (fy : (∑ i ∈ s, moved (y i)) ≤ s.card / 4) :
    (∑ i ∈ s, (C.c d (x i) (y i) - rate)) ≤
      s.card / 8 * C.w (some d) - (∑ i ∈ s, C.w (x i)) := by
  let r := 1 - C.c d none none
  have rn : 0 ≤ r := sub_nonneg.mpr (C.interval d none none).2
  -- Stationary discount `r` usable on at least half the packets
  -- (by few movers on both sides).
  have point (a b : Option D) :
      C.c d a b - rate ≤ 1 - rate - (1 - moved a - moved b) * r - C.w a := by
    cases a <;> cases b
    · simp [moved, r, C.wnone]
    all_goals
      refine le_trans (sub_le_sub_right ((le_sub_iff_add_le).mpr (C.bonus ..)) _) ?_
      norm_num [moved]
      linarith
  refine (sum_le_sum (fun i _ => point (x i) (y i))).trans ?_
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, ← sum_mul,
    sum_sub_distrib, sum_sub_distrib, sum_const]
  simp only [nsmul_eq_mul]
  have h := mul_le_mul_of_nonneg_left (C.stationary d) (Nat.cast_nonneg s.card)
  linarith only [h, mul_le_mul_of_nonneg_right fx rn, mul_le_mul_of_nonneg_right fy rn,
    mul_nonneg (Nat.cast_nonneg s.card) rn]

/-- Total price at most `rate` times volume, plus forecast error term. -/
lemma match_price (s : Finset I) (μ : D → ℝ) (x : I → Option D)
    (y : D → I → Option D) (μn : ∀ d, 0 ≤ μ d) (fx : FairMotion s μ x)
    (fy : ∀ d, (∑ i ∈ s, moved (y d i)) ≤ s.card / 4)
    (W : D → I → ℝ) (δ : ℝ) (error : ∀ d, ∀ i ∈ s, |W d i - μ d| ≤ δ) :
    (∑ d, ∑ i ∈ s, W d i * (C.c d (x i) (y d i) - rate)) ≤
      Fintype.card D * (s.card : ℝ) * δ := by
  have per (d : D) :
      (∑ i ∈ s, W d i * (C.c d (x i) (y d i) - rate)) ≤
        (μ d * C.w (some d) * (s.card / 8) - μ d * (∑ i ∈ s, C.w (x i))) +
        s.card * δ := by
    calc
      _ ≤ ∑ i ∈ s, (μ d * (C.c d (x i) (y d i) - rate) + δ) := by
        refine sum_le_sum fun i hi => ?_
        rw [← sub_le_iff_le_add', ← sub_mul]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (error d i hi)
        obtain ⟨h, j⟩ := C.interval d (x i) (y d i)
        unfold rate
        rw [abs_le]; constructor <;> linarith
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left (C.segment s d x (y d) fx.few (fy d)) (μn d)]
  -- Enough movers to cover the stationary-discount deficits.
  refine (sum_le_sum (fun d _ => per d)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, sum_const, nsmul_eq_mul, card_univ]
  linarith only [fx.enough C.w C.wn C.wnone]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Shrink

end

section

/-!
# Shrink geometry and stencil

One box per pack. Sites `a` with placement paths to cells. Old cables
end up internal to cells. Supplies can use a new direction per edge.
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

abbrev Site (D : Type) := Option D × Option D
abbrev Edge (D : Type) := Site D × Site D

variable {k : ℕ} {D B Y : Type}

/--
Placement path. `(none, x)`: for bodies with motion label `x`.
`(some d, y)`: outgoing exits for cables to neighbor in direction `d`
and motion label `y` there.
-/
def place (m : Bool) (a : Site D) : List (Port D) :=
  (a.1.toList ++ if m then a.2.toList else []).map (fun d => (d, false))

def center : Site D := (none, none)

lemma still m : place m (center (D := D)) = [] := by cases m <;> rfl

lemma place_dest m d j :
    place m (some d, j) = (d, false) :: place m (none, (j : Option D)) := rfl

def endpt (e : Edge D) (t : Bool) : Site D := if t then e.2 else e.1

/-- Identical placement path in either mode merits half cap. -/
def cap (e : Edge D) : ℚ :=
  if ∃ m, place m e.1 = place m e.2 then 1 / 2 else 1

variable (D) [Fintype D] [Nonempty D]

abbrev market : Market where
  S := alphabet (Site D)
  A := alphabet (Edge D)
  endpt := endpt
  cost := cap
  pos _ := by unfold cap; split <;> norm_num
  size := by
    change 2 ≤ Fintype.card (Site D)
    have := Fintype.card_pos (α := D)
    simp only [Fintype.card_prod, Fintype.card_option]
    nlinarith
  connected x _ h step y := step (x, y) h
  ε := epsilon
  εpos := epsPos

abbrev H := Bool × Edge D

-- Tags: old cable (outgoing site and original slot) or supply (edge).
abbrev shape (k : ℕ) : Shape where
  market := market D
  R := alphabet Unit
  L := alphabet Unit
  C := alphabet (Site D)
  T := alphabet ((Site D × Vec k) ⊕ (Edge D))

variable {D}

def undo (l : List (Port D)) := l.reverse.map rev

/-- From placement of one site to placement of another at the same box. -/
def path (h : H D) := undo (place h.1 h.2.1) ++ place h.1 h.2.2

def here : H D := (false, center, center)

def nextD (d : D) : H D := (false, center, some d, none)

/-- Scale forecasts by packet size so each head has this approximate volume. -/
def forecast (u : ℕ) (μ : Port D → ℝ) (d : D) := 2 ^ u * μ (d, false)

variable (u : ℕ) (w : Window k D (H D))

/-- Motion label (for slot `i` at location given by `h`). -/
def label (h : H D) (i : Vec k) : Option D :=
  paint (heads k u) (forecast u (w.μ h)) (top u i)

def offset (d : Port D) (i : Vec k) : Vec k :=
  w.shift here d + i

def own (i : Vec k) : Site D := (none, label u w here i)

/-- Look up motion label at neighbor, translating slot. -/
def dest (i : Vec k) (d : D) : Site D :=
  (some d, label u w (nextD d) (offset w (d, false) i))

/-- Supply emits when placement paths differ. -/
def emit (m : Bool) (e : Edge D) : Option (Edge D) :=
  if place m e.1 = place m e.2 then none else some e

def rule : Local (shape D k) k D (Edge D) (H D) where
  layout _ := {
    active := fun _ => true
    body := own u w
    exit := fun i d => if d.2 then own u w i else dest u w i d.1
  }
  owner _ := ()
  -- Follow edge in either orientation.
  dart m _ d := ((m, endpt d.1 d.2, endpt d.1 (!d.2)), ())
  -- In slot `a`, pull that site by walking back along its placement path.
  pull m _ a := ((m, a, center), (), a)
  routes m _ := {
    old := fun i d =>
      (none, Sum.inl (if d.2 then ((some d.1, label u w here i), offset w d i)
        else (dest u w i d.1, i)))
    supply := fun e => (emit m e, Sum.inr e)
  }

def stencil : Stencil (shape D k) k D (Edge D) where
  H := alphabet (H D)
  path := path
  rule := rule u

variable [Fintype B] [Fintype Y] [AddCommGroup Y]

abbrev win (f : Fabric D B (Y × Vec k)) (b : B) : Window k D (H D) :=
  (stencil u).window f b

def pattern (f : Fabric D B (Y × Vec k)) :=
  (stencil u).pattern f

lemma slots_all (f : Fabric D B (Y × Vec k)) b :
    slots (pattern u f) b = univ := by
  change ({ _i : Vec k | true = true } : Finset _) = _
  simp

lemma here_mean (f : Fabric D B (Y × Vec k)) b :
    (win u f b).μ here = f.mean b := rfl

lemma next_mean (f : Fabric D B (Y × Vec k)) b d :
    (win u f b).μ (nextD d) = f.mean (f.graph.dart b (d, false)).1 := rfl

lemma charge (f : Fabric D B (Y × Vec k)) b e :
    routed (((pattern u f).plan false).routes b) e +
    routed (((pattern u f).plan true).routes b) e ≤ 2 * (cap e : ℝ) := by
  change (if (emit false e).isSome then (1 : ℝ) else 0) +
    (if (emit true e).isSome then (1 : ℝ) else 0) ≤ _
  by_cases h₀ : place false e.1 = place false e.2 <;>
    by_cases h₁ : place true e.1 = place true e.2 <;>
    norm_num [emit, cap, h₀, h₁, Option.isSome]

lemma count (f : Fabric D B (Y × Vec k)) :
    N f (pattern u f) * 2 ^ k = (f.n : ℝ) := by
  simp only [N, occ, Busy, slots_all, univ_nonempty, and_true]
  change (∑ z : (B × Unit) × Y, if f.live z.1.1 then (1 : ℝ) else 0) * _ = _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  simp [Fabric.n]
  ring

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Shrink

end

section

/-! # Verify paths and routing for shrink -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Nonempty D] [Fintype B] [Fintype Y] [AddCommGroup Y]
  (u : ℕ) (f : Fabric D B (Y × Vec k)) (good : f.Good) (m : Bool)

-- Both boxes and cells indexed by position (forget packet slot).
abbrev Position (B Y : Type) := (B × Unit) × Y

def forget (z : B × Y × Vec k) : Position B Y := ((z.1, ()), z.2.1)

/-- Walk at position level. -/
def go (l : List (Port D)) (z : Position B Y) : Position B Y :=
  let res := f.graph.walk l (z.1.1, 0)
  ((res.1, ()), res.2.1 + z.2)

section
omit [Fintype D] [Nonempty D] [Fintype B] [Fintype Y]

lemma translate (l : List (Port D)) (b : B) (x y : Y × Vec k) :
    f.graph.walk l (b, x + y) =
      ((f.graph.walk l (b, x)).1, (f.graph.walk l (b, x)).2 + y) := by
  induction l generalizing b x with
  | nil => rfl
  | cons p l ih => simp [Frame.walk, Frame.send, ← add_assoc, ih]

lemma go_forget (z : B × Y × Vec k) (l) :
    go f l (forget z) = forget (f.graph.walk l z) := by
  have h := translate f l z.1 0 z.2
  rw [zero_add, Prod.eta] at h
  rw [h]
  rfl

lemma go_cons (z : B × Y × Vec k) (p l) :
    go f (p :: l) (forget z) = go f l (forget (f.graph.send p z)) := by
  rw [go_forget, go_forget]; rfl

omit [AddCommGroup Y] in
lemma all_forget (k : ℕ) (z : Position B Y) :
    ∃ y : B × Y × Vec k, forget y = z :=
  ⟨(z.1.1, z.2, 0), rfl⟩

lemma go_nil z : go f [] z = z := by
  obtain ⟨_, rfl⟩ := all_forget k z
  rw [go_forget]; rfl

lemma go_append l r z : go f (l ++ r) z = go f r (go f l z) := by
  induction l generalizing z with
  | nil => rw [go_nil, List.nil_append]
  | cons p l ih =>
    obtain ⟨_, rfl⟩ := all_forget k z
    rw [List.cons_append, go_cons, go_cons, ih]

include good in
lemma back l z : go f (undo l) (go f l z) = z := by
  induction l generalizing z with
  | nil => simp [undo, go_nil]
  | cons p l ih =>
    obtain ⟨_, rfl⟩ := all_forget k z
    rw [show undo (p :: l) = undo l ++ [rev p] by simp [undo],
      go_cons, go_append, ih, go_cons, good.1, go_nil]

include good in
lemma forth l z : go f l (go f (undo l) z) = z := by
  have eq : undo (undo l) = l := by simp [undo, ← List.map_reverse, Function.comp_def]
  simpa only [eq] using back f good (undo l) z

end



lemma dart e t z : ((pattern u f).plan m).graph.send (e, t) z =
    go f (place m (endpt e (!t))) (go f (undo (place m (endpt e t))) z) := by
  rw [← go_append]
  rfl

/-- Cell location of a box site. -/
def host (z : Box (shape D k) B Y) (a : Site D) :=
  go f (place m a) z

lemma pull z a : ((pattern u f).plan m).pullNode (z, a) =
    (go f (undo (place m a)) z, a) := by
  change (go f (undo (place m a) ++ place m center) z, a) = _
  rw [still, List.append_nil]

include good

lemma graph_good : ((pattern u f).plan m).graph.Good := by
  rintro ⟨e, t⟩ z
  rw [rev, dart, dart, Bool.not_not, back f good, forth f good]

lemma bij : Function.Bijective ((pattern u f).plan m).pullNode := by
  exact (Equiv.mk ((pattern u f).plan m).pullNode
    (fun z => (host f m z.1 z.2, z.2))
    (by
      rintro ⟨z, a⟩
      erw [pull u f m z a]
      exact Prod.ext (forth f good _ z) rfl)
    (by
      rintro ⟨z, a⟩
      erw [pull u f m (host f m z a) a]
      exact Prod.ext (back f good _ z) rfl)).bijective

/-- Supply delivery: internal if same paths, otherwise new direction. -/
lemma supply z e :
    (pattern u f).supplyAt m (host f m) z e true =
      shift ((pattern u f).plan m).graph false ((pattern u f).supplyAt m (host f m) z e false) := by
  refine Prod.ext ?_ rfl
  change go f (place m e.2) z = (emit m e).elim (go f (place m e.1) z)
    (fun d => ((pattern u f).plan m).graph.send (d, false) (go f (place m e.1) z))
  unfold emit
  split
  · rename_i h; rw [h]; rfl
  · simp only [Option.elim_some, dart, endpt, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
      back f good]

/-- Old cable delivery is internal; tags match by reconstructing slot. -/
lemma old z d :
    (pattern u f).oldAt m (host f m) (f.graph.send (d, false) z) (d, true) =
      shift ((pattern u f).plan m).graph false ((pattern u f).oldAt m (host f m) z (d, false)) := by
  let z' := f.graph.send (d, false) z
  let j := label u (win u f z'.1) here z'.2.2
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change go f (place m (none, j)) (forget z') = go f (place m (some d, j)) (forget z)
    rw [place_dest, go_cons]
  · change (Sum.inl ((some d, j), (f.graph.send (rev (d, false)) z').2.2) : _ ⊕ Edge D) =
      Sum.inl ((some d, j), z.2.2)
    unfold z'
    rw [good.1]

/-- Recover source: walk back using outgoing site, determined by tag. -/
def decode (x : At (shape D k) (Edge D) B Y) :
    ((B × Y × Vec k) × D) ⊕ (Position B Y × Edge D) :=
  Sum.elim
    (fun (l : Site D × Vec k) =>
      let z := go f (undo (place m l.1)) x.1
      Sum.inl ((z.1.1, z.2, l.2), l.1.1.getD (Classical.arbitrary D)))
    (fun (e : Edge D) => Sum.inr (go f (undo (place m e.1)) x.1, e))
    x.2.2

lemma inject : Function.Injective ((pattern u f).srcBoth m (host f m)) := by
  refine Function.LeftInverse.injective (g := decode f m) ?_
  rintro (⟨z, d⟩ | ⟨z, e⟩)
  · let l := place m (dest u (win u f z.1) z.2.2 d)
    change (let y := go f (undo l) (go f l (forget z)); Sum.inl ((y.1.1, y.2, z.2.2), d)) = _
    rw [back f good]
    rfl
  · let l := place m e.1
    change Sum.inr (go f (undo l) (go f l z), e) = _
    rw [back f good]

lemma valid : (pattern u f).Valid f.graph where
  partition _ _ _ := ⟨fun _ => rfl, fun _ => rfl⟩
  graph := graph_good u f good
  bij := bij u f good
  hosted m := by
    refine ⟨host f m, ?_, old u f good m, supply u f good m, inject u f good m⟩
    rintro ⟨z, a⟩
    rw [pull]
    exact forth f good _ _

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Shrink

end

section

/-! # CAT midpoint discount -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

section
open ErhDzBsd.NumberTheory.Transcendence.Tensor.WireGeometry
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Geodesic
variable {S : Type} [Laws] (p : Price ℚ S)

local instance : Geometry ℚ := geometry (Rat.castHom ℂ)

lemma wl : WireLaws p.d := Geometry.wirelaws p

lemma d_comm (x y : S) : p.d x y = p.d y x := (wl p).comm x y

lemma d_self (x : S) : p.d x x = 0 := (wl p).self x

lemma d_tri (x y z : S) : p.d x z ≤ p.d x y + p.d y z := (wl p).triangle x y z

lemma d_nn (x y : S) : 0 ≤ p.d x y := by
  linarith [d_tri p x y x, d_comm p x y, d_self p x]

lemma d_rect (x y z w : S) :
    p.d x w ≤ p.d x y + p.d y z + p.d z w := by
  linarith [d_tri p x z w, d_tri p x y z]

/-- CAT inequality for a site on a segment, as seen from `z`. -/
lemma d_cmp {a b c : S} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (h : Between p.d a b c t) (z : S) :
    p.d c z ^ 2 ≤ (1 - t) * p.d a z ^ 2 + t * p.d b z ^ 2 - t * (1 - t) * p.d a b ^ 2 := by
  let q : Price ℚ (Fin 4) := p.pull ![a, b, c, z]
  simpa [q] using (family ℚ).cat (d := q.d) ⟨q, rfl⟩ ht (x := 0) (y := 1) (o := 2)
    (by simpa [q, Between] using h) 3

lemma d_mid {a b c : S} (h : Between p.d a b c (1 / 2)) (z : S) :
    4 * p.d c z ^ 2 + p.d a b ^ 2 ≤ 2 * (p.d a z ^ 2 + p.d b z ^ 2) := by
  linarith [d_cmp p (by constructor <;> norm_num) h z]

end
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.Cube.Geodesic

variable [Laws]

/-- Approximate midpoint of near-diameter pair is close to everyone. -/
lemma waist {S : Type} [Fintype S] (p : Price ℚ S) (a b c y : S)
    (bd : ∀ x z, p.d x z ≤ 1) (far : 999 / 1000 ≤ p.d a b)
    (ac : p.d a c ≤ 1 / 2) (bc : p.d b c ≤ 1 / 2) :
    p.d c y ≤ 99 / 100 := by
  have : Nonempty S := ⟨a⟩
  let : Geometry ℚ := geometry (Rat.castHom ℂ)
  obtain ⟨q, eq, mid⟩ := addSite p a b (t := 1 / 2) (by constructor <;> norm_num)
  have same (x z) : q.d (some x) (some z) = p.d x z := by rw [← Price.d_pull, eq]
  have far2 := pow_le_pow_left₀ (by norm_num) far 2
  have short (x : S) := d_mid q mid (some x)
  simp_rw [same] at short
  have qc : q.d none (some c) ≤ 1 / 20 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [short c, far2,
      pow_le_pow_left₀ (d_nn ..) ac 2, pow_le_pow_left₀ (d_nn ..) bc 2]
  have qy : q.d none (some y) ≤ 9 / 10 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    linarith only [short y, far2, pow_le_pow_left₀ (d_nn ..) (bd a y) 2,
      pow_le_pow_left₀ (d_nn ..) (bd b y) 2]
  rw [← same]
  refine (d_tri q _ none _).trans ?_
  rw [d_comm q _ none]
  linarith only [qc, qy]

variable {D : Type} [Fintype D]

/-- Every price within cap provides discounts as needed for `Cost`. -/
theorem discount (p : Price ℚ (Site D))
    (hp : ∀ x y, p.d x y ≤ cap (x, y)) :
    ∃ C : Cost D, C.c = (fun d x y => p.d (none, x) (some d, y)) := by
  let far (d : D) := 999 / 1000 ≤ p.d center (some d, none)
  let w (x : Option D) : ℝ := x.elim 0 (fun d => if far d then 1 / 100 else 0)
  have bd x y : p.d x y ≤ 1 := (hp x y).trans (by unfold cap; split <;> norm_num)
  have cheap m x y (h : place m x = place m y) : p.d x y ≤ 1 / 2 := (hp x y).trans (by
    rw [cap, ite_eq_left ⟨m, h⟩]
    norm_num)
  refine ⟨⟨_, w, fun d x y => ⟨d_nn .., bd ..⟩, ?_, rfl, ?_, ?_⟩, rfl⟩
  · rintro (_ | d)
    · exact le_rfl
    · simp only [w, Option.elim_some]; split <;> norm_num
  · rintro d (_ | e) y
    · simpa [w] using bd (none, none) (some d, y)
    · simp only [w, Option.elim_some]
      split
      · rename_i h
        -- `(none, some e)` shares a placement path with the center in one mode,
        -- with `(some e, none)` in the other mode; thus an approximate midpoint
        -- when these two are far.
        have := waist p center (some e, none) (none, some e) (some d, y)
          bd h (cheap false _ _ rfl) (cheap true _ _ rfl)
        linarith
      · rw [add_zero]
        exact bd ..
  · intro d
    unfold rate
    simp only [w, Option.elim_some]
    split
    · linarith [bd (none, none) (some d, none)]
    · rename_i h
      unfold far center at h
      linarith

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Shrink

end

section

/-! # Compose the shrink certificate -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Shrink

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Nonempty D] [Fintype B] [Fintype Y] [AddCommGroup Y]

lemma head_shift (u : ℕ) (v : Vec k) (m : Vec k → ℝ) :
    (∑ i ∈ heads k u, m (top u v + i)) = ∑ i ∈ heads k u, m i := by
  have hh i (hi : i ∈ heads k u) : top u v + i ∈ heads k u := by
    rw [mem_heads, top_add, top_top le_rfl, mem_heads.mp hi]
  have inv i (_ : i ∈ heads k u) : top u v + (top u v + i) = i := by
    rw [← add_assoc, vec_sq, zero_add]
  exact sum_nbij' _ _ hh hh inv inv (by intros; rfl)

variable [Laws]

lemma quoted (f : Fabric D B (Y × Vec k)) (u : ℕ)
    (uk : u ≤ k) (size : 8 * Fintype.card D ≤ (heads k u).card)
    (z : Box (shape D k) B Y) :
    let p := pattern u f
    Quote (p.layout z.1) (p.ask f z)
      (rate * ow f p z + Fintype.card D * ((heads k u).card : ℝ) * drift f p z) := by
  intro p
  refine ⟨add_nonneg (mul_nonneg rate0 (ow0 ..))
    (mul_nonneg (by positivity) (drift0 ..)), ?_⟩
  intro q hq
  obtain ⟨C, Ceq⟩ := discount (D := D) q (fun x y => hq (x, y))
  let w := win u f z.1.1
  let forecastAt h := forecast u (w.μ h)
  let motion h := paint (heads k u) (forecastAt h)
  have fn h d : 0 ≤ forecastAt h d := by
    simp only [forecastAt, forecast, w, Stencil.window, Fabric.mean]
    positivity
  have fm h : FairMotion (heads k u) (forecastAt h) (motion h) :=
    painted size (fn h)
  -- Motion labels at neighbors; few movers there too even after pack shifts,
  -- since shifts permute packets.
  let y d r := motion (nextD d) (top u (w.shift here (d, false)) + r)
  have fy d : (∑ i ∈ heads k u, moved (y d i)) ≤ (heads k u).card / 4 :=
    (head_shift u _ (fun r => moved (motion (nextD d) r))).trans_le (fm _).few
  let W d r := ∑ i ∈ packet u r, (f.w (z.1.1, z.2, i) (d, false) : ℝ)
  have err d r (hr : r ∈ heads k u) : |W d r - forecastAt here d| ≤ drift f p z :=
    packet_vol f p z (some (d, false)) u r uk hr
      (by dsimp only [p]; rw [slots_all]; exact mem_univ _)
  -- Incoming is free; outgoing costs given by motion labels, constant per packet.
  have inc i d : q.d ((p.layout z.1).body i) ((p.layout z.1).exit i (d, true)) = 0 :=
    (Laws.wirelaws (Rat.castHom ℂ) q).self _
  have cost i d : q.d ((p.layout z.1).body i) ((p.layout z.1).exit i (d, false)) =
      C.c d (motion here (top u i)) (y d (top u i)) := by
    change q.d _ (some d, motion (nextD d) (top u (_ + i))) = _
    rw [top_add, Ceq]
    rfl
  -- Sum using packet volumes; conclude by matching estimate.
  rw [← sub_le_iff_le_add']
  refine le_trans (le_of_eq ?_) (match_price C _ _ _ _ (fn _) (fm _) fy W _ err)
  have slots0 : slots p z.1 = univ := slots_all ..
  rw [sum_ask f p z (fun i d => q.d ((p.layout z.1).body i) ((p.layout z.1).exit i d)),
    ow_eq, slots0, mul_comm rate]
  simp only [sum_port, inc, cost, mul_zero, sum_const_zero, add_zero]
  simp only [sum_mul, ← sum_sub_distrib, ← mul_sub]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_packets u]
  refine sum_congr rfl fun r _ => ?_
  unfold W
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_packet.mp hi]

variable (D)

theorem exists_series (cost : Market → ℕ) :
    Nonempty (Series cost 0 D (Edge D)) := by
  -- Use fixed number of packets `2^b`. Thus fixed surcharge.
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt (8 * Fintype.card D) (show 1 < 2 by decide)
  let size : ℝ := Fintype.card D * ((2 ^ b : ℕ) : ℝ)
  refine ⟨⟨size, amp (shape D 0) (cost (market D)), amp0, ?_⟩⟩
  filter_upwards [eventually_ge_atTop b] with k hk
  let u := k - b
  have uk : u ≤ k := Nat.sub_le ..
  have heads_card : (heads k u).card = 2 ^ b := by
    apply mul_right_cancel₀ (show 2 ^ u ≠ 0 by positivity)
    rw [card_heads uk, ← pow_add, Nat.add_sub_of_le hk]
  refine ⟨⟨shape D k, stencil u⟩, rfl, ?_⟩
  intro B Y _ _ _ f good
  change Bill f (pattern u f) 0 size
  refine ⟨.inl rfl, by unfold size; positivity, rfl, valid u f good, ?_, ?_,
    fun h => (zero_ne_one h).elim, fun _ _ _ _ _ => rfl, charge u f⟩
  · rw [count]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro z _
    have h := quoted f u uk (heads_card.symm ▸ hb.le) z
    dsimp only at h
    rw [heads_card] at h
    simpa [size] using h

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Shrink

end

section

/-! # Refresh local windows and rates -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

/-- Roles: body (stay put), or exit (neighbor that way). -/
abbrev Role (D : Type) := Option (Port D)

/-- Instructions for a walk of at most `n` steps. -/
def H (D : Type) [Fintype D] : ℕ → Alphabet
  | 0 => alphabet Unit
  | n + 1 => alphabet (Role D × H D n)

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

def here : (n : ℕ) → H D n
  | 0 => ()
  | n + 1 => (none, here n)

def path : {n : ℕ} → H D n → List (Port D)
  | 0, _ => []
  | _ + 1, (r, h) => r.toList ++ path h

lemma path_here n : path (D := D) (here n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

abbrev View (k : ℕ) (D : Type) [Fintype D] (n : ℕ) := Window k D (H D n)

/-- View at neighbor. -/
def child {n : ℕ} (w : View k D (n + 1)) (r : Role D) : View k D n where
  μ h := w.μ (r, h)
  shift h := w.shift (r, h)
  level := w.level

/-- Local forecast per slot relative to level. -/
def forecast {n : ℕ} (w : View k D n) (r : Role D) : ℝ :=
  r.elim (∑ p, w.μ (here n) p) (w.μ (here n)) / w.level

def back (r : Role D) := r.map rev

omit [Fintype D] in
lemma back_back (r : Role D) : back (back r) = r := by
  cases r <;> simp [back]

variable (f : Fabric D B (Y × Vec k)) (good : f.Good)

def nb (b : B) (r : Role D) : B := r.elim b (fun p => (f.graph.dart b p).1)

def win (n : ℕ) (b : B) : View k D n where
  μ h := f.mean (f.graph.walk (path h) (b, 0)).1
  shift h p := (f.graph.dart (f.graph.walk (path h) (b, 0)).1 p).2.2
  level := f.level

omit [Fintype D] [Fintype B] [Fintype Y] in
lemma walk_base l b y z :
    (f.graph.walk l (b, y)).1 = (f.graph.walk l (b, z)).1 := by
  induction l generalizing b y z with
  | nil => rfl
  | cons p l ih =>
    simp only [Frame.walk, Function.comp_apply, Frame.send]
    apply ih

lemma child_win n b r : child (win f (n + 1) b) r = win f n (nb f b r) := by
  cases r with
  | none => rfl
  | some p =>
    simp only [win, child, path, Option.toList_some, List.cons_append, List.nil_append,
      Frame.walk, Function.comp_apply, Frame.send]
    congr 1
    · funext h
      rw [walk_base f _ _ _ 0]; rfl
    · funext h _; rw [walk_base f _ _ _ 0]; rfl

/-- Relative forecast on the actual fabric. -/
def rel (b : B) (r : Role D) : ℝ := f.rate b r / f.level

lemma forecast_win n b r : forecast (win f n b) r = rel f b r := by
  simp only [forecast, win, path_here]
  cases r <;> rfl

section
omit [AddCommGroup Y]

lemma level_pos : 0 < (f.level : ℝ) := by unfold Fabric.level; positivity

lemma rel0 b r : 0 ≤ rel f b r := by rw [rel, f.rate_eq]; positivity

lemma rel_sum b : (∑ r, rel f b r) = 2 * rel f b none := by
  rw [Fintype.sum_option, two_mul]
  congr 1
  simp [rel, Fabric.rate, sum_div]

end

omit [Fintype D] [Fintype B] [Fintype Y] in
include good in
lemma nb_back b r : nb f (nb f b r) (back r) = b := by
  cases r with
  | none => rfl
  | some p => exact congrArg Prod.fst (good.1 p (b, 0))

omit [Fintype D] [Fintype Y] in
include good in
lemma nb_sum (r) (c : B → ℝ) : (∑ b, c (nb f b r)) = ∑ b, c b :=
  Equiv.sum_comp (Equiv.mk (nb f · r) (nb f · (back r)) (fun b => nb_back f good b r)
    (fun b => by simpa only [back_back] using nb_back f good b (back r))) c

include good in
/-- Forecast in port role agrees with mirrored forecast. -/
lemma rel_back b r : rel f (nb f b r) (back r) = rel f b r := by
  cases r with
  | none => rfl
  | some p =>
    simp only [rel, back, Option.map_some, Fabric.rate, Fabric.mean]
    have h : f.total (nb f b (some p)) (rev p) = f.total b p := by
      symm
      exact (sum_congr rfl (fun x _ => good.2 (b, x) p)).trans
        (Equiv.sum_comp (Equiv.addLeft (f.graph.dart b p).2)
          (fun y => f.w (nb f b (some p), y) (rev p)))
    rw [h]

def active : Finset B := {b | f.live b}

/-- Total pressure at most live-base count. -/
lemma sum_rel : ∑ b, rel f b none ≤ (active f).card := by
  simp only [rel, Fabric.rate, Fabric.mean, ← sum_div]
  rw [div_le_iff₀ (level_pos f), div_le_iff₀ (by positivity)]
  rw [mul_right_comm]
  norm_cast
  change _ ≤ f.n * f.level
  rcases Nat.eq_zero_or_pos f.n with h | h
  · have ac : (active f).card = 0 := by
      unfold Fabric.n at h
      exact (mul_eq_zero.mp h).resolve_right Fintype.card_pos.ne'
    have dead b : (∑ p, f.total b p) = 0 := by
      by_contra! hn
      have hb : b ∈ active f := mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hn⟩
      rw [card_eq_zero.mp ac] at hb
      contradiction
    simp [dead]
  · rw [mul_comm]
    exact le_of_lt ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _))

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Refresh

end

section

/-!
# Smooth forecasts to coordinate refresh subpack sizes

Use pressure (relative total-load forecast) to subdivide each pack
into subpacks, so non-singleton subpacks have bounded forecast.
Smoothing ensures comparable sizes at neighbors. Still a good bound
on the number of subpacks over live bases.
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

def g (D : Type) [Fintype D] : ℝ := Fintype.card (Role D)
lemma g1 (D : Type) [Fintype D] : 1 ≤ g D := by unfold g; exact_mod_cast Fintype.card_pos
lemma g0 (D : Type) [Fintype D] : 0 < g D := zero_lt_one.trans_le (g1 D)

/-- Diffuse with half damping, finite range. -/
def diffuse : {n : ℕ} → View k D n → ℝ
  | 0, w => min (2 ^ k) (forecast w none)
  | _ + 1, w => min (2 ^ k) (forecast w none) + (∑ r, diffuse (child w r)) / (2 * g D)

variable (f : Fabric D B (Y × Vec k)) (good : f.Good)

def seed b := min (2 ^ k) (rel f b none)

/-- Smoothed pressure at depth `n`. -/
def P (n : ℕ) b := diffuse (win f n b)

lemma P_zero b : P f 0 b = seed f b := by rw [P, diffuse, forecast_win]; rfl

lemma P_succ n b :
    P f (n + 1) b = seed f b + (∑ r, P f n (nb f b r)) / (2 * g D) := by
  rw [P, diffuse, forecast_win]
  simp_rw [child_win]
  rfl

omit [AddCommGroup Y] in
lemma seed0 b : 0 ≤ seed f b := le_min (by positivity) (rel0 ..)

lemma P0 n b : 0 ≤ P f n b := by
  induction n generalizing b with
  | zero => rw [P_zero]; exact seed0 ..
  | succ n ih =>
    rw [P_succ]
    exact add_nonneg (seed0 ..) (div_nonneg (sum_nonneg fun _ _ => ih _)
      (by have := g0 D; positivity))

lemma seed_le n b : seed f b ≤ P f n b := by
  cases n with
  | zero => rw [P_zero]
  | succ n =>
    rw [P_succ]
    exact le_add_of_nonneg_right (div_nonneg (sum_nonneg fun r _ => P0 f n (nb f b r))
      (by have := g0 D; positivity))

lemma damp (x : Role D → ℝ) (L : ℝ) (h : ∀ r, x r ≤ L) :
    (∑ r, x r) / (2 * g D) ≤ L / 2 := by
  rw [div_le_iff₀ (by have := g0 D; positivity)]
  refine (sum_le_sum (fun r _ => h r)).trans ?_
  rw [sum_const, card_univ, g, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- The last term decays geometrically. -/
lemma tail n b : P f (n + 1) b - P f n b ≤ (2 : ℝ) ^ k / 2 ^ (n + 1) := by
  induction n generalizing b with
  | zero =>
    rw [P_succ, P_zero, add_sub_cancel_left, pow_one]
    refine damp _ _ fun r => ?_
    rw [P_zero]; exact min_le_left ..
  | succ n ih =>
    rw [P_succ, P_succ f n b, add_sub_add_left_eq_sub, ← sub_div, ← sum_sub_distrib,
      pow_succ, ← div_div (2 ^ k : ℝ)]
    apply damp; intro r; exact ih _

/-- At depth `k` a neighbor's pressure influences ours up to constant loss. -/
lemma nearby b r : P f k (nb f b r) ≤ 2 * g D * (P f k b + 1) := by
  have h := tail f k b
  rw [pow_succ, ← div_div, div_self (by positivity)] at h
  rw [← div_le_iff₀' (by have := g0 D; positivity)]
  calc
    _ ≤ (∑ s, P f k (nb f b s)) / (2 * g D) := by
      have := g0 D
      gcongr
      exact single_le_sum (fun s _ => P0 f k (nb f b s)) (mem_univ r)
    _ ≤ _ := by linarith [P_succ f k b, seed0 f b]

include good in
/-- L¹ cost: only factor 2. -/
lemma total_P n : ∑ b, P f n b ≤ 2 * ((active f).card : ℝ) := by
  have base := (sum_le_sum (fun b _ => min_le_right (2 ^ k) (rel f b none))).trans (sum_rel f)
  induction n with
  | zero =>
    simp_rw [P_zero]
    exact base.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  | succ n ih =>
    simp_rw [P_succ]
    rw [sum_add_distrib, ← sum_div, sum_comm (γ := B) (α := Role D)]
    conv_rhs => rw [two_mul]
    refine add_le_add base ?_
    refine (damp _ _ (fun r => (nb_sum f good r (P f n)).trans_le ih)).trans ?_
    exact le_of_eq (by ring)

/-- Largest packet exponent with acceptable pressure, or zero. -/
def cut (k : ℕ) (x : ℝ) : ℕ := Nat.findGreatest (fun t => 2 ^ t * x ≤ 2 ^ k) k

lemma cut_le (k : ℕ) x : cut k x ≤ k := Nat.findGreatest_le _

lemma cut_low {k : ℕ} {x} (h : cut k x ≠ 0) : 2 ^ (cut k x) * x ≤ 2 ^ k :=
  Nat.findGreatest_of_ne_zero (P := fun t => 2 ^ t * x ≤ 2 ^ k) (n := k) rfl h

lemma cut_high {k : ℕ} {x} (h : cut k x ≠ k) : 2 ^ k ≤ 2 ^ (cut k x) * 2 * x := by
  rw [← pow_succ]
  by_contra! hl
  have : cut k x + 1 ≤ cut k x :=
    Nat.le_findGreatest ((cut_le ..).lt_of_ne h) hl.le
  omega

def spanWin (w : View k D k) := cut k (diffuse w)

/-- Subpack size exponent. -/
def span b := cut k (P f k b)

lemma span_le b : span f b ≤ k := cut_le ..

lemma span_low {b} (h : span f b ≠ 0) :
    2 ^ span f b * rel f b none ≤ 2 ^ k := by
  have em : 2 ^ span f b * seed f b ≤ 2 ^ k :=
    (mul_le_mul_of_nonneg_left (seed_le f k b) (by positivity)).trans (cut_low h)
  unfold seed at em
  rcases min_choice (2 ^ k) (rel f b none) with l | l
  · rw [l] at em
    exact (not_lt.mpr em (lt_mul_of_one_lt_left (by positivity)
      (one_lt_pow₀ (by norm_num) h))).elim
  · rwa [l] at em

lemma span_ratio b r :
    (2 : ℝ) ^ span f b ≤ 2 ^ span f (nb f b r) * (8 * g D) := by
  have := g0 D
  have sk : (2 : ℝ) ^ span f b ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (span_le ..)
  by_cases easy : span f b ≤ span f (nb f b r)
  · exact (pow_le_pow_right₀ (by norm_num) easy).trans
      (le_mul_of_one_le_right (by positivity) (by linarith [g1 D]))
  have src : span f b ≠ 0 := by omega
  have tgt : span f (nb f b r) ≠ k := by have := span_le f b; omega
  have sp : 2 ^ span f b * (P f k b + 1) ≤ 2 * 2 ^ k := by
    rw [mul_add, mul_one, two_mul]
    exact add_le_add (cut_low src) sk
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ k by positivity)
  calc
    _ ≤ 2 ^ span f b * (2 ^ span f (nb f b r) * 2 * (2 * g D * (P f k b + 1))) := by
      gcongr 1
      exact (cut_high tgt).trans (mul_le_mul_of_nonneg_left (nearby f b r) (by positivity))
    _ = (2 ^ span f (nb f b r) * 4 * g D) * (2 ^ span f b * (P f k b + 1)) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left sp (by positivity)).trans ?_
      exact le_of_eq (by ring)

include good in
lemma span_count :
    (∑ b ∈ active f, ((heads k (span f b)).card : ℝ)) ≤ 8 * (active f).card := by
  have each b : ((heads k (span f b)).card : ℝ) ≤ 1 + 2 * P f k b := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ span f b by positivity)
    have eq := congrArg (Nat.cast (R := ℝ)) (card_heads (span_le f b))
    push_cast at eq
    rw [eq]
    by_cases h : span f b = k
    · rw [h]
      exact le_mul_of_one_le_left (by positivity) (by linarith [P0 f k b])
    · have : 2 ^ k ≤ 2 ^ span f b * 2 * P f k b := cut_high h
      linarith [show (0 : ℝ) ≤ 2 ^ span f b by positivity]
  refine (sum_le_sum (fun b _ => each b)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  have t := (sum_le_sum_of_subset_of_nonneg (subset_univ (active f))
    (fun b _ _ => P0 f k b)).trans (total_P f good k)
  linarith

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Refresh

end

section

/-!
# Bundle schedule and mesh-port assignment

Subpack defines a box. Each role subdivides it into bundles.
Each bundle gets its own mesh port in the box.
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

/-- Heads inside a box. -/
def headsIn (t u : ℕ) (l : Vec k) := {j ∈ heads k u | top t j = l}

lemma partition {t u : ℕ} (h : u ≤ t) (l : Vec k) (c : Vec k → ℝ) :
    (∑ j ∈ headsIn t u l, ∑ i ∈ packet u j, c i) = ∑ i ∈ packet t l, c i := by
  calc
    _ = ∑ j ∈ heads k u, ∑ i ∈ packet u j, if top t i = l then c i else 0 := by
      rw [headsIn, sum_filter]
      refine sum_congr rfl fun j _ => ?_
      rw [ite_sum_zero]
      refine sum_congr rfl fun i hi => ?_
      rw [← mem_packet.mp hi, top_top h]
    _ = _ := by rw [sum_packets, ← sum_filter]; rfl

lemma headsIn_card {t u : ℕ} (h : u ≤ t) (tk : t ≤ k)
    (l : Vec k) (hl : l ∈ heads k t) :
    ((headsIn t u l).card : ℝ) = 2 ^ t / 2 ^ u := by
  have eq := partition h l (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_packet tk hl] at eq
  rw [eq_div_iff (by positivity)]
  push_cast at eq
  rw [← eq, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun j hj => ?_
  rw [card_packet (h.trans tk) (mem_filter.mp hj).1]
  simp

/-- Mesh data; `M` ports, `d` permutation directions. -/
structure Batch where
  M : ℕ
  d : ℕ
  large : 2 ≤ M
  mesh : EucMesh M d

instance (b : Batch) : NeZero b.M := ⟨by have := b.large; omega⟩

/-- Size exponents: subpack `t`; bundles `u` per role. -/
structure Sizes (D : Type) where
  t : ℕ
  u : Role D → ℕ

namespace Sizes

def slotsOf (s : Sizes D) (l : Vec k) (r : Role D) :=
  headsIn s.t (s.u r) l

/-- Bundle IDs in box at subpack head `l`. -/
def reservations (s : Sizes D) (l : Vec k) := univ.sigma (s.slotsOf l)

end Sizes

abbrev Ticket (D : Type) (k : ℕ) := Σ _ : Role D, Vec k

variable (a : Batch)

/-- Port assignment, injective on actual reservations. -/
def encoder (s : Sizes D) (l : Vec k) : Ticket D k → Fin a.M :=
  Classical.epsilon (fun e => Set.InjOn e ↑(s.reservations l))

lemma enc_inj {s : Sizes D} {l : Vec k} (h : (s.reservations l).card ≤ a.M) :
    Set.InjOn (encoder a s l) ↑(s.reservations l) := by
  obtain ⟨e⟩ : Nonempty (s.reservations l ↪ Fin a.M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  refine Classical.epsilon_spec
    (p := fun (e : Ticket D k → Fin a.M) => Set.InjOn e ↑(s.reservations l)) ?_
  refine ⟨fun x => if hx : x ∈ s.reservations l then e ⟨x, hx⟩ else 0, ?_⟩
  intro x hx y hy h
  simp only [mem_coe] at hx hy
  beta_reduce at h
  rw [dite_eq_left hx, dite_eq_left hy] at h
  exact congrArg Subtype.val (e.injective h)

/-- Slot/role location (subpack head and mesh port). -/
def spot (s : Sizes D) (r : Role D) (i : Vec k) : Vec k × Fin a.M :=
  (top s.t i, encoder a s (top s.t i) ⟨r, top (s.u r) i⟩)

structure SoundSizes (s : Sizes D) (k : ℕ) : Prop where
  ut r : s.u r ≤ s.t
  small {l : Vec k} : l ∈ heads k s.t → (s.reservations l).card ≤ a.M

lemma spot_eq {s : Sizes D} (h : SoundSizes a s k) (r r' : Role D) (i j : Vec k) :
    spot a s r i = spot a s r' j ↔ r = r' ∧ top (s.u r) i = top (s.u r) j := by
  have valid r (i : Vec k) : (⟨r, top (s.u r) i⟩ : Ticket D k) ∈ s.reservations (top s.t i) :=
    mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨top_mem, top_top (h.ut _) _⟩⟩
  constructor
  · simp only [spot, Prod.mk.injEq]
    rintro ⟨e, hj⟩
    have vi := valid r i
    rw [e] at hj vi
    have hp := enc_inj a (h.small top_mem) vi (valid _ _) hj
    have := congrArg Sigma.fst hp
    change r = r' at this
    subst r'
    simpa using hp
  · rintro ⟨rfl, eq⟩
    have hl := congrArg (top s.t) eq
    rw [top_top (h.ut _), top_top (h.ut _)] at hl
    simp [spot, hl, eq]

def localSizes (w : View k D (k + 1)) : Sizes D where
  t := spanWin (child w none)
  u r := min (min (spanWin (child w none)) (spanWin (child w r)))
    (cut k (a.M * forecast w r / 16))

variable (f : Fabric D B (Y × Vec k)) (good : f.Good)

/--
Local schedule: for bundle size, take minimum of subpack sizes
at both ends and cut further according to role forecast.
-/
def schedule (b : B) : Sizes D where
  t := span f b
  u r := min (min (span f b) (span f (nb f b r))) (cut k (a.M * rel f b r / 16))

lemma local_win b : localSizes a (win f _ b) = schedule a f b := by
  simp only [localSizes, child_win, forecast_win]; rfl

lemma ub b r : (schedule a f b).u r ≤ span f b :=
  (min_le_left ..).trans (min_le_left ..)

include good in
lemma u_back b r :
    (schedule a f (nb f b r)).u (back r) = (schedule a f b).u r := by
  simp only [schedule, nb_back f good, rel_back f good]
  rw [min_comm (span _ _)]

/-- Non-singleton bundle forecast cap in relative units. -/
lemma u_low {b r} (h : (schedule a f b).u r ≠ 0) :
    2 ^ (schedule a f b).u r * rel f b r ≤ 16 * (2 : ℝ) ^ k / a.M := by
  have le : (schedule a f b).u r ≤ cut k (a.M * rel f b r / 16) := min_le_right ..
  have p := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) le
  have mp : 0 < a.M := by have := a.large; omega
  rw [le_div_iff₀ (by positivity)]
  have hi := cut_low ((Nat.pos_of_ne_zero h).trans_le le).ne'
  have := rel0 f b r
  linarith only [hi, mul_le_mul_of_nonneg_right p
    (show 0 ≤ a.M * rel f b r by positivity)]

/--
Number of bundles for one role inside a subpack: either due to
subpack boundaries (pay via span ratio) or forecast pressure.
-/
lemma role_card b r :
    2 ^ span f b / (2 : ℝ) ^ (schedule a f b).u r ≤
      8 * g D + rel f b r * a.M * 2 ^ span f b / (8 * 2 ^ k) := by
  have := g0 D
  have := rel0 f b r
  by_cases h : min (span f b) (span f (nb f b r)) ≤ cut k (a.M * rel f b r / 16)
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    simp only [schedule, min_eq_left h]
    rw [div_le_iff₀ (by positivity), mul_comm]
    rcases min_choice (span f b) (span f (nb f b r)) with h | h
    · rw [h]
      exact le_mul_of_one_le_right (by positivity) (by linarith [g1 D])
    · rw [h]
      exact span_ratio f b r
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have lt := lt_of_not_ge h
    have lt' := lt.trans_le ((min_le_left ..).trans (span_le ..))
    have hi := mul_le_mul_of_nonneg_left (cut_high lt'.ne)
      (show 0 ≤ (2 : ℝ) ^ span f b by positivity)
    simp only [schedule, min_eq_right lt.le]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hi]

/-- Required mesh size against role count. -/
def Room (D : Type) [Fintype D] : Prop := 16 * (g D) ^ 2 ≤ a.M

/--
Enough ports: in non-singleton case, summing `role_card` works
by total forecast cap (`span_low`), body + exits at twice body forecast.
-/
lemma schedule_ok (room : Room a D) b : SoundSizes a (schedule a f b) k := by
  refine ⟨ub a f b, ?_⟩
  intro l hl
  rw [Sizes.reservations, card_sigma]
  have card r := headsIn_card (ub a f b r) (span_le ..) l hl
  rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
  simp only [Sizes.slotsOf]
  change (∑ r, ((headsIn (span f b) ((schedule a f b).u r) l).card : ℝ)) ≤ _
  simp_rw [card]
  unfold Room at room
  by_cases h : span f b = 0
  · rw [h]
    calc
      _ ≤ ∑ _ : Role D, (1 : ℝ) := by
        refine sum_le_sum fun _ _ => ?_
        rw [div_le_one (by positivity), pow_zero]
        exact one_le_pow₀ (by norm_num)
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, mul_one, ← g]
        nlinarith [g1 D]
  refine (sum_le_sum (fun r _ => role_card a f b r)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← g,
    ← sum_div, ← sum_mul, ← sum_mul, rel_sum]
  rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  have : 0 ≤ (a.M : ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left room (show 0 ≤ (2 : ℝ) ^ k by positivity),
    mul_le_mul_of_nonneg_right (span_low f h) this,
    mul_nonneg this (show 0 ≤ (2 : ℝ) ^ k by positivity)]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Refresh

end

section

/-! # Refresh stencil -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)

/-- Copies of connector direction (only first used); and mesh directions. -/
abbrev Dir := Fin 6 ⊕ Fin a.d

abbrev Edge := Fin a.d × Fin a.M

def ends (e : Edge a) (t : Bool) := if t then a.mesh.step e.1 e.2 else e.2

abbrev market : Market where
  S := alphabet (Fin a.M)
  A := alphabet (Edge a)
  endpt := ends a
  cost _ := 1
  pos _ := zero_lt_one
  size := (Fintype.card_fin _).symm ▸ a.large
  connected x _ h step := a.mesh.walk x h (fun i y => step (i, y))
  ε := epsilon
  εpos := epsPos

/-- Location within base/remaining lane: subpack head and mesh port. -/
abbrev Site (k : ℕ) := Vec k × Fin a.M

/-- One cell per box-site pair (market sites are the mesh ports). -/
abbrev shape (D : Type) [Fintype D] (k : ℕ) : Shape where
  market := market a
  R := alphabet (Vec k)
  L := alphabet (Site a k)
  C := alphabet Unit
  T := alphabet ((D × Vec k) ⊕ Edge a)

variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]

/-- This exit pin is assigned here. -/
def wired (s : Sizes D) (x : Site a k) (pin : Port D × Vec k) : Prop :=
  spot a s (some pin.1) pin.2 = x

/--
Connector via arbitrary representative: if assigned a bundle for
a signed exit, follow it to counterpart at neighbor. Else self-link.
-/
def link (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Role D × Site a k :=
  if h : ∃ pin, wired a (S none) x pin then
    let p := h.choose
    (some p.1, spot a (S (some p.1)) (some (rev p.1)) (off p.1 + p.2))
  else (none, x)

/-- New direction step: specify walk and target location there. -/
def step (S : Role D → Sizes D) (off : Port D → Vec k)
    (x : Site a k) : Dir a → Role D × Site a k
  | .inl _ => link a S off x
  | .inr j => (none, x.1, a.mesh.step j x.2)

def layout (s : Sizes D) (l : Vec k) : Layout (shape a D k) k D where
  active i := decide (l = top s.t i)
  body i := (spot a s none i).2
  exit i d := (spot a s (some d) i).2

/--
Old cables use connector; supplies use mesh. Tags remember
original direction and outgoing slot, or supply edge.
-/
def route (off : Port D → Vec k) : Routes (shape a D k) k D (Dir a) where
  old i d := (some (.inl 0), Sum.inl (d.1, if d.2 then off d + i else i))
  supply e := (some (.inr e.1), Sum.inr e)

def request (r : Role D) : H D (k + 2) := (r, here (k + 1))

def build (S : Role D → Sizes D) (off : Port D → Vec k) :
    Local (shape a D k) k D (Dir a) (H D (k + 2)) where
  layout := layout a (S none)
  owner := top (S none).t
  dart _ x d :=
    let dest := step a S off x d.1
    (request dest.1, dest.2)
  pull _ x _ := (request none, x)
  routes _ _ := route a off

/-- See enough to compute schedules here and at neighbors. -/
def stencil : Stencil (shape a D k) k D (Dir a) where
  H := H D (k + 2)
  path := path
  rule w := build a (fun r => localSizes a (child w r)) (w.shift (here (k + 2)))

variable (f : Fabric D B (Y × Vec k))

def off b (d : Port D) := (f.graph.dart b d).2.2

def near b r := schedule a f (nb f b r)

/-- Pattern expressed via actual schedules. -/
def pattern := (stencil a).assemble ((stencil a).loc f.graph)
  (fun b => build a (near a f b) (off f b))

lemma real_pattern : (stencil a).pattern f = pattern a f := by
  unfold Stencil.pattern pattern
  congr 1
  funext b
  change build a (fun r => localSizes a (child (win f _ b) r))
    ((win f _ b).shift (here (k + 2))) = _
  simp only [child_win, local_win]
  simp only [win, path_here]
  rfl

lemma slots_eq b (l : Vec k) :
    slots (pattern a f) (b, l) = packet (span f b) l := by
  ext i
  simp only [slots, mem_filter, mem_univ, true_and, mem_packet]
  change decide (l = top (span f b) i) = true ↔ _
  simp [eq_comm]

def offset (b : B) (r : Role D) : Y :=
  r.elim 0 (fun p => (f.graph.dart b p).2.1)

omit [Fintype B] [Fintype Y] in
lemma loc b r : (stencil a).loc f.graph b (request r) = (nb f b r, offset f b r) := by
  unfold Stencil.loc
  have h : (stencil (D := D) (k := k) a).path (request r) = r.toList := by
    change _ ++ path (here (k + 1)) = _
    rw [path_here, List.append_nil]
  rw [h]
  cases r
  · rfl
  · simp [Frame.walk, Frame.send, nb, offset]



lemma active_iff b (l : Vec k) i :
    ((pattern a f).layout (b, l)).active i ↔ l = (pattern a f).owner b i :=
  decide_eq_true_iff

lemma pull m b (x : Site a k) y :
    ((pattern a f).plan m).pullNode (((b, x), y), ()) = (((b, x.1), y), x.2) := by
  let z := (stencil a).loc f.graph b (request none)
  change (((z.1, x.1), z.2 + y), x.2) = _
  unfold z
  rw [loc]
  change (((b, x.1), (0 : Y) + y), x.2) = _
  rw [zero_add]

def direction b := step a (near a f b) (off f b)

lemma sent m j t b x y :
    ((pattern a f).plan m).graph.send (j, t) ((b, x), y) =
      let dest := direction a f b x j
      ((nb f b dest.1, dest.2), offset f b dest.1 + y) := by
  let d := direction a f b x j
  let z := (stencil a).loc f.graph b (request d.1)
  change ((z.1, d.2), z.2 + y) = ((nb f b d.1, d.2), offset f b d.1 + y)
  unfold z
  rw [loc]

lemma send_mesh m j t b (x : Site a k) y :
    ((pattern a f).plan m).graph.send (.inr j, t) ((b, x), y) = ((b, x.1, a.mesh.step j x.2), y) := by
  rw [sent]
  simp [direction, step, nb, offset]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Refresh

end

section

/-! # Verify refresh routing -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)
variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
variable (f : Fabric D B (Y × Vec k)) (good : f.Good) (room : Room a D)



def slot b p (i : Vec k) := spot a (schedule a f b) (some p) i

def target b (pin : Port D × Vec k) :=
  (some pin.1, slot a f (nb f b (some pin.1)) (rev pin.1) (off f b pin.1 + pin.2))

include good room

/-- Bundle match across cable: sizes agree, and translation maps packets to packets. -/
lemma same_bundle b p q i j (h : slot a f b p i = slot a f b q j) :
    target a f b (p, i) = target a f b (q, j) := by
  obtain ⟨heq, hj⟩ := (spot_eq a (schedule_ok a f room b) _ _ _ _).mp h
  obtain rfl : p = q := Option.some.inj heq
  refine Prod.ext rfl ((spot_eq a (schedule_ok a f room _) _ _ _ _).mpr ⟨rfl, ?_⟩)
  change top ((schedule a f _).u (back (some p))) (off f b p + i) =
    top ((schedule a f _).u (back (some p))) (off f b p + j)
  rw [u_back a f good, top_add, top_add, hj]

lemma slot_direction b p i j :
    direction a f b (slot a f b p i) (.inl j) = target a f b (p, i) := by
  have h : ∃ pin, wired a (near a f b none) (slot a f b p i) pin := ⟨(p, i), rfl⟩
  rw [direction, step, link, dite_eq_left h]
  exact same_bundle a f good room b h.choose.1 p h.choose.2 i h.choose_spec

/-- Cell for exit. -/
def atSlot (z : B × Y × Vec k) (p : Port D) : Cell (shape a D k) B Y :=
  ((z.1, slot a f z.1 p z.2.2), z.2.1)

/-- Connector sends cell to partner cell. -/
lemma goes z p j t m :
    ((pattern a f).plan m).graph.send (.inl j, t) (atSlot a f z p) =
      atSlot a f (f.graph.send p z) (rev p) := by
  rw [atSlot, sent, slot_direction a f good room]
  rfl

lemma graph_good m : ((pattern a f).plan m).graph.Good := by
  rintro ⟨j | j, t⟩ ⟨⟨b, x⟩, y⟩
  · rw [rev]
    by_cases h : ∃ pin, wired a (near a f b none) x pin
    · obtain ⟨⟨p, i⟩, hx⟩ := h
      change slot a f b p i = x at hx
      subst x
      change ((pattern a f).plan m).graph.send _ (((pattern a f).plan m).graph.send _ (atSlot a f (b, y, i) p)) =
        atSlot a f (b, y, i) p
      rw [goes a f good room, goes a f good room, good.1, rev_rev]
    have fixed (t) : ((pattern a f).plan m).graph.send (.inl j, t) ((b, x), y) = ((b, x), y) := by
      rw [sent, direction, step, link, dite_eq_right h]
      simp [nb, offset]
    rw [fixed, fixed]
  · rw [rev, send_mesh, send_mesh]
    exact congrArg (fun s => ((b, x.1, s), y)) (a.mesh.back j x.2)

omit good room

def host (z : Box (shape a D k) B Y) (s : Fin a.M) : Cell (shape a D k) B Y :=
  ((z.1.1, z.1.2, s), z.2)

lemma bij m : Function.Bijective ((pattern a f).plan m).pullNode := by
  exact (Equiv.mk ((pattern a f).plan m).pullNode
    (fun z => (host a z.1 z.2, ()))
    (by rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟩⟩; rw [pull]; rfl)
    (by
      rintro ⟨⟨⟨b,l⟩,y⟩,s⟩
      exact pull a f m b (l,s) y)).bijective

/-- Source decoding by tag. -/
def decode (x : At (shape a D k) (Dir a) B Y) :
    ((B × Y × Vec k) × D) ⊕ (Box (shape a D k) B Y × Edge a) :=
  Sum.elim
    (fun t => Sum.inl ((x.1.1.1, x.1.2, t.2), t.1))
    (fun e => Sum.inr (((x.1.1.1, x.1.1.2.1), x.1.2), e))
    x.2.2

lemma inject m : Function.Injective ((pattern a f).srcBoth m (host a)) :=
  Function.LeftInverse.injective (g := decode a) (by rintro (_ | _) <;> rfl)

include good room

lemma valid : (pattern a f).Valid f.graph where
  partition := active_iff a f
  graph := graph_good a f good room
  bij := bij a f
  hosted m := by
    refine ⟨host a, ?_, ?_, ?_, inject a f m⟩
    · rintro ⟨⟨⟨_, _⟩, _⟩, ⟨⟩⟩
      rw [pull]
      rfl
    · intro z d
      refine Prod.ext (goes a f good room z (d, false) 0 false m).symm
        (Prod.ext rfl ?_)
      let z' := f.graph.send (d, false) z
      change (Sum.inl (d, (f.graph.send (rev (d, false)) z').2.2) : _ ⊕ Edge a)
        = Sum.inl (d, z.2.2)
      unfold z'
      rw [good.1]
    · intro z e
      exact Prod.ext (send_mesh a f m e.1 false z.1.1 (z.1.2, e.2) z.2).symm rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Refresh

end

section

/-! # Refresh price bound and certificate -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace Refresh

variable (a : Batch)
variable {k : ℕ} {D B Y : Type}
  [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
variable (f : Fabric D B (Y × Vec k)) (good : f.Good) (room : Room a D)



lemma busy b (l : Vec k) : Busy f (pattern a f) (b, l) ↔
    f.live b ∧ l ∈ heads k (span f b) := by
  rw [Busy, slots_eq]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨i, hi⟩
    rw [← mem_packet.mp hi]
    exact top_mem
  · intro h
    exact ⟨l, mem_packet.mpr (mem_heads.mp h)⟩

set_option maxHeartbeats 1600000 in
include good in
lemma count : N f (pattern a f) * 2 ^ k ≤ 8 * (f.n : ℝ) := by
  have he : N f (pattern a f) =
      (Fintype.card Y : ℝ) * ∑ b ∈ active f, ((heads k (span f b)).card : ℝ) := by
    unfold N occ
    rw [Fintype.sum_prod_type, sum_comm]
    rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_prod_type, active, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    change (∑ l : Vec k, if Busy f (pattern a f) (b,l) then (1 : ℝ) else 0) = _
    by_cases hb : f.live b
    · rw [ite_eq_left hb]
      have hu : ∀ l : Vec k, Busy f (pattern a f) (b,l) ↔ l ∈ heads k (span f b) :=
        fun l => (busy a f b l).trans (and_iff_right hb)
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hf : (univ.filter (fun l : Vec k => Busy f (pattern a f) (b,l))) =
          heads k (span f b) := by
        ext l
        exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (hu l)
      rw [hf]
    · rw [ite_eq_right hb]
      apply sum_eq_zero
      intro l _
      exact ite_eq_right (fun h => hb ((busy a f b l).mp h).1)
  rw [he]
  calc
    _ ≤ Fintype.card Y * (8 * ((active f).card : ℝ)) * 2 ^ k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (span_count f good) (by positivity)) (by positivity)
    _ = _ := by simp [Fabric.n, active]; ring

variable (b : B) (l : Vec k) (y : Y)


/--
Drift plus relative-volume budget times level suffices.
Singleton could be over budget in forecast but drift covers actuals.
-/
lemma paid (r) {u : ℕ} (uk : u ≤ k) (j : Vec k) (hj : j ∈ heads k u)
    (hs : top (span f b) j = l)
    (Dollars : ℝ) (pos : 0 ≤ Dollars) (bud : u ≠ 0 → 2 ^ u * rel f b r ≤ Dollars) :
    ∑ i ∈ packet u j, (f.vol (b, y, i) r : ℝ) ≤ Dollars * f.level + drift f (pattern a f) ((b, l), y) := by
  have active : j ∈ slots (pattern a f) (b, l) := by rwa [slots_eq, mem_packet]
  by_cases h : u = 0
  · rw [h, packet_zero, sum_singleton]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    refine (Nat.cast_le.mpr ?_).trans (drift_load f (pattern a f) ((b, l), y) active)
    cases r
    · exact le_rfl
    · exact f.load_one _ _
  · have hi := bud h
    rw [rel, ← mul_div_assoc, div_le_iff₀ (level_pos f)] at hi
    exact (sub_le_iff_le_add'.mp (le_of_abs_le (packet_vol f (pattern a f) ((b, l), y) r u j uk hj active))).trans
      (add_le_add_left hi _)

lemma cap (hl : l ∈ heads k (span f b)) : wt f (pattern a f) ((b, l), y) ≤ xscale f + drift f (pattern a f) ((b, l), y) := by
  rw [wt_eq]
  erw [slots_eq a f b l]
  exact paid a f b l y none (span_le f b) l hl (mem_heads.mp hl) _ (by positivity)
    (span_low f)



/-- Volume allowance per mesh port. -/
def amount (z' : Box (shape a D k) B Y) :=
  (16 * 2 ^ k / a.M) * f.level + drift f (pattern a f) z'

lemma amount0 : 0 ≤ amount a f ((b, l), y) := by
  exact add_nonneg (by positivity) (drift0 ..)

variable (ψ : Fin a.M → ℝ) (hn : ∀ x, 0 ≤ ψ x)
include hn

/-- Charge role volumes by mesh-port tariffs. -/
lemma role_bill r :
    ∑ i ∈ packet (span f b) l, (f.vol (b, y, i) r : ℝ) * ψ (spot a (schedule a f b) r i).2 ≤
    amount a f ((b, l), y) * ∑ j ∈ (schedule a f b).slotsOf l r, ψ (encoder a (schedule a f b) l ⟨r, j⟩) := by
  rw [← partition (ub a f b r), mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj, hs⟩ := mem_filter.mp hj
  have h := paid a f b l y r ((ub a f b r).trans (span_le ..)) j hj hs
    (16 * 2 ^ k / a.M) (by positivity) (u_low a f)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (hn _))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have eq := mem_packet.mp hi
  have ht : top (schedule a f b).t i = l := by
    change top (span f b) _ = _; rw [← top_top (ub a f b r), eq]; exact hs
  simp [spot, ht, eq]

include room

/-- Thus pays at most allowance × full mesh-port tariff sum. -/
lemma hub (hl : l ∈ heads k (span f b)) :
    (∑ i ∈ packet (span f b) l, ∑ r, (f.vol (b, y, i) r : ℝ) * ψ (spot a (schedule a f b) r i).2) ≤
      amount a f ((b, l), y) * ∑ x, ψ x := by
  rw [sum_comm]
  refine (sum_le_sum (fun r _ => role_bill a f b l y ψ hn r)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (amount0 ..)
  calc
    _ = ∑ t ∈ (schedule a f b).reservations l, ψ (encoder a (schedule a f b) l t) := by
      rw [Sizes.reservations, sum_sigma']
    _ ≤ _ := by
      rw [← sum_image (enc_inj a ((schedule_ok a f room b).small hl))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hn x)

omit hn

variable [Laws]

/--
Use mesh center for given price; tariffs = distances to center.
Sum at most `3 M`; covers price by triangle (one role per end of demand).
-/
lemma quoted (hl : l ∈ heads k (span f b)) :
    Quote ((pattern a f).layout (b, l)) ((pattern a f).ask f ((b, l), y))
      (rate * ow f (pattern a f) ((b, l), y) + (3 * a.M) * drift f (pattern a f) ((b, l), y) + 100 * 1 * xscale f) := by
  have ow := mul_nonneg rate0 (ow0 f (pattern a f) ((b, l), y))
  have := drift0 f (pattern a f) ((b, l), y)
  have := xscale0 f
  refine ⟨by positivity, ?_⟩
  intro (p : Price ℚ (Fin a.M)) hp
  obtain ⟨c, hc⟩ := a.mesh.center p (fun j x => by
    have : p.d x (a.mesh.step j x) ≤ ((1 : ℚ) : ℝ) := hp (j, x)
    simpa using this)
  have mp : 0 < (a.M : ℝ) := by exact_mod_cast (by have := a.large; omega : 0 < a.M)
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, div_le_iff₀ mp] at hc
  have bound : amount a f ((b, l), y) * (∑ x, p.d c x) ≤ _ := mul_le_mul_of_nonneg_left hc (amount0 ..)
  have endpt : amount a f ((b, l), y) * (3 * a.M) = (3 * a.M) * drift f (pattern a f) ((b, l), y) + 48 * xscale f := by
    unfold amount xscale
    field_simp
    ring
  erw [sum_ask f (pattern a f) ((b, l), y) (fun i d => p.d (((pattern a f).layout (b, l)).body i)
    (((pattern a f).layout (b, l)).exit i d))]
  erw [slots_eq a f b l]
  refine le_trans ?_ ((hub a f room b l y (p.d c) (p.d_nonneg c) hl).trans (bound.trans ?_))
  · have law := Laws.wirelaws (Rat.castHom ℂ) p
    refine sum_le_sum fun i _ => ?_
    rw [Fintype.sum_option]
    simp only [Fabric.vol, Fabric.load, Nat.cast_sum, sum_mul, ← sum_add_distrib]
    refine sum_le_sum fun d _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [law.comm c]
    exact law.triangle _ c _
  · rw [endpt]
    exact add_le_add (le_add_of_nonneg_left ow)
      (mul_le_mul_of_nonneg_right (by norm_num) (xscale0 f))

include good in
lemma billing : Bill f (pattern a f) 1 (3 * a.M) where
  casesR := .inr rfl
  g0 := by positivity
  market := rfl
  valid := valid a f good room
  count := count a f good
  quoted := by
    rintro ⟨⟨bb, ll⟩, yy⟩ h
    exact quoted a f room bb ll yy ((busy ..).mp h).2
  cap := by
    rintro _ ⟨⟨bb, ll⟩, yy⟩ h
    exact cap a f bb ll yy ((busy ..).mp h).2
  old h := (one_ne_zero h).elim
  cost _ _ := by
    change 1 + 1 ≤ 2 * ((1 : ℚ) : ℝ)
    norm_num

variable (D)

/-- Series with amplification and surcharge independent of `k`. -/
theorem exists_series (cost : Market → ℕ) :
    Nonempty (Series cost 1 D (Dir a)) := by
  refine ⟨⟨3 * a.M, amp (shape a D 0) (cost (market a)), amp0, Eventually.of_forall fun k => ?_⟩⟩
  refine ⟨⟨shape a D k, stencil a⟩, rfl, ?_⟩
  intro B Y _ _ _ f good
  change Bill f ((stencil a).pattern f) _ _
  rw [real_pattern]
  exact billing a f good room

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo.Refresh

end

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

open scoped Classical
open Finset Filter
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

open Refresh (Batch)

/-- Directions after refresh and `i` shrink steps. -/
def dirs (a : Batch) : ℕ → Alphabet
  | 0 => alphabet (Refresh.Dir a)
  | n + 1 => alphabet (Shrink.Edge (dirs a n))

variable (a : Batch)

lemma starts : 6 ≤ Fintype.card (dirs a 0).ty := by
  change 6 ≤ Fintype.card (Fin 6 ⊕ Fin a.d)
  simp

lemma nonempty_dir (i : ℕ) : Nonempty (dirs a i) := by
  cases i with
  | zero => exact ⟨Sum.inl 0⟩
  | succ i => exact ⟨((none, none), (none, none))⟩

def size (i : ℕ) := 16 * (Fintype.card (dirs a i).ty + 1)

lemma growth i : size a (i + 1) ≤ (size a i) ^ 4 := by
  let d := Fintype.card (dirs a i).ty
  have hd : Fintype.card (dirs a (i + 1)).ty = (d + 1) ^ 4 := by
    change Fintype.card (Shrink.Edge (dirs a i)) = _
    simp only [Fintype.card_prod, Fintype.card_option, d]
    ring
  unfold size
  rw [hd]
  change 16 * ((d + 1) ^ 4 + 1) ≤ (16 * (d + 1)) ^ 4
  rw [mul_pow]
  have : 0 < (d + 1) ^ 4 := by positivity
  omega

lemma size_le i : size a i ≤ (max 2 a.d) ^ (10 * 4 ^ i) := by
  induction i with
  | zero =>
    change 16 * (Fintype.card (Fin 6 ⊕ Fin a.d) + 1) ≤ _
    simp only [Fintype.card_sum, Fintype.card_fin, pow_zero, mul_one]
    calc
      _ ≤ (max 2 a.d) * (2 ^ 9) := by omega
      _ ≤ (max 2 a.d) * (max 2 a.d) ^ 9 := by gcongr; exact le_max_left ..
      _ = _ := (pow_succ' ..).symm
  | succ i ih =>
    rw [pow_succ, ← mul_assoc, pow_mul (max ..) (_ * _) 4]
    exact (growth ..).trans (Nat.pow_le_pow_left ih _)

/--
Given length `i`, can close back up with ample room for refresh:
number of mesh ports can beat any fixed power of the degree.
-/
lemma batch_exists (meshAPI : EucMeshAPI) {n : ℕ} (npos : 0 < n) (fail : ¬ EucFlatOAI n) (i : ℕ) :
    ∃ a : Batch, Refresh.Room a (dirs a i) := by
  let r := (10 * 4 ^ i) * 2
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨e, re, d, de, ⟨mesh⟩⟩ := meshAPI n npos fail r rp r
  let a : Batch := ⟨2 ^ e, d, (Nat.le_self_pow (by omega) _), mesh⟩
  have big : size a i ^ 2 ≤ a.M := by
    refine (Nat.pow_le_pow_left (size_le a i) 2).trans ?_
    rw [← pow_mul]
    change (max 2 d) ^ r ≤ 2 ^ e
    rcases max_choice 2 d with h | h
    · rw [h]; gcongr
    · rw [h]; exact de
  refine ⟨a, ?_⟩
  unfold Refresh.Room Refresh.g
  norm_cast
  refine le_trans ?_ big
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, size]
  rw [show 16 = (4 : ℕ) ^ 2 by decide, ← mul_pow]
  exact Nat.pow_le_pow_left (by omega) _

def rise : ℝ := 1000001 / 1000000

lemma rise_gt : 1 < rise := by unfold rise; norm_num

variable {a} {cost : Market → ℕ} {last : ℕ}
  (shrink : ∀ i, Series cost 0 (dirs a i) (dirs a (i + 1)))
  (refresh : Series cost 1 (dirs a last) (dirs a 0))

/-- Weight on V: drops rapidly during shrink to cover amplification. -/
def coeff : ℕ → ℝ
  | 0 => 1 / (refresh.amp + 1)
  | i + 1 => coeff i / ((shrink i).amp * 3 + 1)

lemma coeff_pos (i) : 0 < coeff shrink refresh i := by
  induction i with
  | zero => rw [coeff]; have := refresh.amp0; positivity
  | succ i _ => rw [coeff]; have := (shrink i).amp0; positivity

/-- Weight on W rises exponentially. -/
def weight (i : ℕ) : Weight where
  a := rise ^ i
  b := coeff shrink refresh i
  a_ge := one_le_pow₀ rise_gt.le
  b_nn := (coeff_pos ..).le

/--
Many shrinks then one refresh. Enough rise before refresh to pay
for refresh even charging 4× (thus ratio 1/4).
-/
lemma step (high : 10000 ≤ rise ^ last) (i : Fin (last + 1)) :
    ∀ᶠ k in atTop, ∃ m : Move k (dirs a i) (dirs a (nextPhase i)),
      Sound cost (weight shrink refresh i) (weight shrink refresh (nextPhase i)) (ratio i) m := by
  unfold ratio nextPhase
  by_cases h : i.val = last
  · rw [ite_eq_left h, dite_eq_left h, h, Fin.val_zero]
    apply refresh.eventually_sound
    · have ha : coeff shrink refresh 0 * refresh.amp ≤ 1 := by
        rw [coeff, div_mul_eq_mul_div, div_le_one]
        · linarith
        · linarith [refresh.amp0]
      simp only [wRate, weight, pow_zero, rate, eps, epsilon]
      push_cast
      linarith only [high, ha]
    · simp only [weight]
      linarith only [coeff_pos shrink refresh last]
  · rw [ite_eq_right h, dite_eq_right h]
    apply (shrink i).eventually_sound
    · have p : 0 < rise ^ i.val := pow_pos (zero_lt_one.trans rise_gt) _
      simp only [wRate, weight, pow_succ, rate, eps, epsilon]
      push_cast
      unfold rise at p ⊢
      linarith only [p]
    · simp only [weight, coeff]
      have := (shrink i).amp0
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith only [coeff_pos shrink refresh i]

private theorem buildTechnique (meshAPI : EucMeshAPI) [Laws] : Technique where
  exists_strategy npos fail cost := by
    -- Order: length, mesh, series with fixed amplification,
    -- then phase weights, finally pack size.
    obtain ⟨last, high⟩ := pow_unbounded_of_one_lt 10000 rise_gt
    obtain ⟨a, room⟩ := batch_exists meshAPI npos fail last
    have shr (i) : Nonempty (Series cost 0 (dirs a i) (dirs a (i + 1))) := by
      have := nonempty_dir a i
      exact Shrink.exists_series (dirs a i) cost
    let shrink i := Classical.choice (shr i)
    obtain ⟨refresh⟩ : Nonempty (Series cost 1 (dirs a last) (dirs a 0)) :=
      Refresh.exists_series a (dirs a last) room cost
    obtain ⟨k, h⟩ := (eventually_all.mpr (step shrink refresh high.le)).exists
    choose move sound using h
    exact ⟨⟨k, last, fun i => dirs a i, starts a, fun i => weight shrink refresh i, move, sound⟩⟩

theorem technique (laws : TensorPriceLawsProp) (meshAPI : EucMeshAPI) : Technique :=
  @buildTechnique meshAPI laws

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Geo

end
end
end
