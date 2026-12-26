import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1

/-!
`Press` Wave 1 foundation: `Lane`, `Net`, `Facts`, `Pattern`, `Fee`, `Stencil`, `Technique`.
Verbatim port of `OAI/NumberTheory/HeckeWeil/Flats/Press/{Lane,Net,Facts,Pattern,Fee,Stencil,Technique}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open Finset
open scoped Classical BigOperators
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice (Price)
open Conjectures.Bsd.UpperFlatsV1 (EucFlatOAI)

/-! ## 1. Lane (`Press/Lane.lean`) -/

section LaneSec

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
def top (u : ℕ) (x : Vec k) : Vec k := fun j => if u ≤ j.val then x j else 0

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

end LaneSec

/-! ## 2. Net (`Press/Net.lean`) -/

section NetSec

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

/-- Raw public graph. Image base plus left translation of lane. -/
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

/-- Load-spread term: √n times ℓ² norm of loads. -/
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

end NetSec

/-! ## 3. Facts (`Press/Facts.lean`) -/

section FactsSec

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

end Fabric

end FactsSec

/-! ## 4. Pattern (`Press/Pattern.lean`) -/

section PatternSec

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
  R : Alphabet
  L : Alphabet
  C : Alphabet
  T : Alphabet

/-- Sites. -/
abbrev Shape.S (g : Shape) := g.market.S

/-- Supplies. -/
abbrev Shape.A (g : Shape) := g.market.A

/-- Layout at a box. -/
structure Layout (g : Shape) (k : ℕ) (D : Type) where
  active : Vec k → Bool
  body : Vec k → g.S
  exit : Vec k → Port D → g.S

/-- How to route a cable: stay internal to a cell (`none`), or emit with tag. -/
abbrev Trace (g : Shape) (D' : Type) := Option D' × g.T

/-- Routing indicated locally at box. -/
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

/-- A regrouping and route plan (one per mode). -/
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

/-- Consistency of node hosting and cable routing. -/
structure Hosted [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  place (u) : let x := (p.plan m).pullNode u; host x.1 x.2 = u.1
  old (z d) :
    p.oldAt m host (f.send (d, false) z) (d, true) =
      shift (p.plan m).graph false (p.oldAt m host z (d, false))
  supply (b a) :
    p.supplyAt m host b a true = shift (p.plan m).graph false (p.supplyAt m host b a false)
  inject : Function.Injective (p.srcBoth m host)

/-- Layout partitions positions; both plans arrange a good frame on cells and valid hosting. -/
structure Valid [AddCommGroup Y] (f : Frame D B (Y × Vec k)) : Prop where
  partition (b r i) : (p.layout (b, r)).active i ↔ r = p.owner b i
  graph (m : Bool) : (p.plan m).graph.Good
  bij (m : Bool) : Function.Bijective (p.plan m).pullNode
  hosted (m : Bool) : ∃ h, p.Hosted m h f

end Pattern

end PatternSec

/-! ## 5. Fee (`Press/Fee.lean`) -/

section FeeSec

/-- Demand widths at a box. -/
abbrev Request (k : ℕ) (D : Type) := Vec k → Port D → ℕ

variable {g : Shape} {k : ℕ} {D D' B Y : Type}

/-- Demand: one wire per old pin to connect body to exit. -/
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

end FeeSec

/-! ## 6. Stencil (`Press/Stencil.lean`) -/

section StencilSec

/-- Window of data: cable means and pack shifts on an indexed neighborhood, plus global level. -/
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

/-- Rule for obtaining local pattern data from window. -/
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

/-- Assembled pattern. -/
def pattern : Pattern g k D D' B Y := s.assemble (s.loc f.graph) (s.rule ∘ s.window f)

end Stencil

end StencilSec

/-! ## 7. Technique (`Press/Technique.lean`) -/

section TechniqueSec

variable {g : Shape} {k : ℕ} {D : Type} [Fintype D]

/-- Upper bound for demand price when supplies respect caps. -/
def Quote (l : Layout g k D) (w : Request k D) (x : ℝ) : Prop :=
  0 ≤ x ∧ ∀ p : Price ℚ g.S,
    (∀ a, p.d (g.market.endpt a false) (g.market.endpt a true) ≤ g.market.cost a) →
    (∑ i, ∑ d, w i d * p.d (l.body i) (l.exit i d)) ≤ x

/-- Fee estimates expected from stamp. -/
structure Fair (A B : ℕ) (l : Layout g k D) (w : Request k D)
    (t : Fee g) : Prop where
  width : (∑ a, t.width a) ≤ A * mass w
  cost (x) : Quote l w x →
    (∑ a, t.width a * (g.market.cost a : ℝ)) ≤
      x + (g.market.ε : ℝ) * mass w + (A : ℝ) * t.counter + B

/-- Shape and local rule specifying a pattern. -/
structure Move (k : ℕ) (D D' : Type) where
  shape : Shape
  stencil : Stencil shape k D D'

/-- Produces a valid pattern; controls potential under mixer hypothesis on current fabric. -/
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

end TechniqueSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
