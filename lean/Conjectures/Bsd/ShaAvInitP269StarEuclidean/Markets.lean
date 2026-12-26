import Mathlib
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Geometry
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M04WireNat
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Balance
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.PairCore
import Conjectures.Bsd.FlatsIndstepDeployApiV1.M07SortBatch

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered induction interfaces from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/
Page, Row, Tile, Group, Sale, Offer, Cell, Exchange, Routes, Transfer, Digit, Auction.
Changes include explicit sum transformations, bit encodings and size estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (bits ofBits ofBits_lt bits_ofBits ofBits_bits)

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {I J K : Type}

structure Reindex (s : Finset I) (t : Finset J) (f : I → J) : Prop where
  maps : ∀ x ∈ s, f x ∈ t
  inj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y
  card : #s = #t

lemma Reindex.trans {s : Finset I} {t : Finset J} {u : Finset K} {f g}
    (p : Reindex s t f) (q : Reindex t u g) : Reindex s u (g ∘ f) where
  maps x h := q.maps _ (p.maps x h)
  inj x h y k e := p.inj x h y k (q.inj _ (p.maps x h) _ (p.maps y k) e)
  card := p.card.trans q.card

lemma Reindex.sum {s : Finset I} {t : Finset J} {f} (p : Reindex s t f)
    {A : Type} [AddCommMonoid A] {g : I → A} {h : J → A}
    (e : ∀ x ∈ s, g x = h (f x)) : ∑ x ∈ s, g x = ∑ y ∈ t, h y := by
  have hi : Set.InjOn f s := fun x hx y hy => p.inj x hx y hy
  have eq : t = s.image f := (eq_of_subset_of_card_le (image_subset_iff.mpr p.maps)
    (by rw [card_image_of_injOn hi, p.card])).symm
  rw [eq, sum_image hi]
  exact sum_congr rfl e

variable [Fintype I]

def grid {T : I → Type} (s : ∀ i, Finset (T i)) := Fintype.piFinset s

@[simp] lemma mem_grid {T : I → Type} {s : ∀ i, Finset (T i)} {x} :
    x ∈ grid s ↔ ∀ i, x i ∈ s i := Fintype.mem_piFinset

lemma card_grid {T : I → Type} (s : ∀ i, Finset (T i)) :
    Finset.card (grid s) = ∏ i, Finset.card (s i) := Fintype.card_piFinset _

lemma prod_sum_grid {T : I → Type} {R : Type} [CommSemiring R]
    (s : ∀ i, Finset (T i)) (f : ∀ i, T i → R) :
    ∏ i, ∑ x ∈ s i, f i x = ∑ x ∈ grid s, ∏ i, f i (x i) := prod_univ_sum ..

def page (w : I → ℕ) : Finset (I → ℕ) := grid fun i => range (2 ^ w i)

lemma mem_page {w : I → ℕ} {x} : x ∈ page w ↔ ∀ i, x i < 2 ^ w i := by simp [page]

lemma card_page (w : I → ℕ) : #(page w) = 2 ^ (∑ i, w i) := by
  simp only [page, card_grid, card_range, prod_pow_eq_pow_sum]

def shelf (w : I → ℕ) : Fin (2 ^ (∑ i, w i)) ≃ ↥(page w) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, card_page])

def read (w : I → ℕ) (z : ℕ) : I → ℕ :=
  if h : _ then (shelf w ⟨z, h⟩).1 else fun _ => 0

lemma read_ok (w : I → ℕ) (z : ℕ) : read w z ∈ page w := by
  unfold read; split
  · exact Subtype.property _
  · exact mem_page.mpr fun _ => pow_pos (by decide) _

lemma read_inj {w : I → ℕ} {x y : ℕ}
    (hx : x < 2 ^ (∑ i, w i)) (hy : y < 2 ^ (∑ i, w i))
    (e : read w x = read w y) : x = y := by
  rw [read, dite_eq_left hx, read, dite_eq_left hy] at e
  exact congrArg Fin.val ((shelf w).injective (Subtype.ext e))

variable [Fintype J]

lemma restrict_reindex (w : I → ℕ) (v : J → ℕ) {loc : J → I} (hto : Function.Injective loc)
    (he : ∀ f : I → ℕ, ∑ i, w i * f i = ∑ j, v j * f (loc j)) :
    Reindex (page w) (page v) (fun x j => x (loc j)) := by
  have test (i : I) : w i = ∑ j, if loc j = i then v j else 0 := by
    simpa using he (fun r => if r = i then 1 else 0)
  refine ⟨fun x h => mem_page.mpr fun j => ?_, ?_, ?_⟩
  · have : w (loc j) = v j := by rw [test]; simp [hto.eq_iff]
    rw [← this]; exact mem_page.mp h _
  · intro x hx y hy e
    funext i
    by_cases p : ∃ j, loc j = i
    · obtain ⟨j, rfl⟩ := p; exact congrFun e j
    push Not at p
    have : w i = 0 := by simp [test, p]
    have a := mem_page.mp hx i; have b := mem_page.mp hy i
    rw [this, pow_zero] at a b; omega
  · rw [card_page, card_page]; congr 1; simpa using he (fun _ => 1)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

structure Gate (D J : Type) where
  w : Port D → ℕ
  sign : (J → ℕ) → (Port D → ℕ) → ℤ

structure Row (D B X J : Type) where
  graph : Frame D B X
  gate : B × X → Gate D J

variable {D B X J : Type}

def Gate.Small (g : Gate D J) : Prop := ∀ e x, |g.sign e x| ≤ 1

abbrev Cable (D B X : Type) := (B × X) × D

def Frame.feed [AddCommGroup X] (g : Frame D B X)
    (x : Cable D B X → ℕ) (z : B × X) : Port D → ℕ
  | (d, false) => x (z, d)
  | (d, true) => x (g.send (d, true) z, d)

namespace Row

variable (r : Row D B X J)

def web : Fabric D B X := ⟨r.graph, fun z => (r.gate z).w⟩

def width (p : Cable D B X) := r.web.w p.1 (p.2, false)

def Small : Prop := ∀ z, (r.gate z).Small

variable [Fintype D] [Fintype B] [Fintype X]

def input := page r.width

lemma card_input : #(r.input) = 2 ^ r.web.W := by
  rw [input, card_page, Fintype.sum_prod_type]; rfl

variable [AddCommGroup X]

def eval (e : B × X → J → ℕ) : ℤ :=
  ∑ x ∈ r.input, ∏ z, (r.gate z).sign (e z) (r.graph.feed x z)

lemma feed_ok (good : r.web.Good) {x} (hx : x ∈ r.input) (z p) :
    r.graph.feed x z p < 2 ^ (r.gate z).w p := by
  rcases p with ⟨d, _ | _⟩
  · exact mem_page.mp hx (z, d)
  · change _ < 2 ^ r.web.w z _
    rw [good.2]
    exact mem_page.mp hx (r.graph.send (d, true) z, d)

lemma abs_eval_le (h : r.Small) (e) : |r.eval e| ≤ 2 ^ r.web.W := calc
  _ ≤ ∑ _x ∈ r.input, (∏ _ : B × X, (1 : ℤ)) := by
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun x _ => ?_
    rw [abs_prod]
    exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun z _ => h z ..)
  _ = _ := by simp [r.card_input]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Row

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

structure Tile (g : Shape) (k : ℕ) (D J : Type) where
  layout : Layout g k D
  slot : Vec k → Gate D J

abbrev PackExt (k : ℕ) (J : Type) := Vec k → J → ℕ

namespace Tile

variable (t : Tile g k D J)

def req : Request k D := fun i d => if t.layout.active i then (t.slot i).w d else 0

def Small : Prop := ∀ i, (t.slot i).Small

def slotSign (e : PackExt k J) (x : Request k D) (i : Vec k) : ℤ :=
  if t.layout.active i then (t.slot i).sign (e i) (x i) else 1

def eval (e : PackExt k J) (x : Request k D) : ℤ := ∏ i, t.slotSign e x i

end Tile

structure Sheet (g : Shape) (k : ℕ) (D J : Type) where
  fee : Fee g
  node : g.S → PackExt k J → Request k D → (Port g.A → ℕ) → ℤ

namespace Sheet

def eval (s : Sheet g k D J) (e : PackExt k J) (x : Request k D) : ℤ :=
  ∑ y ∈ page s.fee.width, ∏ a, s.node a e x (fun p => y p.1)

structure OK [Fintype D] (t : Tile g k D J) (s : Sheet g k D J) : Prop where
  bound (a e x y) : |s.node a e x y| ≤ 2 ^ mass t.req
  loc {a e e' x x' y y'} :
    (∀ i, t.layout.active i → t.layout.body i = a → e i = e' i) →
    (∀ i d, t.layout.active i → t.layout.exit i d = a → x i d = x' i d) →
    (∀ i p, g.market.endpt i p = a → y (i, p) = y' (i, p)) →
    s.node a e x y = s.node a e' x' y'

end Sheet

def coord (b : Box g B Y) (i : Vec k) : B × Y × Vec k := (b.1.1, b.2, i)

abbrev Packed (k : ℕ) (D B Y J : Type) := Row D B (Y × Vec k) J

def exts (e : B × Y × Vec k → J → ℕ) (b : Box g B Y) : PackExt k J :=
  fun i => e (coord b i)

def Row.cables [AddCommGroup Y] (r : Packed k D B Y J)
    (x : Cable D B (Y × Vec k) → ℕ) (b : Box g B Y) : Request k D :=
  fun i => r.graph.feed x (coord b i)

namespace Pattern

variable (p : Pattern g k D D' B Y)
    (r : Packed k D B Y J)

def tile (b : Box g B Y) : Tile g k D J :=
  ⟨p.layout b.1, fun i => r.gate (coord b i)⟩

lemma small (h : r.Small) (b) : (p.tile r b).Small := fun _ => h _

@[simp] lemma coord_box (z) : coord (p.box z) z.2.2 = z := rfl

variable [AddCommGroup Y]

lemma box_coord {f} (h : p.Valid f) (b : Box g B Y) (i : Vec k) (hi : (p.layout b.1).active i) :
    p.box (coord b i) = b := by
  rcases b with ⟨⟨b, r⟩, y⟩
  have := (h.partition b r i).mp hi
  subst r; rfl

variable [Fintype B] [Fintype Y]

lemma prod_active {f} (h : p.Valid f) {M : Type} [CommMonoid M]
    (v : Box g B Y → Vec k → M) :
    (∏ b, ∏ i, if (p.layout b.1).active i then v b i else 1) =
      ∏ z, v (p.box z) z.2.2 := by
  simp only [Fintype.prod_prod_type]
  refine prod_congr rfl fun b _ => ?_
  rw [prod_comm]; refine prod_congr rfl fun y _ => ?_
  rw [prod_comm]; refine prod_congr rfl fun i _ => ?_
  simp [box, h.partition]

lemma sum_active {f} (h : p.Valid f) {M : Type} [AddCommMonoid M]
    (v : Box g B Y → Vec k → M) :
    (∑ b, ∑ i, if (p.layout b.1).active i then v b i else 0) =
      ∑ z, v (p.box z) z.2.2 := by
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun i _ => ?_
  simp [box, h.partition]

variable [Fintype D]

lemma sum_req {f} (h : p.Valid f) :
    ∑ b, mass (p.tile r b).req = ∑ z, r.web.load z := by
  have he b : mass (p.tile r b).req = ∑ i, if (p.layout b.1).active i
      then r.web.load (coord b i) else 0 := by
    simp [mass, Tile.req, tile, Fabric.load, Row.web]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases active : (p.layout b.1).active i <;> simp [active]
  simp_rw [he]
  exact p.sum_active h (fun b i => r.web.load (coord b i))

lemma tile_eval {f} (h : p.Valid f) (e) :
    r.eval e =
      ∑ x ∈ r.input, ∏ b, (p.tile r b).eval (exts e b) (r.cables x b) :=
  sum_congr rfl fun x _ =>
    (p.prod_active h (fun b i => (r.gate (coord b i)).sign (e (coord b i))
      (r.cables x b i))).symm

end Pattern

def Row.contract [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
    (r : Packed k D B Y J) (s : Box g B Y → Sheet g k D J)
    (e : B × Y × Vec k → J → ℕ) : ℤ :=
  ∑ x ∈ r.input, ∏ b, (s b).eval (exts e b) (r.cables x b)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {I S : Type} {X : I → Type} [Fintype (∀ i, X i)]
  (atSite : I → S) (zero : ∀ i, X i)

def restricted (s : S) : Finset (∀ i, X i) :=
  {x | ∀ i, atSite i ≠ s → x i = zero i}

lemma product_sum_restricted [Fintype S] {R : Type} [CommSemiring R]
    (f : S → (∀ i, X i) → R)
    (loc : ∀ s x y, (∀ i, atSite i = s → x i = y i) → f s x = f s y) :
    ∏ s, ∑ x ∈ restricted atSite zero s, f s x = ∑ x, ∏ s, f s x := by
  rw [prod_sum_grid]
  unfold restricted
  refine sum_nbij' (fun x i => x (atSite i) i)
    (fun x s i => if atSite i = s then x i else zero i)
    (fun _ _ => mem_univ _) (fun x _ => ?_) ?_ ?_ ?_
  · exact mem_grid.mpr fun s => mem_filter.mpr ⟨mem_univ _, fun _ h => ite_eq_right h⟩
  · intro x hx
    funext s i
    split
    next h => subst s; rfl
    next h => exact ((mem_filter.mp (mem_grid.mp hx s)).2 i h).symm
  · intro x _; funext i; exact ite_eq_left rfl
  · exact fun x _ => prod_congr rfl fun s _ => loc _ _ _ fun i hi => by rw [hi]

def page_equiv [Fintype I] (w : I → ℕ) : (page w) ≃ (∀ i, Bits (w i)) where
  toFun x i := bits (w i) (x.val i)
  invFun y := ⟨fun i => ofBits (y i), mem_page.mpr fun _ => ofBits_lt _⟩
  left_inv x := Subtype.ext (funext fun i => ofBits_bits _ (mem_page.mp x.property i))
  right_inv _ := funext fun _ => bits_ofBits _

lemma card_words [Fintype I] (w : I → ℕ) :
    Nat.card (∀ i, Bits (w i)) = 2 ^ (∑ i, w i) := by
  rw [← Nat.card_congr (page_equiv w), Nat.card_eq_fintype_card, Fintype.card_coe, card_page]

lemma sum_words [Fintype I] {R : Type} [AddCommMonoid R] (w : I → ℕ)
    [Fintype (∀ i, Bits (w i))]
    (g : (I → ℕ) → R) :
    ∑ x ∈ page w, g x = ∑ y : (∀ i, Bits (w i)), g (fun i => ofBits (y i)) := by
  rw [← sum_attach]
  exact (Equiv.sum_comp (page_equiv w).symm (fun x => g x.val)).symm

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {g : Shape} {k : ℕ} {D J : Type}

abbrev Market.listing (m : Market) : Stamp.Market where
  S := m.S
  A := m.A
  edge := m.endpt
  cost := m.cost
  nn a := (m.pos a).le
  size := m.size
  connected P h x y hx := m.connected x P hx (fun a => (h a (m.pos a)).mp) y
  ε := m.ε
  pos := m.εpos

abbrev Demand (k : ℕ) (D : Type) := Vec k × Port D

abbrev Key (g : Shape) (cap : ℕ) := Stamp.Key g.A cap cap

def fee {cap : ℕ} (x : Key g cap) : Fee g :=
  ⟨fun a => (x.width a).val, x.lo.val + x.hi.val⟩

namespace Tile

variable (t : Tile g k D J)

def order : Stamp.Request g.S (Demand k D) where
  edge p b := if b then t.layout.exit p.1 p.2 else t.layout.body p.1
  width p := t.req p.1 p.2
  mark := 0

abbrev Alpha := ∀ p, Bits (t.order.width p)

def nil : t.Alpha := fun _ _ => false

def words (x : Request k D) : t.Alpha := fun p => bits _ (x p.1 p.2)

def digits (a : t.Alpha) : Request k D := fun i d => ofBits (a (i, d))

def pins (x : Request k D) (a : t.Alpha) : Stamp.Pins t.order.width :=
  fun p b => if b then t.words x p else a p

def station (p : Demand k D) := t.layout.body p.1

def factor (s : g.S) (e : PackExt k J) (a : t.Alpha) : ℤ :=
  ∏ i, if t.layout.body i = s then t.slotSign e (t.digits a) i else 1

lemma slot_small (h : t.Small) (e x i) : |t.slotSign e x i| ≤ 1 := by
  unfold slotSign; split
  · exact h _ _ _
  · simp

lemma eval_small (h : t.Small) (e x) : |t.eval e x| ≤ 1 := by
  rw [eval, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => t.slot_small h ..

lemma factor_small (h : t.Small) (s e a) : |t.factor s e a| ≤ 1 := by
  rw [factor, abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => ?_
  split
  · exact t.slot_small h ..
  · simp

lemma prod_factor (e a) : ∏ s, t.factor s e a = t.eval e (t.digits a) := by
  unfold factor
  rw [prod_comm]
  simp [eval]

lemma factor_congr (s) {e e' : PackExt k J} {a a' : t.Alpha}
    (he : ∀ i, t.layout.active i → t.layout.body i = s → e i = e' i)
    (ha : ∀ p, t.station p = s → a p = a' p) :
    t.factor s e a = t.factor s e' a' := by
  refine prod_congr rfl fun i _ => ?_
  unfold slotSign
  split <;> [rename_i h; rfl]
  split <;> [rename_i v; rfl]
  rw [he i v h]
  have eq : t.digits a i = t.digits a' i := by
    funext d; unfold digits; rw [ha (i, d) h]
  rw [eq]

lemma pins_congr (s) {x x' : Request k D} {a a' : t.Alpha}
    (hx : ∀ i d, t.layout.active i → t.layout.exit i d = s → x i d = x' i d)
    (ha : ∀ p, t.station p = s → a p = a' p) (p b) (hp : t.order.edge p b = s) :
    t.pins x a p b = t.pins x' a' p b := by
  cases b
  · exact ha p hp
  · by_cases h : t.layout.active p.1
    · simp [pins, words, hx p.1 p.2 h hp]
    · funext i
      have : t.order.width p = 0 := by simp [order, req, h]
      have := i.isLt
      omega

lemma ask (x a) :
    Stamp.ask (t.pins x a) = if a = t.words x then 1 else 0 := by
  simp [Stamp.ask, pins, funext_iff]

def Fits (x : Request k D) : Prop :=
  ∀ i d, t.layout.active i → x i d < 2 ^ t.req i d

lemma recovery {x} (hx : t.Fits x) (e) :
    t.eval e (t.digits (t.words x)) = t.eval e x := by
  refine prod_congr rfl fun i _ => ?_
  unfold slotSign
  split <;> [rename_i v; rfl]
  rw [show t.digits (t.words x) i = x i from
    funext fun d => ofBits_bits _ (hx i d v)]

variable [Fintype D]

lemma mass_order : t.order.mass = mass t.req := by
  rw [Stamp.Request.mass, Fintype.sum_prod_type]
  exact add_zero _

lemma card_alpha : #(univ : Finset t.Alpha) = 2 ^ mass t.req := by
  rw [← mass_order, Stamp.Request.mass, show t.order.mark = 0 from rfl, add_zero,
    card_univ, ← Nat.card_eq_fintype_card]
  exact card_words _

lemma quote {z} (h : Quote t.layout t.req z) : Stamp.Quote g.market.listing t.order z := by
  refine ⟨h.1, fun p y _ ok _ => ?_⟩
  rw [Fintype.sum_prod_type, show t.order.mark = 0 from rfl, Nat.cast_zero, zero_mul, add_zero]
  exact h.2 p (fun a => ok a (g.market.pos a))

end Tile

structure Panel (g : Shape) (k : ℕ) (D J : Type) (cap : ℕ) where
  valid : Key g cap → Prop
  node : Key g cap → g.S → PackExt k J → Request k D → (Port g.A → ℕ) → ℤ

namespace Panel

variable {cap : ℕ} (p : Panel g k D J cap)

def sheet (a : Key g cap) : Sheet g k D J := ⟨fee a, p.node a⟩

def cash (e : PackExt k J) (x : Request k D) (a : Key g cap) : ℚ :=
  if p.valid a then 2 ^ a.exponent.val * (p.sheet a).eval e x else 0

structure Good [Fintype D] (N L H B : ℕ) (t : Tile g k D J) : Prop where
  fair a : p.valid a → Fair N B t.layout t.req (fee a)
  ok a : p.valid a → Sheet.OK t (p.sheet a)
  total (e x) : t.Fits x → ∑ a, p.cash e x a = (t.eval e x : ℚ)
  balance (e x) : BalanceV3 L H ((N + 1) * mass t.req) (fun a => a.lo.val)
    (fun a => a.hi.val) (p.cash e x)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Panel

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Tile

open scoped Classical

variable {g : Shape} {k : ℕ} {D J : Type} {cap : ℕ}

def pickup (z : Key g cap) (s : g.S) (y : Port g.A → ℕ) : Stamp.Load z :=
  fun a => bits _ (y (a, decide (g.market.endpt a true = s)))

lemma pickup_congr (z : Key g cap) (s) {y y' : Port g.A → ℕ}
    (hy : ∀ i p, g.market.endpt i p = s → y (i, p) = y' (i, p)) (a b)
    (ha : g.market.endpt a b = s) :
    pickup z s y a = pickup z s y' a := by
  have h : g.market.endpt a (decide (g.market.endpt a true = s)) = s := by
    by_cases e : g.market.endpt a true = s
    · simp [e]
    · cases b
      · simpa [e]
      · contradiction
  unfold pickup; rw [hy a _ h]

lemma pickup_both (z : Key g cap) (L : Stamp.Load z) (s) :
    pickup z s (fun p => ofBits (L p.1)) = L := funext fun _ => bits_ofBits _

variable (t : Tile g k D J) (F : Stamp.Form g.S g.A t.order.width cap cap)

def branch (z : Key g cap) (s) (e x) (L : Stamp.Load z) (a : t.Alpha) :=
  t.factor s e a * (F.digit z (t.pins x a) L s : ℤ)

variable [Fintype D]

def panel : Panel g k D J cap where
  valid := F.valid
  node z s e x y := ∑ a ∈ restricted t.station t.nil s,
    t.branch F z s e x (pickup z s y) a

variable {N L H B : ℕ} (h : Stamp.Sound g.market.listing t.order N L H B F)
include h

lemma panel_ok (hs : t.Small) (z : Key g cap) (hz : F.valid z) :
    Sheet.OK t ((t.panel F).sheet z) where
  bound s e x y := by
    dsimp only [Panel.sheet, panel]
    calc
      _ ≤ ∑ _ ∈ restricted t.station t.nil s, (1 : ℤ) := by
        refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => ?_)
        rw [branch, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (t.factor_small hs ..)).trans
          ((show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _)
      _ ≤ ∑ _ : t.Alpha, (1 : ℤ) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by norm_num)
      _ = _ := by rw [sum_const, t.card_alpha]; simp
  loc {s e e' x x' y y'} he hx hy := by
    dsimp only [Panel.sheet, panel]
    refine sum_congr rfl fun a _ => ?_
    unfold branch
    rw [t.factor_congr s he (fun _ _ => rfl)]
    rw [h.locality s z hz _ _ _ _ (t.pins_congr s hx (fun _ _ => rfl))
      (pickup_congr z s hy)]

lemma panel_eval (z : Key g cap) (hz : F.valid z) (e x) :
    ((t.panel F).sheet z).eval e x =
      ∑ a : t.Alpha, t.eval e (t.digits a) * ∑ l : Stamp.Load z,
        ∏ s : g.S, (F.digit z (t.pins x a) l s : ℤ) := by
  unfold Sheet.eval
  dsimp only [Panel.sheet, panel, fee]
  rw [sum_words]
  simp_rw [mul_sum, pickup_both]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [product_sum_restricted]
  · simp_rw [branch, prod_mul_distrib, prod_factor]
  · intro s a a' ha
    unfold branch
    rw [t.factor_congr s (fun _ _ _ => rfl) ha]
    rw [h.locality s z hz _ _ _ _
      (t.pins_congr s (fun _ _ _ _ => rfl) ha)
      (fun _ _ _ => rfl)]

lemma cash_eq (z : Key g cap) (hz : F.valid z) (e x) :
    (t.panel F).cash e x z =
      ∑ a : t.Alpha, (t.eval e (t.digits a) : ℚ) * F.ticket z (t.pins x a) := by
  rw [Panel.cash, ite_eq_left (show (t.panel F).valid z from hz), t.panel_eval F h z hz]
  have cast (s : SignType) : ((s : ℤ) : ℚ) = (s : ℚ) := by cases s <;> simp
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_prod, cast]
  rw [mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm ..

omit h [Fintype D] in
lemma sum_valid (v : Key g cap → ℚ) (hv : ∀ z, ¬ F.valid z → v z = 0) :
    ∑ z, v z = ∑ z : F.Choice, v z.val := by
  let s : Finset (Key g cap) := {z | F.valid z}
  rw [← sum_subtype s (by simp [s])]
  symm
  exact sum_subset (subset_univ _) fun z _ hn => hv z (by simpa [s] using hn)

lemma panel_good (hs : t.Small) : (t.panel F).Good N L H B t where
  fair z hz := {
    width := by
      have e := h.widths z hz
      rw [t.mass_order] at e
      exact e
    cost x hx := by
      have e := h.price z hz x (t.quote hx)
      rw [t.mass_order] at e
      dsimp only [fee]
      push_cast
      exact e }
  ok := t.panel_ok F h hs
  total e x hx := by
    rw [t.sum_valid F]
    · simp_rw [fun z : F.Choice => t.cash_eq F h z.val z.property e x]
      rw [sum_comm]
      simp_rw [← mul_sum, h.total, t.ask]
      simp [t.recovery hx]
    · intro z hz; exact ite_eq_right hz
  balance e x := by
    have each (a : t.Alpha) := (h.balance (t.pins x a)).scalar
      (n := 0) (x := (t.eval e (t.digits a) : ℚ))
      (by rw [pow_zero]; exact_mod_cast t.eval_small hs ..)
      (by simp only [mul_zero, Nat.cast_zero, neg_zero]; exact EntV3.int _)
    refine (BalanceV3.sum each ?_).transfer ?_
    · rw [t.mass_order, Nat.card_eq_fintype_card, ← card_univ, t.card_alpha,
        Nat.clog_pow 2 _ (by decide : 1 < 2), zero_add, add_mul, one_mul]
      omega
    · intro v
      rw [t.sum_valid F]
      · exact sum_congr rfl fun z _ => congrArg (· * _) (t.cash_eq F h _ z.property e x)
      · intro z hz
        rw [Panel.cash, ite_eq_right (show ¬(t.panel F).valid z from hz), zero_mul]

end Tile

abbrev Seller (g : Shape) (k : ℕ) (D J : Type) (cap : ℕ) :=
  Tile g k D J → Panel g k D J cap

def Honest {g : Shape} {k : ℕ} {D J : Type} [Fintype D]
    {cap : ℕ} (N L H B : ℕ) (s : Seller g k D J cap) : Prop :=
  ∀ t, t.Small → N * mass t.req ≤ cap → B * mass t.req ≤ cap →
    (s t).Good N L H B t

lemma seller {g : Shape} {k : ℕ} {D : Type} [Fintype D] {N L H B : ℕ}
    (o : Stamp.Offers g.market.listing (Demand k D) N L H B) (J : Type) (cap : ℕ) :
    ∃ s : Seller g k D J cap, Honest N L H B s := by
  have each (t : Tile g k D J) : ∃ p : Panel g k D J cap, t.Small →
      N * mass t.req ≤ cap → B * mass t.req ≤ cap → p.Good N L H B t := by
    by_cases h : (N * mass t.req ≤ cap ∧ B * mass t.req ≤ cap)
    · obtain ⟨F, hF⟩ := o t.order cap cap
        (by rw [t.mass_order]; exact h.1)
        (by rw [t.mass_order]; exact h.2)
      exact ⟨t.panel F, fun hs _ _ => t.panel_good F hF hs⟩
    · exact ⟨⟨fun _ => False, fun _ _ _ _ _ => 0⟩, fun _ a b => (h ⟨a, b⟩).elim⟩
  exact Classical.skolem.mp each

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' J : Type}

structure Node (g : Shape) (k : ℕ) (D D' J : Type) where
  tile : Tile g k D J
  sheet : Sheet g k D J
  route : Routes g k D D'
  site : g.S

namespace Node

variable (n : Node g k D D' J)

def sign (e : PackExt k J) (feed : Bool → Trace g D' → ℕ) : ℤ :=
  n.sheet.node n.site e
    (fun i p => feed p.2 (n.route.old i p))
    (fun p => feed p.2 (n.route.supply p.1))

variable [Fintype D]

def pile : ℕ := mass n.tile.req + 2 * ∑ a, n.sheet.fee.width a

def bill (t : Bool) (f : Trace g D' → ℕ) : ℕ :=
  (∑ i, ∑ d, if n.tile.layout.exit i (d, t) = n.site
    then n.tile.req i (d, t) * f (n.route.old i (d, t)) else 0) +
  ∑ a, if g.market.endpt a t = n.site then n.sheet.fee.width a * f (n.route.supply a) else 0

lemma bill_bound : n.bill false (fun _ => 1) + n.bill true (fun _ => 1) ≤ n.pile := by
  have aux t : n.bill t (fun _ => 1) ≤
      (∑ i, ∑ d, n.tile.req i (d, t)) + ∑ a, n.sheet.fee.width a := by
    unfold bill
    simp only [mul_one]
    gcongr <;> split <;> simp
  apply (add_le_add (aux _) (aux _)).trans
  simp only [pile, mass, sum_port, sum_add_distrib]
  omega

def table (t : Bool) (r : Trace g D') := n.bill t (fun r' => if r' = r then 1 else 0)

lemma pay [Fintype D'] (t) (f) : ∑ r, n.table t r * f r = n.bill t f := by
  have key (p : Prop) (w : ℕ) (v : Trace g D') :
      ∑ r, (if p then w * (if v = r then 1 else 0) else 0) * f r =
        if p then w * f v else 0 := by
    by_cases p <;> simp [*]
  unfold table bill
  simp only [add_mul, sum_mul, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => key _ _ _
  · rw [sum_comm]
    exact sum_congr rfl fun a _ => key _ _ _

end Node

structure Batch (g : Shape) (k : ℕ) (D D' J : Type) where
  node : g.C → Node g k D D' J

abbrev More (g : Shape) (k : ℕ) (J : Type) := g.C.ty × Vec k × J

namespace Batch

variable [Fintype D]
    (b : Batch g k D D' J)

def table (t : Bool) (r : Trace g D') := ∑ c, (b.node c).table t r

def width (t : Bool) (d : Option D') := ∑ tag, b.table t (d, tag)

def unpack (ins : Port D' → ℕ) (loop : ℕ) (t : Bool) (r : Trace g D') :=
  read (fun tag => b.table t (r.1, tag))
    (r.1.elim loop (fun d => ins (d, t))) r.2

def product (e : More g k J → ℕ) (ins : Port D' → ℕ) (loop : ℕ) :=
  ∏ c, (b.node c).sign (fun i j => e (c, i, j)) (b.unpack ins loop)

def gate : Gate D' (More g k J) where
  w p := b.width p.2 p.1
  sign e ins := ∑ loop ∈ range (2 ^ b.width false none), b.product e ins loop

def pile : ℕ := ∑ c, (b.node c).pile

variable [Fintype D']

lemma pay (t) (f) : ∑ r, b.table t r * f r = ∑ c, (b.node c).bill t f := by
  simp only [table, sum_mul]; rw [sum_comm]; simp_rw [Node.pay]

lemma sum_width (t) : ∑ d, b.width t d = ∑ c, (b.node c).bill t (fun _ => 1) := by
  simpa only [width, mul_one, Fintype.sum_prod_type] using b.pay t (fun _ => 1)

lemma width_bound : (∑ p, b.gate.w p) + b.width false none + b.width true none ≤ b.pile := calc
  _ = (∑ d, b.width false d) + ∑ d, b.width true d := by
    rw [sum_port, Fintype.sum_option, Fintype.sum_option]; simp only [gate]; omega
  _ ≤ _ := by
    rw [sum_width, sum_width, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => Node.bill_bound _

lemma gate_bound (ok : ∀ c, Sheet.OK (b.node c).tile (b.node c).sheet) (e ins) :
    |b.gate.sign e ins| ≤ 2 ^ (b.pile + b.pile) := by
  exact (abs_sum_le_sum_abs _ _).trans (calc
    ∑ loop ∈ range (2 ^ b.width false none), |b.product e ins loop|
      ≤ ∑ _ ∈ range (2 ^ b.width false none), ∏ c, (2 : ℤ) ^ (b.node c).pile := by
        refine sum_le_sum fun loop _ => ?_
        rw [product, abs_prod]
        refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
        exact ((ok c).bound ..).trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right ..))
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum, sum_const, card_range, nsmul_eq_mul, pow_add]
      push_cast
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
        (by have := b.width_bound; omega)) (by positivity))

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Batch

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

structure Exchange (g : Shape) (k : ℕ) (D D' B Y J : Type) [AddCommGroup Y] where
  row : Packed k D B Y J
  net : Pattern g k D D' B Y
  sheet : Box g B Y → Sheet g k D J
  good : row.web.Good
  valid : net.Valid row.graph

namespace Exchange

variable [AddCommGroup Y]
  (x : Exchange g k D D' B Y J)

def fee (b) := (x.sheet b).fee

variable [Fintype D] [Fintype B] [Fintype Y]

def mode := x.net.best x.row.web x.fee

def plan := x.net.plan x.mode

def node (b : Box g B Y) (a : g.S) : Node g k D D' J :=
  ⟨x.net.tile x.row b, x.sheet b, x.plan.routes b.1, a⟩

def batch (z : Cell g B Y) : Batch g k D D' J :=
  ⟨fun c => let t := x.plan.pullNode (z, c); x.node t.1 t.2⟩

def raw : Row D' (CellBase g B) Y (More g k J) where
  graph := x.plan.graph
  gate z := (x.batch z).gate

def host := (x.valid.hosted x.mode).choose

lemma hosted : x.net.Hosted x.mode x.host x.row.graph := (x.valid.hosted x.mode).choose_spec

def oldAt := x.net.oldAt x.mode x.host

def saleAt := x.net.supplyAt x.mode x.host

def table (t : Bool) (v : At g D' B Y) := (x.batch v.1).table t v.2

lemma bill_box (t : Bool) (f : At g D' B Y → ℕ) (b : Box g B Y) :
    (∑ a, (x.node b a).bill t (fun r => f (x.host b a, r))) =
      (∑ i, ∑ d, (x.net.tile x.row b).req i (d, t) * f (x.oldAt (coord b i) (d, t))) +
      ∑ a, (x.fee b).width a * f (x.saleAt b a t) := by
  simp only [node, Node.bill, sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    erw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    by_cases h : (x.net.layout b.1).active i
    · rw [oldAt, Pattern.oldAt, x.net.box_coord x.valid _ _ h]; rfl
    · simp [Pattern.tile, Tile.req, h]
  · rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    erw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]; rfl

variable [Fintype D']

lemma spread (t : Bool) (f : At g D' B Y → ℕ) :
    ∑ v, x.table t v * f v = ∑ b, ∑ a, (x.node b a).bill t (fun r => f (x.host b a, r)) := by
  let F := fun z c => ((x.batch z).node c).bill t (fun r => f (z, r))
  let G := fun b a => (x.node b a).bill t (fun r => f (x.host b a, r))
  rw [Fintype.sum_prod_type]
  refine (show _ = ∑ z, ∑ c, F z c from
    sum_congr rfl fun z _ => (x.batch z).pay t (fun r => f (z, r))).trans ?_
  have e : ∑ u : Cell g B Y × g.C, F u.1 u.2 = ∑ u : Box g B Y × g.S, G u.1 u.2 := by
    refine Fintype.sum_equiv (Equiv.ofBijective x.plan.pullNode (x.valid.bij x.mode)) _ _
      fun u => ?_
    change F _ _ = G (x.plan.pullNode u).1 (x.plan.pullNode u).2
    have h : x.host (x.plan.pullNode u).1 (x.plan.pullNode u).2 = u.1 := x.hosted.place u
    dsimp only [G]; rw [h]; rfl
  conv at e => rhs; rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type] at e; exact e

lemma bill (t : Bool) (f : At g D' B Y → ℕ) :
    ∑ v, x.table t v * f v =
      (∑ z, ∑ d, x.row.web.w z (d, t) * f (x.oldAt z (d, t))) +
      ∑ b, ∑ a, (x.fee b).width a * f (x.saleAt b a t) := by
  rw [spread]
  simp_rw [bill_box]; rw [sum_add_distrib]
  congr 1
  let F i := ∑ d, x.row.web.w i (d, t) * f (x.oldAt i (d, t))
  refine Eq.trans ?_ (x.net.sum_active x.valid (fun b i => F (coord b i)))
  refine sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_
  by_cases hi : (x.net.layout b.1).active i <;>
    simp [Tile.req, Pattern.tile, hi, F, Row.web]

omit [Fintype D'] in
lemma shift_inv (t : Bool) (v) :
    shift x.raw.graph (!t) (shift x.raw.graph t v) = v := by
  rcases v with ⟨z, _ | d, r⟩
  · rfl
  · exact Prod.ext (x.valid.graph x.mode (d, t) z) rfl

omit [Fintype D'] in
lemma incoming_old (z d) :
    x.oldAt z (d, true) =
      shift x.raw.graph false (x.oldAt (x.row.graph.send (d, true) z) (d, false)) := by
  have hz : x.row.graph.send (d, false) (x.row.graph.send (d, true) z) = z :=
    x.good.1 (d, true) z
  exact (congrArg (fun y => x.oldAt y (d, true)) hz.symm).trans (x.hosted.old _ d)

lemma conserved (f : At g D' B Y → ℕ) :
    ∑ v, x.table false v * f (shift x.raw.graph false v) = ∑ v, x.table true v * f v := by
  rw [bill, bill]
  congr 1
  · conv => rhs; rw [sum_comm]
    conv => lhs; rw [sum_comm]
    refine sum_congr rfl fun d _ =>
      Fintype.sum_equiv (x.good.1.perm (d, false)) _ _ fun z =>
        congrArg₂ _ (x.good.2 z (d, false)) (congrArg f (x.hosted.old _ _).symm)
  · exact sum_congr rfl fun b _ => sum_congr rfl fun a _ =>
      congrArg (_ * ·) (congrArg f (x.hosted.supply _ _).symm)

lemma table_move (t) (v) : x.table t v = x.table (!t) (shift x.raw.graph t v) := by
  have aux z : x.table false z = x.table true (shift x.raw.graph false z) := by
    have hinj : Function.Injective (shift x.raw.graph false) :=
      Function.LeftInverse.injective (x.shift_inv false)
    simpa [hinj.eq_iff] using x.conserved
      (fun w => if w = shift x.raw.graph false z then 1 else 0)
  cases t
  · exact aux _
  · have h : shift x.raw.graph false (shift x.raw.graph true v) = v := x.shift_inv true v
    exact (congrArg (x.table true) h.symm).trans (aux _).symm

lemma raw_good : x.raw.web.Good :=
  ⟨x.valid.graph _, fun z p => sum_congr rfl fun tag _ => x.table_move p.2 (z, some p.1, tag)⟩

lemma W_eq : x.raw.web.W = x.net.kept x.row.web x.fee x.mode := by
  let f : At g D' B Y → ℕ := fun v => if v.2.1.isSome then 1 else 0
  have key : (∑ v, x.table false v * f v) = x.raw.web.W := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    simp [f]
    rfl
  rw [← key, spread]
  refine sum_congr rfl fun b _ => ?_
  simp only [Node.bill, node, sum_add_distrib, Routes.kept]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    erw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    simp [f]
    rfl
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    erw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    simp [f]
    rfl

lemma outcome : x.net.Outcome x.row.web x.fee x.raw.web where
  load z := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (x.batch z).width_bound
  W m := by
    rw [W_eq, mode, Pattern.best]
    cases m <;> by_cases h : x.net.kept x.row.web x.fee true < x.net.kept x.row.web x.fee false <;>
      simp [h] <;> omega

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Exchange

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

namespace Exchange

variable (x : Exchange g k D D' B Y J)

def loops := page fun z => (x.batch z).width false none

abbrev Ride (g : Shape) (D' B Y : Type) :=
  (Cable D' (CellBase g B) Y → ℕ) × (Cell g B Y → ℕ)

def rides : Finset (Ride g D' B Y) := x.raw.input ×ˢ x.loops

def sock (r : Ride g D' B Y) (t : Bool) (v : At g D' B Y) : ℕ :=
  (x.batch v.1).unpack (x.raw.graph.feed r.1 v.1) (r.2 v.1) t v.2

lemma sock_move (r : Ride g D' B Y) (v) :
    x.sock r true (shift x.raw.graph false v) = x.sock r false v := by
  rcases v with ⟨z, _ | d, tag⟩ <;> dsimp [shift, sock, Batch.unpack, Frame.feed]
  · exact congrArg (fun w => read w (r.2 z) tag)
      (funext fun i => (x.table_move false (z, none, i)).symm)
  · have h : x.raw.graph.send (d, true) (x.raw.graph.send (d, false) z) = z :=
      x.raw_good.1 (d, false) z
    rw [h]
    exact congrArg (fun w => read w (r.1 (z, d)) tag)
      (funext fun i => (x.table_move false (z, some d, i)).symm)

lemma reAt : Reindex x.rides (page (x.table false)) (fun r => x.sock r false) where
  maps r _ := by
    refine mem_page.mpr ?_
    rintro ⟨z, d, t⟩
    exact mem_page.mp (read_ok (fun i => (x.batch z).table false (d, i)) _) t
  inj r hr s hs e := by
    apply Prod.ext
    · ext ⟨z, d⟩
      exact read_inj (w := fun i => (x.batch z).table false (some d, i))
        (mem_page.mp (mem_product.mp hr).1 (z, d))
        (mem_page.mp (mem_product.mp hs).1 (z, d))
        (funext fun t => congrFun e (z, some d, t))
    · exact funext fun z => read_inj (w := fun i => (x.batch z).table false (none, i))
        (mem_page.mp (mem_product.mp hr).2 z)
        (mem_page.mp (mem_product.mp hs).2 z)
        (funext fun t => congrFun e (z, none, t))
  card := by
    rw [rides, card_product, Row.card_input, loops, card_page, ← pow_add, card_page]
    congr 1
    unfold Fabric.W
    conv => rhs; rw [Fintype.sum_prod_type]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option, add_comm]
    rfl

def rideOld (r : Ride g D' B Y) (i : Cable D B (Y × Vec k)) :=
  x.sock r false (x.oldAt i.1 (i.2, false))

def rideSale (r : Ride g D' B Y) (b : Box g B Y) (a) :=
  x.sock r false (x.saleAt b a false)

def pairs := x.row.input ×ˢ (grid fun b => page (x.fee b).width)

lemma reRide : Reindex x.rides x.pairs (fun r => (x.rideOld r, x.rideSale r)) := by
  let w := Sum.elim x.row.width (fun v : Box g B Y × g.A => (x.fee v.1).width v.2)
  have h₁ := x.reAt.trans (restrict_reindex (x.table false) w x.hosted.inject (by
    intro f
    rw [bill, Fintype.sum_sum_type]
    congr 1 <;> symm <;> rw [Fintype.sum_prod_type] <;> rfl))
  have h₂ : Reindex (page w) x.pairs
      (fun u => (fun i => u (.inl i), fun b a => u (.inr (b, a)))) := by
    constructor
    · exact fun u hu => mem_product.mpr
        ⟨mem_page.mpr fun i => mem_page.mp hu (.inl i),
         mem_grid.mpr fun b => mem_page.mpr fun a => mem_page.mp hu (.inr (b, a))⟩
    · intro u _ v _ e
      funext i; cases i with
      | inl i => exact congrFun (congrArg Prod.fst e) i
      | inr i => exact congrFun (congrFun (congrArg Prod.snd e) i.1) i.2
    · rw [card_page, Fintype.sum_sum_type, pairs, card_product, card_grid]
      simp_rw [Row.input, card_page]
      rw [prod_pow_eq_pow_sum, ← pow_add]
      congr 2
      rw [Fintype.sum_prod_type]; rfl
  exact h₁.trans h₂

lemma rideOld_feed (r) (z d) :
    x.row.graph.feed (x.rideOld r) z d = x.sock r d.2 (x.oldAt z d) := by
  rcases d with ⟨d, _ | _⟩
  · rfl
  · rw [x.incoming_old]
    exact (x.sock_move r _).symm

lemma rideSale_feed (r) (b a t) : x.rideSale r b a = x.sock r t (x.saleAt b a t) := by
  cases t
  · rfl
  · have h : x.saleAt b a true = shift x.raw.graph false (x.saleAt b a false) :=
      x.hosted.supply b a
    rw [h, x.sock_move]; rfl

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Exchange

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

def Pattern.advance [AddCommGroup Y] (p : Pattern g k D D' B Y) (m : Bool)
    (e : B × Y × Vec k → J → ℕ) (z : Cell g B Y) (a : More g k J) : ℕ :=
  let t := (p.plan m).pullNode (z, a.1)
  let l := p.layout t.1.1
  if l.active a.2.1 ∧ l.body a.2.1 = t.2 then e (coord t.1 a.2.1) a.2.2 else 0

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

namespace Exchange

variable (x : Exchange g k D D' B Y J)

def OK : Prop := ∀ b, Sheet.OK (x.net.tile x.row b) (x.sheet b)

variable (e : B × Y × Vec k → J → ℕ)

def nextExt := x.net.advance x.mode e

def onCell (r : Ride g D' B Y) (z : Cell g B Y) :=
  (x.batch z).product (x.nextExt e z) (x.raw.graph.feed r.1 z) (r.2 z)

lemma eval_rides : x.raw.eval (x.nextExt e) = ∑ r ∈ x.rides, ∏ z, x.onCell e r z := by
  rw [rides, sum_product]
  refine sum_congr rfl fun w _ => ?_
  have hs := prod_sum_grid (fun z => range (2 ^ (x.batch z).width false none))
    (fun z => (x.batch z).product (x.nextExt e z) (x.raw.graph.feed w z))
  exact hs

def onSite (w) (y : Box g B Y → g.A → ℕ) (b) (a) :=
  (x.sheet b).node a (exts e b) (x.row.cables w b) (fun d => y b d.1)

lemma exchange (ok : x.OK) : x.raw.eval (x.nextExt e) = x.row.contract x.sheet e := by
  rw [eval_rides]
  have he : x.row.contract x.sheet e =
      ∑ p ∈ x.pairs, ∏ b, ∏ a, x.onSite e p.1 p.2 b a := by
    rw [pairs, sum_product]
    refine sum_congr rfl fun w _ => ?_
    have hs := prod_sum_grid (fun b => page (x.fee b).width) (fun b v => ∏ a,
      (x.sheet b).node a (exts e b) (x.row.cables w b) (fun d => v d.1))
    exact hs
  rw [he]
  refine x.reRide.sum (fun r _ => ?_)
  let left (z : Cell g B Y) (c) := ((x.batch z).node c).sign
    (fun i j => x.nextExt e z (c, i, j)) (fun t v => x.sock r t (z, v))
  let right := x.onSite e (x.rideOld r) (x.rideSale r)
  change (∏ z, ∏ c, left z c) = ∏ b, ∏ a, right b a
  have key : (∏ u : Cell g B Y × g.C, left u.1 u.2)
      = ∏ v : Box g B Y × g.S, right v.1 v.2 := by
    refine Fintype.prod_equiv (Equiv.ofBijective x.plan.pullNode (x.valid.bij x.mode)) _ _ ?_
    rintro ⟨z, c⟩
    let b := (x.plan.pullNode (z, c)).1
    let a := (x.plan.pullNode (z, c)).2
    have home : x.host b a = z := x.hosted.place (z, c)
    change left z c = right b a
    change (x.sheet b).node a (fun i j => x.nextExt e z (c, i, j))
      (fun i d => x.sock r d.2 (z, (x.plan.routes b.1).old i d))
      (fun p => x.sock r p.2 (z, (x.plan.routes b.1).supply p.1))
      = (x.sheet b).node a (exts e b) (x.row.cables (x.rideOld r) b)
        (fun p => x.rideSale r b p.1)
    apply (ok b).loc
    · intro i hi hl
      funext j
      change (if (x.net.tile x.row b).layout.active i ∧
        (x.net.tile x.row b).layout.body i = a then e (coord b i) j else 0) = _
      exact ite_eq_left (And.intro hi hl)
    · intro i d hi hl
      have loc : x.oldAt (coord b i) d = (z, (x.plan.routes b.1).old i d) := by
        rw [oldAt, Pattern.oldAt, x.net.box_coord x.valid b i hi]
        change (x.host b ((x.net.tile x.row b).layout.exit i d), _) = _
        rw [hl, home]; rfl
      exact (congrArg (x.sock r d.2) loc.symm).trans (x.rideOld_feed ..).symm
    · intro i t hl
      have loc : x.saleAt b i t = (z, (x.plan.routes b.1).supply i) := by
        rw [saleAt, Pattern.supplyAt, hl, home]; rfl
      exact (congrArg (x.sock r t) loc.symm).trans (x.rideSale_feed ..).symm
  conv at key => rhs; rw [Fintype.prod_prod_type]
  rw [Fintype.prod_prod_type] at key; exact key

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Exchange

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

lemma digits_exist (n : ℕ) (z : ℤ) :
    ∃ f : Fin n → ℤ, (∀ i, |f i| ≤ 1) ∧
      (|z| < 2 ^ n → z = ∑ i, 2 ^ i.val * f i) := by
  induction n generalizing z with
  | zero =>
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp
  | succ n ih =>
    let h := if z < 0 then (z + 1) / 2 else z / 2
    obtain ⟨f, hf, eq⟩ := ih h
    refine ⟨Fin.cons (z - 2 * h) f, ?_, fun hz => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.cons_zero, abs_le]; unfold h; split <;> omega
      | succ i => rw [Fin.cons_succ]; exact hf _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, one_mul,
      Fin.val_succ, pow_succ', mul_assoc, ← mul_sum]
    rw [← eq]
    · ring
    rw [pow_succ, abs_lt] at hz; rw [abs_lt]
    unfold h; split <;> omega

variable {n : ℕ}

def Gate.digit (g : Gate D J) (i : Fin n) : Gate D J where
  w := g.w
  sign e x := (digits_exist _ (g.sign e x)).choose i

def Row.digit (r : Row D B Y J) (i : B × Y → Fin n) : Row D B Y J where
  graph := r.graph
  gate z := (r.gate z).digit (i z)

lemma Row.digit_small (r : Row D B Y J) (i : B × Y → Fin n) : (r.digit i).Small :=
  fun z e x => (digits_exist n ((r.gate z).sign e x)).choose_spec.1 _

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

lemma Row.digits (r : Row D B Y J) (h : ∀ z e x, |(r.gate z).sign e x| < 2 ^ n) (e) :
    r.eval e = ∑ i ∈ grid (fun _ : B × Y => (univ : Finset (Fin n))),
      2 ^ (∑ z, (i z).val) * (r.digit i).eval e := by
  let sign (x) z (d : Fin n) :=
    ((r.gate z).digit d).sign (e z) (r.graph.feed x z)
  calc
    _ = ∑ x ∈ r.input, ∏ z, ∑ d : Fin n, 2 ^ d.val * sign x z d := by
      refine sum_congr rfl fun x _ => prod_congr rfl fun z _ =>
        (digits_exist n _).choose_spec.2 (h z _ _)
    _ = _ := by
      simp_rw [prod_sum_grid, prod_mul_distrib, prod_pow_eq_pow_sum]
      rw [sum_comm]; simp_rw [← mul_sum]; rfl

namespace Exchange

variable (x : Exchange g k D D' B Y J)

lemma next (ok : x.OK) (h : ∀ z, (x.batch z).pile * 2 < n) (e) :
    x.row.contract x.sheet e =
      ∑ i ∈ grid (fun _ : Cell g B Y => (univ : Finset (Fin n))),
        2 ^ (∑ z, (i z).val) * (x.raw.digit i).eval (x.nextExt e) := by
  rw [← x.exchange e ok]
  have hx := x.raw.digits (n := n) (fun z e y =>
    ((x.batch z).gate_bound (fun c => ok (x.plan.pullNode (z, c)).1) e y).trans_lt
      (pow_lt_pow_right₀ (by decide) (by simpa [mul_two] using h z))) (x.nextExt e)
  exact hx

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Exchange

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

structure Auction (g : Shape) (k : ℕ) (D D' B Y J : Type) [AddCommGroup Y]
    (cap : ℕ) where
  row : Packed k D B Y J
  net : Pattern g k D D' B Y
  seller : Seller g k D J cap
  good : row.web.Good
  valid : net.Valid row.graph

variable {g : Shape} {k : ℕ} {D D' B Y J : Type} [AddCommGroup Y] {cap : ℕ}

def risk (N W : ℕ) := W + (N + 1) * (2 * W)

namespace Auction

variable (x : Auction g k D D' B Y J cap)

def panel (b) := x.seller (x.net.tile x.row b)

abbrev Offers (g : Shape) (B Y : Type) (cap : ℕ) := Box g B Y → Key g cap

def accepts (z : Offers g B Y cap) : Prop :=
  ∀ b, (x.panel b).valid (z b)

def exchange (z : Offers g B Y cap) : Exchange g k D D' B Y J :=
  ⟨x.row, x.net, fun b => (x.panel b).sheet (z b), x.good, x.valid⟩

section

variable [Fintype D]

def Backed (N L H T : ℕ) : Prop :=
  ∀ b, (x.panel b).Good N L H T (x.net.tile x.row b)

lemma backed {N L H T : ℕ} (o : Honest N L H T x.seller)
    (small : x.row.Small)
    (mn : ∀ b, N * mass (x.net.tile x.row b).req ≤ cap)
    (mt : ∀ b, T * mass (x.net.tile x.row b).req ≤ cap) :
    x.Backed N L H T :=
  fun b => o _ (x.net.small x.row small b) (mn b) (mt b)

end

variable [Fintype B] [Fintype Y]

def lo (z : Offers g B Y cap) := ∑ b, (z b).lo.val

def hi (z : Offers g B Y cap) := ∑ b, (z b).hi.val

def change (z : Offers g B Y cap) : ℤ := ∑ b, (z b).exponent.val

def Wins (budget : ℕ) (z : Offers g B Y cap) : Prop :=
  x.accepts z ∧ lo z ≤ budget ∧ hi z ≤ budget

variable [Fintype D] {N L H T : ℕ} (hx : x.Backed N L H T)
variable (e : B × Y × Vec k → J → ℕ)

def product (w) (z : Offers g B Y cap) :=
  ∏ b, (x.panel b).cash (exts e b) (x.row.cables w b) (z b)

def cash (z : Offers g B Y cap) :=
  ∑ w : x.row.input, x.product e w.val z

lemma fits (w : x.row.input) (b) :
    (x.net.tile x.row b).Fits (x.row.cables w.val b) := by
  intro i d hi
  rw [Tile.req, ite_eq_left hi]
  exact x.row.feed_ok x.good w.property _ _

include hx

lemma product_total (w : x.row.input) :
    ∑ z, x.product e w.val z =
      ∏ b, ((x.net.tile x.row b).eval (exts e b) (x.row.cables w.val b) : ℚ) := by
  simp_rw [← fun b => (hx b).total (exts e b) _ (x.fits w b)]
  rw [prod_sum_grid]
  have eq : grid (fun _ : Box g B Y => (univ : Finset (Key g cap))) = univ := by
    ext; simp
  rw [eq]; rfl

lemma total : ∑ z, x.cash e z = (x.row.eval e : ℚ) := by
  rw [x.net.tile_eval x.row x.valid, ← sum_attach x.row.input]
  push_cast
  unfold cash
  rw [sum_comm]
  exact sum_congr rfl fun w _ => x.product_total hx e w

lemma balance : BalanceV3 L H (risk N x.row.web.W) lo hi (x.cash e) := by
  refine BalanceV3.sum (m := ∑ b, (N + 1) * mass (x.net.tile x.row b).req)
    (f := fun w : x.row.input => x.product e w.val) (fun w => ?_) ?_
  · exact BalanceV3.pi fun b => (hx b).balance (exts e b) (x.row.cables w.val b)
  · rw [Nat.card_eq_fintype_card, Fintype.card_coe, Row.card_input,
      Nat.clog_pow 2 _ (by decide),
      ← mul_sum, x.net.sum_req x.row x.valid, x.good.sum_load]
    exact le_refl _

omit hx

lemma cash_eq (z) :
    x.cash e z = if x.accepts z
      then 2 ^ change z * (x.row.contract (x.exchange z).sheet e : ℚ)
      else 0 := by
  unfold cash product
  split
  next hz =>
    rw [Row.contract, ← sum_attach x.row.input]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    unfold accepts at hz
    simp only [Panel.cash, hz, ite_true, prod_mul_distrib]
    have pow (s : Finset (Box g B Y)) :
        (2 : ℚ) ^ (∑ b ∈ s, (z b).exponent.val) =
          ∏ b ∈ s, 2 ^ (z b).exponent.val := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert b s hb ih =>
        rw [sum_insert hb, prod_insert hb, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), ih]
    rw [change, pow]
    rfl
  next hz =>
    obtain ⟨b, hb⟩ := not_forall.mp hz
    exact sum_eq_zero fun _ _ => prod_eq_zero (mem_univ b) (ite_eq_right hb)

include hx

variable [Fintype D'] {n : ℕ}

omit [Fintype B] [Fintype Y] [Fintype D'] in
lemma ok (z) (hz : x.accepts z) : (x.exchange z).OK :=
  fun b => (hx b).ok _ (hz b)

lemma rewrite (z) (hz : x.accepts z)
    (digits : ∀ c, ((x.exchange z).batch c).pile * 2 < n) :
    x.cash e z = ∑ i : Cell g B Y → Fin n,
      2 ^ (change z + ↑(∑ c, (i c).val)) *
      (((x.exchange z).raw.digit i).eval ((x.exchange z).nextExt e) : ℚ) := by
  rw [x.cash_eq, ite_eq_left hz]
  have a := (x.exchange z).next (x.ok hx z hz) digits e
  change x.row.contract _ _ = _ at a
  rw [a]
  have eq : grid (fun _ : Cell g B Y => (univ : Finset (Fin n))) = univ := by
    ext; simp
  rw [eq, Int.cast_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, ← mul_assoc,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]

lemma cut (budget goal : ℕ)
    (digits : ∀ z, x.accepts z → ∀ c, ((x.exchange z).batch c).pile * 2 < n)
    (low : goal + risk N x.row.web.W ≤ L * (budget + 1))
    (high : goal + L * risk N x.row.web.W ≤ H * (budget + 1)) :
    NearV3 goal (x.row.eval e : ℚ) (∑ z, if x.Wins budget z then
      ∑ i : Cell g B Y → Fin n,
        2 ^ (change z + ↑(∑ c, (i c).val)) *
        (((x.exchange z).raw.digit i).eval ((x.exchange z).nextExt e) : ℚ)
      else 0) := by
  rw [← x.total hx]
  have h := (x.balance hx e).cut budget low high
  refine Eq.mp (congrArg (NearV3 goal _) (sum_congr rfl ?_)) h
  intro z _
  by_cases hz : x.accepts z
  · rw [x.rewrite hx e z hz (digits z hz)]
    simp only [Wins, hz, true_and]
  · simp [Wins, hz, x.cash_eq]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Auction

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered induction interfaces from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/
Pack, Line, Block, Buses, Walsh, Greedy, Deck, Discrepancy, Score, Format.
Changes include explicit sum transformations, bit encodings and size estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (bits ofBits ofBits_lt bits_ofBits ofBits_bits)

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable {B D X Y J : Type} [AddCommGroup X] [AddCommGroup Y]
  (σ : Y ≃+ X)

def sendPos : B × Y ≃ B × X := (Equiv.refl _).prodCongr σ.toEquiv

def Frame.pack (f : Frame D B X) : Frame D B Y where
  dart b p := (sendPos σ).symm (f.dart b p)

lemma Frame.send_pack (f : Frame D B X) (p z) :
    sendPos σ ((f.pack σ).send p z) = f.send p (sendPos σ z) := by
  simp [send, pack, sendPos]

def Fabric.pack (f : Fabric D B X) : Fabric D B Y :=
  ⟨f.graph.pack σ, fun z => f.w (sendPos σ z)⟩

namespace Fabric

variable (f : Fabric D B X)

lemma good_pack (h : f.Good) : (f.pack σ).Good :=
  ⟨fun p z => (sendPos σ).injective (by
    dsimp only [pack]
    rw [Frame.send_pack, Frame.send_pack, h.1]),
    fun z p => by dsimp only [pack]; rw [Frame.send_pack]; exact h.2 _ _⟩

lemma vol_pack [Fintype D] (z p) : (f.pack σ).vol z p = f.vol (sendPos σ z) p := by
  cases p <;> rfl

variable [Fintype X] [Fintype Y]

lemma total_pack : (f.pack σ).total = f.total := by
  funext b p
  exact Equiv.sum_comp σ.toEquiv (fun x => f.w (b, x) p)

variable [Fintype D]

lemma rate_pack : (f.pack σ).rate = f.rate := by
  funext b p
  cases p <;> simp [rate, mean, total_pack, Fintype.card_congr σ.toEquiv]

variable [Fintype B]

lemma W_pack : (f.pack σ).W = f.W :=
  Equiv.sum_comp (sendPos σ) (fun z => ∑ d, f.w z (d, false))

lemma energy_pack : (f.pack σ).energy = f.energy :=
  Equiv.sum_comp (sendPos σ) (fun z => (f.load z : ℝ) ^ 2)

lemma n_pack : (f.pack σ).n = f.n := by
  unfold n live; rw [total_pack, Fintype.card_congr σ.toEquiv]

lemma potential_pack (w) : (f.pack σ).potential w = f.potential w := by
  simp [potential, V, n_pack, energy_pack, W_pack]

end Fabric

namespace Row

variable (r : Row D B X J)

def pack : Row D B Y J := ⟨r.graph.pack σ, r.gate ∘ sendPos σ⟩

lemma web_pack : (r.pack σ).web = r.web.pack σ := rfl

lemma eval_pack [Fintype X] [Fintype Y] [Fintype B] [Fintype D] (e) :
    (r.pack σ).eval (e ∘ sendPos σ) = r.eval e := by
  let ψ (x : Cable D B X → ℕ) (p : Cable D B Y) := x (sendPos σ p.1, p.2)
  have re : Reindex r.input (r.pack σ).input ψ := {
    maps _ h := mem_page.mpr fun p => mem_page.mp h (sendPos σ p.1, p.2)
    inj x _ y _ h := by
      funext ⟨z, d⟩
      obtain ⟨z, rfl⟩ := (sendPos σ).surjective z
      exact congrFun h (z, d)
    card := by rw [card_input, card_input, web_pack, Fabric.W_pack]
  }
  symm; apply re.sum
  intro x _
  symm
  refine Fintype.prod_equiv (sendPos σ) _ _ fun z => ?_
  dsimp only [pack, Function.comp_apply]
  congr 1
  funext ⟨d, t⟩
  cases t
  · rfl
  · simp [Frame.feed, ψ, Frame.send_pack]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Row

end

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable {g : Shape} {D D' B J A : Type} {k n h l : ℕ}

abbrev Line (A : Type) (l : ℕ) := Option (A × Vec l)

abbrev Lines (A B J : Type) (n l : ℕ) := B → Vec n → J → Line A l

namespace Lines

variable (s : Lines A B J n l)

def spot (z : (B × Lane n l) × J) : Option (A × Vec l) :=
  (s z.1.1 z.1.2.1 z.2).map fun p => (p.1, p.2 + z.1.2.2)

def Thin : Prop :=
  ∀ z z' p, s.spot z = some p → s.spot z' = some p → z = z'

lemma Thin.base {s : Lines A B J n l} (h : s.Thin) {b b' x x' j j' a t t'}
    (h₁ : s b x j = some (a, t)) (h₂ : s b' x' j' = some (a, t')) :
    (b, x, j) = (b', x', j') :=
  congrArg (fun p => (p.1.1, p.1.2.1, p.2)) (h ((b, x, -t), j) ((b', x', -t'), j') (a, 0)
    (by simp [spot, h₁]) (by simp [spot, h₂]))

def ext (e : A → Vec l → ℕ) (z : B × Lane n l) (j : J) : ℕ :=
  (s.spot (z, j)).elim 0 fun p => e p.1 p.2

end Lines

namespace Pattern

open scoped Classical

variable (p : Pattern g k D D' B (Lane h l)) (m : Bool) (σ : Mix n h k l)
  (s : Lines A B J n l)

def nextSpot (z : Cell g B (Lane h l)) (j : More g k J) : Line A l :=
  let t := (p.plan m).pullNode (z, j.1)
  let a := p.layout t.1.1
  if a.active j.2.1 ∧ a.body j.2.1 = t.2 then
    s.spot (sendPos σ.get (coord t.1 j.2.1), j.2.2)
  else none

def nextLines : Lines A (CellBase g B) (More g k J) h l :=
  fun b x => p.nextSpot m σ s (b, x, 0)

lemma spot_next (u) : (p.nextLines m σ s).spot u = p.nextSpot m σ s u.1 u.2 := by
  rcases u with ⟨⟨b, x, y⟩, j⟩
  have stripe (w : Lane h l) (i : Vec k) :
      σ.get (w + (x, y), i) = σ.get (w + (x, 0), i) + (0, y) := by
    rw [← σ.stripe y, ← map_add]; simp [add_assoc]
  simp only [Lines.spot, nextLines, nextSpot, Plan.pullNode, sendPos, coord,
    Equiv.prodCongr_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv]
  split
  · simp [stripe, Option.map_map, Function.comp_def, add_assoc]
  · rfl

lemma advance_nextLines (e) : p.advance m (s.ext e ∘ sendPos σ.get) =
    (p.nextLines m σ s).ext e := by
  funext z j
  simp only [advance, Function.comp_apply, Lines.ext, spot_next, nextSpot]
  split <;> rfl

lemma thin_nextLines {f} (v : p.Valid f) (hs : s.Thin) :
    (p.nextLines m σ s).Thin := by
  rintro ⟨z, c, i, j⟩ ⟨z', c', i', j'⟩ a h h'
  simp only [spot_next, nextSpot] at h h'
  split at h <;> [rename_i hc; contradiction]
  split at h' <;> [rename_i hc'; contradiction]
  have e := hs _ _ _ h h'
  rw [Prod.mk.injEq, Equiv.apply_eq_iff_eq] at e
  obtain ⟨eq, rfl⟩ := e
  have : i = i' := congrArg (·.2.2) eq
  subst i'
  have b := congrArg p.box eq
  rw [p.box_coord v _ _ hc.1, p.box_coord v _ _ hc'.1] at b
  have r : (z, c) = (z', c') := (v.bij m).1 (Prod.ext b (by rw [← hc.2, ← hc'.2, b]))
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj r
  rfl

end Pattern

lemma Plan.base_inj {Y : Type} [AddCommGroup Y] (p : Plan g k D D' B Y)
    (inj : Function.Injective p.pullNode) :
    Function.Injective (fun z : CellBase g B × g.C =>
      ((p.pull z.1 z.2).1, (p.pull z.1 z.2).2.2)) := by
  let loc (z : CellBase g B × g.C) := ((z.1, -(p.pull z.1 z.2).2.1), z.2)
  intro a b e
  have h : loc a = loc b := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    apply inj
    simp [Plan.pullNode, loc, e1, e2]
  exact congrArg (fun z => (z.1.1, z.2)) h

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable (c : Scale)

def hi := 20 * c.dp

def block := (shield 2000) * c.dp

def lo := c.dH - hi c - block c

abbrev Stripe := Vec (lo c)

abbrev Block := Vec (block c)

abbrev First := Lane (hi c) (lo c)

def L := 2 ^ block c

lemma card_vector (n) : Nat.card (Vec n) = 2 ^ n := by
  rw [Nat.card_eq_fintype_card, card_vec]

private lemma split_size : hi c + lo c + block c = c.dH := by
  unfold lo hi block
  rw [shield_eq]
  have := c.levels.j
  have := c.dH_eq
  omega

namespace Seed

def split : c.Lane ≃+ First c × Block c :=
  let e : Fin c.dH ≃ (Fin (hi c) ⊕ Fin (lo c)) ⊕ Fin (block c) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_sum]; exact (split_size c).symm)
  { toEquiv := (Equiv.arrowCongr e (Equiv.refl _)).trans
      ((Equiv.sumArrowEquivProdArrow ..).trans
        ((Equiv.sumArrowEquivProdArrow ..).prodCongr (Equiv.refl _)))
    map_add' := fun _ _ => rfl }

def slice : Vec (hi c) ≃ c.Slice := Fintype.equivOfCardEq (by
  rw [card_vec, Fintype.card_fin, c.H_eq, c.q_pow, Scale.expDiv]
  · congr 1
    unfold Scale.qLog hi
    have h := split_size c
    unfold hi at h
    omega
  · unfold Scale.qLog; omega)

def grid : Stripe c × Block c ≃ Fin c.q := Fintype.equivOfCardEq (by
  rw [Fintype.card_prod, card_vec, card_vec, Fintype.card_fin, c.q_pow, ← pow_add]
  congr 1
  unfold Scale.qLog
  have h := split_size c
  unfold hi at h
  omega)

def unlane : c.Unlane :=
  (split c).toEquiv.trans ((Equiv.prodAssoc ..).trans ((slice c).prodCongr (grid c)))

def basic : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin]; simp [Block, L])

def blockEquiv : (Block c → Bool) ≃ Fin (2 ^ L c) :=
  (basic c).trans (Equiv.swap ((basic c) (fun _ => false)) ⟨0, by positivity⟩)

lemma zero : ((blockEquiv c) (fun _ => false)).val = 0 := by simp [blockEquiv]

def bit (x : ℕ) : Block c → Bool :=
  if h : x < 2 ^ L c then (blockEquiv c).symm ⟨x, h⟩ else fun _ => false

lemma bit_ok {x} (hx : x < 2 ^ L c) : (blockEquiv c (bit c x)).val = x := by simp [bit, hx]

lemma bit_put (v) : bit c (blockEquiv c v).val = v := by simp [bit]

lemma bit_zero : bit c 0 = fun _ => false := (zero c ▸ bit_put c _)

end Seed

def air {c : Scale} (x : c.Exterior) (a : c.Outer) (s : Stripe c) : ℕ :=
  (Seed.blockEquiv c (fun b => x a (Seed.grid c (s, b)))).val

namespace Seed

variable {c : Scale} (g : c.Prepared)

open scoped Classical
open Scale (Dir)

def lines : Lines c.Outer (Fin g.n) Unit (hi c) (lo c) :=
  fun v h _ => Function.extend g.pin (fun a => some (a, 0)) (fun _ => none) (v, slice c h)

lemma thin : (lines g).Thin := by
  have identify {z a t} (e : (lines g).spot z = some (a, t)) :
      z = (((g.pin a).1, (slice c).symm (g.pin a).2, t), ()) := by
    rcases z with ⟨⟨v, h, s⟩, _⟩
    dsimp only [Lines.spot, lines, Function.extend] at e
    split at e
    next h' =>
      simp only [Option.map_some, zero_add, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      simp [h'.choose_spec]
    next => contradiction
  rintro z z' ⟨a, t⟩ e e'
  exact (identify e).trans (identify e').symm

lemma input (x) (z : Fin g.n × First c) (b) :
    bit c ((lines g).ext (air x) z ()) b =
      g.input (unlane c) x z.1 ((split c).symm (z.2, b)) := by
  simp only [Lines.ext, Lines.spot, lines, Scale.Prepared.input, unlane,
    Equiv.trans_apply, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
    AddEquiv.apply_symm_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply, Prod.map]
  unfold Function.extend
  split
  · simp [air, bit_put]
  · exact congrFun (bit_zero c) b

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Seed

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Circuit

scoped instance : Bus (ZMod 2) := inferInstanceAs (Bus (Fin 2))

scoped instance : Finite (Bus.Pin (ZMod 2)) := inferInstanceAs (Finite (Bus.Pin (Fin 2)))

lemma width_bit : width (ZMod 2) = 1 := by
  change width (Fin 2) = 1
  rw [width_fin]; decide

variable (a : Alphabet)

instance : Bus a.ty := .equiv (Finite.equivFin a.ty)

instance : Finite (Bus.Pin a.ty) := inferInstanceAs (Finite (Bus.Pin (Fin (Nat.card a.ty))))

lemma width_alpha : width a.ty = Nat.clog 2 (Nat.card a.ty) := by
  exact width_fin _

variable (g : Shape) (k : ℕ) (D D' B X H : Type)
  [Finite D] [Finite D'] [Bus D'] [Finite (Bus.Pin D')]
  [Finite B] [Bus B] [Finite (Bus.Pin B)]
  [Finite X] [Bus X] [Finite (Bus.Pin X)]
  [Bus H] [Finite (Bus.Pin H)]


def frameTuple (D : Type) (B : Type) (X : Type) : Frame D B X ≃ (B → Port D → B × X) where
  toFun s := (s.dart)
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
instance : Bus (Frame D B X) := Bus.equiv (frameTuple D B X)

set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Frame D B X)) :=
  inferInstanceAs (Finite (Bus.Pin ((B → Port D → B × X))))

def layoutTuple (g : Shape) (k : ℕ) (D : Type) : Layout g k D ≃ (Vec k → Bool) × (Vec k → g.S) × (Vec k → Port D → g.S) where
  toFun s := (s.active, s.body, s.exit)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
instance : Bus (Layout g k D) := Bus.equiv (layoutTuple g k D)

set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Layout g k D)) :=
  inferInstanceAs (Finite (Bus.Pin ((Vec k → Bool) × (Vec k → g.S) × (Vec k → Port D → g.S))))

def routesTuple (g : Shape) (k : ℕ) (D : Type) (D' : Type) : Routes g k D D' ≃ (Vec k → Port D → Trace g D') × (g.A → Trace g D') where
  toFun s := (s.old, s.supply)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
instance : Bus (Routes g k D D') := Bus.equiv (routesTuple g k D D')

set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Routes g k D D')) :=
  inferInstanceAs (Finite (Bus.Pin ((Vec k → Port D → Trace g D') × (g.A → Trace g D'))))

def localTuple (g : Shape) (k : ℕ) (D : Type) (D' : Type) (H : Type) : Local g k D D' H ≃ (g.R → Layout g k D) × (Vec k → g.R) × (Bool → g.L → Port D' → H × g.L) × (Bool → g.L → g.C → H × g.R × g.S) × (Bool → g.R → Routes g k D D') where
  toFun s := (s.layout, s.owner, s.dart, s.pull, s.routes)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
instance : Bus (Local g k D D' H) := Bus.equiv (localTuple g k D D' H)

set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Local g k D D' H)) :=
  inferInstanceAs (Finite (Bus.Pin ((g.R → Layout g k D) × (Vec k → g.R) × (Bool → g.L → Port D' → H × g.L) × (Bool → g.L → g.C → H × g.R × g.S) × (Bool → g.R → Routes g k D D'))))

def planTuple (g : Shape) (k : ℕ) (D : Type) (D' : Type) (B : Type) (X : Type) : Plan g k D D' B X ≃ (Frame D' (CellBase g B) X) × (CellBase g B → g.C → BoxBase g B × X × g.S) × (BoxBase g B → Routes g k D D') where
  toFun s := (s.graph, s.pull, s.routes)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
instance : Bus (Plan g k D D' B X) := Bus.equiv (planTuple g k D D' B X)

set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Plan g k D D' B X)) :=
  inferInstanceAs (Finite (Bus.Pin ((Frame D' (CellBase g B) X) × (CellBase g B → g.C → BoxBase g B × X × g.S) × (BoxBase g B → Routes g k D D'))))

def patternTuple (g : Shape) (k : ℕ) (D : Type) (D' : Type) (B : Type) (X : Type) : Pattern g k D D' B X ≃ (BoxBase g B → Layout g k D) × (B → Vec k → g.R) × (Bool → Plan g k D D' B X) where
  toFun s := (s.layout, s.owner, s.plan)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

set_option synthInstance.maxSize 2048 in
instance : Bus (Pattern g k D D' B X) := Bus.equiv (patternTuple g k D D' B X)

set_option synthInstance.maxSize 2048 in
instance : Finite (Bus.Pin (Pattern g k D D' B X)) :=
  inferInstanceAs (Finite (Bus.Pin ((BoxBase g B → Layout g k D) × (B → Vec k → g.R) × (Bool → Plan g k D D' B X))))

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Circuit

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Walsh

variable {k l : ℕ}

def flipB (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

lemma flip_add (a b : ZMod 2) : flipB (a + b) = flipB a * flipB b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [flipB, CharTwo.add_self_eq_zero]

def dot (x y : Vec k) : ZMod 2 := ∑ i, x i * y i

def ch (x y : Lane k l) : ℝ := flipB (dot x.1 y.1 + dot x.2 y.2)

lemma ch_symm (x y : Lane k l) : ch x y = ch y x := by simp [ch, dot, mul_comm]

@[simp] lemma ch_zero (x : Lane k l) : ch x 0 = 1 := by simp [ch, dot, flipB]

lemma ch_add (x y z : Lane k l) : ch x (y + z) = ch x y * ch x z := by
  simp only [ch, ← flip_add, Prod.fst_add, Prod.snd_add, dot, Pi.add_apply, mul_add,
    sum_add_distrib]; rw [add_add_add_comm]

lemma ch_le (x y : Lane k l) : ch x y ≤ 1 := by unfold ch flipB; split <;> norm_num

lemma dot_e (x : Vec k) (i : Fin k) : dot x (Vec.e i) = x i := by
  simp [dot, Vec.e]

lemma ch_ext (x : Lane k l) (h : ∀ y, ch x y = 1) : x = 0 := by
  ext i
  · specialize h (Vec.e i, 0)
    norm_num [ch, dot_e, show dot x.2 0 = 0 by simp [dot], flipB] at h
    exact h
  · specialize h (0, Vec.e i)
    norm_num [ch, dot_e, show dot x.1 0 = 0 by simp [dot], flipB] at h
    exact h

lemma ch_vanish {x : Lane k l} (hx : x ≠ 0) : ∑ y, ch x y = 0 := by
  by_contra h
  apply hx
  apply ch_ext
  intro z
  have r := Equiv.sum_comp (Equiv.addLeft z) (ch x)
  simp only [Equiv.coe_addLeft, ch_add, ← mul_sum] at r
  exact (mul_left_eq_self₀.mp r).resolve_right h

def cf (f : Lane k l → ℝ) (x : Lane k l) : ℝ := ∑ y, ch x y * f y

lemma delta (x y : Lane k l) :
    ∑ w, ch w x * ch w y = if x = y then (Fintype.card (Lane k l) : ℝ) else 0 := by
  split
  · subst y; simp [← ch_add, lane_sq]
  next h =>
    simp_rw [← ch_add, fun w ↦ ch_symm w (x + y)]
    exact ch_vanish (fun e => h (add_right_cancel (e.trans (lane_sq y).symm)))

variable (f : Lane k l → ℝ)

lemma inversion (x : Lane k l) : ∑ w, ch w x * cf f w =
    (Fintype.card (Lane k l) : ℝ) * f x := by
  simp only [cf, mul_sum]
  rw [sum_comm]
  simp_rw [← mul_assoc, ← sum_mul, delta]
  simp

lemma corr (a : Lane k l) :
    (Fintype.card (Lane k l) : ℝ) * ∑ x, f x * f (a + x) =
      ∑ w, ch w a * cf f w ^ 2 := calc
  _ = ∑ x, ∑ w, ch w a * cf f w * (ch w x * f x) := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_left_comm, ← inversion, mul_sum]; exact sum_congr rfl fun _ _ => by rw [ch_add]; ring
  _ = _ := by rw [sum_comm]; simp [← mul_sum, cf, sq, mul_assoc]

lemma energy : ∑ w, cf f w ^ 2 =
    (Fintype.card (Lane k l) : ℝ) * ∑ x, f x ^ 2 := by simpa [sq] using (corr f 0).symm

lemma cf_zero : cf f 0 = ∑ x, f x := by
  simp [cf, ch_symm 0]

lemma ch_positive {G : Type} [AddCommGroup G] (s : Finset G)
    (hs : ∀ y ∈ s, ∀ x, (x ∈ s ↔ x + y ∈ s))
    (c : G → ℝ) (hc : ∀ x y, c (x + y) = c x * c y) :
    0 ≤ ∑ x ∈ s, c x := by
  by_cases h : ∑ x ∈ s, c x = 0
  · exact h.ge
  refine sum_nonneg fun y hy => ?_
  have e : (∑ x ∈ s, c x) * c y = ∑ x ∈ s, c x := by
    rw [sum_mul]
    exact sum_equiv (Equiv.addRight y) (hs y hy) (fun x _ => (hc x y).symm)
  rw [(mul_left_cancel₀ h (e.trans (mul_one _).symm))]
  norm_num

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Walsh

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Mix

open Walsh

variable {n h k l : ℕ}

def loss (m : Mix n h k l) (u : ℕ) (w : Lane n l) : ℝ :=
  ∑ i ∈ packet u 0, ch w (m.get (0, i))

def total (m : Mix n h k l) (w : Lane n l) : ℝ := ∑ u ∈ range (k + 1), m.loss u w

variable (m : Mix n h k l)

lemma loss_nn (u) (w) : 0 ≤ m.loss u w :=
  ch_positive _ (by intro y hy x; simp [top_add, mem_packet.mp hy]) _ (by
    intro x y
    rw [← ch_add, ← map_add]; simp)

lemma total_nn (w) : 0 ≤ m.total w := sum_nonneg fun u _ => m.loss_nn u w

lemma loss_le {u} (hu : u ≤ k) (w) : m.loss u w ≤ 2 ^ k := calc
  _ ≤ ∑ _ ∈ packet u (0 : Vec k), (1 : ℝ) := sum_le_sum fun _ _ => ch_le ..
  _ = 2 ^ u := by simp [card_zero_packet hu]
  _ ≤ _ := pow_le_pow_right₀ (by norm_num) hu

lemma total_le (w) : m.total w ≤ (k + 1 : ℝ) * 2 ^ k := by
  apply (sum_le_sum (fun _ h => m.loss_le (Nat.lt_succ_iff.mp (mem_range.mp h)) w)).trans
  simp

private abbrev L (h l k : ℕ) := Lane h l × Vec k

variable (i : Fin k)

private def shear (a x : L h l k) : L h l k :=
  if x.2 i = 0 then x else x + a

private lemma sqL (x : L h l k) : x + x = 0 := Prod.ext (lane_sq _) (vec_sq _)

private def shearE (a : L h l k) (ha : a.2 i = 0) : L h l k ≃+ L h l k where
  toFun := shear i a
  invFun := shear i a
  left_inv x := by
    by_cases h : x.2 i = 0 <;> simp [shear, h, ha, add_assoc, sqL]
  right_inv x := by
    by_cases h : x.2 i = 0 <;> simp [shear, h, ha, add_assoc, sqL]
  map_add' x y := by
    rcases bit_cases (x.2 i) with h | h <;> rcases bit_cases (y.2 i) with g | g <;>
      simp [shear, h, g, CharTwo.add_self_eq_zero, add_assoc, add_left_comm a y, add_comm a y, sqL]

private lemma modify (b : L h l k) (hb : b.2 i = 1) :
    ∃ m' : Mix n h k l, (∀ u ≤ i.val, m'.loss u = m.loss u) ∧
      ∀ w, m'.loss (i.val + 1) w = m.loss i.val w * (1 + ch w (m.get b)) := by
  let e : L h l k := (0, Vec.e i)
  let a := e + b
  have ea : a.2 i = 0 := by simp [a, e, Vec.e, hb, CharTwo.add_self_eq_zero]
  let m' : Mix n h k l := {
    get := (shearE i a ea).trans m.get
    stripe := by intro s; simp [shearE, shear, m.stripe]
  }
  have basis : m'.get e = m.get b := by
    have h : e.2 i ≠ 0 := by simp [e, Vec.e]
    change m.get (shear i a e) = _
    simp [shear, h, a, ← add_assoc, sqL]
  have same (u) (h : u ≤ i.val) : m'.loss u = m.loss u := by
    funext w
    exact sum_congr rfl fun x hx => by
      change ch w (m.get (shear i a (0, x))) = _
      have : x i = 0 := by simpa [top, h] using congrFun (mem_packet.mp hx) i
      simp [shear, this]
  refine ⟨m', same, fun w => ?_⟩
  rw [← same _ le_rfl]
  unfold loss; rw [sum_packet_succ, mul_add, mul_one, sum_mul]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [← basis, ← ch_add, ← map_add]
    simp [e]

private lemma half {w : Lane n l} (hw : w ≠ 0) :
    ∑ b : L h l k with b.2 i ≠ 0, ch w (m.get b) ≤ 0 := by
  have eq : ∑ b, ch w (m.get b) = 0 :=
    (Equiv.sum_comp m.get.toEquiv (ch w)).trans (ch_vanish hw)
  have hp : 0 ≤ ∑ b : L h l k with b.2 i = 0, ch w (m.get b) :=
    ch_positive _ (by intro b hb x; simp [(mem_filter.mp hb).2]) _ (by simp [ch_add])
  exact (le_add_of_nonneg_left hp).trans ((sum_filter_add_sum_filter_not _ _ _).trans eq).le

open scoped Classical in

def freqs (n l : ℕ) : Finset (Lane n l) := univ.erase 0

variable (p : Lane n l → ℝ) (hp : ∀ w, 0 ≤ p w)
include hp

private lemma step :
    ∃ m' : Mix n h k l, (∀ u ≤ i.val, m'.loss u = m.loss u) ∧
      ∑ w ∈ freqs n l, p w * m'.loss (i.val + 1) w ≤ ∑ w ∈ freqs n l, p w * m.loss i.val w := by
  let s : Finset (L h l k) := {b : L h l k | b.2 i ≠ 0}
  have : ∃ b : L h l k, b.2 i ≠ 0 ∧
      (∑ w ∈ freqs n l, p w * m.loss i.val w * ch w (m.get b)) ≤ 0 := by
    by_contra! h
    apply not_lt_of_ge (a := ∑ b ∈ s, ∑ w ∈ freqs n l, p w * m.loss i.val w * ch w (m.get b))
      _ (sum_pos (fun b hb => h b (mem_filter.mp hb).2) ⟨(0, Vec.e i), by simp [s, Vec.e]⟩)
    rw [sum_comm]
    exact sum_nonpos fun w hw => by
      rw [← mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hp _) (m.loss_nn ..))
        (m.half i (mem_erase.mp hw).1)
  obtain ⟨b, hb, g⟩ := this
  obtain ⟨m', old, now⟩ := m.modify i b ((bit_cases _).resolve_left hb)
  exact ⟨m', old, by simp_rw [now, mul_add, mul_one, ← mul_assoc, sum_add_distrib]; linarith⟩

theorem greedy (eq : n = h + k) : ∃ m : Mix n h k l,
    ∑ w ∈ freqs n l, p w * m.total w ≤ (∑ w ∈ freqs n l, p w) * (k + 1) := by
  have aux (r) (hr : r ≤ k) : ∃ m : Mix n h k l, ∀ u ≤ r,
      ∑ w ∈ freqs n l, p w * m.loss u w ≤ ∑ w ∈ freqs n l, p w := by
    induction r with
    | zero =>
      obtain ⟨m⟩ := nonempty (l := l) eq
      refine ⟨m, fun u hu => ?_⟩
      have zero (w) : ch w (m.get (0, 0)) = 1 := by change ch w (m.get 0) = _; simp
      simp [Nat.eq_zero_of_le_zero hu, loss, zero]
    | succ r ih =>
      obtain ⟨m, hm⟩ := ih (by omega)
      obtain ⟨m', old, new⟩ := m.step ⟨r, hr⟩ p hp
      exact ⟨m', fun u hu => by
        rcases hu.eq_or_lt with rfl | h
        · exact new.trans (hm r le_rfl)
        · rw [old u (Nat.le_of_lt_succ h)]; exact hm u (by omega)⟩
  obtain ⟨m, hm⟩ := aux k le_rfl
  use m
  simp only [total, mul_sum]
  rw [sum_comm]
  apply (sum_le_sum fun u h => hm u (Nat.le_of_lt_succ (mem_range.mp h))).trans
  simp [mul_comm]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Mix

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open Real

namespace Mix

variable {n h k l : ℕ}

def rounds (n k l : ℕ) : ℕ := (n + l + 1) * 2 ^ k

instance : NeZero (rounds n k l) := ⟨by unfold rounds; positivity⟩

private def rate (k : ℕ) : ℝ := (2 * (k + 1) * 2 ^ k)⁻¹

private lemma step_exp (m : Mix n h k l) (w) :
    exp (rate k * m.total w) ≤ 1 + 2 * rate k * m.total w := by
  have lo := mul_nonneg (show 0 ≤ rate k by unfold rate; positivity) (m.total_nn w)
  have hi : rate k * m.total w ≤ 1 / 2 := by
    rw [rate, inv_mul_le_iff₀ (by positivity)]
    apply (m.total_le w).trans; exact le_of_eq (by ring)
  apply (exp_bound_div_one_sub_of_interval lo (by linarith)).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith only [mul_nonneg lo (sub_nonneg.mpr hi)]

private lemma short (he : n = h + k) (N : ℕ) :
    ∃ d : Fin N → Mix n h k l,
      ∑ w ∈ freqs n l, exp (rate k * ∑ i, (d i).total w)
        ≤ exp ((n + l : ℝ) + N * (2 * rate k * (k + 1))) := by
  induction N with
  | zero =>
    use Fin.elim0
    have card : ((freqs n l).card : ℝ) ≤ 2 ^ (n + l) := by
      exact_mod_cast (card_le_univ (freqs n l)).trans (le_of_eq (by simp [Lane, pow_add]))
    suffices ((freqs n l).card : ℝ) ≤ exp ((n : ℝ) + l) by simpa
    apply card.trans
    rw [← Nat.cast_add, ← mul_one ((n + l : ℕ) : ℝ), exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
  | succ N ih =>
    obtain ⟨d, hd⟩ := ih
    let p := fun w => exp (rate k * ∑ i, (d i).total w)
    obtain ⟨m, hm⟩ := greedy p (fun _ => (exp_pos _).le) he
    have hr : 0 ≤ 2 * rate k := by unfold rate; positivity
    use Fin.cons m d
    calc
      _ ≤ ∑ w ∈ freqs n l, (2 * rate k * (p w * m.total w) + p w) := by
        refine sum_le_sum fun w _ => ?_
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, exp_add]
        exact (mul_le_mul_of_nonneg_right (step_exp m w) (show 0 ≤ p w from (exp_pos _).le)).trans
          (le_of_eq (by ring))
      _ ≤ (∑ w ∈ freqs n l, p w) * (2 * rate k * (k + 1) + 1) := by
        rw [sum_add_distrib, ← mul_sum]
        linear_combination (2 * rate k) * hm
      _ ≤ _ := by
        rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, exp_add (_ + ↑N * _)]
        exact mul_le_mul hd (add_one_le_exp _) (by positivity) (exp_pos _).le

theorem short_deck (he : n = h + k) :
    ∃ d : Fin (rounds n k l) → Mix n h k l, ∀ w ≠ 0,
      ∑ i, (d i).total w ≤ rounds n k l * (4 * (k + 1 : ℝ)) := by
  obtain ⟨d, hd⟩ := short (l := l) he (rounds n k l)
  refine ⟨d, fun w hw => ?_⟩
  have h := exp_le_exp.mp ((single_le_sum (fun _ _ => (exp_pos _).le) (show w ∈ freqs n l by
    simp [freqs, hw])).trans hd)
  apply le_of_mul_le_mul_left _ (show 0 < rate k by unfold rate; positivity)
  apply h.trans
  unfold rate rounds
  push_cast; field_simp; linarith

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Mix

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Mix

open Walsh

variable {n h k l : ℕ}

variable (m : Mix n h k l)

def mass (f : Lane n l → ℝ) (y : Lane h l) (u : ℕ) (r : Vec k) : ℝ :=
  ∑ i ∈ packet u r, f (m.get (y, i))

def dispersion (f : Lane n l → ℝ) : ℝ :=
  ∑ u ∈ range (k + 1), ∑ y, ∑ r ∈ heads k u, m.mass f y u r ^ 2

def center (f : Lane n l → ℝ) : Lane n l → ℝ := fun x =>
  f x - (∑ z, f z) / Fintype.card (Lane n l)

def variance (f : Lane n l → ℝ) : ℝ := m.dispersion (center f)

variable (f : Lane n l → ℝ)

lemma mass_corr (y : Lane h l) (u : ℕ) :
    ∑ r ∈ heads k u, m.mass f y u r ^ 2 =
      ∑ i, ∑ j ∈ packet u 0,
        f (m.get (y, i)) * f (m.get (0, j) + m.get (y, i)) := by
  rw [← sum_packets u]
  refine sum_congr rfl fun r _ => ?_
  rw [mass, sq, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [← mem_packet.mp hi, sum_packet_translate i, mul_sum]
  simp [← map_add]

lemma dispersion_eq :
    (Fintype.card (Lane n l) : ℝ) * m.dispersion f = ∑ w, m.total w * cf f w ^ 2 := by
  simp only [total, sum_mul, dispersion]
  rw [sum_comm (f := fun w u => m.loss u w * cf f w ^ 2), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have reindex :=
    Equiv.sum_comp m.get.toEquiv (fun z => ∑ j ∈ packet u 0, f z * f (m.get (0, j) + z))
  rw [Fintype.sum_prod_type] at reindex
  simp_rw [mass_corr]
  refine (congrArg (_ * ·) reindex).trans ?_
  rw [sum_comm, mul_sum]
  simp_rw [corr]
  rw [sum_comm]; simp [loss, sum_mul]

lemma center_zero : cf (center f) 0 = 0 := by
  rw [cf_zero]
  simp [center, sum_sub_distrib]
  field_simp; simp

lemma center_energy : ∑ z, center f z ^ 2 ≤ ∑ z, f z ^ 2 := by
  let a := (∑ z, f z) / Fintype.card (Lane n l)
  have hz := center_zero f; rw [cf_zero] at hz
  calc
    _ = ∑ z, (center f z ^ 2 + 2 * a * center f z) := by
      rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero]
    _ ≤ _ := sum_le_sum fun z _ => by
      change (f z - a) ^ 2 + 2 * a * (f z - a) ≤ _
      nlinarith only [sq_nonneg a]

def deck (he : n = h + k) (l : ℕ) : Fin (rounds n k l) → Mix n h k l :=
  (short_deck he).choose

lemma avg_variance (he : n = h + k) :
    ∑ i, (deck he l i).variance f ≤ rounds n k l * (4 * (k + 1 : ℝ)) * ∑ z, f z ^ 2 := by
  let b : ℝ := rounds n k l * (4 * (k + 1 : ℝ))
  have hb : 0 ≤ b := by unfold b; positivity
  apply le_of_mul_le_mul_left _
    (show 0 < (Fintype.card (Lane n l) : ℝ) by exact_mod_cast Fintype.card_pos)
  rw [mul_sum]; simp_rw [variance, dispersion_eq]; rw [sum_comm]
  calc
    _ ≤ ∑ w, b * cf (center f) w ^ 2 := by
      refine sum_le_sum fun w _ => ?_
      rw [← sum_mul]
      by_cases hw : w = 0
      · simp [hw, center_zero]
      · exact mul_le_mul_of_nonneg_right ((short_deck he).choose_spec w hw) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum, energy, mul_left_comm]
      gcongr ?_ * (?_ * ?_)
      exact center_energy f

theorem best_variance {A : Type} [Fintype A] (he : n = h + k) (fs : A → Lane n l → ℝ)
    (hm : ∀ i, ∑ a, m.variance (fs a) ≤ ∑ a, (deck he l i).variance (fs a)) :
    ∑ a, m.variance (fs a) ≤ (4 * (k + 1 : ℝ)) * ∑ a, ∑ z, fs a z ^ 2 := by
  apply le_of_mul_le_mul_left _ (show 0 < (rounds n k l : ℝ) by exact_mod_cast (NeZero.pos _))
  calc
    _ = ∑ _ : Fin (rounds n k l), ∑ a, m.variance (fs a) := by simp
    _ ≤ _ := by
      apply (sum_le_sum fun i _ => hm i).trans
      rw [sum_comm, ← mul_assoc, mul_sum]
      exact sum_le_sum fun _ _ => avg_variance _ he

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Mix

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

variable {D B : Type} {n h k l : ℕ}

def sample (w : Port D → ℕ) [Fintype D] : Option (Port D) → ℕ
  | none => ∑ p, w p
  | some p => w p

lemma sample_le [Fintype D] (w : Port D → ℕ) (p) :
    sample w p ≤ ∑ q, w q := by
  cases p
  · exact le_rfl
  · exact single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ _)

variable [Fintype D]

def score (w : Vec k → Port D → ℕ) : ℕ :=
  ∑ p, ∑ u ∈ range (k + 1), ∑ r ∈ heads k u, (∑ i ∈ packet u r, sample (w i) p) ^ 2

lemma score_bound (w : Vec k → Port D → ℕ) (c : ℕ) (hw : ∀ i, (∑ p, w i p) ≤ c) :
    score w ≤ Fintype.card (Option (Port D)) * ((k + 1) * (2 ^ k * (2 ^ k * c) ^ 2)) := by
  have bound {I : Type} (s : Finset I) (m b : ℕ) (f : I → ℕ) (hc : #s ≤ m)
      (h : ∀ i, f i ≤ b) : ∑ i ∈ s, f i ≤ m * b := calc
    _ ≤ ∑ _ ∈ s, b := sum_le_sum fun i _ => h i
    _ ≤ _ := by rw [sum_const, smul_eq_mul]; gcongr
  have card (s : Finset (Vec k)) : #s ≤ 2 ^ k := card_vec ▸ card_le_univ s
  refine bound _ _ _ _ (by simp) fun p => bound _ _ _ _ (by simp) fun u =>
    bound _ _ _ _ (card _) fun r => ?_
  gcongr
  exact bound _ _ _ _ (card _) fun i => (sample_le ..).trans (hw i)

namespace Mix

open Walsh

variable (m m' : Mix n h k l)

lemma diff (f : Lane n l → ℝ) :
    m.dispersion f - m'.dispersion f = m.variance f - m'.variance f := by
  have pos : 0 < (Fintype.card (Lane n l) : ℝ) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ pos.ne'
  simp_rw [variance, mul_sub, dispersion_eq, ← sum_sub_distrib]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w = 0
  · subst w; simp [total, loss, ch_symm 0]
  · have eq : cf (center f) w = cf f w := by
      simp only [cf, center, mul_sub, sum_sub_distrib, ← sum_mul, ch_vanish hw, zero_mul, sub_zero]
    rw [eq]

end Mix

namespace Fabric

variable (f : Fabric D B (Lane n l)) (m : Mix n h k l)

def bank (b : B) : ℕ := ∑ y, score fun i => f.w (b, m.get (y, i))

def streams (s : B × Option (Port D)) (x : Lane n l) : ℝ := f.vol (s.1, x) s.2

lemma sample_eq (z p) : sample (f.w z) p = f.vol z p := by cases p <;> rfl

variable [Fintype B]

lemma sum_bank : ((∑ b, f.bank m b : ℕ) : ℝ) = ∑ a, m.dispersion (f.streams a) := by
  rw [Fintype.sum_prod_type]
  simp only [bank, score, sample_eq]; push_cast
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_comm

lemma loss_pack : (f.pack m.get).loss = ∑ a, m.variance (f.streams a) := by
  rw [Fintype.sum_prod_type]
  simp only [loss, err, rate_pack, vol_pack, f.rate_eq, Nat.cast_sum]
  rfl

lemma stream_energy : ∑ a, ∑ x, f.streams a x ^ 2 ≤ 2 * f.energy := by
  rw [Fintype.sum_prod_type, energy, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [Fintype.sum_option, two_mul]
  apply add_le_add le_rfl
  simp only [streams, vol, sq]
  nth_rewrite 1 [load]; rw [Nat.cast_sum, sum_mul]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (by exact_mod_cast f.load_one ..) (by positivity)

theorem mixed_pack (he : n = h + k) (best : ∀ i, (∑ b, f.bank m b) ≤
    ∑ b, f.bank (Mix.deck he l i) b) : (f.pack m.get).Mixed := by
  rw [Mixed, loss_pack, energy_pack]
  refine (m.best_variance he f.streams ?_).trans ?_
  · intro i
    rw [← sub_nonpos]
    simp only [← sum_sub_distrib, ← Mix.diff]
    rw [sum_sub_distrib, ← sum_bank, ← sum_bank, sub_nonpos]
    exact_mod_cast best i
  · linear_combination (4 * (k + 1 : ℝ)) * f.stream_energy

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Fabric

end

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit

structure Format (c : Scale) where
  n : ℕ
  high : n ≤ hi c
  progress : ℕ
  started : progress ≥ 1
  early : progress ≤ c.p
  B : Type
  [fin : Fintype B]
  [bus : Bus B]
  [pins : Finite (Bus.Pin B)]
  bases : Nat.card B ≤ progress * c.graphSize
  bus_size : width B ≤ progress * c.h ^ 2
  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  J : Alphabet
  slots : Nat.card J.ty ≤ progress

instance {c : Scale} (f : Format c) : Fintype f.B := f.fin
instance {c : Scale} (f : Format c) : Bus f.B := f.bus
instance {c : Scale} (f : Format c) : Finite (Bus.Pin f.B) := f.pins

namespace Format

variable {c : Scale} (f : Format c)

def loadCap := f.progress * c.p ^ (shield 2001)

def codeBits := f.progress * c.p ^ 20

abbrev X := Lane f.n (lo c)

abbrev Graph := Frame f.D f.B f.X

abbrev Lines := PressStarEucl.Lines c.Outer f.B f.J f.n (lo c)

abbrev Row := PressStarEucl.Row f.D f.B f.X f.J

end Format

variable {c : Scale}

structure Turn (f : Format c) where
  τ : ℕ
  ample : τ ≥ (shield 1000000)
  small : τ ≤ c.M
  room : τ ^ (shield 100) * f.progress ≤ c.p
  g : Shape
  sites : Nat.card g.S.ty ≤ τ
  edges : Nat.card g.A.ty ≤ τ
  copies : Nat.card g.R.ty ≤ τ
  hosts : Nat.card g.L.ty ≤ τ
  seats : Nat.card g.C.ty ≤ τ
  labels : Nat.card g.T.ty ≤ τ

  D : Alphabet
  dirs : Nat.card D.ty ≤ c.M
  k : ℕ
  pack : 2 ^ k ≤ τ

  h : ℕ
  eqn : f.n = h + k
  stencil : Stencil g k f.D D
  paths : Nat.card stencil.H.ty ≤ τ
  length (i) : (stencil.path i).length ≤ τ


namespace Turn

variable {f : Format c} (t : Turn f)

lemma high : t.h ≤ f.n := by have := t.eqn; omega

lemma k_le : t.k ≤ t.τ := Nat.lt_two_pow_self.le.trans t.pack

abbrev Y := Lane t.h (lo c)

abbrev Z := t.Y × Vec t.k

abbrev Packed := Row f.D f.B t.Z f.J

abbrev Boxes := BoxBase t.g f.B

abbrev Cells := CellBase t.g f.B

abbrev Box := t.Boxes × t.Y

abbrev Cell := t.Cells × t.Y

abbrev Slots := More t.g t.k f.J

abbrev Pat := Pattern t.g t.k f.D t.D f.B t.Y

abbrev Index := Fin (Mix.rounds f.n t.k (lo c))

def mix (i : t.Index) := Mix.deck t.eqn (lo c) i

lemma ample_nat : 1000000 ≤ t.τ := by
  simpa only [shield_eq] using t.ample

private lemma more_square : t.τ ^ 2 ≤ t.τ ^ shield 100 := by
  rw [shield_eq]
  exact Nat.pow_le_pow_right (by have := t.ample_nat; omega) (by decide)

private lemma more_add : 1 + t.τ ≤ t.τ ^ shield 100 := by
  refine le_trans ?_ t.more_square
  rw [sq]
  have := t.ample_nat
  exact le_trans (show 1 + t.τ ≤ 2 * t.τ by omega) (Nat.mul_le_mul_right _ (by omega))

def next : Format c where
  n := t.h
  high := t.high.trans f.high
  progress := t.τ ^ (shield 100) * f.progress
  started := Nat.mul_pos
    (pow_pos (by have := t.ample_nat; omega) _) f.started
  early := t.room
  B := t.Cells
  bases := by
    rw [Nat.card_prod]
    exact (Nat.mul_le_mul f.bases (t.hosts.trans ((Nat.le_add_left t.τ 1).trans t.more_add))).trans
      (le_of_eq (by ac_rfl))
  bus_size := by
    change width (f.B × t.g.L.ty) ≤ _
    rw [width_prod, Circuit.width_alpha, mul_assoc]
    have z : 0 < f.progress * c.h ^ 2 := Nat.mul_pos f.started (pow_pos c.h_pos _)
    have y : Nat.clog 2 (Nat.card t.g.L.ty) ≤ t.τ :=
      (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans t.hosts
    refine le_trans (Nat.add_le_add f.bus_size y) ?_
    refine le_trans ?_ (Nat.mul_le_mul_right _ t.more_add)
    rw [add_mul, one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ z) _
  D := t.D
  dirs := t.dirs
  J := alphabet t.Slots
  slots := by
    change Nat.card (t.g.C.ty × Vec t.k × f.J.ty) ≤ _
    rw [Nat.card_prod, Nat.card_prod, card_vector]
    apply (Nat.mul_le_mul t.seats (Nat.mul_le_mul t.pack f.slots)).trans
    rw [← mul_assoc, ← sq]
    exact Nat.mul_le_mul_right _ t.more_square

lemma progress_next : t.next.progress = t.τ ^ (shield 100) * f.progress := rfl

end Turn

namespace Circuit


lemma width_vec (n) : width (Vec n) = n := by
  unfold Vec; rw [width_fun, Nat.card_fin, width_bit, mul_one]

end Circuit

def toll (c : Scale) (grade : ℕ) := c.E / c.H * 2 ^ (grade * c.dp)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/Maps.lean.
Replaced automated estimates with explicit sorting bounds and XOR gates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (batch sortCost)
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
open scoped Circuit

def tabulate {A B I : Type} [Bus A] (c : Scale) (f : A → B) (x : I → A)
    (_small : 2 * width A ≤ c.h) : I → B := fun i => f (x i)

namespace Circuit

lemma tabulate_gates {A B I : Type}
    [Bus A] [Bus B] [Finite (Bus.Pin A)] [Finite (Bus.Pin B)] [Finite I]
    (c : Scale) (f : A → B) (small) :
    Gates (fun x : I → A => tabulate c f x small)
      (2 ^ shield 1000 * sortCost (2 ^ (c.h / 2) + Nat.card I) (c.h + width B)) := by
  let := Bus.finite A
  have h : width A ≤ c.h / 2 := by omega
  have ha : Nat.card A + Nat.card I ≤ 2 ^ (c.h / 2) + Nat.card I :=
    Nat.add_le_add_right ((Bus.card A).trans (Nat.pow_le_pow_right (by decide) h)) _
  have hb : width A ≤ c.h := by omega
  have hs := (((Cost.const (.own (I → A)) f).pair (Cost.own (I → A))).map
    Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire)
  refine hs.le ?_
  simp only [zero_add, sortCost, shield_eq]
  have hc := Nat.clog_mono_right 2 ha
  have hd : (2 : ℕ) ^ 80 ≤ 2 ^ 1000 := Scale.expLe (by decide)
  gcongr

lemma add_bit :
    Gates (fun p : ZMod 2 × ZMod 2 => p.1 + p.2) 4096 := by
  let x := Cost.own (ZMod 2 × ZMod 2)
  let i : Bus.Pin (ZMod 2) := (0 : Fin 1)
  have y := (x.fst.send_wire.eval i).xorBool (x.snd.send_wire.eval i)
  refine (Cost.le (k := 1) ?_ (by decide))
  refine y.makes.restrict ?_
  rintro _ ⟨j, rfl⟩
  refine ⟨(), ?_⟩
  have h : j = i := @Subsingleton.elim (Fin 1) _ j i
  subst j
  funext p
  symm
  change (Bus.send (p.1 + p.2) i) = xor (Bus.send p.1 i) (Bus.send p.2 i)
  revert p
  dsimp only [i]
  decide

lemma add_vec {n : ℕ} :
    Gates (fun p : Vec n × Vec n => p.1 + p.2) (8192 * n) := by
  have x := Cost.own (Vec n × Vec n)
  refine Cost.le (Cost.piConst (k := 4096) ?_) ?_
  · intro i
    exact ((x.fst.eval i).pair (x.snd.eval i)).map add_bit
  · rw [Nat.card_fin]; omega

lemma add_lane {n l : ℕ} :
    Gates (fun p : Lane n l × Lane n l => p.1 + p.2) (65536 * (n + l)) := by
  have x := Cost.own (Lane n l × Lane n l)
  have a := (x.fst.fst.pair x.snd.fst).map add_vec
  have b := (x.fst.snd.pair x.snd.snd).map add_vec
  exact (a.pair b).le (by omega)

lemma add_full {n l k : ℕ} :
    Gates (fun p : (Lane n l × Vec k) × (Lane n l × Vec k) => p.1 + p.2)
      (2 ^ 20 * (n + l + k)) := by
  have x := Cost.own ((Lane n l × Vec k) × (Lane n l × Vec k))
  have a := (x.fst.fst.pair x.snd.fst).map add_lane
  have b := (x.fst.snd.pair x.snd.snd).map add_vec
  exact (a.pair b).le (by omega)

lemma option_map {A B : Type} (f : A → B) (x : Option A) :
    x.map f = if h : x.isSome then some (f (x.get h)) else none := by
  cases x <;> rfl

end Circuit
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end
