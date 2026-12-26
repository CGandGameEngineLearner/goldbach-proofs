import Mathlib
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P01LaneNetPatternTechnique
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P03WalshPageTilePackScore

/-!
`Press` Wave 2: `Cell`, `Exchange`, `Routes`, `Transfer`.
Verbatim port of `OAI/NumberTheory/HeckeWeil/Flats/Press/{Cell,Exchange,Routes,Transfer}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

open Finset
open scoped Classical BigOperators

/-! ## 1. Cell (`Press/Cell.lean`) -/

section CellSec

variable {g : Shape} {k : ℕ} {D D' J : Type}

/-- All box data at one node. -/
structure Node (g : Shape) (k : ℕ) (D D' J : Type) where
  tile : Tile g k D J
  sheet : Sheet g k D J
  route : Routes g k D D'
  site : g.S

namespace Node

variable (n : Node g k D D' J)

/-- Integral node evaluator with queries relocated to bundle labels. -/
def sign (e : PackExt k J) (feed : Bool → Trace g D' → ℕ) : ℤ :=
  n.sheet.node n.site e
    (fun i p => feed p.2 (n.route.old i p))
    (fun p => feed p.2 (n.route.supply p.1))

variable [Fintype D]

/-- Pile of all pin widths in box. -/
def pile : ℕ := mass n.tile.req + 2 * ∑ a, n.sheet.fee.width a

/-- Sum width-weighted charges `f` on pins here on side `t` (`false`: outgoing). -/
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

/-- Widths here on one side, by label. -/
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

/-- Data for a cell. -/
structure Batch (g : Shape) (k : ℕ) (D D' J : Type) where
  node : g.C → Node g k D D' J

/-- New socket names. -/
abbrev More (g : Shape) (k : ℕ) (J : Type) := g.C.ty × Vec k × J

namespace Batch

variable [Fintype D] (b : Batch g k D D' J)

/-- Total pin widths at cell by side and label. -/
def table (t : Bool) (r : Trace g D') := ∑ c, (b.node c).table t r

/-- Widths after bundling by direction (`none`: internal bundle). -/
def width (t : Bool) (d : Option D') := ∑ tag, b.table t (d, tag)

/-- Unpack bundle data to pin data according to width schedule by tag. -/
def unpack (ins : Port D' → ℕ) (loop : ℕ) (t : Bool) (r : Trace g D') :=
  read (fun tag => b.table t (r.1, tag))
    (r.1.elim loop (fun d => ins (d, t))) r.2

/-- Product of pulled node values. -/
def product (e : More g k J → ℕ) (ins : Port D' → ℕ) (loop : ℕ) :=
  ∏ c, (b.node c).sign (fun i j => e (c, i, j)) (b.unpack ins loop)

/-- New gate: takes new socket data and incident bundles; multiply node signs and sum over
internal bundle. -/
def gate : Gate D' (More g k J) where
  w p := b.width p.2 p.1
  sign e ins := ∑ loop ∈ range (2 ^ b.width false none), b.product e ins loop

/-- Piles from pulled boxes with multiplicity. -/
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

/-- Magnitude bound, using pile to account both for product of node bounds and number of
internal bundle assignments. -/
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

end Batch

end CellSec

/-! ## 2. Exchange (`Press/Exchange.lean`) -/

section ExchangeSec

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

/-- Row with pattern and proposed sheets; conditions here don't speak about node values. -/
structure Exchange (g : Shape) (k : ℕ) (D D' B Y J : Type) [AddCommGroup Y] where
  row : Packed k D B Y J
  net : Pattern g k D D' B Y
  sheet : Box g B Y → Sheet g k D J
  good : row.web.Good
  valid : net.Valid row.graph

namespace Exchange

variable [AddCommGroup Y] (x : Exchange g k D D' B Y J)

/-- Transaction fee per box. -/
def fee (b) := (x.sheet b).fee

variable [Fintype D] [Fintype B] [Fintype Y]

/-- Cheaper mode. -/
def mode := x.net.best x.row.web x.fee

/-- Chosen plan. -/
def plan := x.net.plan x.mode

/-- Data for a node. -/
def node (b : Box g B Y) (a : g.S) : Node g k D D' J :=
  ⟨x.net.tile x.row b, x.sheet b, x.plan.routes b.1, a⟩

/-- Pull data to cell. -/
def batch (z : Cell g B Y) : Batch g k D D' J :=
  ⟨fun c => let t := x.plan.pullNode (z, c); x.node t.1 t.2⟩

/-- Resulting row (not yet restoring ternary entries). -/
def raw : Row D' (CellBase g B) Y (More g k J) where
  graph := x.plan.graph
  gate z := (x.batch z).gate

/-- Node placement. -/
def host := (x.valid.hosted x.mode).choose

lemma hosted : x.net.Hosted x.mode x.host x.row.graph := (x.valid.hosted x.mode).choose_spec

/-- Routing address for old pins. -/
def oldAt := x.net.oldAt x.mode x.host

/-- Routing address for supply pins. -/
def saleAt := x.net.supplyAt x.mode x.host

/-- Global width schedule. -/
def table (t : Bool) (v : At g D' B Y) := (x.batch v.1).table t v.2

lemma bill_box (t : Bool) (f : At g D' B Y → ℕ) (b : Box g B Y) :
    (∑ a, (x.node b a).bill t (fun r => f (x.host b a, r))) =
      (∑ i, ∑ d, (x.net.tile x.row b).req i (d, t) * f (x.oldAt (coord b i) (d, t))) +
      ∑ a, (x.fee b).width a * f (x.saleAt b a t) := by
  dsimp only [node, Node.bill]
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    by_cases h : (x.net.layout b.1).active i
    · rw [oldAt, Pattern.oldAt, x.net.box_coord x.valid _ _ h]; rfl
    · simp [Pattern.tile, Tile.req, h]
  · rw [sum_comm]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]; rfl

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
  dsimp only [Node.bill, node, Routes.kept]
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    simp [f]
    rfl
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite_eq_of_mem _ _ _ (mem_univ _)]
    simp [f]
    rfl

lemma outcome : x.net.Outcome x.row.web x.fee x.raw.web where
  load z := ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans (x.batch z).width_bound
  W m := by
    rw [W_eq, mode, Pattern.best]
    cases m <;> by_cases h : x.net.kept x.row.web x.fee true < x.net.kept x.row.web x.fee false <;>
      simp [h] <;> omega

end Exchange

end ExchangeSec

/-! ## 3. Routes (`Press/Routes.lean`) -/

section RoutesSec

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}
variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

namespace Exchange

variable (x : Exchange g k D D' B Y J)

/-- All assignments to internal bundles. -/
def loops := page fun z => (x.batch z).width false none

/-- Bundle data (emitted × internal). -/
abbrev Ride (g : Shape) (D' B Y : Type) :=
  (Cable D' (CellBase g B) Y → ℕ) × (Cell g B Y → ℕ)

/-- New cable assignments plus internal bundle assignments. -/
def rides : Finset (Ride g D' B Y) := x.raw.input ×ˢ x.loops

/-- Unpacked value at an address; consistent along shift by `table_move`. -/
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

/-- Decode old cables. -/
def rideOld (r : Ride g D' B Y) (i : Cable D B (Y × Vec k)) :=
  x.sock r false (x.oldAt i.1 (i.2, false))

/-- Decode supplies. -/
def rideSale (r : Ride g D' B Y) (b : Box g B Y) (a) :=
  x.sock r false (x.saleAt b a false)

/-- Old cable assignments plus supply assignments. -/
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

end Exchange

end RoutesSec

/-! ## 4. Transfer (`Press/Transfer.lean`) -/

section TransferSec

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

/-- Transport exterior coordinates to their new padded slots. -/
def Pattern.advance [AddCommGroup Y] (p : Pattern g k D D' B Y) (m : Bool)
    (e : B × Y × Vec k → J → ℕ) (z : Cell g B Y) (a : More g k J) : ℕ :=
  let t := (p.plan m).pullNode (z, a.1)
  let l := p.layout t.1.1
  if l.active a.2.1 ∧ l.body a.2.1 = t.2 then e (coord t.1 a.2.1) a.2.2 else 0

variable [Fintype D] [Fintype B] [Fintype Y] [Fintype D'] [AddCommGroup Y]

namespace Exchange

variable (x : Exchange g k D D' B Y J)

/-- Node bounds and locality in every box. -/
def OK : Prop := ∀ b, Sheet.OK (x.net.tile x.row b) (x.sheet b)

variable (e : B × Y × Vec k → J → ℕ)

/-- Socket data after assembly. -/
def nextExt := x.net.advance x.mode e

/-- Cell value with bundle assignments. -/
def onCell (r : Ride g D' B Y) (z : Cell g B Y) :=
  (x.batch z).product (x.nextExt e z) (x.raw.graph.feed r.1 z) (r.2 z)

lemma eval_rides : x.raw.eval (x.nextExt e) = ∑ r ∈ x.rides, ∏ z, x.onCell e r z := by
  rw [rides, sum_product]
  refine sum_congr rfl fun w _ => ?_
  have hs := prod_sum_grid (fun z => range (2 ^ (x.batch z).width false none))
    (fun z => (x.batch z).product (x.nextExt e z) (x.raw.graph.feed w z))
  exact hs

/-- Node value with old cable and supply assignments. -/
def onSite (w) (y : Box g B Y → g.A → ℕ) (b) (a) :=
  (x.sheet b).node a (exts e b) (x.row.cables w b) (fun d => y b d.1)

/-- Assembly identity: raw new row evaluates to contraction with sheets. -/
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

end Exchange

end TransferSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
