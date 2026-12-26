import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.SignedAdd

/-
Block assembly, Tickets (commands).
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/Tickets.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Issuing new public tickets

One bundle (dealt column of grids) per destination block.
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open scoped Classical

open RadixWire

lemma blockScale {c : Scale} {n k a : ℕ} (hn : n ≤ c.T) (hk : k ≤ c.T ^ a) :
    n * k ≤ c.T ^ (a + 1) := by
  rw [pow_succ, mul_comm n]
  exact Nat.mul_le_mul hk hn

lemma Level.bits_top {c : Scale} (l : Level c) : l.bits ≤ c.T ^ 101 := by
  rw [l.bits_pow, c.T_eq, ← pow_mul]
  apply expLe
  unfold Level.bitsLog
  obtain ⟨ak, am, a0, ar, ad, aS, ap, aj, aH, at', ah⟩ := c.levels
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := l.bands
  omega

lemma Level.admin_min {c : Scale} (l : Level c) : c.T ^ 1000 ≤ l.admin := by
  rw [Level.admin, shield_eq]
  exact Nat.le_mul_of_pos_right _ l.G_pos

lemma Level.knob_top {c : Scale} (l : Level c) : l.knob ≤ c.T ^ 102 :=
  blockScale l.t_le l.bits_top

lemma Level.knob_min {c : Scale} (l : Level c) : c.T ^ 100 ≤ l.knob :=
  l.bits_big.trans (Nat.le_mul_of_pos_left _ l.t_pos)

lemma Stage.rows_le {c : Scale} (s : Stage c) : Nat.card (Row c) ≤ c.T := by
  rw [Row, Nat.card_fin]
  have h : s.grids ≤ c.T := by simpa only [Stage.Grid, Nat.card_fin] using s.grid_le
  exact (Nat.le_mul_of_pos_right _ s.dst.count_pos).trans h

namespace Compile
-- large instance terms with the new key bank

variable {c : Scale} (s : Stage c) (r : Rep s.src)

def clock : Row c × s.Pos × s.src.Time ≃ s.dst.Time :=
  Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Nat.card_prod, Nat.card_prod, Row, Level.Time, Level.Time, Nat.card_fin, Nat.card_fin,
      Nat.card_fin, s.card_pos, s.merger, mul_assoc])

set_option synthInstance.maxSize 1024 in
/-- The new key contains the cell scores and keys to run each grid
in the bundle. -/
abbrev key : Bank :=
  letI : Ready s.CellScore := readyScore _ _
  letI : Ready s.Descriptor := RadixWire.instReadyPi
  { α := Row c → s.Descriptor × (s.Pos → r.key.α) }

lemma size_key : width (key s r).α ≤ s.dst.knob := by
  change width (Row c → (s.Pos → s.CellScore) × (s.Pos → r.key.α)) ≤ s.dst.knob
  rw [width_fun, width_prod, width_fun, width_fun, ← mul_add,
    Row, Nat.card_fin, s.card_pos, Level.knob, s.merger, ← mul_assoc, mul_assoc _ s.src.t]
  apply Nat.mul_le_mul_left
  have h₁ := tallT c
  have h₂ : c.T ≤ c.T ^ 100 := by simpa using Tpow c (by decide : 1 ≤ 100)
  have h₃ := h₂.trans s.src.knob_min
  have h₄ := s.width_cell
  have h₅ := r.size_key
  rw [s.bits_up, mul_left_comm s.src.t]
  unfold Level.knob at h₃ h₅
  omega

/-- Command for destination block b -/
def command (p : Ticket s.src r.key) (a : s.Report) (b : s.dst.Block) :
    Command s.dst (key s r) :=
  let row : Row c → s.Descriptor × (s.Pos → Command s.src r.key) :=
    let plan : s.Grid → _ := fun j => (a j, fun h => p.cmd (s.cell (j, h)))
    fun i => plan (s.deal a b i)
  {
    knob := fun i => ((row i).1, fun h => ((row i).2 h).knob)
    read := fun tick =>
      let q := (clock s).symm tick
      ((row q.1).2 q.2.1).read q.2.2
  }

abbrev Origin := Ticket s.src r.key × s.Report
abbrev Bundle := s.Descriptor × (s.Pos → Command s.src r.key)

def plan (q : Origin s r) (j : s.Grid) : Bundle s r :=
  (q.2 j, fun h => q.1.cmd (s.cell (j, h)))

def rows (q : Origin s r) (b : s.dst.Block) (i : Row c) : Bundle s r :=
  plan s r q (s.deal q.2 b i)

lemma width_bundle : width (Bundle s r) ≤ c.T ^ 106 := by
  change width ((s.Pos → s.CellScore) × (s.Pos → Command s.src r.key)) ≤ c.T ^ 106
  rw [width_prod, width_fun, width_fun]
  have ht : width c.Tick ≤ c.T := by
    change width (Fin c.T) ≤ c.T
    rw [width_fin]
    exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have u : width (Command s.src r.key) ≤ c.T ^ 103 := by
    change width (r.key.α × (s.src.Time → c.Tick)) ≤ _
    rw [width_prod, width_fun, Level.Time, Nat.card_fin]
    have ha : s.src.t * width c.Tick ≤ c.T ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul s.src.t_le ht
    exact Tsum c (r.size_key.trans s.src.knob_top) ha (by decide) (by decide)
  have w : width s.CellScore ≤ c.T ^ 1 := by
    rw [pow_one]
    have := tallT c
    exact s.width_cell.trans (by omega)
  exact Tsum c (blockScale s.pos_le w) (blockScale s.pos_le u) (by decide) (by decide)

lemma plan_cost (j : s.Grid) :
    Cost (.own (Origin s r)) (fun q => plan s r q j) 0 := by
  have h : Cost (.own (Origin s r)) (fun q => ticketEquiv s.src r.key q.1) 0 :=
    (Cost.own _).fst
  exact ((Cost.own (Origin s r)).snd.eval j).pair
    (Cost.piZero (fun x => h.snd.snd.eval (s.cell (j,x))))

set_option maxHeartbeats 1600000 in
lemma rows_cost (b : s.dst.Block) :
    Cost (.own (Origin s r)) (fun q => rows s r q b) (c.T ^ 109) := by
  have v : Cost (.own (Origin s r)) (fun q => rows s r q b)
      (Nat.card (Row c) * c.T ^ 108) := by
    apply Cost.piConst
    intro i
    have h := (((Cost.own (Origin s r)).snd.map s.rank_gates).eval (finProdFinEquiv (i,b)))
    have eq (j : s.Grid) : Cost (.own (Origin s r)) (fun q => s.deal q.2 b i = j)
        (0 + c.T ^ 32 + 0 + 2 * width s.Grid) :=
      (h.pair (Cost.const _ j)).map (Gates.eq_pin (α := s.Grid))
    refine (chooseIndex (σ := Origin s r) (I := s.Grid) (α := Bundle s r)
      (finProdFinEquiv (i,b)) (fun q => s.deal q.2 b i)
      (plan s r) eq (plan_cost s r)).le (blockScale (a := 107) s.grid_le ?_)
    have g : width s.Grid ≤ c.T := by
      change width (Fin s.grids) ≤ c.T
      rw [width_fin]
      have e : Nat.clog 2 s.grids ≤ c.h := by
        simpa only [Stage.Grid, Nat.card_fin] using s.grid_log
      exact e.trans (T_ge_h c)
    have t₁ := Tpow c (by decide : 32 ≤ 106)
    have t₂ : c.T ≤ c.T ^ 106 := by simpa using Tpow c (by decide : 1 ≤ 106)
    have t₃ := Tdouble c (by decide : 106 < 107)
    have := width_bundle s r
    omega
  exact v.le (blockScale s.rows_le le_rfl)

set_option maxHeartbeats 1600000 in
lemma command_gates :
    Gates (fun q : Ticket s.src r.key × s.Report => command s r q.1 q.2)
      (c.T ^ shield 200) := by
  rw [shield_eq]
  let Z := Origin s r
  have all : Cost (.own Z) (rows s r) (Nat.card s.dst.Block * c.T ^ 109) :=
    Cost.piConst (rows_cost s r)
  refine (all.bind (l := 0) ?_).le ?_
  · let D := (Deck.own Z).add (rows s r)
    have a : Cost D (rows s r) 0 := Cost.last _ _
    have cell (b : s.dst.Block) (i : Row c) (x : s.Pos) :
        Cost D (fun q => commandEquiv s.src r.key ((rows s r q b i).2 x)) 0 :=
      ((a.eval b).eval i).snd.eval x
    apply Cost.piZero
    intro b
    have out : Cost D (fun q => commandEquiv s.dst (key s r) (command s r q.1 q.2 b)) 0 := by
      exact (Cost.piZero (fun i => ((a.eval b).eval i).fst.pair
        (Cost.piZero (fun x => (cell b i x).fst)))).pair
        (Cost.piZero (fun t => ((cell b ((clock s).symm t).1 ((clock s).symm t).2.1).snd.eval
          ((clock s).symm t).2.2)))
    exact out
  · rw [Level.Block, Nat.card_fin, add_zero]
    exact (blockScale s.dst.count_upper le_rfl).trans (Tpow c (by decide))

end Compile

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
