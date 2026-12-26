import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.Budget

/-
Prove the cell specification by transporting catalysts, summing scores and connecting the component circuits.
Adapted from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2
under Apache-2.0, OAI/NumberTheory/HeckeWeil/Flats/Speed/Assemble/CellProof.lean.
-/

noncomputable section

open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Scale
open scoped Classical

/-!
# Substitute boxes in a cell
-/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble

open RadixWire

namespace Substitute

variable {c : Scale} (s : Stage c)

/-! Split catalyst inputs -/

def portIndex :
    s.Slot × Fin (s.layout.capacity s.focus) ≃ Fin s.Q × s.Mark :=
  Fintype.equivOfCardEq (by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    conv_lhs => rw [Nat.card_prod, Nat.card_fin, s.catalyst_length]
    conv_rhs => rw [Nat.card_prod, Nat.card_fin, mark_card])

def pins (z : s.Ports) (i : s.Slot) : Catalyst s.layout s.focus :=
  fun t b =>
    let u := portIndex s (i, b)
    z t u.1 u.2

lemma pins_return (z : s.Ports) :
    ∏ i, returnRailV3 (pins s z i) = returnRailV3 z := by
  unfold returnRailV3
  by_cases e : ∀ j, z (false, j) = z (true, j)
  · rw [ite_eq_left e]
    apply Finset.prod_eq_one
    intro i _
    apply ite_eq_left
    intro j
    ext
    simp only [pins, e]
  · rw [ite_eq_right e]
    by_contra h
    apply e
    intro j
    funext q m
    obtain ⟨⟨i, b⟩, hb⟩ := (portIndex s).surjective (q, m)
    have hi := Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
    split at hi
    next g => simpa [pins, hb] using congrFun (g j) b
    exact (hi rfl).elim

abbrev Scores := s.Slot → BoxScore s.focus

variable {s} {r : Rep s.src} (m : Mid s r) (b : Box s.layout s.focus)

/-- Mid sign with box inputs, for cell input and a mid guess. -/
def split (x : s.CellInput r) (u : m.bank.α) :
    SignType × (s.Slot → BoxInput s.layout s.focus) :=
  let z := m.run (x.1, u)
  (z.1, fun i => (z.2 i, pins s x.2 i))

/-- At fixed local scores -/
def raw (a : Scores s) (x : s.CellInput r) : ℚ :=
  ∑ u, (split m x u).1 * ∏ i, b.coeff (a i) ((split m x u).2 i)

/-- Group box-score tuples by aggregate (the cell score) -/
def coeff (k : s.CellScore) (x : s.CellInput r) : ℚ :=
  ∑ a, if aggregate a = k then raw m b a x else 0

lemma contract (x : s.CellInput r) :
    Contract c s.cellMass id (fun k => coeff m b k x)
      (r.block x.1 * returnRailV3 x.2) := by
  have h (u : m.bank.α) (i : s.Slot) :
      Contract c (boxGuess s.focus) id
        (fun k => b.coeff k ((split m x u).2 i))
        (((m.run (x.1, u)).2 i).eval * returnRailV3 (pins s x.2 i)) :=
    ⟨b.total _, b.balance _⟩
  have p := Contract.sum (mass' := s.cellMass)
    (fun u => (Contract.pi (h u)).sign ((m.run (x.1, u)).1)) (by
      have := (logBank m.bank.α).trans m.small
      have := s.box_guesses
      unfold Stage.cellMass
      omega)
  simp only [Finset.prod_mul_distrib, pins_return, ← mul_assoc, ← Finset.sum_mul,
    m.spec] at p
  exact p.push

/-! Guess-and-check -/

abbrev Guess := Scores s × m.bank.α × (s.Slot → b.bank.α)

lemma small : width (Guess m b) ≤ s.cellMass := by
  unfold Guess Scores Stage.cellMass
  rw [width_prod, width_prod, width_fun, width_fun]
  have := m.small
  have := (Nat.mul_le_mul_left (Nat.card s.Slot) b.small).trans s.box_guesses
  have := s.score_space
  have := s.src.mass_min
  omega

/-- Given guessed box scores: generate box inputs and concatenate finishes;
mask sign if aggregate is wrong. -/
def run (p : s.CellScore × s.CellInput r × (Guess m b)) :
    Finish s.focus.b s.focus.w s.Wire :=
  let z := split m p.2.1 p.2.2.2.1
  let a := p.2.2.1
  combine (if aggregate a = p.1 then z.1 else 0)
    (fun i => b.run (a i, z.2 i, p.2.2.2.2 i))

lemma gates : Gates (run m b) s.cellCost := by
  let X := s.CellScore × s.CellInput r × Guess m b
  let z := fun q : X => m.run (q.2.1.1, q.2.2.2.1)
  let D := Deck.own X
  let x := Cost.own X
  have hz : Cost D z (2 ^ 20 * s.src.cost) :=
    ((x.snd.fst.fst.pair x.snd.snd.snd.fst).map m.gates).le (by omega)
  let y := Cost.last D z
  let e := x.weaken z
  have agg : Cost (D.add z) (fun q => aggregate q.2.2.1) s.agCost :=
    (e.snd.snd.fst.map aggregate_gates).le (by rw [zero_add]; exact le_rfl)
  have test := (agg.pair e.fst).map Gates.eq_pin
  have sign := test.itePin y.fst (Cost.const _ 0)
  have jobs : Cost (D.add z) (fun q i =>
      b.run (q.2.2.1 i, (split m q.2.1 q.2.2.2.1).2 i, q.2.2.2.2 i))
      (Nat.card s.Slot * boxCost s.focus) := by
    apply Cost.piConst
    intro i
    have w : Cost (D.add z) (fun q => pins s q.2.1.2 i) 0 :=
      Cost.piZero fun t => Cost.piZero fun k =>
        (((e.snd.fst.snd.eval t).eval (portIndex s (i, k)).1).eval (portIndex s (i, k)).2)
    have tail := ((y.snd.eval i).pair w).pair (e.snd.snd.snd.snd.eval i)
    exact (((e.snd.snd.fst.eval i).pair tail).map b.gates).le (by omega)
  refine (hz.bind ((sign.pair jobs).map combine_gates)).le ?_
  have := s.box_cost
  have wc := s.width_cell
  unfold Stage.CellScore Stage.cellM Stage.cellP at wc
  have := s.ag_cost
  obtain ⟨h₁,h₂⟩ := s.own_space
  have := s.src.cost_min
  have := s.src.vol_pos
  rw [widthSign]
  unfold Stage.cellCost
  omega

lemma spec (k : s.CellScore) (x : s.CellInput r) :
    coeff m b k x = ∑ g, weight (run m b (k, x, g)) := by
  dsimp [run]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  split
  · refine Finset.sum_congr rfl fun u _ => ?_
    simp_rw [b.spec]
    exact (sum_weight_combine _
      (fun i v => b.run (a i, (split m x u).2 i, v))).symm
  · simp [weight_combine]

lemma visited (k : s.CellScore) (x : s.CellInput r) (g : Guess m b) :
    weight (run m b (k, x, g)) ≠ 0 →
      visits (run m b (k, x, g)) ≤ k.room.val := by
  dsimp [run]
  split
  next e =>
    subst k
    exact visits_combine_le _ _ (fun i => (g.1 i).room.val) fun _ => b.visited _ _ _
  · simp [weight_combine]

/-! Pricing. All private guesses of the old block hidden together at 0.
Fix the individual scores to compose box quotes; sum over scores
within a fibre, paying a little for mixing here in the local frame. -/

def hidden : EViewV3 (PointV3 c.k) (s.CellInput r × m.bank.α) :=
  (s.cellView r).prod (EViewV3.atom 0 _)

lemma center_has :
    (hidden m).Has 0 (fun z => m.run (z.1.1, z.2)) := by
  intro z z' h
  have h₁ : z.1.1 = z'.1.1 := h.1.1 rfl
  have h₂ : z.2 = z'.2 := h.2 rfl
  exact congrArg m.run (Prod.ext h₁ h₂)

lemma box_read (i : s.Slot) :
    ((boxView s.layout s.focus).comap
      (fun z : s.CellInput r × m.bank.α => (split m z.1 z.2).2 i)).le (hidden m) := by
  intro y z z' h
  constructor
  · rintro rfl
    exact congrArg (fun q => q.2 i) (center_has m h)
  · intro t e
    change pins s z.1.2 i t = pins s z'.1.2 i t
    have h' : z.1.2 t = z'.1.2 t := h.1.2 t e
    funext j
    simp only [pins, h']

def boxBase (s : Stage c) :=
  2 * s.layout.M * c.k * s.layout.capacity s.focus + 128 * s.dst.hop

lemma box_price (k : BoxScore s.focus) :
    PaidV3 (boxView s.layout s.focus) (b.coeff k) (boxBase s + fee c s.dst.hop k) := by
  simp only [boxBase, fee, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← add_sub_assoc]
  exact b.price k

lemma raw_price (a : Scores s) :
    PaidV3 (s.cellView r) (raw m b a)
      (↑(Nat.card s.Slot * boxBase s) + fee c s.dst.hop (aggregate a)) := by
  rw [← sum_quote]
  have hs : PaidV3 (hidden m) (fun z => (split m z.1 z.2).1) 0 :=
    PaidV3.here 0 fun _ _ h => congrArg (fun q => (q.1 : ℚ)) (center_has m h)
  have h := hs.mul (PaidV3.prod fun i =>
    (box_price b (a i)).pull _ (box_read m i))
  rw [zero_add] at h
  exact (Hide.atom 0 _).free h

lemma cell_radius (y : PointV3 c.k) (hy : y ∈ (s.cellView r).supp) :
    dist y 0 ≤ s.layout.M := by
  rcases hy with ⟨_, _, h⟩
  by_contra g
  apply h
  constructor
  · rintro rfl; simp at g
  · rintro t rfl; simp [contact_norm] at g

lemma cell_tax (s : Stage c) :
    Nat.card s.Slot * boxBase s +
        8 * c.k * s.layout.M * Nat.clog 2 (Nat.card (Scores s))
      ≤ s.cellBase := by
  have h : 8 * c.k * s.layout.M * Nat.clog 2 (Nat.card (Scores s)) ≤
      Nat.card s.Slot * (128 * s.dst.hop) := by
    refine (Nat.mul_le_mul_left _ (logBank (Scores s))).trans ?_
    unfold Scores
    rw [width_fun, mul_left_comm (8 * _ * _)]
    exact Nat.mul_le_mul_left _ s.mix_cost
  refine (Nat.add_le_add_left h _).trans ?_
  rw [boxBase, Stage.cellBase, ← s.catalyst_length, ← s.short_volume]
  apply le_of_eq
  ring

lemma price (k : s.CellScore) :
    PaidV3 (s.cellView r) (coeff m b k) (s.cellBase + fee c s.dst.hop k) := by
  have each (a : Scores s) : PaidV3 (s.cellView r)
      (fun x => if aggregate a = k then raw m b a x else 0)
      (↑(Nat.card s.Slot * boxBase s) + fee c s.dst.hop k) := by
    by_cases e : aggregate a = k
    · simp only [ite_eq_left e]
      subst k
      exact raw_price m b a
    · simp only [ite_eq_right e]
      exact PaidV3.zero
  refine (PaidV3.mix _ each _ _ (Nat.cast_nonneg _) cell_radius).mono ?_
  rw [add_right_comm]
  apply add_le_add _ le_rfl
  exact_mod_cast cell_tax s

/-- Cell construction after radix and given catalyst box -/
def cell : Cell s r where
  coeff := coeff m b
  contract := contract m b
  price := price m b
  bank := { α := Guess m b }
  small := small m b
  run := run m b
  gates := gates m b
  spec := spec m b
  visited := visited m b

end Substitute
end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Assemble
