import Mathlib
import Conjectures.Bsd.ShaAvInitP269StarEuclidean.Encoding
import Conjectures.Bsd.FlatsIndstepSpeedFromBoxV1.BusRules

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered induction interfaces from openai/math at
25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/
Survey, Protocol.
Changes include explicit sum transformations, bit encodings and size estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (bits ofBits ofBits_lt bits_ofBits ofBits_bits)

section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

abbrev Measure := Port f.D ⊕ t.Index

abbrev Summary := Form c f.B t.Measure

def record (w : t.Index → Vec t.k → Port f.D → ℕ) : t.Measure → ℕ
  | .inl d => ∑ k, w 0 k d
  | .inr i => score (w i)

def choose (best : t.Index → Prop) : t.Index :=
  if h : ∃ i, best i then h.choose else 0

def vote (r : t.Summary) : t.Index :=
  t.choose fun i => ∀ j, roll r (.inr i) ≤ roll r (.inr j)

open Conjectures.Bsd.FlatsIndstepDeployApiV1 (span)

lemma measureSize : Poly c 4 (Nat.card t.Measure) := by
  rw [Nat.card_sum]
  exact (baseDirs f).add t.indexSize

private lemma unaryRoll (i : t.Index) :
    Gates (fun r : t.Summary => roll r (.inr i)) (toll c 15000) := by
  let q := fun (r : t.Summary) b => (r b (.inr i)).val
  refine baseAdd (f := f) q ?_ ((SizeLog.radBound c).up (by decide)) ?_
  · intro b
    exact (Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.fin_val (((Cost.own t.Summary).eval b).eval (.inr i))).le (Nat.zero_le _)
  · intro r b
    exact (r b (.inr i)).isLt.le

private lemma rollSize (i : t.Index) :
    Poly c 10006 (span (fun r : t.Summary => roll r (.inr i))) := by
  have cap := ((Toll.base f).budget_log (by decide)).mul (SizeLog.radBound c)
  refine gateSpan _ ?_ cap
  intro r
  exact (roll_bound r (.inr i))

private lemma preferred (i j : t.Index) :
    Gates (fun r : t.Summary => roll r (.inr i) ≤ roll r (.inr j)) (toll c 20000) := by
  have test := Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.leNat (t.unaryRoll i) (t.unaryRoll j)
  have size : Poly c 10006 (max (span (fun r : t.Summary => roll r (.inr i)))
      (span (fun r : t.Summary => roll r (.inr j)))) :=
    max_le (t.rollSize i).out (t.rollSize j).out
  have price := ((Poly.num c (x := 16) (by decide)).mul size).add (Poly.one c)
  have base := Toll.raw c 15000
  exact test.le (((base.add base).add (Toll.plain price)).lim (by decide))

private lemma winners :
    Gates (fun r : t.Summary => fun i : t.Index => ∀ j : t.Index,
      roll r (.inr i) ≤ roll r (.inr j)) (toll c 50000) := by
  let per := Nat.card t.Index * toll c 20000 + Nat.card t.Index
  let first := fun (r : t.Summary) (i j : t.Index) => roll r (.inr i) ≤ roll r (.inr j)
  have masks (i : t.Index) :
      Gates (fun r => ∀ j, first r i j) per := by
    have vector := Cost.piConst (D := .own t.Summary) (z := fun r => first r i)
      (fun j => preferred t i j)
    exact vector.map Gates.allFin
  have cost := (((Toll.raw c 20000).left t.indexSize).add (Toll.plain t.indexSize)).left t.indexSize
  exact (Cost.piConst (D := .own t.Summary) (z := fun r i => ∀ j, first r i j) masks).le
    (cost.lim (by decide))

lemma vote_gates : Gates t.vote (toll c (shield 200000)) := by
  have w : 2 * width (t.Index → Prop) ≤ c.h := by
    rw [width_fun,width_prop,mul_one]
    exact t.indexSize.twoShort (by decide)
  have sz : Toll c 100000 (Nat.card Unit) := by
    rw [show Nat.card Unit = 1 by simp]
    exact (Toll.plain (Poly.one c)).up (by decide)
  have wi : Poly c 40000 (width t.Index) := by
    change Poly c 40000 (width (Fin (Mix.rounds f.n t.k (lo c))))
    rw [width_fin]
    have a := t.indexSize.sizeBound
    rw [Nat.card_fin] at a
    exact a.up (by decide)
  let u := fun q : t.Index → Prop => fun _ : Unit => q
  have repeatWord : Gates u 0 := Cost.piZero fun _ => Cost.own _
  have q := Circuit.tabulate_gates (I := Unit) c t.choose w
  have h := ((t.winners.comp repeatWord).map q).eval ()
  exact h.le (by rw [Nat.add_zero]; exact ((Toll.raw c 50000).add (Toll.tab sz wi)).shielded (by decide))

lemma wins_vote (r : t.Summary) (j : t.Index) :
    roll r (.inr (t.vote r)) ≤ roll r (.inr j) := by
  obtain ⟨i, hi⟩ := Finite.exists_min (fun i => roll r (.inr i))
  have h : ∃ i, ∀ j, roll r (.inr i) ≤ roll r (.inr j) := ⟨i, hi⟩
  rw [vote, choose, dite_eq_left h]
  exact h.choose_spec j

def totals (r : t.Summary) : Totals f := fun b d => r b (.inl d)

def pattern (a : Header f) (r : t.Summary) : t.Pat :=
  t.design (t.packGraph a.graph (t.vote r)) (t.totals r)

lemma pattern_gates :
    Gates (fun p : Header f × t.Summary => t.pattern p.1 p.2)
      (toll c (shield 230000)) := by
  let X := Header f × t.Summary
  have me := Cost.own X
  have a : Cost (.own X) (fun p => headerTuple f p.1) 0 := me.fst
  have choice := me.snd.map t.vote_gates
  have all := (a.fst.pair choice).map t.packGraph_gates
  have totals : Cost (.own X) (fun p => t.totals p.2) 0 :=
    Cost.piZero fun b => Cost.piZero fun k => (me.snd.eval b).eval (.inl k)
  have paid := (all.pair totals).map t.design_gates
  have one := Toll.sh c 200000
  exact paid.le (by simp only [Nat.add_zero,Nat.zero_add]
                    exact ((one.add one).add (Toll.sh c 220000)).shielded (by decide))

abbrev Surveyor := Validator c Unit Unit t.Measure

variable (s : Stock f)

def census (_ : Unit) (y : t.Y) (z : Unit → Bits c.q) : Mark t.Measure :=
  (True, t.record fun i k =>
    (s.gate (s.o.see (z ()) ((t.mix i).get (y, k)))).w)

lemma laneCount : Nat.card t.Y ≤ c.q / c.p ^ shield 300 := by
  change Nat.card (Vec t.h × Vec (lo c)) ≤ _
  rw [Nat.card_prod,card_vector,card_vector,←pow_add]
  apply (Nat.le_div_iff_mul_le (by rw [c.p_eq]; positivity)).mpr
  rw [shield_eq,c.p_eq,←pow_mul,←pow_add,c.q_pow]
  apply Scale.expLe
  have h := t.high.trans f.high
  have d := c.levels.j
  have i := c.dH_eq
  unfold Scale.qLog lo hi block
  unfold hi at h
  rw [shield_eq]
  omega

lemma surveyor (n) (hn : n < c.p) :
    ∃ v : t.Surveyor, Reserved n (n + 1) (v.Need (t.census s)) := by
  have ha : Nat.clog 2 (Nat.card Unit) ≤ c.p ^ shield 400 := by
    simp
  have hs : Nat.card Unit ≤ c.maxInputs := by
    rw [show Nat.card Unit = 1 by simp,Scale.maxInputs]
    exact Nat.one_le_pow _ _ (Poly.pos c)
  refine Validator.build _ (fun _ y label => ?_) t.laneCount
    (t.measureSize.shielded (by decide)) ha hs hn
  refine ((Read.array fun i => Read.array fun k => s.o.read (label ()) ((t.mix i).get (y, k))).map
    (fun m => (True, t.record fun i k => (s.gate (m i k)).w))).le ?_
  intro x
  have v : Poly c 1 (Nat.card (Vec t.k)) := by
    rw [card_vector]
    exact t.branches.of t.pack
  have w : Poly c 128 (word c) := by rw [word,shield_eq]; exact Poly.unit c _
  exact (t.indexSize.mul (v.mul w)).shielded (by decide)

def survey (v : t.Surveyor) (r : t.Summary) :=
  v.jobs (fun _ => ()) r fun b _ => s.p.loc b

lemma survey_gates (v : t.Surveyor) :
    Gates (t.survey s v) (toll c (shield 210000)) := by
  have small : 2 * width (Unit × Report c t.Measure) ≤ c.h := by
    rw [width_prod,width_unit,zero_add]
    change 2 * width (t.Measure → Fin (rad c)) ≤ c.h
    rw [width_fun,width_fin]
    exact (t.measureSize.mul (SizeLog.radBound c).cl).twoShort (by decide)
  have base : Nat.card f.B ≤ c.E / c.H * c.p ^ 8 :=
    (Toll.up (Toll.power (baseSpace f)) (show 2 ≤ 8 by decide)).asPower
  have r := v.jobs_gates small base
  let D := Deck.own t.Summary
  have free := (Cost.const D (fun _ : f.B => ())).pair
    ((Cost.own t.Summary).pair (Cost.const D (fun b _ => s.p.loc b : f.B → Unit → c.Inner)))
  exact (free.map r).le (by simp only [Nat.zero_add]; exact (Toll.sh c 200000).shielded (v := 210000) (by decide))

lemma survey_uses (v : t.Surveyor) (r p) :
    (∑ b, (t.survey s v r b).uses p) ≤ rent c := by
  simp only [survey, Validator.jobs, v.uses, Fintype.sum_unique]
  exact (s.p.charge p).trans (Nat.div_le_div_left
    (Nat.pow_le_pow_right (Poly.pos c) (by decide : 5 ≤ 13))
    (pow_pos (Poly.pos c) 5))

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

namespace Turn

variable {c : Scale} {f : Format c} (t : Turn f)

def cap (c : Scale) := c.p ^ (shield 2040)

def goal (c : Scale) (limit : ℕ) := aim c + (aim c + limit)

abbrev Ticket := Key t.g (cap c)

abbrev Digit (c : Scale) := Fin (cap c)

abbrev Tickets := t.Box → t.Ticket

abbrev Digits := t.Cell → Digit c

structure Protocol where
  before : Weight
  after : Weight
  limit : ℕ
  next : ℕ
  budget : ℕ
  N : ℕ
  L : ℕ
  H : ℕ
  tax : ℕ
  seller : Seller t.g t.k f.D f.J (cap c)
  honest : Honest N L H tax seller
  modest : N ≤ t.τ
  small : tax ≤ c.p
  bar : limit ≤ c.E * c.p
  cheap : budget ≤ c.E * c.p
  low : goal c limit + risk N limit ≤ L * (budget + 1)
  high : goal c limit + L * risk N limit ≤ H * (budget + 1)
  valid (r : Fabric f.D f.B t.Z) :
    r.Good → (t.stencil.pattern r).Valid r.graph
  bound (r : Fabric f.D f.B t.Z) (fees : t.Box → Fee t.g)
    (r' : Fabric t.D t.Cells t.Y) : r.Good → r.Mixed → r.potential before ≤ limit →
    let p := t.stencil.pattern r
    (∀ b, Fair N tax (p.layout b.1) (p.ask r b) (fees b)) →
    (∑ b, (fees b).counter) ≤ 2 * budget →
    p.Outcome r fees r' → r'.potential after ≤ next


variable {t : Turn f}

structure Point (P : t.Protocol) (s : Stock f) where
  a : Header f
  b : f.File
  ok : s.Valid P.before P.limit a b

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

def r := (s.row x.a x.b).web

def tell (z : f.B × t.Y) := t.record fun i k => x.r.w (z.1, (t.mix i).get (z.2, k))

def summary := fill c x.tell

def i := t.vote x.summary

def row : t.Packed := (s.row x.a x.b).pack (t.mix x.i).get

def net := t.pattern x.a x.summary

lemma summary_eq (b d) :
    (x.summary b d).val = ∑ y, x.tell (b, y) d := by
  apply fill_eq
  have h z d : x.r.w z d ≤ f.loadCap :=
    (x.r.load_one z d).trans (x.ok.load z)
  have g (j : t.Index) (y : t.Y) :=
    score_bound (fun k => x.r.w (b, (t.mix j).get (y, k))) f.loadCap (fun _ => x.ok.load _)
  have lane : Fintype.card t.Y ≤ c.H := by
    change Fintype.card (Vec t.h × Vec (lo c)) ≤ _
    rw [Fintype.card_prod,card_vec,card_vec,←pow_add,c.H_eq]
    apply Scale.expLe
    have := t.high
    have := hiLo f
    omega
  have point (y : t.Y) : x.tell (b, y) d ≤ c.H := by
    cases d with
    | inl z =>
      simp only [tell, record]
      apply le_trans (Finset.sum_le_card_nsmul _ _ f.loadCap (fun i _ => h _ z))
      rw [Finset.card_univ, card_vec, smul_eq_mul]
      exact radialBudget ((t.branches.of t.pack).mul (loadCapBudget f)) (by decide)
    | inr i =>
      apply (g i y).trans
      have p : Poly c 3 (Fintype.card (Option (Port f.D))) := by
        rw [Fintype.card_option,← Nat.card_eq_fintype_card]
        exact (baseDirs f).add (Poly.one c)
      have q := ((t.branches.of t.k_le).add (Poly.one c))
      have a := t.branches.of t.pack
      exact radialBudget (p.mul (q.mul (a.mul ((a.mul (loadCapBudget f)).pow 2)))) (by decide)
  apply lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ c.H (fun y _ => point y))
  rw [Finset.card_univ, smul_eq_mul]
  have one : 1 < c.H := (show 1 < c.p from Poly.two c).trans_le
    (radialBudget (Poly.le le_rfl) (by decide))
  exact (Nat.mul_le_mul_right c.H lane).trans_lt (by
    rw [← sq, rad]
    exact pow_lt_pow_right₀ one (by decide))



lemma verified (v : t.Surveyor) (d e u)
    (need : v.Need (t.census s) d) (see : x.b = s.tape.get u)
    (z : t.Summary) :
    verdict d e u (t.survey s v z) = yes (z = x.summary) := by
  rw [survey, need.eval _ _ _ _ _ (fun b y => (True, x.tell (b, y)))]
  · rw [claims_iff _ x.summary x.summary_eq]
    simp
  · intros
    unfold census tell r
    rw [see]
    rfl

lemma web : x.row.web = x.r.pack (t.mix x.i).get := rfl

lemma good : x.row.web.Good := x.r.good_pack (t.mix x.i).get x.ok.good

lemma small : x.row.Small := fun z => x.ok.small (sendPos (t.mix x.i).get z)

lemma load (z) : x.row.web.load z ≤ f.loadCap := x.ok.load (sendPos (t.mix x.i).get z)

lemma W : x.row.web.W ≤ P.limit := by rw [x.web, Fabric.W_pack]; exact x.ok.W

lemma safe : x.row.web.potential P.before ≤ P.limit := by
  rw [x.web, Fabric.potential_pack]; exact x.ok.safe

lemma mixed : x.row.web.Mixed := by
  rw [x.web]
  apply x.r.mixed_pack _ t.eqn
  intro j
  have e (k : t.Index) : roll x.summary (.inr k) = ∑ b, x.r.bank (t.mix k) b :=
    sum_congr rfl fun b _ => x.summary_eq b (.inr k)
  have := t.wins_vote x.summary j
  rw [e, e] at this
  exact this

lemma net_eq : x.net = t.stencil.pattern x.row.web := by
  refine t.design_eq x.row.web (t.totals x.summary) ?_ x.load
  intro b d
  rw [totals, x.summary_eq, x.web, Fabric.total_pack,
    ← x.r.total_pack (t.mix 0).get, Fabric.total]
  symm
  rw [Fintype.sum_prod_type]
  rfl

lemma valid : x.net.Valid x.row.graph := by rw [x.net_eq]; exact P.valid x.row.web x.good

def auction : Auction t.g t.k f.D t.D f.B t.Y f.J (cap c) :=
  ⟨x.row, x.net, P.seller, x.good, x.valid⟩

def wins (z : t.Tickets) : Prop := x.auction.Wins P.budget z

def swap (z : t.Tickets) := x.auction.exchange z

def mode (z) := (x.swap z).mode

lemma mass_le (b) : mass (x.net.ask x.row.web b) ≤ t.τ * f.loadCap := by
  calc
    _ ≤ ∑ _ : Vec t.k, f.loadCap := sum_le_sum fun k _ =>
      le_trans (sum_le_sum fun d _ => by
        unfold Pattern.ask
        split
        · exact le_rfl
        · exact Nat.zero_le _) (x.load (b.1.1, b.2, k))
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,card_vec]
      exact Nat.mul_le_mul_right _ t.pack

lemma backed : x.auction.Backed P.N P.L P.H P.tax := by
  apply x.auction.backed P.honest x.small
  · intro b
    change P.N * mass (x.net.ask x.row.web b) ≤ _
    have m := (t.branches.mul (loadCapBudget f)).of (x.mass_le b)
    exact ((t.branches.of P.modest).mul m).shielded (by decide)
  · intro b
    change P.tax * mass (x.net.ask x.row.web b) ≤ _
    have m := (t.branches.mul (loadCapBudget f)).of (x.mass_le b)
    exact ((Poly.le P.small).mul m).shielded (by decide)

lemma fair (z) (hz : x.auction.accepts z) (b) :
    Fair P.N P.tax (x.net.layout b.1) (x.net.ask x.row.web b) ((x.swap z).fee b) :=
  (x.backed b).fair (z b) (hz b)

lemma pile (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile ≤ t.next.loadCap := by
  have h (b : t.Box) :
      x.net.pile x.row.web (x.swap z).fee b ≤ 4 * t.τ ^ 2 * f.loadCap := by
    unfold Pattern.pile
    have hw := (x.fair z hz b).width
    have hw' := hw.trans (Nat.mul_le_mul P.modest (x.mass_le b))
    rw [← mul_assoc, ← sq] at hw'
    have h₁ := (x.mass_le b).trans
      (Nat.mul_le_mul_right f.loadCap (Nat.le_self_pow (by decide : 2 ≠ 0) _))
    rw [mul_assoc]
    omega
  change (∑ a : t.g.C, x.net.pile x.row.web (x.swap z).fee
      ((x.swap z).plan.pullNode (w, a)).1) ≤ _
  refine (Finset.sum_le_card_nsmul _ _ (4 * t.τ ^ 2 * f.loadCap)
    (fun _ _ => h _)).trans ?_
  rw [Finset.card_univ,smul_eq_mul,←Nat.card_eq_fintype_card]
  have hτ := t.ample_nat
  have hcost : Nat.card t.g.C.ty * (4 * t.τ ^ 2) ≤ t.τ ^ shield 100 := by
    apply (Nat.mul_le_mul t.seats (Nat.mul_le_mul_right _ (show 4 ≤ t.τ by omega))).trans
    rw [shield_eq,show t.τ * (t.τ * t.τ ^ 2) = t.τ ^ 4 by ring]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  rw [←mul_assoc,Format.loadCap, Format.loadCap, t.progress_next, mul_assoc (t.τ ^ _)]
  exact Nat.mul_le_mul_right _ hcost

lemma digits (z) (hz : x.auction.accepts z) (w) :
    ((x.swap z).batch w).pile * 2 < cap c := by
  have a := ((loadCapBudget t.next).of (x.pile z hz w)).mul (Poly.num c (x := 2) (by decide))
  rw [cap,shield_eq]
  exact a.out.trans_lt (pow_lt_pow_right₀ (show 1 < c.p from Poly.two c) (by decide))


lemma load_next (z) (hz : x.auction.accepts z) (w) :
    (x.swap z).raw.web.load w ≤ t.next.loadCap :=
  ((x.swap z).outcome.load w).trans (x.pile z hz w)

lemma safe_next (z) (hz : x.wins z) :
    (x.swap z).raw.web.potential P.after ≤ P.next := by
  have h := P.bound x.row.web (x.swap z).fee (x.swap z).raw.web x.good x.mixed x.safe
  rw [← x.net_eq] at h
  refine h (x.fair z hz.1) ?_ (x.swap z).outcome
  change (∑ b, ((z b).lo.val + (z b).hi.val)) ≤ _
  rw [sum_add_distrib, two_mul]
  exact Nat.add_le_add hz.2.1 hz.2.2

end Point

def Protocol.window (P : t.Protocol) (a : Header f) : Prop :=
  a.exponent.val.natAbs ≤ aim c + P.limit

namespace Point

variable {t : Turn f} {P : t.Protocol} {s : Stock f} (x : Point P s)

def shift (z : t.Tickets) (j : t.Digits) : ℤ :=
  x.a.exponent.val + (Auction.change z + ↑(∑ w, (j w).val))

def ext (e : c.Exterior) := x.a.lines.ext (air e) ∘ sendPos (t.mix x.i).get

def term (e : c.Exterior) (z : t.Tickets) (j : t.Digits) : ℚ :=
  2 ^ x.shift z j *
    (((x.swap z).raw.digit j).eval ((x.swap z).nextExt (x.ext e)) : ℚ)

lemma near (e : c.Exterior) (hw : P.window x.a) :
    NearV3 (aim c) (s.value x.a x.b e) (∑ z, ∑ j, if x.wins z then x.term e z j else 0) := by
  have risk_le : risk P.N x.auction.row.web.W ≤ risk P.N P.limit := by
    unfold risk; gcongr <;> exact x.W
  have h := (x.auction.cut x.backed (x.ext e) P.budget (goal c P.limit) x.digits
    (le_trans (Nat.add_le_add le_rfl risk_le) P.low)
    (le_trans (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ risk_le)) P.high)).shift
    x.a.exponent.val (show aim c + _ ≤ _ from Nat.add_le_add (Nat.le_refl (aim c))
      (show _ ≤ aim c + P.limit from hw))
  have eq : x.auction.row.eval (x.ext e) = (s.row x.a x.b).eval (x.a.lines.ext (air e)) :=
    (s.row x.a x.b).eval_pack (t.mix x.i).get (x.a.lines.ext (air e))
  rw [eq, mul_sum] at h
  refine Eq.mp (congrArg (NearV3 _ _) (sum_congr (congrArg _ (Subsingleton.elim _ _)) ?_)) h
  intro z _
  unfold wins
  split
  next hz =>
    rw [mul_sum]
    refine sum_congr (congrArg _ (Subsingleton.elim _ _)) fun j _ => ?_
    symm
    rw [term, shift, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_assoc]
    rfl
  next hz => simp

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn.Point

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2,
lean/OAI/NumberTheory/HeckeWeil/Flats/Press/Send.lean.
The routing proof uses explicit Boolean selection and gate estimates.
https://www.apache.org/licenses/LICENSE-2.0 -/

noncomputable section
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (batch sortCost)
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn

open scoped Circuit Classical
variable {c : Scale} {f : Format c} (t : Turn f)

abbrev RequestIndex := (t.Cells × t.g.C) × (Vec t.h × Vec t.k)

def requests (p : t.Pat) (m : Bool) (i : t.Index) : t.RequestIndex → f.X :=
  let plan := p.plan m
  batch (fun a : t.Index × t.Z => (t.mix a.1).get a.2) (fun z =>
    (i, (plan.pull z.1.1 z.1.2).2.1 + (z.2.1, 0), z.2.2))

abbrev Parcel :=
  (t.Cells × t.g.C) →
    (Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D

def parcel (s : f.Lines) (p : t.Pat) (m : Bool) : t.Parcel :=
  let plan := p.plan m
  batch (fun b : t.Boxes => (s b.1, p.layout b))
    (fun z => (plan.pull z.1 z.2).1)

abbrev NewLines := Lines c.Outer t.Cells t.Slots t.h (lo c)

def send (s : f.Lines) (p : t.Pat) (m : Bool) (i : t.Index) : t.NewLines :=
  let request := t.requests p m i
  let found := t.parcel s p m
  let plan := p.plan m
  fun b x a =>
    let d := found (b, a.1)
    if d.2.active a.2.1 ∧ d.2.body a.2.1 = (plan.pull b a.1).2.2 then
      let z := request ((b, a.1), x, a.2.1)
      let line := d.1 z.1 a.2.2
      line.map fun v => (v.1, v.2 + z.2)
    else none

lemma send_eq (s p m i) : t.send s p m i = p.nextLines m (t.mix i) s := rfl

private lemma oldSites (f : Format c) : Poly c 20 (Nat.card (Vec f.n)) := by
  rw [card_vector, Poly, c.p_eq,←pow_mul]
  apply Scale.expLe
  rw [mul_comm]
  exact f.high

private lemma newSites : Poly c 20 (Nat.card (Vec t.h)) := by
  rw [card_vector, Poly, c.p_eq,←pow_mul]
  apply Scale.expLe
  rw [mul_comm]
  exact t.high.trans f.high

private lemma seatPairs : Toll c 403 (Nat.card (t.Cells × t.g.C)) := by
  rw [Nat.card_prod]
  exact t.cellsBound.mul (t.branches.of t.seats)

private lemma sendIndex : Toll c 424 (Nat.card t.RequestIndex) := by
  rw [Nat.card_prod, Nat.card_prod (Vec t.h) (Vec t.k)]
  have hv : Poly c 1 (Nat.card (Vec t.k)) := by
    rw [card_vector]
    exact t.branches.of t.pack
  exact t.seatPairs.mul (t.newSites.mul hv)

private lemma loBound (c : Scale) : Poly c 1 (lo c) := by
  exact Poly.le (((Nat.sub_le _ _).trans (Nat.sub_le _ _)).trans (Poly.dpH c))

private lemma circuitOuter (c : Scale) : Poly c 10008 (width c.Outer) := by
  have e := Toll.graph_log c
  have pp := Nat.le_mul_of_pos_left c.P c.t_pos
  have tr := Nat.le_mul_of_pos_right c.T c.box_pos
  rw [← c.E_eq] at pp tr
  have a : SizeLog c 10003 (c.P / c.q / c.T) :=
    e.of (((Nat.div_le_self _ _).trans (Nat.div_le_self _ _)).trans pp)
  have b := (Poly.num c (x := 2) (by decide)).mul ((Poly.parameter c).of c.k_upper)
  have page : SizeLog c 10004 c.pageCount := b.log.mul a
  have ext : SizeLog c 10004 c.extFill :=
    ((e.of tr).pow (Poly.num c (x := 2) (by decide))).of (Nat.sub_le _ _)
  change Poly c 10008 (width (Fin c.pageCount × Fin c.extFill))
  rw [width_prod, width_fin, width_fin]
  exact (page.cl.add ext.cl).up (by decide)

private lemma circuitLine (c : Scale) : Poly c 10010 (width (Line c.Outer (lo c))) := by
  change Poly c 10010 (width (Option (c.Outer × Vec (lo c))))
  rw [widthOption, width_prod, Circuit.width_vec]
  exact ((circuitOuter c).add (loBound c)).add (Poly.one c)

private lemma chunkWidth :
    Poly c 10032 (width ((Vec f.n → f.J → Line c.Outer (lo c)) × Layout t.g t.k f.D)) := by
  rw [width_prod, width_fun, width_fun]
  have hj := Poly.le (c := c) (f.slots.trans f.early)
  exact ((oldSites f).mul (hj.mul (circuitLine c))).add t.layoutBound

private lemma siteBits : Poly c 1 (width t.g.S.ty) := by
  rw [Circuit.width_alpha]
  exact (t.branches.of t.sites).sizeBound

private lemma boxBits : Poly c 20002 (width t.Boxes) := by
  change Poly c 20002 (width (f.B × t.g.R.ty))
  rw [width_prod, Circuit.width_alpha]
  exact (addressCap f).add (t.branches.of t.copies).sizeBound

private lemma lookupShift : 2 * width (t.Index × t.Z) ≤ c.h := by
  rw [width_prod]
  have hw : Poly c 3 (width t.Index) := by
    change Poly _ _ (width (Fin (Mix.rounds f.n t.k (lo c))))
    rw [width_fin]
    have h := t.indexSize.sizeBound
    rw [Nat.card_fin] at h
    exact h
  exact (hw.add t.packWidth).twoShort (by decide)

private lemma fragSize : Poly c 20003 (width (t.Boxes × t.Y × t.g.S)) := by
  rw [width_prod, width_prod t.Y t.g.S.ty]
  exact t.boxBits.add (t.middleWidth.add t.siteBits)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
lemma pullCost {X : Type} {D : Deck X}
    {p : X → t.Pat} {m : X → Bool}
    (hp : Cost D p 0) (hm : Cost D m 0) (b : t.Cells) (a : t.g.C) :
    Cost D (fun x => ((p x).plan (m x)).pull b a) (c.p ^ 25000) := by
  have pat : Cost D (fun x => Circuit.patternTuple _ _ _ _ _ _ (p x)) 0 := hp
  have plan (u : Bool) : Cost D (fun x => Circuit.planTuple _ _ _ _ _ _ ((p x).plan u)) 0 :=
    pat.snd.snd.eval u
  have read (u : Bool) := ((plan u).snd.fst.eval b).eval a
  have test := Cost.itePin (hm.map Gates.true_eq) (read true) (read false)
  refine (test.congr ?_).le ?_
  · intro x
    cases h : m x <;> simp [Circuit.planTuple]
  · simp only [Nat.zero_add]
    exact ((Poly.num c (x := 4) (by decide)).mul t.fragSize).limit (by decide)

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
lemma requests_gates :
    Gates (fun a : t.Pat × Bool × t.Index => t.requests a.1 a.2.1 a.2.2)
      (toll c (shield 200000)) := by
  let X := t.Pat × Bool × t.Index
  let D := Deck.own X
  let read := fun (a : X) (z : t.RequestIndex) =>
    (a.2.2,((a.1.plan a.2.1).pull z.1.1 z.1.2).2.1 + (z.2.1,0),z.2.2)
  have x := Cost.own X
  have y : Cost D read (Nat.card t.RequestIndex * (c.p ^ 25001)) := by
    apply Cost.piConst
    intro z
    have h := t.pullCost x.fst x.snd.fst z.1.1 z.1.2
    have w := (h.snd.fst.pair (Cost.const D ((z.2.1,0) : t.Y))).map Circuit.add_lane
    have hh := t.middleSize.of (Nat.le_add_right (t.h + lo c) t.k)
    have fee := (Poly.unit c 25000).add ((Poly.num c (x:=65536) (by decide)).mul hh)
    exact (x.snd.snd.pair (w.pair (Cost.const D z.2.2))).le
      (by simp only [Nat.zero_add,Nat.add_zero]; exact fee.out)
  have k := Circuit.tabulate_gates (I := t.RequestIndex) c
    (fun a : t.Index × t.Z => (t.mix a.1).get a.2) t.lookupShift
  have work := t.sendIndex.mul (Poly.unit c 25001)
  have tab := Toll.tab (t.sendIndex.up (by decide)) ((oldWidth f).up (by decide))
  exact (y.map k).le ((work.add tab).shielded (by decide))

set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 2048 in
lemma parcel_gates :
    Gates (fun a : f.Lines × t.Pat × Bool => t.parcel a.1 a.2.1 a.2.2)
      (toll c (shield 200000)) := by
  let X := f.Lines × t.Pat × Bool
  let D := Deck.own X
  let src := fun (x : X) (b : t.Boxes) => (x.1 b.1, x.2.1.layout b)
  let addr := fun (x : X) (z : t.Cells × t.g.C) => ((x.2.1.plan x.2.2).pull z.1 z.2).1
  have x := Cost.own X
  have p : Cost D (fun v => Circuit.patternTuple _ _ _ _ _ _ v.2.1) 0 := x.snd.fst
  have table : Cost D src 0 := Cost.piZero fun b => (x.fst.eval b.1).pair (p.fst.eval b)
  have query : Cost D addr (Nat.card (t.Cells × t.g.C) * c.p ^ 25000) :=
    Cost.piConst fun z => (t.pullCost x.snd.fst x.snd.snd z.1 z.2).fst
  have g := (table.pair query).map Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.batch_wire
  have fee := t.seatPairs.mul (Poly.unit c 25000)
  have tab := Toll.sort ((t.boxesBound.add t.seatPairs).up (by decide))
    ((t.boxBits.add t.chunkWidth).up (by decide)) (by decide : 80 ≤ 1000)
  exact g.le (by rw [zero_add]; exact (fee.add tab).shielded (by decide))

private lemma readSelected {X I A : Type} [Bus I] [Bus A] [Finite I]
    [Finite (Bus.Pin I)] [Finite (Bus.Pin A)] {D : Deck X}
    {z : X → I → A} {p : X → I}
    (h : Cost D z 0) (k : Cost D p 0) :
    Cost D (fun x => z x (p x))
      (width A * (Nat.card I * (2 * width I + 1) + 4 * (1 + Nat.card I))) := by
  apply Cost.pins
  intro j
  let test := fun x i => p x = i ∧ Bus.send (z x i) j = true
  have all : Cost D test (Nat.card I * (2 * width I + 1)) := by
    apply Cost.piConst
    intro i
    have a := (k.pair (Cost.const _ i)).map Gates.eq_pin
    have b := ((h.eval i).send_wire.eval j).map Gates.true_eq
    exact (a.andProp b).le (by omega)
  have yes := all.map Gates.existsFin
  exact (Cost.decide_wire (fun x => ∃ i, test x i) yes).congr (by intro x; simp [test])

private lemma bitSum (a b : ZMod 2) (j : Bus.Pin (ZMod 2)) :
    xor (Bus.send a j) (Bus.send b j) = Bus.send (a+b) j := by
  let i : Bus.Pin (ZMod 2) := (0 : Fin 1)
  have h : j = i := @Subsingleton.elim (Fin 1) _ j i
  subst j
  revert a b
  dsimp only [i]
  decide

private lemma lineShift {A : Type} [Bus A] [Finite (Bus.Pin A)] (n : ℕ) :
    Gates (fun p : Line A n × Vec n => p.1.map fun v => (v.1,v.2 + p.2)) (width (Line A n) * 2) := by
  let X := Line A n × Vec n
  have x := Cost.own X
  have y := x.fst.send_wire
  apply Cost.pins
  rintro (_ | (k | ⟨i,j⟩))
  · refine ((y.eval none).congr ?_).le (by decide)
    rintro ⟨_ | _,_⟩ <;> rfl
  · refine ((y.eval (some (.inl k))).congr ?_).le (by decide)
    rintro ⟨_ | _,_⟩ <;> rfl
  · have old := y.eval (some (.inr ⟨i,j⟩))
    have new := (x.snd.eval i).send_wire.eval j
    refine ((y.eval none).andBool (old.xorBool new)).congr ?_
    rintro ⟨_ | v,b⟩
    · rfl
    · change (true && xor (Bus.send (v.2 i) j) (Bus.send (b i) j)) = Bus.send (v.2 i + b i) j
      rw [Bool.true_and]
      exact bitSum _ _ _

private abbrev PublicData := t.Pat × Bool × (t.RequestIndex → f.X) × t.Parcel

private def emit (p : t.PublicData) : t.NewLines :=
  fun b x a =>
    let d := p.2.2.2 (b, a.1)
    if d.2.active a.2.1 ∧ d.2.body a.2.1 = ((p.1.plan p.2.1).pull b a.1).2.2 then
      let z := p.2.2.1 ((b,a.1),x,a.2.1)
      let line := d.1 z.1 a.2.2
      line.map fun v => (v.1,v.2+z.2)
    else none

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxSize 2048 in
private lemma emitGate (b : t.Cells) (x : Vec t.h) (a : t.Slots) :
    Gates (fun p => t.emit p b x a) (c.p ^ 30000) := by
  let D := Deck.own t.PublicData
  let sheet := fun p : t.PublicData => p.2.2.2 (b,a.1)
  let hop := fun p : t.PublicData => p.2.2.1 ((b,a.1),x,a.2.1)
  have p := Cost.own t.PublicData
  have u := p.snd.snd.snd.eval (b,a.1)
  have v := p.snd.snd.fst.eval ((b,a.1),x,a.2.1)
  have dy : Cost D (fun p => Circuit.layoutTuple _ _ _ (sheet p).2) 0 := u.snd
  have active := (dy.fst.eval a.2.1).map Gates.true_eq
  have target := (t.pullCost p.fst p.snd.fst b a.1).snd.snd
  have agree := ((dy.snd.fst.eval a.2.1).pair target).map Gates.eq_pin
  have on := active.andProp agree
  have table : Cost D (fun p => fun z => (sheet p).1 z a.2.2) 0 :=
    Cost.piZero fun z => (u.fst.eval z).eval a.2.2
  have z := readSelected table v.fst
  have act := (z.pair v.snd).map (lineShift (A := c.Outer) (lo c))
  have all := Cost.itePin on act (Cost.const D none)
  have high : Poly c 1 (width (Vec f.n)) := by
    rw [Circuit.width_vec]
    exact Poly.le ((Nat.le_add_right f.n _).trans ((hiLo f).trans (Poly.dpH c)))
  have two := Poly.num c (x:=2) (by decide)
  have four := Poly.num c (x:=4) (by decide)
  have one := Poly.one c
  have aFee := ((Poly.unit c 25000).add (two.mul t.siteBits)).add one
  have index := oldSites f
  have line := circuitLine c
  have addr := line.mul ((index.mul ((two.mul high).add one)).add (four.mul (one.add index)))
  have bit := addr.add (line.mul two)
  refine all.le ?_
  simp only [Nat.zero_add,Nat.add_zero]
  exact ((aFee.add bit).add (four.mul line)).limit (by decide)

lemma slotsCount : Poly c 3 (Nat.card t.Slots) := by
  change Poly c 3 (Nat.card (t.g.C.ty × Vec t.k × f.J.ty))
  rw [Nat.card_prod,Nat.card_prod,card_vector]
  exact (t.branches.of t.seats).mul ((t.branches.of t.pack).mul
    (Poly.le (f.slots.trans f.early)))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private lemma emitGates : Gates t.emit (toll c 40000) := by
  have hb (b : t.Cells) (x : Vec t.h) :
      Cost (.own t.PublicData) (fun p => t.emit p b x) (Nat.card t.Slots * c.p ^ 30000) :=
    Cost.piConst (t.emitGate b x)
  have step (b : t.Cells) :
      Cost (.own t.PublicData) (fun p => t.emit p b)
        (Nat.card (Vec t.h) * (Nat.card t.Slots * c.p ^ 30000)) :=
    Cost.piConst (hb b)
  have full := Cost.piConst (D := .own t.PublicData) (z := t.emit) step
  exact full.le ((t.cellsBound.mul (t.newSites.mul (t.slotsCount.mul
    (Poly.unit c 30000)))).lim (by decide))

set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
lemma send_gates :
    Gates (fun a : f.Lines × t.Pat × Bool × t.Index => t.send a.1 a.2.1 a.2.2.1 a.2.2.2)
      (toll c (shield 210000)) := by
  have x := Cost.own (f.Lines × t.Pat × Bool × t.Index)
  have req := x.snd.map t.requests_gates
  have data := (x.fst.pair (x.snd.fst.pair x.snd.snd.fst)).map t.parcel_gates
  have emit := (x.snd.fst.pair (x.snd.snd.fst.pair (req.pair data))).map t.emitGates
  have each := Toll.sh c 200000
  refine emit.le ?_
  simp only [Nat.zero_add,Nat.add_zero]
  exact ((each.add each).add (Toll.raw c 40000)).shielded (by decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Turn
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Seed, Start, Run, Compressed.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section

/-! Prepared rows after lane bundling.

For each `j` (prepared exponent index) multiply together all gates of a block, `L` positions
varying in block index. Thus save in position count; one `L`-bit cable instead of `L` wires.
-/


open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

namespace Seed

open scoped Classical


variable {D : Type}

/-- Prepared sign table type. -/
abbrev Truth :=
  (Scale.Dir → Bool) → (Scale.Dir → Bool) → Bool → ZMod 2 → Bool → SignType

/-- Fixed gate parameters: truth table, block shifts along incoming directions, lane bit
index. -/
abbrev Params (c : Scale) := Truth × (Scale.Dir → Block c) × Fin c.dH

variable {c : Scale} (e : Scale.Dir ↪ D) (g : c.Prepared)

/-- Parameters by base. -/
def params (v : Fin g.n) : Params c :=
  (g.sign v, fun d => (split c (g.shift d ((g.step d).symm v))).2, g.coord v)

/-- Cable width (zero padded). -/
def size (c : Scale) (d : D) := if d ∈ Set.range e then L c else 0

/-- Gate also uses the one flag bit depending on `j`, and new lane. -/
def gate (p : Params c) (flag : Bool) (y : First c) : Gate D Unit where
  w a := size e c a.1
  sign u x :=
    ∏ b : Block c, (p.1 (fun d => bit c (x (e d, true)) (b + p.2.1 d))
      (fun d => bit c (x (e d, false)) b) (bit c (u ()) b)
      ((split c).symm (y, b) p.2.2) flag : ℤ)

/-- Prepared direction (arbitrary on padding). -/
def dir (d : D) : Scale.Dir := Function.invFun e d

/-- Forget block shifts (handled by gate); pad to direction set `D` with unused directions,
width zero. -/
def graph : Frame D (Fin g.n) (First c) where
  dart v a :=
    let d := dir e a.1
    if a.2 then
      let u := (g.step d).symm v
      (u, (split c (g.shift d u)).1)
    else (g.step d v, (split c (g.shift d v)).1)

variable (j : c.GraphIndex)

/-- Starting row at exponent. -/
def row : Row D (Fin g.n) (First c) Unit where
  graph := graph e g
  gate z := gate e (params g z.1) (g.flag z.1 j) z.2

lemma good : (row e g j).web.Good := by
  refine ⟨?_, fun z a => rfl⟩
  change (graph e g).Good
  rintro ⟨d, _ | _⟩ z <;> simp [Frame.send, rev, graph, ← add_assoc, lane_sq]

lemma small : (row e g j).Small := by
  intro z u x
  dsimp only [row, gate]
  rw [abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) fun b _ => ?_
  exact (show ∀ s : SignType, |(s : ℤ)| ≤ 1 by intro s; cases s <;> decide) _

/-- Unpack cables to prepared assignment. -/
def bits (x : Cable D (Fin g.n) (First c) → ℕ) : g.Cables :=
  fun v l d => bit c (x ((v, (split c l).1), e d)) (split c l).2

lemma inc (x) (z : Fin g.n × First c) (b d) :
    g.incoming (bits e g x) z.1 ((split c).symm (z.2, b)) d =
      bit c ((graph e g).feed x z (e d, true)) (b + (params g z.1).2.1 d) := by
  have h : dir e (e d) = d := Function.leftInverse_invFun e.injective d
  simp [Scale.Prepared.incoming, bits, Frame.feed, Frame.send, graph, h, params, add_comm z.2]

/-- Product over block indeed realized. -/
lemma at_block (airdata x z) :
    (((row e g j).gate z).sign ((lines g).ext (air airdata) z) ((row e g j).graph.feed x z) : ℚ) =
      ∏ b, (g.atCell (unlane c) airdata j (bits e g x) z.1 ((split c).symm (z.2, b)) : ℚ) := by
  dsimp only [row, gate]
  push_cast
  refine prod_congr rfl fun b _ => ?_
  rw [input, Scale.Prepared.atCell, funext (inc e g x z b)]
  have out : bits e g x z.1 ((split c).symm (z.2, b)) = fun d =>
      bit c ((graph e g).feed x z (e d, false)) b := by
    funext d; simp [bits, Frame.feed]
  rw [out]
  rfl

variable [Fintype D]

lemma sum_size (c : Scale) : ∑ d, size e c d = 6 * L c := calc
  _ = ∑ d ∈ univ.map e, size e c d := by
    symm
    refine sum_subset (subset_univ _) fun d _ h => ?_
    rw [size, ite_eq_right]
    simpa using h
  _ = _ := by
    rw [sum_map]
    simp [size, Scale.Dir]

lemma load (z) : (row e g j).web.load z = 12 * L c := by
  rw [Fabric.load, sum_port]
  dsimp only [Row.web, row, gate]
  rw [sum_size]
  omega

lemma W : (row e g j).web.W = g.n * (Fintype.card (First c) * (6 * L c)) := by
  simp [Fabric.W, row, Row.web, gate, sum_size, mul_assoc]

lemma reindex : Reindex (row e g j).input univ (bits e g) where
  maps _ _ := mem_univ _
  inj x hx y hy eq := by
    funext ⟨z, d⟩
    have hx' := mem_page.mp hx (z, d)
    have hy' := mem_page.mp hy (z, d)
    dsimp only [Row.width, row, Row.web, gate, size] at hx' hy'
    by_cases h : d ∈ Set.range e
    · rw [ite_eq_left h] at hx' hy'
      obtain ⟨d, rfl⟩ := h
      have hbits : bit c (x (z, e d)) = bit c (y (z, e d)) := by
        funext b
        simpa [bits] using congrFun (congrFun (congrFun eq z.1) ((split c).symm (z.2, b))) d
      rw [← bit_ok c hx', ← bit_ok c hy', hbits]
    · rw [ite_eq_right h, pow_zero] at hx' hy'
      omega
  card := by
    rw [Row.card_input, W, card_univ,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (split c).toEquiv]
    rw [← pow_mul, ← pow_mul]
    simp [Block, L, Scale.Dir, mul_comm, mul_left_comm, mul_assoc]

/-- Row value equals prepared coefficient by reindexing. -/
theorem eval (x) :
    ((row e g j).eval ((lines g).ext (air x)) : ℚ) = g.coeff (unlane c) x j := by
  rw [Row.eval, Scale.Prepared.coeff]
  push_cast
  apply (reindex e g j).sum
  intro w _
  simp_rw [at_block]
  rw [Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ => ?_
  have t := Equiv.prod_comp (split c).symm.toEquiv
    (fun l => (g.atCell (unlane c) x j (bits e g w) v l : ℚ))
  rw [Fintype.prod_prod_type] at t
  exact t

lemma card_truth : Nat.card Truth ≤ 2 ^ shield 65536 := by
  unfold Truth Scale.Dir
  have hs : Nat.card SignType = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have hb : Nat.card Bool = 2 := by simp
  have hz : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  simp only [Nat.card_fun,Nat.card_fin,hs,hb,hz,shield_eq]
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_mul]
  apply (Nat.pow_le_pow_left (show 3 ≤ 2 ^ 2 by decide) _).trans
  rw [←pow_mul]
  exact Scale.expLe (by decide)

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Seed

end

section

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

/-- Stage with no data. -/
abbrev emptyStage {c : Scale} (value : c.Exterior → ℚ) : Stage c where
  Public := Unit
  Local := Unit
  view _ := ()
  ok _ _ := True
  value _ _ := value

namespace Seed

variable {c : Scale} (g : c.Prepared)

/-- Initial stage: prepared value. -/
abbrev origin := emptyStage (g.eval (unlane c))

/-- Initial potential bound. -/
def big (c : Scale) := c.E * c.s ^ shield 500

variable (D : Alphabet) (dirs : Nat.card D.ty ≤ c.M)

/-- Start progress `1`. -/
abbrev fmt (dirs : Nat.card D.ty ≤ c.M) : Format c where
  n := hi c
  high := le_rfl
  progress := 1
  started := le_rfl
  early := Poly.pos c
  B := Fin g.n
  bases := by rw [Nat.card_fin, one_mul]; exact g.small
  bus_size := by
    rw [width_fin, one_mul, c.h_eq, shield_eq, ← pow_mul]
    exact (((Toll.graph c).of g.small).budget_log (by decide)).cl.limit (by decide)
  D := D
  dirs := dirs
  J := alphabet Unit
  slots := by simp

variable (e : Scale.Dir ↪ D)

include e in
lemma potential (j) (w : Weight) (ha : w.a ≤ c.M) (hb : w.b ≤ c.M) :
    (row e g j).web.potential w ≤ big c := by
  let r := (row e g j).web
  let n := Fintype.card (Fin g.n × First c)
  let l := 12 * L c
  have W : r.W ≤ n * l := by
    unfold r n l; rw [Fintype.card_prod, Fintype.card_fin, Seed.W, mul_assoc g.n]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide)))
  have hv : r.V ≤ (n : ℝ) * l := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have en : r.energy = (n : ℝ) * (l : ℝ) ^ 2 := by
      unfold r Fabric.energy
      simp_rw [load]
      rw [sum_const, nsmul_eq_mul, card_univ]
    rw [en]
    calc
      _ ≤ (n : ℝ) * ((n : ℝ) * (l : ℝ) ^ 2) := by gcongr; exact r.n_le
      _ = _ := by ring
  change w.a * r.W + w.b * r.V ≤ _
  have : 0 ≤ r.V := Real.sqrt_nonneg _
  calc
    _ ≤ (c.M : ℝ) * ((n : ℝ) * l) + (c.M : ℝ) * ((n : ℝ) * l) := by gcongr; exact_mod_cast W
    _ ≤ _ := by
      norm_cast
      unfold n l big
      rw [Fintype.card_prod, Fintype.card_fin, shield_eq]
      have eq : g.n * c.H ≤ c.E * c.s ^ 400 := by
        apply (Nat.mul_le_mul_right _ g.small).trans
        rw [Scale.graphSize, Scale.graphExp, shield_eq]
        apply Nat.div_mul_le_self
      have hM : c.M ≤ c.s := by
        refine le_trans ?_ (show c.S ≤ c.s by rw [c.s_eq]; exact Nat.lt_two_pow_self.le)
        obtain ⟨_,_,a,b,d,e,_⟩ := c.levels; omega
      have hq : 24 ≤ c.s := (le_trans (by decide) c.levels.m).trans hM
      calc
        _ = g.n * (Fintype.card (First c) * L c) * (24 * c.M) := by ring
        _ ≤ (c.E * c.s ^ 400) * (c.s * c.s) := by
          rw [Caps.firstL]
          exact Nat.mul_le_mul eq (Nat.mul_le_mul hq hM)
        _ = c.E * c.s ^ 402 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right c.s_pos (by decide))

lemma room_exp (c : Scale) : c.graphExp ≤ radius c := by
  rw [Scale.graphExp, radius, shield_eq, c.s_eq, c.H_eq, ← pow_mul, ← pow_mul]
  apply Nat.mul_le_mul_left
  apply Scale.expLe
  obtain ⟨_,_,_,_,_,_,a,b,d,_⟩ := c.levels
  omega

/-- Initial header for exponent. -/
def head (dirs : Nat.card D.ty ≤ c.M) (e : Scale.Dir ↪ D)
    (j : c.GraphIndex) : Header (fmt g D dirs) :=
  ⟨graph e g, lines g, ⟨j.val, j.bound.trans (room_exp c)⟩⟩

/-- Job parameters. -/
abbrev Token (c : Scale) := Params c × Bool

/-- Gate description adding lane. -/
abbrev Message (c : Scale) := Token c × First c

/-- Job parameters by exponent and base. -/
def token (j : c.GraphIndex) (v : Fin g.n) : Token c := (params g v, g.flag v j)

/-- Canonical initial file. -/
def make (write : Message c ↪ Word c) (j) (z : Fin g.n × First c) :=
  write (token g j z.1, z.2)

variable (s : Stock (fmt g D dirs))

/-- Local word test (empty statistics). -/
def test (write : Message c ↪ Word c) (z : Token c) (y : First c)
    (box : Unit → Bits c.q) : Mark Empty :=
  (s.o.see (box ()) y = write (z, y), Empty.elim)

/-- Verification job per base. -/
def work (v : Validator c (Token c) Unit Empty) (j : c.GraphIndex) (b : Fin g.n) : c.Job :=
  v.job (token g j b) Empty.elim (fun _ => s.p.loc b)

lemma blockSize (c : Scale) : SizeLog c 2 (Nat.card (Block c)) := by
  rw [Block,card_vector,block,shield_eq]
  exact ((Poly.num c (x := 2000) (by decide)).mul (Poly.le (Poly.dp c))).exp

lemma tokenSize (c : Scale) : SizeLog c 7 (Nat.card (Token c)) := by
  have h : SizeLog c 1 (Nat.card Truth) :=
    ((Poly.num c (x := 65536) (by decide)).exp).of (by simpa only [shield_eq] using card_truth)
  have d : SizeLog c 3 (Nat.card (Scale.Dir → Block c)) := by
    rw [Nat.card_fun,Scale.Dir,Nat.card_fin]
    exact (blockSize c).pow (Poly.num c (by decide))
  have t : SizeLog c 1 (Nat.card (Fin c.dH)) := by
    rw [Nat.card_fin]; exact (Poly.le (Poly.dpH c)).log
  have b : SizeLog c 1 (Nat.card Bool) := (Poly.num c (by simp)).log
  change SizeLog _ _ (Nat.card ((Truth × (Scale.Dir → Block c) × Fin c.dH) × Bool))
  rw [Nat.card_prod,Nat.card_prod,Nat.card_prod]
  exact ((h.mul (d.mul t)).mul b).up (by decide)

lemma firstSize (c : Scale) : SizeLog c 1 (Nat.card (First c)) := by
  rw [Nat.card_eq_fintype_card]
  exact (SizeLog.big c).of (by
    rw [← Caps.firstL]
    exact Nat.le_mul_of_pos_right _ (by unfold L; positivity))

set_option maxHeartbeats 1300000 in
private lemma signed_extend {m n : ℕ} (h : m ≤ n) :
    Gates (fun x : Signed m => (⟨x.val,x.bound.trans h⟩ : Signed n))
      (16 * Nat.clog 2 (2*n+1)) := by
  let i := Nat.clog 2 (2*n+1)
  have hi : 2*n+1 ≤ 2^i := Nat.le_pow_clog (by decide : 1 < 2) _
  have a : Cost (.own (Signed m)) (fun x => Signed.equiv m x) 0 := Cost.own _
  have b := a.map (RadixWire.Gates.fin_val _)
  have e (x : Signed m) : (Signed.equiv m x).val + (n-m) =
      (Signed.equiv n ⟨x.val,x.bound.trans h⟩).val := by
    have := x.bound
    simp only [Signed.equiv, Equiv.coe_fn_mk]
    omega
  have t := RadixWire.Cost.addN (D := .own (Signed m)) (x := fun x => (Signed.equiv m x).val)
    (y := fun _ => n-m) i (fun x => (Signed.equiv m x).isLt.trans_le (by omega))
    (fun _ => by omega) b (Cost.const _ _)
  have u : Cost (.own (Signed m))
      (fun x => (Signed.equiv n ⟨x.val,x.bound.trans h⟩).val) (16*i) :=
    (t.congr e).le (by omega)
  have v : Cost (.own (Signed m))
      (fun x => Signed.equiv n ⟨x.val,x.bound.trans h⟩) (16*i) :=
    RadixWire.Cost.fin (fun x : Signed m => (Signed.equiv n ⟨x.val,x.bound.trans h⟩).isLt) u
  exact v

lemma radiusSize (c : Scale) : SizeLog c 10004 (radius c) :=
  (Toll.graph_log c).mul ((SizeLog.big c).pow (Poly.num c (by decide)))

private def headCost (c : Scale) := 16 * Nat.clog 2 (2 * radius c + 1)

private lemma head_gates (dirs : Nat.card D.ty ≤ c.M) (e : Scale.Dir ↪ D) :
    Gates (head g D dirs e) (headCost c) := by
  let F := fmt g D dirs
  let B := Deck.own c.GraphIndex
  have a : Cost B (fun j => headerTuple F (head g D dirs e j)) (0 + (0 + headCost c)) :=
    (Cost.const B (graph e g)).pair ((Cost.const B (lines g)).pair (signed_extend (room_exp c)))
  exact a.le (by rw [zero_add,zero_add])

private lemma task_cost {A : Type} [Bus A] [Finite (Bus.Pin A)] (task : Bool → A) :
    Gates task (4 * width A) := by
  have h := Cost.itePin ((Cost.own Bool).map Gates.true_eq)
    (Cost.const _ (task true)) (Cost.const _ (task false))
  exact (h.congr (x' := task) (fun b => by cases b <;> rfl)).le (by omega)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxSize 1024 in

/-- Charge flag circuits (part of `Prepared`). -/
lemma gates (v : Validator c (Token c) Unit Empty) :
    Gates (fun p : Unit × c.GraphIndex =>
      (head g D dirs e p.2, True, work g D dirs s v p.2))
      (1 * charge c - 1) := by
  let task (b : Fin g.n) (flag : Bool) :=
    v.job (params g b, flag) Empty.elim (fun _ => s.p.loc b)
  change Gates (fun p : Unit × c.GraphIndex =>
    (head g D dirs e p.2, True, fun b => task b (g.flag b p.2))) _
  let T := Unit × c.GraphIndex
  have x := (Cost.own T).snd
  have h := x.map (head_gates g D dirs e)
  have j : Cost (.own T) (fun p b => task b (g.flag b p.2))
      (Nat.card (Fin g.n) * (c.h^2 + 4 * width c.Job)) := by
    apply Cost.piConst
    intro i
    exact ((x.map (g.gates i)).map (task_cost (task i))).le (by omega)
  refine (h.pair ((Cost.const _ True).pair j)).le ?_
  simp only [zero_add, one_mul, Nat.card_fin]
  apply Nat.le_sub_of_add_le
  have hcost : Poly c 10007 (headCost c) :=
    (Poly.num c (x := 16) (by decide)).mul
      (((Poly.num c (x := 2) (by decide)).log.mul (radiusSize c)).more).cl
  have jcost := ((Toll.hwidth c).pow 2).add
    ((Poly.num c (x := 4) (by decide)).mul (Caps.job_width c))
  have a := (Toll.graph c).of g.small
  exact (((Toll.plain hcost).add (a.mul jcost)).add (Toll.plain (Poly.one c))).shielded (by decide)


set_option maxHeartbeats 2500000 in
set_option synthInstance.maxSize 1024 in
/-- Thus one `Advance` using one slot. -/
lemma start (weight : Weight) (ha : weight.a ≤ c.M) (hb : weight.b ≤ c.M)
    (limit : ℕ) (l : big c ≤ limit) (e : Scale.Dir ↪ D) :
    ∃ s : Stock (fmt g D dirs), Advance (origin g) (s.stage weight limit) 0 1 := by
  obtain ⟨s, w, bot, read⟩ := Stock.create (fmt g D dirs) 0 (Poly.pos c)
    (fun z : Message c => gate e z.1.1 z.1.2 z.2)
    (by change _ ≤ 1 * c.p ^ 20; rw [one_mul, Message, Nat.card_prod]; exact ((tokenSize c).mul (firstSize c)).cl.limit (v := 20) (by decide))
  obtain ⟨v, hv⟩ := Validator.build (test g D dirs s w) (fun z y label =>
    ((s.o.read (label ()) y).map (fun r => (r = w (z, y), Empty.elim))).le (by
      intro
      rw [word, probe, shield_eq, shield_eq]
      exact Nat.pow_le_pow_right (Poly.pos c) (by decide)))
    (Caps.firstSmall c) (by simp) ((tokenSize c).cl.shielded (by decide))
    (by simpa using Nat.succ_le_of_lt (Conjectures.Bsd.FlatsIndstepDeployApiV1.ScaleAux.maxInputs_pos c)) (Poly.pos c)
  have eq (j) : s.row (head g D dirs e j) (make g w j) = row e g j := by
    have h : s.gate ∘ make g w j = (row e g j).gate := funext fun _ => read _
    unfold Stock.row; rw [h]; rfl
  refine ⟨s,
    { Seed := c.GraphIndex
      Secret := (fmt g D dirs).File
      Index := Fin g.n
      tape := s.tape
      need := v.Need (test g D dirs s w)
      valid := fun _ _ j z => z = make g w j
      info := fun _ => head g D dirs e
      hide := fun _ z => z
      jobs := fun _ j => (True, work g D dirs s v j) },
    { width_le := by
        change width c.GraphIndex ≤ _
        rw [one_mul]
        exact (Toll.plain (Caps.signed_width c (Caps.graphExp c))).shielded (by decide)
      count := by
        change Nat.card (Fin g.n) ≤ _
        rw [Nat.card_fin,one_mul]
        exact ((Toll.graph c).of g.small).shielded (by decide)
      before := by
        have := s.p.before s.o
        rw [bot, floorAt, zero_mul, zero_add] at this
        rw [floorAt, zero_add, one_mul]
        exact this
      after := fun _ => by simp [floorAt]
      dict := hv
      gates := gates g D dirs e s v
      view := fun _ => rfl
      ok := ?_
      load := ?_
      test := ?_
      near := ?_ }⟩
  · intro _ _ j z _ h
    change z = _ at h; subst z
    change s.Valid weight limit (head g D dirs e j) _
    refine ⟨thin g, ?_, ?_, ?_, ?_⟩ <;> rw [eq]
    · exact good ..
    · exact small e g j
    · intro z
      rw [load, Caps.L_def]
      change _ ≤ 1 * c.p ^ shield 2001
      rw [one_mul, shield_eq, pow_succ' c.p 2000]
      exact Nat.mul_le_mul_right _ (le_trans (by decide) (Poly.huge c))
    · exact (potential g D e j weight ha hb).trans (by exact_mod_cast l)
  · intro _ _ j _ p _ _
    change (∑ b, (work g D dirs s v j b).uses p) ≤ _
    simp only [work, v.uses, Fintype.sum_unique]
    apply (s.p.charge p).trans
    rw [one_mul, strip, rent]
    exact Nat.div_le_div_left (Nat.pow_le_pow_right (Poly.pos c) (by decide)) (pow_pos (Poly.pos c) _)
  · intro _ u j d x _ need
    change v.Need (test g D dirs s w) d at need
    change audit d x u (True, work g D dirs s v j) = yes (s.tape.get u = make g w j)
    rw [audit, ite_eq_left trivial]
    unfold Validator.Need at need
    simp_rw [work, need, cast_bitSign]
    rw [prod_yes]
    apply congrArg yes
    simp only [Claims, test]
    apply propext
    constructor
    · intro h; funext ⟨b, y⟩; exact (h b).1 y
    · exact fun h b => ⟨fun y => congrFun h (b, y), fun k => k.elim⟩
  · intro _ _ x _
    simp only [Draft.pay, Stock.stage]
    simp_rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), Stock.value, eq]
    dsimp only [head]
    suffices (g.eval (unlane c) x) = _ from this ▸ NearV3.refl _
    exact sum_congr rfl fun j _ => congrArg (_ * ·) (eval e g j x).symm

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Seed

end

section

/-! Extension chain. -/

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

variable {c : Scale} {s t u : Stage c} {n l : ℕ}

lemma charge_limit (c : Scale) {n : ℕ} (hn : n ≤ c.p) : n * charge c ≤ c.E :=
  ((Toll.sh c 1000000000).left (Poly.le hn)).out.trans (Caps.toll_le c (by decide))

lemma scratch_limit (c : Scale) {n : ℕ} (hn : n ≤ c.p) :
    c.pageCount * floorAt c n * c.q ≤ c.E := by
  have e : floorAt c n * c.p ^ 12 ≤ c.T ^ 2 := by
    rw [floorAt,strip,mul_comm n,mul_assoc]
    refine le_trans ?_ (Nat.div_mul_le_self (c.T ^ 2) (c.p ^ 13))
    apply Nat.mul_le_mul_left
    rw [pow_succ' c.p 12]
    exact Nat.mul_le_mul_right _ hn
  apply le_of_mul_le_mul_right _ (pow_pos (Poly.pos c) 12)
  calc
    _ = c.pageCount * (floorAt c n * c.p ^ 12) * c.q := by ring
    _ ≤ c.pageCount * c.T ^ 2 * c.q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
    _ ≤ _ := by
      rw [Caps.pages, mul_comm c.E]
      exact Nat.mul_le_mul_right _
        (((Poly.num c (x := 2) (by decide)).mul (Poly.le (Caps.kp c))).limit (by decide))

private lemma serialGates {A B C I J K L : Type} [Bus A] [Bus B] [Bus C] [Bus I] [Bus J]
    {F : A × I → B × Prop × (K → c.Job)}
    {G : B × J → C × Prop × (L → c.Job)}
    {m r : ℕ} (hf : Gates F m) (hg : Gates G r) :
    Gates (fun p : A × I × J =>
      let a := F (p.1, p.2.1)
      let b := G (a.1, p.2.2)
      (b.1, serialTest a.2 b.2)) (m + (r + 1)) := by
  let T := A × I × J
  let a := fun p : T => F (p.1, p.2.1)
  let b := fun p : T => G ((a p).1, p.2.2)
  let D := Deck.own T
  have p := Cost.own T
  have ha : Cost D a m := ((p.fst.pair p.snd.fst).map hf).le (le_of_eq (zero_add _))
  have z := Cost.last D a
  have hb : Cost (D.add a) b r :=
    ((z.fst.pair (p.snd.snd.weaken a)).map hg).le (le_of_eq (zero_add _))
  apply Cost.bind ha
  apply Cost.bind hb
  have y := Cost.last (D.add a) b
  have x := z.weaken b
  have yes := x.snd.fst.andProp y.snd.fst
  have arr := (x.snd.snd.pair y.snd.snd).map concat_gates
  exact y.fst.pair (yes.pair arr)


namespace Draft

variable {v : Draft s t} {w : Draft t u}
  (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c))

/-- Compose protocols on consecutive slot ranges: both choices, both sets of jobs. -/
abbrev append (hv : v.Sound 0 n (quality c n)) (hw : w.Sound n l (aim c)) : Draft s u where
  Seed := v.Seed × w.Seed
  Secret := v.Secret × w.Secret
  Index := v.Index ⊕ w.Index
  tape := v.tape.join w.tape (by simpa using hv.before) hw.after
  need d := v.need d ∧ w.need d
  valid a b i j := v.valid a b i.1 j.1 ∧ w.valid (v.info a i.1) (v.hide b j.1) i.2 j.2
  info a i := w.info (v.info a i.1) i.2
  hide b j := w.hide (v.hide b j.1) j.2
  jobs a i := serialTest (v.jobs a i.1) (w.jobs (v.info a i.1) i.2)

lemma pay_next (a b x) (ok : s.ok a b) (i j) :
    NearV3 (aim c) (v.pay a b x i j)
      (∑ k, ∑ r, (append hv hw).pay a b x (i, k) (j, r)) := by
  by_cases h : v.valid a b i j
  · simpa [pay, append, h] using hw.near (v.info a i) (v.hide b j) x (hv.ok _ _ _ _ ok h)
  simp [pay, h, NearV3.refl]

variable (np : 0 < n) (lp : 0 < l) (fits : n + l ≤ c.p)

include np lp fits

/-- Summing new error over old public and private choices has limited precision cost (log
counts fit). Combining with existing error costs one more bit. -/
lemma next_near (a b x) (ok : s.ok a b) :
    NearV3 (quality c (n + l)) (s.value a b x)
      (∑ i, ∑ j, (append hv hw).pay a b x i j) := by
  change NearV3 _ _ (∑ i : v.Seed × w.Seed, ∑ j : v.Secret × w.Secret,
    (append hv hw).pay a b x i j)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := v.Secret)]
  refine (hv.near _ _ x ok).trans (n := quality c n) ?_ ?_
  · refine NearV3.sum (m := quality c n + Nat.clog 2 (Nat.card v.Seed)) (fun i => ?_) le_rfl
    rw [sum_comm]
    refine NearV3.sum (pay_next hv hw a b x ok i) ?_
    have ha : Nat.clog 2 (Nat.card v.Seed) ≤ c.E := by
      exact Nat.clog_le_of_le_pow ((Bus.card v.Seed).trans
        (Scale.expLe (hv.width_le.trans (charge_limit c (by omega)))))
    have hb : Nat.clog 2 (Nat.card v.Secret) ≤ c.E := by
      rw [v.tape.card]
      apply Nat.clog_le_of_le_pow
      exact Scale.expLe ((v.tape.fee_le hv.before).trans (scratch_limit c (by omega)))
    have hc : 2 * c.E ≤ 32 * c.r * c.E := Nat.mul_le_mul_right _ (by have := c.r_large; omega)
    unfold quality aim
    rw [show 64 * c.r * c.E = 2 * (32 * c.r * c.E) by ring]
    omega
  · have : n < 32 * c.r * c.E := by
      have h := Caps.pE c
      have he := c.energy_pos
      have h₁ : 2 * c.E ≤ 32 * c.r * c.E :=
        Nat.mul_le_mul_right _ (by have := c.r_large; omega)
      omega
    unfold quality; omega

lemma append_sound : (append hv hw).Sound 0 (n + l) (quality c (n + l)) where
  width_le := by
    change width (v.Seed × w.Seed) ≤ _
    rw [width_prod, add_mul]
    exact Nat.add_le_add hv.width_le hw.width_le
  count := by
    change Nat.card (v.Index ⊕ w.Index) ≤ _
    rw [Nat.card_sum, add_mul]
    exact Nat.add_le_add hv.count hw.count
  before := by
    rw [zero_add]
    exact v.tape.before_join w.tape (by simpa using hv.before) hw.after
      (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) hw.before
  after _ := by unfold floorAt; simp
  dict := by
    have d : Reserved 0 n v.need := by simpa using hv.dict
    rw [zero_add]; exact d.and hw.dict
  gates := by
    change Gates (fun p : s.Public × v.Seed × w.Seed =>
      let a := v.plan (p.1, p.2.1)
      let b := w.plan (a.1, p.2.2)
      (b.1, serialTest a.2 b.2)) _
    apply (serialGates hv.gates hw.gates).le
    have : 0 < charge c := Caps.poll_pos _ _
    have : 0 < n * charge c := by positivity
    have : 0 < l * charge c := by positivity
    rw [add_mul]; omega
  view z := by rw [hw.view, hv.view]; rfl
  ok a b i j h e := hw.ok _ _ _ _ (hv.ok _ _ _ _ h e.1) e.2
  load a b i j p h e := by
    rw [show (append hv hw).jobs a i = serialTest (v.jobs a i.1) (w.jobs _ i.2) from rfl,
      rent_serial, add_mul]
    exact Nat.add_le_add (hv.load _ _ _ _ p h e.1)
      (hw.load _ _ _ _ p (hv.ok _ _ _ _ h e.1) e.2)
  test a z i d x h keys := by
    dsimp only [append]
    rw [audit_serial, hv.test a z i.1 d x h keys.1, Tape.get_join]
    -- If earlier protocol rejects we get zero; if accepts, the appended protocol starts
    -- from valid data.
    by_cases e : v.valid a (s.view z) i.1 (v.tape.get z)
    · rw [← hv.view]
      have ok : t.ok (v.info a i.1) (t.view z) := by
        rw [hv.view]
        exact hv.ok _ _ _ _ h e
      rw [hw.test _ z i.2 d x ok keys.2]
      simp [yes, e]
    · simp [yes, e]
  near := next_near hv hw np lp fits

end Draft

lemma Advance.run (e : Advance s t 0 n) (np : 0 < n) : Run s t n := by
  obtain ⟨v, h⟩ := e
  exact ⟨np, v, { h with near := fun a b x ok => (h.near _ _ x ok).mono (by
    unfold quality aim
    rw [show 64 * c.r * c.E = 2 * (32 * c.r * c.E) by ring]; omega) }⟩

/-- Extend run by one expansion step. -/
lemma Run.trans (e : Run s t n) (h : Advance t u n l) (lp : 0 < l) (fits : n + l ≤ c.p) :
    Run s u (n + l) := by
  obtain ⟨np, v, hv⟩ := e
  obtain ⟨w, hw⟩ := h
  exact ⟨by omega, Draft.append hv hw, Draft.append_sound hv hw np lp fits⟩

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end

section

/-! Interfacing iteration and terminal pass. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit

variable (c : Scale)

/-- Final potential (hence width) bound needed. -/
def target := c.E / c.r ^ shield 4000

/-- Can expand any prepared network to a stage with target potential and leave room for two
final slots. -/
def Compressed : Prop :=
  ∀ g : c.Prepared, ∃ (f : Format c) (s : Stock f) (w : Weight) (n : ℕ),
    n + 2 ≤ c.p ∧ Run (Seed.origin g) (s.stage w (target c)) n

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

end
end
end

section
/- SPDX-License-Identifier: Apache-2.0
Adapted to the registered Euclidean induction interfaces from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2.
OAI/NumberTheory/HeckeWeil/Flats/Press/
Order, Prefix.
https://www.apache.org/licenses/LICENSE-2.0 -/
noncomputable section
open Conjectures.Bsd.PatchUpperFaithfulV3.V3
open Conjectures.Bsd.UpperFlatsV1
open Conjectures.Bsd.ShaFlatsIndstepV1

section

/-! Forming tasks from circuit-generated orders. -/

open Finset

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Circuit Classical

/-- Exponent, public filter, jobs. -/
abbrev Order (c : Scale) (I : Type) :=
  Signed c.shellExp × Prop × (I → c.Job)

variable {c : Scale} {I : Type} [Fintype I]

/-- Contribution of one order and scratch. -/
def assess (d : c.Dictionary) (x : c.Exterior) (a : Order c I) (u : c.Scratch) :=
  2 ^ a.1.val * audit d x u a.2

namespace Order

variable (d : c.Dictionary) (x : c.Exterior) (a : Order c I)

/-- Enumerate jobs for roster. -/
def list : c.Roster (Nat.card I) :=
  ⟨fun i => a.2.2 ((Finite.equivFin I).symm i), a.1⟩

/-- Output after filter. -/
def output : Option (c.Roster (Nat.card I)) :=
  if a.2.1 then some a.list else none

lemma value : a.output.elim 0 (fun r => r.eval d x) = ∑ u, assess d x a u := by
  by_cases h : a.2.1
  · simp only [output, ite_eq_left h, Option.elim_some, Scale.Roster.eval, list,
      assess, audit, mul_sum]
    refine sum_congr rfl fun u _ => congrArg (_ * ·) ?_
    exact Fintype.prod_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)
  · simp [output, h, assess, audit]

/-- Planning budget before final encoding. -/
def budget (c : Scale) := toll c (shield 2000000000)

open Conjectures.Bsd.FlatsIndstepDeployApiV1 (dec sum_dec)

private lemma roomBudget {u x : ℕ} (h : Toll c u x) (hu : u ≤ 1000000000000000000) :
    x ≤ c.taskCost := by
  rw [Scale.taskCost,Nat.le_div_iff_mul_le (pow_pos (by rw [c.J_eq];positivity) _)]
  apply (Nat.mul_le_mul_right _ h.asPower).trans
  rw [mul_assoc]
  apply le_trans _ (Nat.div_mul_le_self c.E c.H)
  apply Nat.mul_le_mul_left
  rw [c.J_eq,c.p_eq,c.H_eq,←pow_mul,←pow_mul,←pow_add]
  apply Scale.expLe
  have he := Nat.mul_le_mul_left c.dp hu
  have hj := c.levels.j
  have hh := c.dH_eq
  rw [mul_comm c.dp 1000000000000000000] at he
  omega

private lemma widthRoster (n : ℕ) (hn : n ≤ budget c) :
    Toll c 2000020000 (width (Option (c.Roster n))) := by
  rw [widthOption]
  change Toll c _ (width ((Fin n → c.Job) × Signed c.shellExp) + 1)
  rw [width_prod,width_fun,Nat.card_fin]
  have hn' := (Toll.sh c 2000000000).of hn
  have h₁ := hn'.mul (Caps.job_width c)
  have h₂ := Toll.plain (Caps.signed_width c (Caps.shellExp c))
  exact ((h₁.add h₂).add (Toll.plain (Poly.one c))).up (by decide)

private lemma emitGate {A : Type} [Bus A] [Finite (Bus.Pin A)]
    (order : A → Order c I) (g : Gates order (budget c)) :
    Gates (fun z : Option A =>
      if h : z.isSome then (let a := order (z.get h); a.output) else none)
      (0 + (budget c + 4 * width (Option (c.Roster (Nat.card I))) + 0) +
        4 * width (Option (c.Roster (Nat.card I)))) := by
  let D := Deck.own (Option A)
  have hz := Cost.own (Option A)
  have hp : Cost D (fun s => s.isSome = true) 0 := hz.isSomeWire
  apply Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.ditePin
    (fun s h => (order (s.get h)).output) (fun _ _ => none) hp _ (Cost.const _ _)
  let S := {s : Option A // s.isSome = true}
  let T := Conjectures.Bsd.FlatsIndstepDeployApiV1.deckPull D (@Subtype.val (Option A)
    (fun s => s.isSome = true))
  have z : Cost T (fun s : S => s.val) 0 :=
    Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.pull hz Subtype.val
  have w : Cost T (fun s : S => s.val.get s.2) 0 :=
    Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.get (fun s => s.2) z
  have a : Cost T (fun s : S => order (s.val.get s.2)) (budget c) :=
    (w.map g).le (le_of_eq (zero_add _))
  apply a.bind
  let v := fun s : S => order (s.val.get s.2)
  have hb := Cost.last T v
  have jobs : Cost (T.add v) (fun s => (v s).list.jobs) 0 :=
    Cost.piZero fun i => hb.snd.snd.eval ((Finite.equivFin I).symm i)
  have r : Cost (T.add v) (fun s => (v s).list) 0 := jobs.pair hb.fst
  exact (Cost.itePin hb.snd.fst r.someFree (Cost.const _ none)).le (by omega)

private lemma runGate {A : Type} [Bus A] [Finite (Bus.Pin A)] [Ready A]
    (order : A → Order c I) (short : width A ≤ budget c) (count : Nat.card I ≤ budget c)
    (g : Gates order (budget c)) :
    Gates (fun x => let z := dec short x
                    if h : z.isSome then (let a := order (z.get h); a.output) else none)
      c.taskCost := by
  have a := Conjectures.Bsd.FlatsIndstepDeployApiV1.GatesAux.dec_bound short
  apply (a.comp (emitGate order g)).le
  simp only [zero_add,add_zero]
  have b := Toll.sh c 2000000000
  have u := ((widthRoster (Nat.card I) count).left (Poly.num c (x := 4) (by decide)))
  have e := ((Toll.plain (Poly.one c)).add b).left
    (Poly.num c (x := 2 ^ 24) (by decide))
  exact roomBudget (e.add ((b.add u).add u)) (by decide)

/-- Implement a sum over letters of a typed seed alphabet: encode/decode, convert to
optional roster. For quota it suffices to handle one scratch with nonzero assessment. -/
lemma tasks {A : Type} [Fintype A] [Bus A] [Finite (Bus.Pin A)] [Ready A]
    (order : A → Order c I)
    (short : width A ≤ budget c)
    (count : Nat.card I ≤ budget c)
    (gates : Gates order (budget c))
    (load : ∀ b x u p, assess d x (order b) u ≠ 0 →
      (∑ i, ((order b).2.2 i).uses p) ≤ c.quota) :
    ∃ t : c.Tasks, ∀ x, t.eval x = ∑ b, ∑ u, assess d x (order b) u := by
  let emit := fun z : Option A =>
    if h : z.isSome then (let a := order (z.get h); a.output) else none
  refine ⟨{
    dictionary := d
    n := Nat.card I
    small := roomBudget ((Toll.sh c 2000000000).of count) (by decide)
    bits := budget c
    short := roomBudget (Toll.sh c 2000000000) (by decide)
    plan := fun b => let z := dec short b; emit z
    gates := runGate order short count gates
    uses := ?_
  }, ?_⟩
  · intro bits r x p eqn nz
    change emit (dec short bits) = _ at eqn
    cases h : dec short bits with
    | none => simp [h, emit] at eqn
    | some b =>
      have out : (order b).output = some r := by simpa [h, emit] using eqn
      have ne : (∑ u, assess d x (order b) u) ≠ 0 := by
        rw [← value, out]; exact nz
      obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero ne
      have e : (order b).list = r := by
        unfold output at out
        split at out
        · exact Option.some.inj out
        · contradiction
      rw [← e]
      exact (Fintype.sum_equiv (Finite.equivFin I).symm _ _ (fun _ => rfl)).trans_le
        (load b x u p hu)
  · intro x
    exact (sum_dec short (fun z => (emit z).elim 0 (fun r => r.eval d x)) rfl).trans
      (sum_congr rfl (fun b _ => value d x (order b)))

end Order

namespace Tape

variable {A B : Type} [Fintype A] [Fintype B] (t : Tape c A) (s : Tape c B) {m : ℕ}

/-- Sum one evaluation fiber, with exponent normalization. -/
lemma account (ht : t.Before m) (hs : s.After m) (a : A) (f : c.Scratch → ℚ) (g : B → ℚ)
    (matchup : ∀ u, t.get u = a →
      f u = 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g (s.get u)) :
    (∑ u ∈ univ.filter (fun u => t.get u = a), f u) = ∑ b, g b := by
  rw [← sum_fiberwise _ s.get]
  refine sum_congr rfl fun b _ => ?_
  rw [filter_filter]
  let z := 2 ^ ((t.fee : ℤ) + s.fee - volume c) * g b
  rw [sum_congr (g := fun _ => z) rfl]
  · have h := (t.join s ht hs).uniform (a, b) z
    simp only [get_join, Prod.mk.injEq, fee_join, ← sum_filter] at h
    rw [h]; dsimp only [z]
    rw [← mul_assoc, ← zpow_add₀ (by decide)]
    push_cast
    rw [show _ - (_ + _) + (_ + _ - _) = (0 : ℤ) from
      sub_add_sub_cancel _ _ _ |>.trans (sub_self _)]
    simp
  · intro u hu
    obtain ⟨_, e, h⟩ := mem_filter.mp hu
    rw [matchup _ e, h]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.Tape

end

section

/-! Unkeyed cumulative packing and its local certificate. -/

namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl

open scoped Classical

variable {I : Type} [Fintype I] {d : ℕ}

/-- Range for offsets. -/
abbrev Span (I : Type) (d : ℕ) := Fin (Nat.card I * d + 1)

/-- Rank-order cumulative offsets (exclusive cumulative). Both a public circuit when on arcs, and
locally checkable by private jobs when on lanes. -/
def spool (w : I → Fin d) : I → Span I d :=
  Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.offset (fun i => ((), w i))

namespace spool

variable (w : I → Fin d)

lemma fits (i) : (spool w i).val + (w i).val ≤ ∑ j, (w j).val := by
  simpa [spool] using Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.offset_end (fun i => ((), w i)) i

lemma inj {i j} {k l : ℕ} (hi : k < (w i).val) (hj : l < (w j).val)
    (e : (spool w i).val + k = (spool w j).val + l) : i = j ∧ k = l :=
  Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.offset_inj (i := i) (j := j) (fun i => ((), w i)) rfl hi hj e

/-- Rank in cumulative order. -/
def rank (i : I) := ((Finite.equivFin I) i).val

/-- Predecessor (self at first). -/
def prev (i : I) : I :=
  (Finite.equivFin I).symm ⟨rank i - 1, lt_of_le_of_lt (Nat.sub_le ..) ((Finite.equivFin I) i).isLt⟩

lemma prev_rank (i : I) : rank (prev i) = rank i - 1 := by simp [rank, prev]

/-- Exclusive offset from predecessor, resetting at first (fallback on overflow). -/
def step (i : I) (last : Span I d) (wLast : Fin d) : Span I d :=
  if rank i = 0 then 0 else
    let v := last.val + wLast.val
    if h : v < Nat.card I * d + 1 then ⟨v, h⟩ else 0

lemma step_eq (i : I) :
    step i (spool w (prev i)) (w (prev i)) = spool w i := by
  unfold step
  split
  · rename_i h
    unfold rank at h
    exact Fin.ext (by simp [spool, Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.offset, Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.charge, h])
  · rename_i h
    have : rank (prev i) + 1 = rank i := by rw [prev_rank]; omega
    unfold rank at this
    have he := Conjectures.Bsd.FlatsIndstepDeployApiV1.Seg.charge_step (fun i => ((), w i)) (prev i) ()
    rw [this, ite_eq_left rfl] at he
    change (spool w i).val = (spool w (prev i)).val + (w (prev i)).val at he
    simp only [← he, dite_eq_left (spool w i).isLt]

lemma unique (x : I → Span I d) (e : ∀ i, x i = step i (x (prev i)) (w (prev i))) (i) :
    x i = spool w i := by
  refine (measure rank).wf.induction (C := fun j => x j = spool w j) i ?_
  · intro i ih
    rw [e i, ← step_eq w i]
    by_cases h : rank i = 0
    · simp [step, h]
    · rw [ih (prev i) (show rank (prev i) < rank i by rw [prev_rank]; omega)]

end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl.spool

end
end
end

section
/- Elementary natural number circuits with simultaneous size and price estimates. -/
noncomputable section
namespace Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
open Conjectures.Bsd.FlatsIndstepDeployApiV1 (span span_le_of_lt)

structure DigitCost (c : Scale) {σ : Type} (D : Deck σ) (m n : ℕ) (x : σ → ℕ) : Prop where
  bits : ∀ s, x s < 2 ^ (c.p ^ m)
  gate : Cost D x (c.p ^ n)

namespace DigitCost
variable {c : Scale} {σ : Type} {D : Deck σ} {m n u v a : ℕ} {x y : σ → ℕ}

lemma constant (D : Deck σ) (h : SizeLog c m a) :
    DigitCost c D (m+1) 0 (fun _ => a) :=
  ⟨fun _ => Nat.lt_of_succ_le h.more.out, (Cost.const _ a).le (Nat.zero_le _)⟩

lemma wire (h : Cost D x 0) (hm : SizeLog c m a) (hx : ∀ s, x s < a) :
    DigitCost c D m 0 x :=
  ⟨fun s => (hx s).trans_le hm.out, h.le (Nat.zero_le _)⟩

lemma finite (h : DigitCost c D m n x) (z : σ → Fin a) (eqn : ∀ s, x s = (z s).val) :
    Cost D z (c.p ^ n) := by
  have e : Cost D (fun s => (z s).val) (c.p ^ n) := h.gate.congr eqn
  exact RadixWire.Cost.fin (fun s => (z s).isLt) e

variable [Finite σ]

lemma span_bound (hx : DigitCost c D m n x) : Poly c m (span x) :=
  span_le_of_lt hx.bits

lemma plus (hx : DigitCost c D m n x) (hy : DigitCost c D u v y) :
    DigitCost c D (max m u + 1) (max (max n v + 1) (1 + max m u) + 1) (fun s => x s + y s) := by
  constructor
  · intro s
    have e := Nat.add_lt_add (hx.bits s) (hy.bits s)
    refine e.trans_le ?_
    apply Scale.expAdd le_rfl le_rfl <;>
      apply Nat.pow_lt_pow_right (Poly.two c) <;> omega
  · apply (Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.addNat hx.gate hy.gate).le
    have hs : Poly c (max m u) (max (span x) (span y)) :=
      max_le (hx.span_bound.limit (le_max_left _ _)) (hy.span_bound.limit (le_max_right _ _))
    exact (((Poly.unit c n).add (Poly.unit c v)).add
      ((Poly.num c (x := 16) (by decide)).mul hs)).out

private lemma division (hx : DigitCost c D m n x) (hy : DigitCost c D u v y) :
    c.p ^ n + c.p ^ v + span x * (shield 65536 * (1 + span x + span y)) ≤
      c.p ^ (max (max n v + 1) (m + (1 + (max (max 0 m + 1) u + 1))) + 1) := by
  have a := ((Poly.one c).add hx.span_bound).add hy.span_bound
  have b : Poly c 1 (shield 65536) := by rw [shield_eq]; exact Poly.num _ (by decide)
  exact (((Poly.unit c n).add (Poly.unit c v)).add (hx.span_bound.mul (b.mul a))).out

lemma quot (hx : DigitCost c D m n x) (hy : DigitCost c D u v y) :
    DigitCost c D m (max (max n v + 1) (m + (1 + (max (max 0 m + 1) u + 1))) + 1)
      (fun s => x s / y s) :=
  ⟨fun s => (Nat.div_le_self _ _).trans_lt (hx.bits s),
   (Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.divNat hx.gate hy.gate).le (hx.division hy)⟩

lemma remainder (hx : DigitCost c D m n x) (hy : DigitCost c D u v y) :
    DigitCost c D m (max (max n v + 1) (m + (1 + (max (max 0 m + 1) u + 1))) + 1)
      (fun s => x s % y s) :=
  ⟨fun s => (Nat.mod_le _ _).trans_lt (hx.bits s),
   (Conjectures.Bsd.FlatsIndstepDeployApiV1.CostAux.modNat hx.gate hy.gate).le (hx.division hy)⟩

end DigitCost
end Conjectures.Bsd.ShaFlatsIndstepV1.PressStarEucl
end
end
