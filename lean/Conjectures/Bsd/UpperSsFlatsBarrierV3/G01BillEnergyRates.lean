import Conjectures.Bsd.UpperSsFlatsBarrierV3.P01LaneNetPatternTechnique

/-!
`Press/Geo` Track G01: `Bill`, `Energy`, `Rates`.
Verbatim port of `OAI/NumberTheory/HeckeWeil/Flats/Press/Geo/{Bill,Energy,Rates}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo

open scoped Classical BigOperators
open Finset Filter
open Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

/-! ## 1. Bill (`Press/Geo/Bill.lean`) -/

section BillSec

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

/-! ### Local estimates -/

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

/-! ### Global estimates -/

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

end BillSec

/-! ## 2. Energy (`Press/Geo/Energy.lean`) -/

section EnergySec

/-- Deviation scale, going to zero. -/
def delta (k : ℕ) : ℝ := √(8 * (9 * ((k : ℝ) + 1)) / 2 ^ k)

lemma delta0 k : 0 ≤ delta k := Real.sqrt_nonneg _

lemma sq_sum {α : Type} (s : Finset α) (x : α → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, x i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) x

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype D'] [Fintype B] [Fintype Y] [AddCommGroup Y]
  {f : Fabric D B (Y × Vec k)} {p : Pattern g k D D' B Y}
  {r G : ℝ} (bill : Bill f p r G) (good : f.Good) (mix : f.Mixed)
  {fee : Box g B Y → Fee g} {A tax : ℕ}
  (fair : ∀ z, Fair A tax (p.layout z.1) (p.ask f z) (fee z))
  {f' : Fabric D' (CellBase g B) Y} (outcome : p.Outcome f fee f')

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

section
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

end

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

end EnergySec

/-! ## 3. Rates (`Press/Geo/Rates.lean`) -/

section RatesSec

variable {g : Shape} {k : ℕ} {D D' B Y : Type}
  [Fintype D] [Fintype D'] [Fintype B] [Fintype Y] [AddCommGroup Y]
  {f : Fabric D B (Y × Vec k)} {p : Pattern g k D D' B Y}
  {r G : ℝ} (bill : Bill f p r G) (good : f.Good) (mix : f.Mixed)
  {fee : Box g B Y → Fee g} {A tax : ℕ}
  (fair : ∀ z, Fair A tax (p.layout z.1) (p.ask f z) (fee z))
  {f' : Fabric D' (CellBase g B) Y} (outcome : p.Outcome f fee f')

section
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

include good mix fair outcome in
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

end

/-! ### New potential as function of old W, V and costs -/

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

end RatesSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo
