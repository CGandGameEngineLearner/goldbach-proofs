import Conjectures.Bsd.UpperSsFlatsBarrierV3.G01BillEnergyRates

/-!
`Press/Geo` Track G03a: `Probe`, `Diffuse`, `Bundle`.
Verbatim port of `OAI/NumberTheory/HeckeWeil/Flats/Press/Geo/{Probe,Diffuse,Bundle}.lean`.
-/

noncomputable section

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo.Refresh

open scoped Classical BigOperators
open Finset Filter
open Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
open Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo
open Conjectures.Bsd.UpperFlatsV1
open ErhDzBsd.NumberTheory.Transcendence.Schanuel.TensorPrice

/-! ## 1. Probe (`Press/Geo/Probe.lean`) -/

section ProbeSec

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

end ProbeSec

/-! ## 2. Diffuse (`Press/Geo/Diffuse.lean`) -/

section DiffuseSec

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

end DiffuseSec

/-! ## 3. Bundle (`Press/Geo/Bundle.lean`) -/

section BundleSec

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

end BundleSec

end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press.Geo.Refresh
