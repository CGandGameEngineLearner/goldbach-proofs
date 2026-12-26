import Mathlib
import Conjectures.Bsd.ClosureShaFlatsIndstepV1
import Conjectures.Bsd.UpperSsFlatsBarrierV3.P01LaneNetPatternTechnique

/-!
Ported with Apache-2.0 attribution from `openai/math` at commit
`25d68c071b4859f800ddbe07a3d51f37830104d2`:
`OAI/NumberTheory/HeckeWeil/Flats/Press/{Walsh,Greedy,Deck,Discrepancy,Page,Group,Row,Pack,Tile,Score}.lean`.
-/

noncomputable section

open Finset
open Conjectures.Bsd.ShaFlatsIndstepV1

namespace Conjectures.Bsd.UpperSsFlatsBarrierV3.Press

/-! ## 1. Walsh -/
section WalshSec

namespace Walsh

variable {k l : ℕ}

/-- Sign character. -/
def flipB (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

lemma flip_add (a b : ZMod 2) : flipB (a + b) = flipB a * flipB b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [flipB, CharTwo.add_self_eq_zero]

/-- Binary dot product. -/
def dot (x y : Vec k) : ZMod 2 := ∑ i, x i * y i

/-- Character indexed by lane `x`. -/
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

/-- Unnormalized Walsh transform. -/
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

/-- Correlation as inverse transform of squared coefficients. -/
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

/-- Character sum on a subgroup. -/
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

end Walsh
end WalshSec

/-! ## 2. Greedy -/
section GreedySec

namespace Mix

open Walsh

variable {n h k l : ℕ}

/-- Penalty at level `u` on a Walsh character: size of packet if character trivial on packet
subspace, else zero. -/
def loss (m : Mix n h k l) (u : ℕ) (w : Lane n l) : ℝ :=
  ∑ i ∈ packet u 0, ch w (m.get (0, i))

/-- Total penalty on character. -/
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
    rcases bit_cases (x.2 i) with h | h <;> rcases bit_cases (y.2 i) with g | g
    · simp [shear, h, g]
    · simp only [shear, Pi.add_apply, Prod.snd_add, h, g, zero_add, one_ne_zero, ↓reduceIte]
      abel
    · simp only [shear, Pi.add_apply, Prod.snd_add, h, g, add_zero, one_ne_zero, ↓reduceIte]
      abel
    · simp only [shear, Pi.add_apply, Prod.snd_add, h, g, CharTwo.add_self_eq_zero, one_ne_zero, ↓reduceIte]
      calc x + y = (x + y) + (a + a) := by rw [sqL a, add_zero]
        _ = (x + a) + (y + a) := by abel

/-- When adding bit `i` to packet, choose its basis image as `m.get b`. Extending the packet
level multiplies penalty by `1` plus the character on this vector. -/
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

/-- For nonzero frequency, sum of character over candidate images is nonpositive (complement
of a subspace). -/
private lemma half {w : Lane n l} (hw : w ≠ 0) :
    ∑ b : L h l k with b.2 i ≠ 0, ch w (m.get b) ≤ 0 := by
  have eq : ∑ b, ch w (m.get b) = 0 :=
    (Equiv.sum_comp m.get.toEquiv (ch w)).trans (ch_vanish hw)
  have hp : 0 ≤ ∑ b : L h l k with b.2 i = 0, ch w (m.get b) :=
    ch_positive _ (by intro b hb x; simp [(mem_filter.mp hb).2]) _ (by simp [ch_add])
  exact (le_add_of_nonneg_left hp).trans ((sum_filter_add_sum_filter_not _ _ _).trans eq).le

open scoped Classical in
/-- Nonzero frequencies. -/
def freqs (n l : ℕ) : Finset (Lane n l) := univ.erase 0

variable (p : Lane n l → ℝ) (hp : ∀ w, 0 ≤ p w)
include hp

/-- Thus can avoid increasing weighted penalty. -/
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

/-- Weighted average total penalty at most `k+1`, for any nonnegative weights on nonzero
frequencies. -/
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

end Mix
end GreedySec

/-! ## 3. Deck -/
section DeckSec

open Real

namespace Mix

variable {n h k l : ℕ}

/-- Size for short deck. -/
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

/-- Bound total weight after `N` rounds weighting `greedy` by exponential of accumulated
penalty times rate. -/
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

/-- Short deck with low average total penalty for each nonzero frequency (bound individual
weight by total). -/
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

end Mix
end DeckSec

/-! ## 4. Discrepancy -/
section DiscrepancySec

namespace Mix

open Walsh

variable {n h k l : ℕ}

variable (m : Mix n h k l)

/-- Packet mass. -/
def mass (f : Lane n l → ℝ) (y : Lane h l) (u : ℕ) (r : Vec k) : ℝ :=
  ∑ i ∈ packet u r, f (m.get (y, i))

/-- Sum squared packet mass over all levels. -/
def dispersion (f : Lane n l → ℝ) : ℝ :=
  ∑ u ∈ range (k + 1), ∑ y, ∑ r ∈ heads k u, m.mass f y u r ^ 2

/-- Center by lane average. -/
def center (f : Lane n l → ℝ) : Lane n l → ℝ := fun x =>
  f x - (∑ z, f z) / Fintype.card (Lane n l)

/-- Thus, on centered function: squared errors forecasting from mean. -/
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

/-- Dispersion is energy weighted by total penalty. Each level via correlation at the shifts
comprising the packet subspace. -/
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

/-- Short deck of mixers with low average total penalty on each nontrivial character. -/
def deck (he : n = h + k) (l : ℕ) : Fin (rounds n k l) → Mix n h k l :=
  (short_deck he).choose

/-- Applying to centered function, averaging over deck where average penalty is controlled
away from zero frequency. -/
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

end Mix
end DiscrepancySec

/-! ## 5. Page -/
section PageSec

open scoped Classical

variable {I J K : Type}

/-- Reindexing witness for finite sums. -/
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

/-- Cartesian product. -/
def grid {T : I → Type} (s : ∀ i, Finset (T i)) := Fintype.piFinset s

@[simp] lemma mem_grid {T : I → Type} {s : ∀ i, Finset (T i)} {x} :
    x ∈ grid s ↔ ∀ i, x i ∈ s i := Fintype.mem_piFinset

lemma card_grid {T : I → Type} (s : ∀ i, Finset (T i)) :
    #(grid s) = ∏ i, #(s i) := Fintype.card_piFinset _

lemma prod_sum_grid {T : I → Type} {R : Type} [CommSemiring R]
    (s : ∀ i, Finset (T i)) (f : ∀ i, T i → R) :
    ∏ i, ∑ x ∈ s i, f i x = ∑ x ∈ grid s, ∏ i, f i (x i) := prod_univ_sum ..

/-- Set of assignments to a family of wires with bit-widths `w`. Unrelated to pages in the
task model. -/
def page (w : I → ℕ) : Finset (I → ℕ) := grid fun i => range (2 ^ w i)

lemma mem_page {w : I → ℕ} {x} : x ∈ page w ↔ ∀ i, x i < 2 ^ w i := by simp [page]

lemma card_page (w : I → ℕ) : #(page w) = 2 ^ (∑ i, w i) := by
  simp only [page, card_grid, card_range, prod_pow_eq_pow_sum]

/-- Read/write a bundle of assignments with one short word. -/
def shelf (w : I → ℕ) : Fin (2 ^ (∑ i, w i)) ≃ ↥(page w) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_coe, card_page])

/-- Decode a short word to assignments of a bundle, zero on overflow. -/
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

/-- Restrict to assignments on a subfamily, dropping only zero-width wires. Condition given
via testing width-weighted sums. -/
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

end PageSec

/-! ## 6. Group -/
section GroupSec

/-! ## Binary encoding helpers (`bits` / `ofBits`) -/

def bits (w n : ℕ) : Bits w := fun i => n.testBit i.val

def ofBits {w : ℕ} (b : Bits w) : ℕ :=
  ∑ i : Fin w, if b i then 2 ^ i.val else 0

lemma ofBits_lt {w : ℕ} (b : Bits w) : ofBits b < 2 ^ w := by
  induction w with
  | zero => simp [ofBits]
  | succ w ih =>
    unfold ofBits
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin w, if b i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ w :=
      ih (fun i => b i.castSucc)
    have h2 : (if b (Fin.last w) then 2 ^ (Fin.last w).val else 0) ≤ 2 ^ w := by
      split_ifs <;> simp
    rw [pow_succ, mul_two]
    omega

lemma testBit_ofBits {w : ℕ} (b : Bits w) (j : ℕ) :
    (ofBits b).testBit j = if h : j < w then b ⟨j, h⟩ else false := by
  induction w generalizing j with
  | zero => simp [ofBits]
  | succ w ih =>
    have hsplit : ofBits b = ofBits (fun i : Fin w => b i.castSucc) +
        (if b (Fin.last w) then 2 ^ w else 0) := by
      unfold ofBits
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsplit]
    have hlt := ofBits_lt (fun i : Fin w => b i.castSucc)
    by_cases hlast : b (Fin.last w)
    · rw [ite_eq_left hlast]
      set x := ofBits (fun i : Fin w => b i.castSucc)
      by_cases hjw : j = w
      · subst hjw
        have hdiv : (x + 2 ^ j) / 2 ^ j = 1 := by
          rw [Nat.add_div_right _ (Nat.two_pow_pos j), Nat.div_eq_of_lt hlt]
        have htb : (x + 2 ^ j).testBit j = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; rfl
        rw [htb, dif_pos (Nat.lt_succ_self j)]
        exact hlast.symm
      · by_cases hltw : j < w
        · have hlt' : j < w + 1 := by omega
          have hpow : 2 ^ w = 2 ^ j * (2 * 2 ^ (w - j - 1)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          have hdiv : (x + 2 ^ w) / 2 ^ j = x / 2 ^ j + 2 * 2 ^ (w - j - 1) := by
            rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
          have htb : (x + 2 ^ w).testBit j = x.testBit j := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]
            simp [Nat.add_mul_mod_self_left]
          rw [htb, ih, dif_pos hltw, dif_pos hlt']
          rfl
        · have hge : ¬ (j < w + 1) := by omega
          have hbig : x + 2 ^ w < 2 ^ j := by
            have h1 : x + 2 ^ w < 2 ^ (w + 1) := by rw [pow_succ, mul_two]; omega
            exact h1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
          rw [Nat.testBit_eq_false_of_lt hbig, dif_neg hge]
    · rw [ite_eq_right hlast, add_zero, ih]
      by_cases hltw : j < w
      · have hlt' : j < w + 1 := by omega
        simp only [hltw, hlt', dite_true]
        rfl
      · by_cases hjw : j = w
        · subst hjw
          simp only [hltw, dite_false, Nat.lt_succ_self, dite_true]
          exact (Bool.eq_false_iff.mpr hlast).symm
        · have hge : ¬ (j < w + 1) := by omega
          simp [hltw, hge]

lemma bits_ofBits {w : ℕ} (b : Bits w) : bits w (ofBits b) = b := by
  funext i
  simp [bits, testBit_ofBits, i.isLt]

lemma ofBits_bits (w : ℕ) {n : ℕ} (h : n < 2 ^ w) : ofBits (bits w n) = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_ofBits]
  by_cases hj : j < w
  · simp [hj, bits]
  · simp only [hj, dite_false]
    exact (Nat.testBit_eq_false_of_lt
      (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm


open scoped Classical

variable {I S : Type} {X : I → Type} [Fintype (∀ i, X i)]
  (atSite : I → S) (zero : ∀ i, X i)

/-- Vary only coordinates assigned to `s`. -/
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

/-- Between assignments and functions into bit words. -/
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

end GroupSec

/-! ## 7. Row -/
section RowSec

/-- Gate at a position; takes socket data (`J → ℕ`) and cable end data. -/
structure Gate (D J : Type) where
  w : Port D → ℕ
  sign : (J → ℕ) → (Port D → ℕ) → ℤ

/-- Network of gates, with underlying fabric `Row.web`. -/
structure Row (D B X J : Type) where
  graph : Frame D B X
  gate : B × X → Gate D J

variable {D B X J : Type}

/-- Ternary gate entries. -/
def Gate.Small (g : Gate D J) : Prop := ∀ e x, |g.sign e x| ≤ 1

/-- Cable index (source and direction). -/
abbrev Cable (D B X : Type) := (B × X) × D

/-- From global cable data to incident cable data. -/
def Frame.feed [AddCommGroup X] (g : Frame D B X)
    (x : Cable D B X → ℕ) (z : B × X) : Port D → ℕ
  | (d, false) => x (z, d)
  | (d, true) => x (g.send (d, true) z, d)

namespace Row

variable (r : Row D B X J)

/-- Underlying wiring with widths. -/
def web : Fabric D B X := ⟨r.graph, fun z => (r.gate z).w⟩

/-- Cable width (source mark). -/
def width (p : Cable D B X) := r.web.w p.1 (p.2, false)

/-- Ternary entries. -/
def Small : Prop := ∀ z, (r.gate z).Small

variable [Fintype D] [Fintype B] [Fintype X]

/-- All assignments to cables. -/
def input := page r.width

lemma card_input : #(r.input) = 2 ^ r.web.W := by
  rw [input, card_page, Fintype.sum_prod_type]; rfl

variable [AddCommGroup X]

/-- Contraction value on exterior data: product of gates summed over cable assignments. -/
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

end Row
end RowSec

/-! ## 8. Pack -/
section PackSec

variable {B D X Y J : Type} [AddCommGroup X] [AddCommGroup Y]
  (σ : Y ≃+ X)

/-- Position in old coordinates. -/
def sendPos : B × Y ≃ B × X := (Equiv.refl _).prodCongr σ.toEquiv

/-- Reorder frame. -/
def Frame.pack (f : Frame D B X) : Frame D B Y where
  dart b p := (sendPos σ).symm (f.dart b p)

lemma Frame.send_pack (f : Frame D B X) (p z) :
    sendPos σ ((f.pack σ).send p z) = f.send p (sendPos σ z) := by
  simp [send, pack, sendPos]

/-- Reorder fabric. -/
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

/-- Reorder row. -/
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

end Row
end PackSec

/-! ## 9. Tile -/
section TileSec

open scoped Classical

variable {g : Shape} {k : ℕ} {D D' B Y J : Type}

/-- A box equipped with old gates. -/
structure Tile (g : Shape) (k : ℕ) (D J : Type) where
  layout : Layout g k D
  slot : Vec k → Gate D J

/-- Socket data for a pack. -/
abbrev PackExt (k : ℕ) (J : Type) := Vec k → J → ℕ

namespace Tile

variable (t : Tile g k D J)

/-- Demand widths. -/
def req : Request k D := fun i d => if t.layout.active i then (t.slot i).w d else 0

/-- Gates ternary. -/
def Small : Prop := ∀ i, (t.slot i).Small

/-- Old gate value (neutral on inactive slots). -/
def slotSign (e : PackExt k J) (x : Request k D) (i : Vec k) : ℤ :=
  if t.layout.active i then (t.slot i).sign (e i) (x i) else 1

/-- Product for active positions (those taken by this box). -/
def eval (e : PackExt k J) (x : Request k D) : ℤ := ∏ i, t.slotSign e x i

end Tile

/-- After transaction (one ticket): fee plus integral node tables (one per site) seeing
socket data, old cable pins and supplies. -/
structure Sheet (g : Shape) (k : ℕ) (D J : Type) where
  fee : Fee g
  node : g.S → PackExt k J → Request k D → (Port g.A → ℕ) → ℤ

namespace Sheet

/-- Product of node tables summed over the box's supply wires. -/
def eval (s : Sheet g k D J) (e : PackExt k J) (x : Request k D) : ℤ :=
  ∑ y ∈ page s.fee.width, ∏ a, s.node a e x (fun p => y p.1)

/-- Magnitude bound; locality of each node (sockets at bodies, old pins at exits, both ends
of supplies at their sites). -/
structure OK [Fintype D] (t : Tile g k D J) (s : Sheet g k D J) : Prop where
  bound (a e x y) : |s.node a e x y| ≤ 2 ^ mass t.req
  loc {a e e' x x' y y'} :
    (∀ i, t.layout.active i → t.layout.body i = a → e i = e' i) →
    (∀ i d, t.layout.active i → t.layout.exit i d = a → x i d = x' i d) →
    (∀ i p, g.market.endpt i p = a → y (i, p) = y' (i, p)) →
    s.node a e x y = s.node a e' x' y'

end Sheet

/-- Position in box's pack. -/
def coord (b : Box g B Y) (i : Vec k) : B × Y × Vec k := (b.1.1, b.2, i)

/-- Row on packed positions. -/
abbrev Packed (k : ℕ) (D B Y J : Type) := Row D B (Y × Vec k) J

/-- Pack socket data at box. -/
def exts (e : B × Y × Vec k → J → ℕ) (b : Box g B Y) : PackExt k J :=
  fun i => e (coord b i)

/-- Pack pin data at box. -/
def Row.cables [AddCommGroup Y] (r : Packed k D B Y J)
    (x : Cable D B (Y × Vec k) → ℕ) (b : Box g B Y) : Request k D :=
  fun i => r.graph.feed x (coord b i)

namespace Pattern

variable (p : Pattern g k D D' B Y)
    (r : Packed k D B Y J)

/-- Equip box with pack's gates. -/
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

/-- Old evaluation as sum over cables of product of tiles. -/
lemma tile_eval {f} (h : p.Valid f) (e) :
    r.eval e =
      ∑ x ∈ r.input, ∏ b, (p.tile r b).eval (exts e b) (r.cables x b) :=
  sum_congr rfl fun x _ =>
    (p.prod_active h (fun b i => (r.gate (coord b i)).sign (e (coord b i))
      (r.cables x b i))).symm

end Pattern

/-- As in `tile_eval` but using sheets instead of tiles. -/
def Row.contract [Fintype D] [Fintype B] [Fintype Y] [AddCommGroup Y]
    (r : Packed k D B Y J) (s : Box g B Y → Sheet g k D J)
    (e : B × Y × Vec k → J → ℕ) : ℤ :=
  ∑ x ∈ r.input, ∏ b, (s b).eval (exts e b) (r.cables x b)

end TileSec

/-! ## 10. Score -/
section ScoreSec

variable {D B : Type} {n h k l : ℕ}

/-- Load or width, from local pin widths. -/
def sample (w : Port D → ℕ) [Fintype D] : Option (Port D) → ℕ
  | none => ∑ p, w p
  | some p => w p

lemma sample_le [Fintype D] (w : Port D → ℕ) (p) :
    sample w p ≤ ∑ q, w q := by
  cases p
  · exact le_rfl
  · exact single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ _)

variable [Fintype D]

/-- Score per pack. -/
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

/-- Centering doesn't affect comparisons (zero mode penalty same). -/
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

/-- Score per base. -/
def bank (b : B) : ℕ := ∑ y, score fun i => f.w (b, m.get (y, i))

/-- Load or width stream indexed by base and role. -/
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

/-- Pick mixer minimizing total score within short deck; this minimizes summed variance, so
meets mixing target. -/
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

end Fabric
end ScoreSec


end Conjectures.Bsd.UpperSsFlatsBarrierV3.Press
