import Mathlib
import Conjectures.Bsd.ClosureExportRadcomC05Ext2
import Conjectures.Bsd.ClosureP14PermService.Mixing

noncomputable section

/- Choose a layout and a permutation object satisfying the pooled width, dispersion and shift bounds. -/

section P14Selection

namespace Conjectures.Bsd.SeedC05.Permutations
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC10C13b
open scoped BigOperators
open Real PermCharge

open Finset
variable {n g h D : ℕ}

variable (L : Layout n g h D)

def individual (y : Board n g h) (p : (Slots g h)) (i : Fin D) (t : Fin n)
    (x : Board n g h) : ℝ :=
  signVal (x (p,t)) * signVal (y (L.slotPerm i p,t))

variable (y : Board n g h)

theorem moments (p : (Slots g h)) (i : Fin D) (s : Finset (Fin n)) :
    let u := fun x => ∑ t ∈ s, individual L y p i t x
    (𝔼 x, u x ^ 2) = s.card ∧ (𝔼 x, u x ^ 4) ≤ 3*s.card^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    let v := individual L y p i
    let u x := ∑ a ∈ s, v a x
    let w x := ∑ a ∈ insert t s, v a x
    let e := Equiv.addRight (fun z : (Slots g h) × Fin n => if z.2 = t then (1 : ZMod 2) else 0)
    have base (x) : w x = v t x + u x := sum_insert ht
    have toggled (x) : w (e x) = -v t x + u x := by
      rw [base]
      have z : u (e x) = u x :=
        sum_congr rfl fun a ha => by simp [v, individual, e, ne_of_mem_of_not_mem ha ht]
      rw [z]
      simp [v, individual,e,signVal_add]
    have sqv (x) : v t x ^ 2 = 1 := by simp [v,individual,mul_pow]
    have i2 : (𝔼 x, u x ^ 2) = s.card := ih.1
    have i4 : (𝔼 x, u x ^ 4) ≤ 3*s.card^2 := ih.2
    dsimp only
    rw [card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
    constructor
    · have k (x) : (w x ^ 2 + w (e x) ^ 2)/2 = u x ^ 2 + 1 := by
        rw [toggled, base]
        linarith [sqv x]
      change (𝔼 x, w x ^ 2) = _
      rw [expect_pair e]
      simp_rw [k, expect_add_distrib, i2, expect_const univ_nonempty]
    · have k (x) : (w x ^ 4 + w (e x) ^ 4)/2 = u x ^ 4 + 6*u x ^ 2 + 1 := by
        rw [toggled, base]
        linear_combination (v t x ^ 2 + 1 + 6*u x^2) * sqv x
      change (𝔼 x, w x ^ 4) ≤ _
      rw [expect_pair e]
      simp_rw [k, expect_add_distrib, ← mul_expect, i2, expect_const univ_nonempty]
      linarith

def trimmed (B : ℝ) (x y : Board n g h) (p : (Slots g h)) (i : Fin D) : ℝ :=
  if |slot L x y p i| ≤ B / √((count g h : ℝ)) then slot L x y p i else 0

def tail (B : ℝ) (x y : Board n g h) (p : (Slots g h)) : Fin D → ℝ :=
  slot L x y p - trimmed L B x y p

theorem tail_orth (B : ℝ) {p q : (Slots g h)} (ne : p ≠ q) (i : Fin D) :
    (𝔼 x, tail L B x y p i * tail L B x y q i) = 0 := by
  let e := Equiv.addRight (fun z : (Slots g h) × Fin n => if z.1 = p then (1 : ZMod 2) else 0)
  rw [expect_pair e, ← expect_const (ι := Board n g h) univ_nonempty (a := (0 : ℝ))]
  apply expect_congr rfl
  intro x _
  have a : slot L (e x) y p i = -slot L x y p i := by
    simp [slot,e,rawSlot,signVal_add, neg_div]
  have b : slot L (e x) y q i = slot L x y q i := by
    simp [slot,e,rawSlot,ne.symm]
  simp only [tail, trimmed, Pi.sub_apply, a, b, abs_neg]
  split <;> ring

variable [NeZero n] [NeZero g] [NeZero h]

theorem slot_fourth (p i) :
    (𝔼 x, slot L x y p i ^ 4) ≤ 3 / ((count g h : ℝ))^2 := by
  have k : (𝔼 x, rawSlot L x y p i ^ 4) ≤ 3*n^2 := by
    simpa [rawSlot,individual] using (moments L y p i univ).2
  have np : 0 < n := NeZero.pos _
  have fp : 0 < count g h := NeZero.pos _
  simp_rw [slot, div_pow, ← expect_div]
  refine (div_le_div_of_nonneg_right k (by positivity)).trans ?_
  have w : (√((count g h : ℝ)) * √n)^4 = ((count g h : ℝ))^2 * (n:ℝ)^2 := by
    rw [show 4 = 2*2 from rfl, pow_mul, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      mul_pow]
  rw [w, mul_div_mul_right _ _ (by positivity)]

theorem tail_second {B} (hB : 0 < B) (s : Finset (Slots g h)) (i) :
    (𝔼 x, (∑ p ∈ s, tail L B x y p) i ^ 2) ≤ (2/B)^2 := by
  have fp : 0 < count g h := NeZero.pos _
  have step (p) : (B / √((count g h : ℝ)))^2 * (𝔼 x, tail L B x y p i ^ 2) ≤ 3 / ((count g h : ℝ))^2 := by
    rw [mul_expect]
    refine le_trans (expect_le_expect fun x _ => ?_) (slot_fourth L y p i)
    rw [tail, Pi.sub_apply, trimmed]
    split
    · rw [sub_self, zero_pow (by decide), mul_zero]; positivity
    · rename_i h
      rw [sub_zero, show 4=2+2 from rfl, pow_add]
      gcongr 1
      rw [← sq_abs (slot ..)]
      gcongr
      exact (not_le.mp h).le
  have eq : (𝔼 x, (∑ p ∈ s, tail L B x y p) i ^ 2) =
      ∑ p ∈ s, 𝔼 x, tail L B x y p i ^ 2 := by
    simp only [Finset.sum_apply, sq, sum_mul_sum, expect_sum_comm]
    refine sum_congr rfl fun p hp => sum_eq_single_of_mem p hp fun q _ ne => ?_
    exact tail_orth L y B ne.symm i
  rw [eq]
  apply le_of_mul_le_mul_left _ (show 0 < (B / √((count g h : ℝ)))^2 by positivity)
  rw [mul_sum]
  apply (sum_le_sum fun p _ => step p).trans
  rw [sum_const, nsmul_eq_mul]
  have sz : s.card ≤ count g h :=
    (card_le_univ s).trans (Nat.le_mul_of_pos_left _ (by decide))

  rw [div_pow, sq_sqrt (by positivity)]
  calc
    _ ≤ ((count g h : ℝ)) * (4 / ((count g h : ℝ))^2) := by gcongr; norm_num
    _ = _ := by field_simp; ring

section
omit [NeZero n] [NeZero g]

private theorem delete_expect (f : Select g h → Fin h → ℝ) (i : Fin g)
    (indep : ∀ s t, (∀ k, k ≠ i → s k = t k) → f s = f t) :
    (𝔼 s, ∑ j, f s j) = h * (𝔼 s, f s (s i)) := by
  have k (j : Fin h) : (𝔼 s, f s (s i + j)) = 𝔼 s, f s (s i) := by
    let e := Equiv.addRight (fun k => if k = i then j else 0)
    refine Fintype.expect_equiv e _ _ fun s => ?_
    rw [← indep s (e s) (by intro t ne; simp [e,ne])]
    simp [e]
  have m (s : Select g h) : ∑ j, f s j = ∑ j, f s (s i + j) :=
    (Equiv.sum_comp (Equiv.addLeft (s i)) _).symm
  simp_rw [m, expect_sum_comm, k]
  simp

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Sheet
variable {C : Sheet} [C.Length] [C.Complete] (S : C.Stack (Fin D))

def LowInfluence (c : ℝ) (X : Select g h → S.total.Flag) : Prop :=
  ∃ e : Select g h → Fin g → S.total.Flag,
    (∀ i s t, (∀ k, k ≠ i → s k = t k) → e s i = e t i) ∧
    (∀ s, ∑ i, d1 (X s) (e s i) ≤ c)

variable (X : Select g h → S.total.Flag) {c : ℝ}

theorem selected_control (low : LowInfluence S c X)
    (v : (Slots g h) → Fin D → ℝ) (B : ℝ) (b : 0 ≤ B) (bound : ∀ p, ‖v p‖ ≤ B) :
    (𝔼 s, S.width (X s) (∑ p, v p)) ≤
      h * (𝔼 s, S.width (X s) (∑ p ∈ selected s, v p)) + 4 * h * B * c := by
  obtain ⟨e, indep, low⟩ := low
  obtain ⟨ℓ, eq, supp, lip⟩ := S.exists_width_support (∑ p, v p)
  have step (i : Fin g) :
      (𝔼 s, ∑ j, ℓ (X s) (v (i,j))) ≤
        h * (𝔼 s, ℓ (X s) (v (i,s i))) + 4*h*B * (𝔼 s, d1 (X s) (e s i)) := by
    have bd (s j) : |ℓ (X s) (v (i,j)) - ℓ (e s i) (v (i,j))| ≤ 2*B * d1 (X s) (e s i) :=
      (lip ..).trans (mul_le_mul_of_nonneg_right (by gcongr; exact bound _) (d1_nonneg ..))
    have t := expect_le_expect (s := univ) fun s _ =>
      sum_le_sum (s := univ) fun j _ => (abs_le.mp (bd s j)).2
    simp only [sum_sub_distrib, expect_sub_distrib, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_expect] at t
    rw [delete_expect (fun s j => ℓ (e s i) (v (i,j))) i
      (by intro s t h'; rw [indep i s t h'])] at t
    have u := expect_le_expect (s := univ) fun s _ => (abs_le.mp (bd s (s i))).1
    rw [expect_neg_distrib, ← mul_expect, expect_sub_distrib] at u
    linarith only [t, mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) h)]
  have k := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← expect_sum_comm,
      ← expect_sum_comm, ← expect_sum_comm] at k
  conv_lhs =>
    arg 2
    ext s
    rw [← eq, Fintype.sum_prod_type, map_sum]
    simp only [map_sum]
  apply k.trans
  refine add_le_add (mul_le_mul_of_nonneg_left (expect_le_expect fun s _ => ?_) (by positivity))
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · rw [sum_selected, ← map_sum]
    exact supp ..
  · exact (expect_le_expect (fun s _ => low s)).trans (expect_const univ_nonempty _).le

end

open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Sheet
variable {C : Sheet} [C.Length] [C.Complete] (S : C.Stack (Fin D))

theorem discrete_width (Z : S.total.Flag) : Discrete.Width (S.width Z) where
  add := S.width_add_le Z
  smul := S.width_smul Z
  const t := by simpa using S.width_add_const Z 0 t
  submod v w := by simp only [Stack.width_eq]; exact S.blocks.width_submodular ..

def finalWidth (s : Select g h) (Z : S.total.Flag) : ℝ :=
  𝔼 z, S.width Z (fullCharge L s z)

omit [NeZero g] [NeZero h] in
theorem finalWidth_le (s : Select g h) (Z : S.total.Flag) (cap : InCap (-0.5) 0.5 Z) :
    finalWidth L S s Z ≤ S.total.rk := by
  have np : 0 < n := NeZero.pos _
  have v (i) : (𝔼 z, fullCharge L s z i ^ 2) ≤ 1 := by
    simp_rw [fullCharge, div_pow]
    rw [← expect_div, sq_sqrt (by positivity)]
    rw [div_le_iff₀ (by positivity), one_mul]
    exact expect_pooled_sq_le _
  exact (S.expect_width_le cap _ v).trans (by norm_num)

def trimmedWidth (B : ℝ) (Z : S.total.Flag) (s : Finset (Slots g h)) : ℝ :=
  𝔼 y, 𝔼 x, S.width Z (∑ p ∈ s, trimmed L B x y p)

theorem trimmed_error {B} (b : 0 < B) (Z : S.total.Flag) (cap : InCap (-0.5) 0.5 Z)
    (s : Finset (Slots g h)) :
    |(𝔼 y, 𝔼 x, S.width Z (∑ p ∈ s, slot L x y p)) - trimmedWidth L S B Z s| ≤
      2/B * S.total.rk := by
  simp only [trimmedWidth, ← expect_sub_distrib]
  apply (abs_expect_le ..).trans
  refine le_trans (expect_le_expect (g := fun _ => 2/B * S.total.rk) fun y _ => ?_)
    (expect_const univ_nonempty _).le
  apply (abs_expect_le ..).trans
  have e := S.expect_width_le cap _ (tail_second L y b s)
  rw [sqrt_sq (by positivity), show (2:ℝ)*0.5 = 1 by norm_num, one_mul] at e
  refine le_trans (expect_le_expect fun x _ => ?_) e
  apply (S.width_sub ..).trans
  rw [← sum_sub_distrib]
  exact le_rfl

variable {c : ℝ} (X : Select g h → S.total.Flag)

omit [NeZero n] [NeZero g] in
theorem trimmed_control {B} (b : 0 < B) (low : LowInfluence S c X) :
    (𝔼 s, trimmedWidth L S B (X s) univ) ≤
      h * (𝔼 s, trimmedWidth L S B (X s) (selected s)) + 4*h*(B/√((count g h : ℝ)))*c := by
  have r : 0 ≤ B/√((count g h : ℝ)) := by positivity

  have bound (x y p) : ‖trimmed L B x y p‖ ≤ B/√((count g h : ℝ)) := by
    refine (pi_norm_le_iff_of_nonneg r).mpr fun i => ?_
    rw [Real.norm_eq_abs, trimmed]
    split
    · assumption
    · rwa [abs_zero]
  have q := expect_le_expect (s := univ) fun y _ => expect_le_expect (s := univ) fun x _ =>
    selected_control S X low _ _ r (bound x y)
  simp only [expect_add_distrib, expect_const univ_nonempty, ← mul_expect] at q
  have swap (f : Select g h → Board n g h → Board n g h → ℝ) :
      (𝔼 s, 𝔼 y, 𝔼 x, f s y x) = 𝔼 y, 𝔼 x, 𝔼 s, f s y x := by
    rw [expect_comm]
    exact expect_congr rfl fun _ _ => expect_comm ..
  unfold trimmedWidth
  rw [swap, swap]
  exact q

theorem finalWidth_bound {B} (b : 0 < B) (low : LowInfluence S c X)
    (cap : ∀ s, InCap (-0.5) 0.5 (X s)) (a : Fin D → ZMod 2) :
    (𝔼 s, S.width (X s) (signVec a)) / 10^10 ≤
      h * ((𝔼 s, finalWidth L S s (X s)) + 2/B * S.total.rk) +
      4*h*(B/√((count g h : ℝ)))*c + 2/B * S.total.rk := by
  calc
    _ ≤ 𝔼 s, (trimmedWidth L S B (X s) univ + 2/B * S.total.rk) := by
      rw [expect_div]
      refine expect_le_expect fun s _ => ?_
      apply (width_slot L (discrete_width S _) a).trans
      linarith [(abs_le.mp (trimmed_error L S b _ (cap s) univ)).2]
    _ ≤ _ := by
      rw [expect_add_distrib, expect_const univ_nonempty]
      apply (add_le_add (trimmed_control L S X b low) le_rfl).trans
      gcongr
      rw [← expect_const (ι := Select g h) univ_nonempty (2/B * S.total.rk), ← expect_add_distrib]
      refine expect_le_expect fun s _ => ?_
      unfold finalWidth
      refine le_trans ?_ (add_le_add (width_full L (discrete_width S _) s) le_rfl)
      linarith [(abs_le.mp (trimmed_error L S b _ (cap s) (selected s))).1]

def clipRate (h : ℕ) : ℝ := 10^24*h

def shiftRate (h : ℕ) : ℝ := clipRate h ^ 2

theorem clipRate_pos (h : ℕ) [NeZero h] : 0 < clipRate h :=
  mul_pos (by positivity) (Nat.cast_pos.mpr (NeZero.pos _))

theorem shiftRate_pos (h : ℕ) [NeZero h] : 0 < shiftRate h :=
  pow_pos (clipRate_pos h) _

def slack (g h : ℕ) := shiftRate h / √(count g h)

theorem slack_pos (g h : ℕ) [NeZero g] [NeZero h] : 0 < slack g h :=
  div_pos (shiftRate_pos h) (sqrt_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _)))

theorem finalWidth_large (low : LowInfluence S (S.total.rk / slack g h) X)
    (cap : ∀ s, InCap (-0.5) 0.5 (X s)) (a : Fin D → ZMod 2)
    (large : S.total.rk / 10^10 ≤ 𝔼 s, S.width (X s) (signVec a)) :
    S.total.rk / 10^21 ≤ h * (𝔼 s, finalWidth L S s (X s)) := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (NeZero.pos h)
  have fp : 0 < count g h := NeZero.pos _
  have Rn := S.total.rk_nonneg
  have q := (div_le_div_of_nonneg_right large (by positivity : (0:ℝ) ≤ 10^10)).trans
    (finalWidth_bound L S X (clipRate_pos h) low cap a)
  have e : 4*h*(clipRate h/√((count g h : ℝ)))*(S.total.rk/slack g h) =
      4*S.total.rk/10^24 := by
    unfold slack shiftRate clipRate
    field_simp

  have t : h * (2/clipRate h * S.total.rk) = 2*S.total.rk/10^24 := by
    unfold clipRate
    field_simp
  rw [e, mul_add, t] at q
  have : 0 ≤ 2/clipRate h * S.total.rk :=
    mul_nonneg (div_nonneg (by norm_num) (clipRate_pos h).le) Rn
  linarith [mul_le_mul_of_nonneg_right h1 this]

omit [NeZero n] [NeZero g] in
theorem select_aux (t : ℝ) (w d : Select g h → ℝ) (tn : 0 ≤ t)
    (large : t / 10^21 ≤ h * (𝔼 s, w s))
    (small : (𝔼 s, d s) ≤ 1000 * t)
    (bound : ∀ s, w s ≤ t) (nn : ∀ s, 0 ≤ d s) :
    ∃ s, (1 / clipRate h) * t ≤ w s ∧ d s ≤ shiftRate h ^ 2 * t := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (NeZero.pos h)
  let f (s) := h * w s - d s / 10^27
  have q : t / 10^24 ≤ 𝔼 s, f s := by
    rw [expect_sub_distrib, ← mul_expect, ← expect_div]
    linarith
  obtain ⟨s,-,max⟩ := exists_max_image univ f univ_nonempty
  have fs : t / 10^24 ≤ h * w s - d s / 10^27 :=
    q.trans ((expect_le_expect max).trans (expect_const univ_nonempty _).le)
  refine ⟨s, ?_, ?_⟩
  · rw [clipRate, one_div, inv_mul_le_iff₀ (by positivity)]
    linarith [nn s]
  · calc
      _ ≤ 10^27 * h * t := by
        linarith [mul_le_mul_of_nonneg_left (bound s) (Nat.cast_nonneg (α := ℝ) h)]
      _ ≤ _ := by
        rw [shiftRate, clipRate, ← pow_mul, mul_pow]
        gcongr
        · norm_num
        · exact le_self_pow₀ h1 (by decide)

theorem select_good (low : LowInfluence S (S.total.rk / slack g h) X)
    (cap : ∀ s, InCap (-0.5) 0.5 (X s)) (a : Fin D → ZMod 2)
    (large : S.total.rk / 10^10 ≤ 𝔼 s, S.width (X s) (signVec a))
    (d : Select g h → ℝ) (nn : ∀ s, 0 ≤ d s) (small : (𝔼 s, d s) ≤ 1000 * S.total.rk) :
    ∃ s, (1 / clipRate h) * S.total.rk ≤ finalWidth L S s (X s) ∧
      d s ≤ shiftRate h ^ 2 * S.total.rk :=
  select_aux _ (fun s => finalWidth L S s (X s)) d S.total.rk_nonneg
    (finalWidth_large L S X low cap a large) small
    (fun s => finalWidth_le L S _ _ (cap s)) nn

end Conjectures.Bsd.SeedC05.Permutations

end P14Selection

section P14Complete

namespace Conjectures.Bsd.SeedC05.Permutations
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC10C13b
open scoped BigOperators
open Real PermCharge
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Conjectures.Bsd.SeedC03.ShaFiniteness Sheet Conjectures.Bsd.SeedC02.Sep
open Finset
variable {n g h D : ℕ}

abbrev ATests (g h : ℕ) := Select g h × Signs (Positions g h)
abbrev Bits (g n : ℕ) := Fin g × Fin (nbits n)
abbrev BTests (g h n : ℕ) := Select g h × (Bits g n → ZMod 2)

variable (L : Layout n g h D)

def ptest (a : ATests g h) (i : Fin D) :=
  parity (L.finalPerm a.1 i) a.2

def bit (s : Select g h) (i : Fin D) (j : Bits g n) : ZMod 2 :=
  L.label i (j.1,s j.1) j.2

def btest (a : BTests g h n) (i : Fin D) : ZMod 2 :=
  ∑ j, a.2 j * bit L a.1 i j

theorem card_select (g h : ℕ) :
    Fintype.card (Select g h) ≤ 2^Fintype.card (Slots g h) := by
  simpa [Select, Slots, mul_comm g h, pow_mul] using
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := h)).le g)

theorem cardA (g h : ℕ) :
    Fintype.card (ATests g h) ≤ 2^(5*Fintype.card (Slots g h)) := by
  unfold ATests
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul_right _ (card_select g h)).trans
  simp [Signs, Positions, ZMod.card, count, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

include L in
theorem cardB :
    Fintype.card (BTests g h n) ≤ 2^(9*bits n*g) := by
  unfold BTests
  rw [Fintype.card_prod]
  apply (Nat.mul_le_mul_right _ (card_select g h)).trans
  rw [Fintype.card_fun, show Fintype.card (Bits g n) = g * nbits n by simp [Bits]]
  simp [ZMod.card, Slots, nbits, ← pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  calc
    _ ≤ g * bits n + g * (8 * bits n) := Nat.add_le_add_right (Nat.mul_le_mul_left g L.bits_ge) _
    _ = _ := by ring

theorem rate_le {k m N : ℕ} (z b : ℕ) (d : 2 ≤ D) (hd : D = 2^N) (hk : 0 < k)
    (small : k ≤ 2^m) (pos : 0 < z) (lo : b ≤ z) (hi : z ≤ n) (mul : z * m ≤ b * N) :
    k ≤ D ∧ z * rateSq D n k ≤ 1 + (b : ℝ) := by
  constructor
  · rw [hd]
    exact small.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_mul_le_mul_left (mul.trans (Nat.mul_le_mul_right _ lo)) pos))
  unfold rateSq
  rw [mul_add]
  apply add_le_add
  · rw [eps, mul_one_div]
    exact (div_le_one (by positivity)).mpr (by exact_mod_cast hi.trans (Nat.le_succ n))
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ (log_pos (by exact_mod_cast (show 1 < D from d)))).mpr
    have a : log k ≤ log ((2:ℝ)^m) := log_le_log (by positivity) (by exact_mod_cast small)
    apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg z)).trans
    rw [hd]
    push_cast
    rw [log_pow, log_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mul) (log_pos (by norm_num)).le

section Rates

variable [NeZero h]
include L

theorem rateA (d : 2 ≤ D) :
    Fintype.card (ATests g h) ≤ D ∧
    n * rateSq D n (Fintype.card (ATests g h)) ≤ 641 := by
  have hn : 640 ≤ n := by have := L.plenty; have := L.large; omega
  convert rate_le n 640 d L.rows Fintype.card_pos (cardA g h) (by omega) hn (le_refl n) ?_
    using 1
  · norm_num
  · apply (Nat.mul_le_mul_right _ L.bits_lower).trans
    exact le_of_eq (by ring)

theorem rateB (d : 2 ≤ D) :
    Fintype.card (BTests g h n) ≤ D ∧
    h * rateSq D n (Fintype.card (BTests g h n)) ≤ 10 := by
  have hh := L.large
  have hn := L.plenty
  convert rate_le h 9 d L.rows Fintype.card_pos (cardB L) (by omega) (by omega)
    (show h ≤ n by omega) ?_ using 1
  · norm_num
  · simp [Slots]; exact le_of_eq (by ring)

end Rates

abbrev Keys (g h : ℕ) := Fin g × Slots g h

def keys (g h : ℕ) : List (Keys g h) := univ.toList

def marker (s : Select g h) (k : Keys g h) (i : Fin D) : ZMod 2 :=
  if L.slotPerm i (k.1, s k.1) = k.2 then 0 else 1

variable {C : Sheet} [C.Length] [C.Complete] (S : C.Stack (Fin D))
variable (x : S.total.Flag)

def clean (s : Select g h) : S.total.Flag :=
  S.soften (slack g h) (marker L s) (keys g h) x

theorem simple_clean (sx : Simple x) (s) : Simple (clean L S x s) :=
  S.simple_soften _ _ _ _ sx

variable [NeZero g] [NeZero h]

theorem cap_clean (cap : InCap (-0.5) 0.5 x) (s) :
    InCap (-0.5) 0.5 (clean L S x s) :=
  S.soften_inCap _ _ _ (slack_pos g h).le cap

theorem low_clean (cap : InCap (-0.5) 0.5 x) :
    LowInfluence S (S.total.rk / slack g h) (clean L S x) := by
  refine ⟨fun s i => S.soften (slack g h) (marker L s)
    ((keys g h).filter (fun k => k.1 != i)) x, ?_, ?_⟩
  · intro i s t eq
    apply S.soften_congr
    intro k hk
    have ne : k.1 ≠ i := by simpa using (List.mem_filter.mp hk).2
    funext j
    rw [marker, marker, eq _ ne]
  · intro s
    apply (le_div_iff₀' (slack_pos g h)).mpr
    refine (S.soften_deletion _ _ x (slack_pos g h).le Prod.fst).trans
      ((sub_le_self _ (sq_nonneg _)).trans ?_)
    apply (pow_le_pow_left₀ (size_nonneg x) cap.size_le_sqrt 2).trans
    rw [rate_F]
    change (0.5 * √S.total.rk)^2 ≤ S.total.rk
    rw [mul_pow, sq_sqrt S.total.rk_nonneg]
    linarith only [S.total.rk_nonneg]

theorem shift_clean (nt : C.NoTwo) (s : Select g h) (u v : (Positions g h)) (t) :
    (S.diagInd {i | L.finalPerm s i u = v}).map ((clean L S x s).atCut t) ≤
      (clean L S x s).atCut (t - slack g h) := by
  let z := clean L S x s
  let e (v) := S.diagInd {i | L.finalPerm s i u = v}
  have nn := (slack_pos g h).le
  have aux (v) (ne : u ≠ v) : (e v).map (z.atCut t) ≤ z.atCut (t - slack g h) := by
    dsimp only [e]
    rcases L.offdiag s ne with h0 | ⟨⟨j, p⟩, sel, q, he⟩
    · rw [h0, S.diagInd_empty, Arr.map_le_iff]
      intro y hy
      exact Cut.zero_mem _
    · rw [mem_selected] at sel
      change s j = p at sel
      subst p
      have bound : S.signFlag (marker L s (j,q)) z ≤ shift z (slack g h) :=
        S.signFlag_soften_le _ _ _ nn (by simp [keys])
      rw [he]
      simpa [marker] using (S.signFlag_le_shift nt _ _ nn).mp bound t
  by_cases hne : u ≠ v
  · exact aux _ hne
  obtain rfl := not_ne_iff.mp hne
  apply Arr.map_le_iff.mpr
  intro y hy
  have sum : ∑ j, e j y = y := S.sum_diagInd_apply _ (z.atCut_le _ hy)
  change e u y ∈ z.atCut (t - slack g h)
  rw [← add_sum_erase _ _ (mem_univ u)] at sum
  rw [eq_sub_of_add_eq sum]
  refine Cut.sub_mem _ (atCut_antitone z (sub_le_self t nn) hy) (Cut.sum_mem _ ?_)
  intro v hv
  exact Arr.map_le_iff.mp (aux _ (Ne.symm (mem_erase.mp hv).1)) _ hy

theorem dist_clean (nt : C.NoTwo) (s : Select g h) :
    dist x (clean L S x s)^2 ≤
      4 * 𝔼 w, S.dispSign x (btest L (s, w)) ^ 2 := by
  obtain ⟨y, dy, fix⟩ := S.exists_signFixed_bits x (bit L s)
  have eq : clean L S y s = y := by
    apply S.soften_fix _ _ _ (slack_pos g h).le
    intro k _
    apply S.signFlag_of_separates nt
    intro i j ne
    apply fix
    intro he
    apply ne
    have hb : L.label i (k.1, s k.1) = L.label j (k.1, s k.1) :=
      funext fun b => congrFun he (k.1, b)
    rw [marker, marker, ← L.spec, ← L.spec j, hb]
  calc
    _ ≤ (2 * dist x y)^2 := by
      apply pow_le_pow_left₀ dist_nonneg
      refine (dist_triangle_right _ _ y).trans ?_
      rw [two_mul]
      apply add_le_add le_rfl
      calc
        _ = dist (clean L S x s) (clean L S y s) := by rw [eq]
        _ ≤ _ := S.dist_soften ..
    _ = 4 * dist x y ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left dy (by norm_num)

theorem width_clean (nt : C.NoTwo) (cap : InCap (-0.5) 0.5 x)
    (a : Fin D → ZMod 2) (s : Select g h) :
    S.dispSign x a ^ 2 ≤ 2 * S.width (clean L S x s) (signVec a) +
      32 * 𝔼 w, S.dispSign x (btest L (s, w)) ^ 2 := by
  let z := clean L S x s
  have cz := cap_clean L S x cap s
  have dz : S.dispSign z a ^ 2 ≤ S.width z (signVec a) := by
    have b := dist_sq_cap cz ((S.via_signFlag a).inCap cz)
    rw [show (0.5:ℝ) - -0.5 = 1 by norm_num, one_mul, ← S.width_sign nt] at b
    exact b
  calc
    _ ≤ (S.dispSign z a + 2 * dist x z)^2 :=
      pow_le_pow_left₀ (S.dispSign_nonneg ..) (S.dispSign_le ..) _
    _ ≤ 2 * S.dispSign z a ^ 2 + 8 * dist x z ^ 2 := by
      linarith only [sq_nonneg (S.dispSign z a - 2 * dist x z)]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left dz (by norm_num))
      (by dsimp only [z]; linarith only [dist_clean L S x nt s])

theorem avg_width_clean (nt : C.NoTwo) (cap : InCap (-0.5) 0.5 x)
    (a : Fin D → ZMod 2)
    (large : 0.00005 ^ 2 * S.total.rk ≤ S.dispSign x a ^ 2)
    (small : h * (𝔼 j, S.dispSign x (btest L j) ^ 2) ≤ 10 * S.total.rk) :
    S.total.rk / 10^10 ≤ 𝔼 s, S.width (clean L S x s) (signVec a) := by
  have b := le_expect univ_nonempty (fun s _ => width_clean L S x nt cap a s)
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, ← expect_product',
    univ_product_univ] at b
  let E := 𝔼 j, S.dispSign x (btest L j) ^ 2
  have sm : 10^16 * E ≤ 10 * S.total.rk :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast L.large : (10:ℝ)^16 ≤ h)
      (expect_nonneg fun _ _ => sq_nonneg _)) small
  change S.dispSign x a ^ 2 ≤ _ + 32 * E at b
  linarith only [S.total.rk_nonneg, sm, large, b]

variable (s : Select g h)

def candidate : PermObj C (Fin D) (Positions g h) :=
  ⟨S, L.finalPerm s, dil (√n) (clean L S x s)⟩

variable [NeZero n]

theorem candidate_shift (nt : C.NoTwo) :
    (candidate L S x s).Shift (shiftRate h * √n / √(Fintype.card (Positions g h))) := by
  rw [Fintype.card_fin, mul_div_right_comm]
  have pn : 0 < √(n:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _))
  intro u v t
  dsimp only [candidate, PermObj.event, Conjectures.Bsd.SeedC03.ShaFiniteness.F.atCut]
  rw [cut_dil pn, cut_dil pn, sub_div, mul_div_cancel_right₀ _ pn.ne']
  exact shift_clean L S x nt s u v _

omit [NeZero g] [NeZero h] in
theorem pooled_candidate :
    (candidate L S x s).pooledWidth n = n * finalWidth L S s (clean L S x s) := by
  have pn : 0 < √(n:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _))
  rw [finalWidth, mul_expect]
  apply expect_congr rfl
  intro z _
  have e : (fun i => pooled (L.finalPerm s i) z) = (√n) • fullCharge L s z := by
    funext i
    simp [fullCharge, mul_div_cancel₀ _ pn.ne']
  dsimp only [candidate]
  change S.width (dil (√n) (clean L S x s)) (fun i => pooled (L.finalPerm s i) z) = _
  rw [S.width_dil pn.le, e, S.width_smul, abs_of_pos pn, ← mul_assoc, mul_self_sqrt]
  positivity

omit [NeZero g] [NeZero h] [NeZero n] in
theorem avg_dispersion_candidate :
    (𝔼 s, (candidate L S x s).dispersion) ≤
      n * 𝔼 j, S.dispSign x (ptest L j)^2 := by
  unfold PermObj.dispersion
  rw [← expect_product', univ_product_univ, mul_expect]
  apply expect_le_expect
  intro j _
  let a := ptest L j
  change S.dispSign (dil (√n) (clean L S x j.1)) a ^ 2 ≤ n * S.dispSign x a ^ 2
  rw [S.dispSign_eq, (S.via_signFlag a).map_dil, dist_dil (sqrt_nonneg _),
    mul_pow, sq_sqrt (Nat.cast_nonneg _), ← S.dispSign_eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ (S.dispSign_nonneg ..) (S.dispSign_soften ..) _

theorem one_le_shiftRate (h : ℕ) [NeZero h] : 1 ≤ shiftRate h := by
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (by exact_mod_cast (NeZero.pos h : 1 ≤ h))

theorem select_candidate (nt : C.NoTwo) (pos : 0 < S.total.rk)
    (sx : Simple x) (cap : InCap (-0.5) 0.5 x)
    (a : Fin D → ZMod 2)
    (large : 0.00005 ^ 2 * S.total.rk ≤ S.dispSign x a ^ 2)
    (sp : n * (𝔼 j, S.dispSign x (ptest L j) ^ 2) ≤ 1000 * S.total.rk)
    (sb : h * (𝔼 j, S.dispSign x (btest L j) ^ 2) ≤ 10 * S.total.rk) :
    ∃ s, (candidate L S x s).GoodSep (shiftRate h) (1 / clipRate h) n := by
  obtain ⟨s, w, d⟩ := select_good L S _ (low_clean L S x cap) (cap_clean L S x cap) a
    (avg_width_clean L S x nt cap a large sb)
    (fun s => (candidate L S x s).dispersion) (fun _ => expect_nonneg fun _ _ => sq_nonneg _)
    ((avg_dispersion_candidate L S x).trans sp)
  refine ⟨s, ⟨pos, (simple_clean L S x sx s).dil _, ?_, d, ?_⟩, candidate_shift L S x s nt⟩
  · have b : √n * 0.5 ≤ shiftRate h * √n := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right ((by norm_num : (0.5:ℝ) ≤ 1).trans (one_le_shiftRate _))
        (sqrt_nonneg _)
    exact ((cap_clean L S x cap s).dil (sqrt_nonneg _)).mono (by simpa using b) b
  · rw [pooled_candidate, mul_comm _ (n : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)

variable [C.Linear ℚ] {D₀ : ℕ → ℕ}

include L in
theorem produce (sep : CatSep D₀ C) (big : D₀ n ≤ D) (d : 2 ≤ D) :
    ∃ Q : PermObj C (Fin D) (Positions g h),
      Q.GoodSep (shiftRate h) (1 / clipRate h) n ∧ ∀ i, 0 < (Q.X.part i).rk := by
  have nlarge : 1000 ≤ n := by have := L.large; have := L.plenty; omega
  obtain ⟨cp, rp⟩ := rateA L d
  obtain ⟨cb, rb⟩ := rateB L d
  obtain ⟨A, x, one, sx, cap, sp, sb, a, large⟩ :=
    three sep nlarge big d L.rows (ptest L) (btest L) cp cb
  have part (i) : ((row A D).part i).rk = 1 := one
  have rk : (row A D).total.rk = D := by simp [Stack.rk_total, one]
  have pos : 0 < (row A D).total.rk := by
    rw [rk]
    exact_mod_cast (show 0 < D by omega)
  rw [← rk] at large
  refine (select_candidate L _ x (C.noTwo_of_linear ℚ) pos sx cap a large ?_ ?_).elim fun s good =>
    ⟨_, good, fun i => (part i).symm ▸ zero_lt_one⟩
  · refine (mul_le_mul_of_nonneg_left sp (Nat.cast_nonneg _)).trans ?_
    rw [rk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (rp.trans (by norm_num)) (Nat.cast_nonneg _)
  · refine (mul_le_mul_of_nonneg_left sb (Nat.cast_nonneg _)).trans ?_
    rw [rk, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right rb (Nat.cast_nonneg _)

theorem result (sep : CatSep D₀ C) : HasPerm C := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ, 10^16 ≤ h := ⟨_, le_rfl⟩
  have : NeZero h := ⟨by omega⟩
  refine ⟨_, one_le_shiftRate h, 1 / clipRate h, one_div_pos.mpr (clipRate_pos h), ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (64*h)] with n hn
  obtain ⟨g, D, pg, d, ⟨L⟩⟩ := exists_layout n h hh hn (D₀ n)
  have : NeZero n := ⟨by omega⟩
  have : NeZero g := ⟨pg.ne'⟩
  exact ⟨_, count_pos g h, Fin D, inferInstance, produce L sep (le_of_max_le_left d)
    (le_of_max_le_right d)⟩

theorem permService : PermService where
  hasPerm := result

end Conjectures.Bsd.SeedC05.Permutations

end P14Complete

theorem Conjectures.Bsd.ClosureP14PermService : (Conjectures.Bsd.SeedC10C13b.PermService) := by
  exact Conjectures.Bsd.SeedC05.Permutations.permService

end

/-
Adapted from OpenAI, openai/math, Apache-2.0.
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory
BSD/RADCOM/C05/Perm/Selection.lean
BSD/RADCOM/C05/Perm/Complete.lean
This version uses the verified BSD definitions and replaces project operators and tactics
with explicit terms and proofs.
https://www.apache.org/licenses/LICENSE-2.0
-/
