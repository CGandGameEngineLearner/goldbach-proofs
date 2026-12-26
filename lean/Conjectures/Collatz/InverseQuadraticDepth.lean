import Mathlib


/-!
# A uniform second-order estimate for the geometric inverse operator

The definitions follow the public inverse-quadratic-depth statement.
On periodic functions the child map runs once over all residues of the
preceding level. Centered increments therefore gain a small factor at
each step. A finite-depth induction using positivity controls the tail.
-/

namespace InvQuad

open Finset
open scoped Classical

noncomputable section

def g : ℕ → ℝ := fun z =>
  let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ))
  (7 - (A.sum (fun b => (b : ℝ)))) / 2

def P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z =>
  3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ)
    then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0)

def H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z

def L : ℕ → Finset (ℕ × ℕ) := fun z =>
  ((Finset.Icc 1 18 ×ˢ Finset.Icc 1 6) : Finset (ℕ × ℕ)).filter (fun bc =>
    2^bc.1 * z % 9 ∈ ({4, 7} : Finset ℕ) ∧
    2^bc.2 * ((2^bc.1 * z - 1) / 3) % 9 ∈ ({4, 7} : Finset ℕ))

def c : ℕ → ℝ := fun z =>
  (9 * (∑ bc ∈ L z, (Nat.choose (bc.1 + bc.2 - 2) 2 : ℝ)) - 7551 + 1188 * g z) / 108

structure Level (n : ℕ) (f : ℕ → ℝ) : Prop where
  rep : ∀ {x y : ℕ}, x ≡ y [MOD 3^n] → f x = f y
  off : ∀ x, x % 3 = 0 → f x = 0

def mask (f : ℕ → ℝ) (x : ℕ) : ℝ := if x % 3 = 1 then f (x/3) else 0

def period (n : ℕ) := 2 * 3^n

variable {n : ℕ} {f q : ℕ → ℝ} {t : ℝ}

lemma Level.raise (hf : Level n f) : Level (n+1) f :=
  ⟨fun h => hf.rep (Nat.ModEq.of_dvd (pow_dvd_pow 3 (Nat.le_succ n)) h),hf.off⟩

lemma Level.sub (hf : Level n f) (hg : Level n q) : Level n (fun x => f x - q x) := by
  constructor
  · intro x y h
    rw [hf.rep h, hg.rep h]
  · intro x h
    rw [hf.off _ h, hg.off _ h, sub_zero]

lemma Level.fold (hf : Level n f) (x : ℕ) : f x = f (x % 3^n) :=
  hf.rep (by rw [Nat.ModEq, Nat.mod_mod])

lemma Level.mask_eq (hf : Level n f) (x : ℕ) :
    mask f x = if x % 9 ∈ ({4,7} : Finset ℕ) then f ((x-1)/3) else 0 := by
  simp only [mask, mem_insert, mem_singleton]
  split_ifs with a b
  · rw [show (x-1)/3 = x/3 by omega]
  · exact hf.off _ (by omega)
  · omega
  · rfl

lemma Level.mask_rep (hf : Level n f) {x y : ℕ} (e : x ≡ y [MOD 3^(n+1)]) :
    mask f x = mask f y := by
  have m : x % 3 = y % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) e
  unfold mask
  rw [m]
  split
  · apply hf.rep
    rw [Nat.ModEq, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self,
      ← pow_succ']
    exact congrArg (· / 3) e
  · rfl

private theorem ord (n : ℕ) : orderOf (4 : ZMod (3^(n+1))) = 3^n := by
  have h := ZMod.orderOf_one_add_prime Nat.prime_three (by decide) n
  norm_num at h
  exact h

private theorem pow_period (n : ℕ) : 2^period n ≡ 1 [MOD 3^(n+1)] := by
  rw [period, pow_mul, ← ZMod.natCast_eq_natCast_iff]
  rw [Nat.cast_pow, show (2:ℕ)^2 = 4 by decide]
  norm_num only [Nat.cast_ofNat, Nat.cast_one]
  rw [← ord n]
  exact pow_orderOf_eq_one _

private lemma reindex_range {m : ℕ} (k : ℕ → ℕ) (hk : ∀ i < m, k i < m)
    (hi : ∀ i < m, ∀ j < m, k i = k j → i = j) (f : ℕ → ℝ) :
    ∑ i ∈ range m, f (k i) = ∑ i ∈ range m, f i := by
  have hin : Set.InjOn k ↑(range m) :=
    fun i hm j ht e => hi _ (mem_range.mp hm) _ (mem_range.mp ht) e
  have eq : (range m).image k = range m := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,h,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (hk _ (mem_range.mp h))
    · rw [card_image_iff.mpr hin]
  rw [← sum_image hin, eq]

private lemma four_res (z i : ℕ) : (4^i*z) % 3 = z % 3 := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, Nat.mul_mod, ih]; omega

private lemma one_third (n x : ℕ) (hx : x % 3 = 1) :
    x % (3^(n+1)) % 3 = 1 := by
  rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega)), hx]

private theorem fourths (hf : Level n f) (z : ℕ) (hz : z % 3 = 1) :
    ∑ i ∈ range (3^n), mask f (4^i*z) = ∑ i ∈ range (3^n), f i := by
  let k := fun i : ℕ => (4^i*z) % (3^(n+1)) / 3
  have hk (i : ℕ) : k i < 3^n := by
    unfold k
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 3), ← pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have hi (i : ℕ) (u : i < 3^n) (j : ℕ) (v : j < 3^n) (e : k i = k j) : i = j := by
    have t := one_third n (4^i*z) ((four_res _ _).trans hz)
    have w := one_third n (4^j*z) ((four_res _ _).trans hz)
    have eq : 4^i*z ≡ 4^j*z [MOD 3^(n+1)] := by
      unfold k at e
      unfold Nat.ModEq
      omega
    have cp : Nat.Coprime 3 z :=
      Nat.prime_three.coprime_iff_not_dvd.mpr (by rw [Nat.dvd_iff_mod_eq_zero]; omega)
    have eq' := Nat.ModEq.cancel_right_of_coprime (cp.pow_left (n+1)) eq
    rw [← ZMod.natCast_eq_natCast_iff] at eq'
    push_cast at eq'
    apply pow_injOn_Iio_orderOf (x := (4 : ZMod (3^(n+1)))) _ _ eq'
    · rwa [Set.mem_Iio, ord]
    · rwa [Set.mem_Iio, ord]
  rw [← reindex_range k (fun i _ => hk i) hi f]
  apply sum_congr rfl
  intro i _
  unfold k
  rw [mask, four_res, ite_eq_left hz, pow_succ', Nat.mod_mul_right_div_self]
  exact hf.fold _

private lemma by_twos (m : ℕ) (v : ℕ → ℝ) :
    ∑ i ∈ range (2*m), v i = ∑ i ∈ range m, (v (2*i) + v (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih, add_assoc]

theorem turn (hf : Level n f) (z : ℕ) (hz : z % 3 ≠ 0) :
    ∑ i ∈ range (period n), mask f (2^(i+1)*z) = ∑ i ∈ range (3^n), f i := by
  have miss (u : ℕ) (e : u % 3 ≠ 1) : ∑ i ∈ range (3^n), mask f (4^i*u) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [mask, four_res, ite_eq_right e]
  have re (i : ℕ) : mask f (2^(2*i+1)*z) + mask f (2^(2*i+1+1)*z) =
      mask f (4^i*(2*z)) + mask f (4^i*(4*z)) := by
    rw [pow_succ (2 : ℕ) (2*i+1), pow_succ, pow_mul]
    congr 2 <;> ring
  rw [period, by_twos]
  simp_rw [re]
  rw [sum_add_distrib]
  rcases (show z % 3 = 1 ∨ z % 3 = 2 by omega) with e|e
  · rw [miss _ (by omega), fourths hf _ (by omega), zero_add]
  · rw [fourths hf _ (by omega), miss _ (by omega), add_zero]

def W (m : ℕ) (t : ℝ) := ∑ j ∈ range m, t^j

lemma W_pos {m : ℕ} (hp : 0 < m) (ht : 0 ≤ t) : 0 < W m t := by
  have e : t^0 ≤ W m t := single_le_sum (f := fun j => t^j)
    (fun _ _ => pow_nonneg ht _) (mem_range.mpr hp)
  exact lt_of_lt_of_le (by simp) e

lemma period_pos (n : ℕ) : 0 < period n := by unfold period; positivity

private lemma geometric_block {m : ℕ} (hm : 0 < m) (ht : 0 ≤ t) (ht' : t < 1)
    (v : ℕ → ℝ) (hv : Function.Periodic v m) :
    (1-t) * (∑' i, t^i * v i) * W m t = ∑ i ∈ range m, t^i * v i := by
  let B := ∑ i ∈ range m, |v i|
  have bd i : |v i| ≤ B := by
    rw [← hv.map_mod_nat i]
    exact single_le_sum (f := fun j => |v j|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt _ hm))
  have h : Summable (fun i => t^i * v i) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one ht ht').mul_right B)
    intro i
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht _)]
    exact mul_le_mul_of_nonneg_left (bd i) (pow_nonneg ht _)
  have sub := h.sum_add_tsum_nat_add m
  have shift : ∀ i : ℕ, t^(i+m)*v (i+m) = t^m * (t^i*v i) := by
    intro i
    rw [hv i, pow_add]
    ring
  simp_rw [shift, tsum_mul_left] at sub
  rw [show (1-t) * (∑' i, t^i * v i) * W m t =
      (W m t*(1-t)) * (∑' i, t^i * v i) by ring, W, geom_sum_mul_neg]
  linarith

theorem Level.block (hf : Level n f) (ht : 0 ≤ t) (ht' : t < 1) (z : ℕ) :
    P t f z * W (period n) t = 3 * ∑ i ∈ range (period n), t^i * mask f (2^(i+1)*z) := by
  let v := fun i : ℕ => mask f (2^(i+1)*z)
  have hp : Function.Periodic v (period n) := by
    intro i
    apply hf.mask_rep
    rw [Nat.add_right_comm, pow_add (2 : ℕ) (i+1)]
    exact ((pow_period n).mul_left (2^(i+1))).mul_right z |>.trans (by rw [mul_one])
  have e : P t f z = 3*(1-t)*(∑' i, t^i*v i) := by
    unfold P
    congr 1
    apply tsum_congr
    intro i
    unfold v
    rw [hf.mask_eq]
    split <;> simp
  rw [e, mul_assoc (3 : ℝ), mul_assoc (3 : ℝ), geometric_block (period_pos n) ht ht' v hp]

lemma Level.step (hf : Level n f) (ht : 0 ≤ t) (ht' : t < 1) : Level (n+1) (P t f) := by
  have d := (W_pos (period_pos n) ht).ne'
  constructor
  · intro x y e
    apply mul_right_cancel₀ d
    rw [hf.block ht ht', hf.block ht ht']
    congr 1
    exact sum_congr rfl (fun i _ => by rw [hf.mask_rep (e.mul_left (2^(i+1)))])
  · intro x hx
    apply mul_right_cancel₀ d
    rw [hf.block ht ht', zero_mul]
    have eq (i : ℕ) : mask f (2^(i+1)*x) = 0 := by
      rw [mask, Nat.mul_mod, hx]
      norm_num
    simp [eq]

private theorem mask_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ range (3*m), mask f i = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e₀ : mask f (3*m) = 0 := by rw [mask, ite_eq_right (by omega)]
    have e₁ : mask f (3*m+1) = f m := by
      rw [mask, ite_eq_left (by omega), show (3*m+1)/3 = m by omega]
    have e₂ : mask f (3*m+2) = 0 := by rw [mask, ite_eq_right (by omega)]
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, e₀, e₁, e₂, add_zero, add_zero]

private lemma mask_perm (hf : Level n f) (k : ℕ) :
    ∑ i ∈ range (3^(n+1)), mask f (2^k*i) = ∑ i ∈ range (3^n), f i := by
  let p := fun i : ℕ => 2^k*i % 3^(n+1)
  have cp : Nat.Coprime (3^(n+1)) (2^k) :=
    ((show Nat.Coprime 3 2 by decide).pow_left _).pow_right _
  have hi (i : ℕ) (u : i < 3^(n+1)) (j : ℕ) (v : j < 3^(n+1)) (w : p i = p j) : i = j :=
    (Nat.ModEq.cancel_left_of_coprime cp (show 2^k*i ≡ 2^k*j [MOD 3^(n+1)] from w)).eq_of_lt_of_lt u v
  have b (i : ℕ) : mask f (2^k*i) = mask f (p i) := by
    apply hf.mask_rep
    unfold p
    rw [Nat.ModEq, Nat.mod_mod]
  simp_rw [b]
  rw [reindex_range p (fun i _ => Nat.mod_lt _ (by positivity)) hi (mask f), pow_succ', mask_sum]

theorem Level.mass (hf : Level n f) (ht : 0 ≤ t) (ht' : t < 1) :
    ∑ i ∈ range (3^(n+1)), P t f i = 3 * ∑ i ∈ range (3^n), f i := by
  apply mul_right_cancel₀ (W_pos (period_pos n) ht).ne'
  rw [sum_mul]
  simp_rw [hf.block ht ht']
  rw [← mul_sum, sum_comm]
  simp_rw [← mul_sum, mask_perm hf]
  rw [← sum_mul, W]
  ring

theorem Level.sub_apply (hf : Level n f) (hq : Level n q) (ht : 0 ≤ t) (ht' : t < 1)
    (z : ℕ) : P t (fun x => f x - q x) z = P t f z - P t q z := by
  apply mul_right_cancel₀ (W_pos (period_pos n) ht).ne'
  rw [sub_mul, (hf.sub hq).block ht ht', hf.block ht ht', hq.block ht ht',
    ← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold mask
  split <;> ring

def χ (x : ℕ) : ℝ := if x % 3 = 0 then 0 else 1

lemma base_level : Level 1 χ := by
  constructor
  · intro x y e
    rw [Nat.ModEq, pow_one] at e
    simp only [χ,e]
  · intro x hx
    exact ite_eq_left hx

def F (t : ℝ) : ℕ → ℕ → ℝ
  | 0 => χ
  | n+1 => P t (F t n)

def D (t : ℝ) (j z : ℕ) := F t (j+1) z - F t j z

lemma H_eq (t : ℝ) : ∀ n : ℕ, H t (n+1) = F t (n+1) := by
  have one : P t (fun _ => 1) = P t χ := by
    funext z
    unfold P
    congr 1
    apply tsum_congr
    intro i
    split
    · rename_i e
      simp only [mem_insert, mem_singleton] at e
      rw [χ, ite_eq_right (by omega)]
    · rfl
  intro j
  induction j with
  | zero => exact one
  | succ j ih =>
    unfold H
    rw [Function.iterate_succ_apply']
    change P t (H t (j+1)) = P t (F t (j+1))
    rw [ih]

lemma F_level (ht : 0 ≤ t) (ht' : t < 1) (i : ℕ) : Level (i+1) (F t i) := by
  induction i with
  | zero => exact base_level
  | succ i ih => exact ih.step ht ht'

lemma D_level (ht : 0 ≤ t) (ht' : t < 1) (i : ℕ) : Level (i+2) (D t i) :=
  (F_level ht ht' (i+1)).sub (F_level ht ht' i).raise

lemma D_next (ht : 0 ≤ t) (ht' : t < 1) (i : ℕ) : D t (i+1) = P t (D t i) := by
  funext z
  exact ((F_level ht ht' (i+1)).sub_apply (F_level ht ht' i).raise ht ht' z).symm

lemma D_mean (ht : 0 ≤ t) (ht' : t < 1) (i : ℕ) :
    ∑ j ∈ range (3^(i+2)), D t i j = 0 := by
  induction i with
  | zero =>
    change (∑ j ∈ range (3^(1+1)), (P t χ j - χ j)) = 0
    rw [sum_sub_distrib, base_level.mass ht ht']
    norm_num [χ, sum_range_succ]
  | succ i ih => rw [D_next ht ht', (D_level ht ht' i).mass ht ht', ih, mul_zero]

private lemma weighted_zero (m : ℕ) (ht : 0 ≤ t) (ht' : t < 1) (v : ℕ → ℝ)
    (hv : ∑ i ∈ range m, v i = 0) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ i, |v i| ≤ b) :
    |∑ i ∈ range m, t^i * v i| ≤ W m t * (m * (1-t) * b) := by
  have w : W m t ≤ (m : ℝ) := by
    calc
      _ ≤ ∑ _i ∈ range m, (1 : ℝ) :=
        sum_le_sum (fun i _ => pow_le_one₀ ht ht'.le)
      _ = _ := by simp
  have d : 1 - t^m ≤ (m : ℝ)*(1-t) := by
    rw [← geom_sum_mul_neg]
    exact mul_le_mul_of_nonneg_right w (sub_nonneg.mpr ht'.le)
  have e : (∑ i ∈ range m, t^i * v i) = ∑ i ∈ range m, (t^i - t^m)*v i := by
    simp_rw [sub_mul, sum_sub_distrib, ← mul_sum, hv, mul_zero, sub_zero]
  rw [e]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold W
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  have lo := pow_le_pow_of_le_one ht ht'.le (mem_range.mp hi).le
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr lo), ← mul_assoc]
  have e' : t^i - t^m ≤ t^i * ((m:ℝ)*(1-t)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left d (pow_nonneg ht i))
    nlinarith [mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht ht'.le (n := i)))
      (pow_nonneg ht m)]
  exact (mul_le_mul_of_nonneg_left (bound i) (sub_nonneg.mpr lo)).trans
    (mul_le_mul_of_nonneg_right e' hb)

lemma D_base (ht : 0 ≤ t) (ht' : t < 1) (z : ℕ) : |D t 0 z| ≤ 12 * (1-t) := by
  by_cases hz : z % 3 = 0
  · rw [(D_level ht ht' 0).off _ hz, abs_zero]
    linarith
  let v := fun i : ℕ => 3 * mask χ (2^(i+1)*z) - 1
  have e : ∑ i ∈ range (period 1), v i = 0 := by
    unfold v
    rw [sum_sub_distrib, ← mul_sum, turn base_level z hz]
    norm_num [χ, period, sum_range_succ]
  have b (i : ℕ) : |v i| ≤ 2 := by
    unfold v mask χ
    split_ifs <;> norm_num
  have w := weighted_zero _ ht ht' _ e (by norm_num : (0:ℝ) ≤ 2) b
  have de : D t 0 z * W (period 1) t = ∑ i ∈ range (period 1), t^i*v i := by
    change (P t χ z - χ z) * W (period 1) t = _
    rw [sub_mul, base_level.block ht ht', show χ z = 1 from ite_eq_right hz, one_mul]
    unfold v W
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [← de, abs_mul, abs_of_pos (W_pos (period_pos 1) ht)] at w
  apply le_of_mul_le_mul_right _ (W_pos (period_pos 1) ht)
  exact w.trans (by norm_num [period]; ring_nf; exact le_rfl)

lemma D_contract (ht : 0 ≤ t) (ht' : t < 1) (i : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (bd : ∀ x, |D t i x| ≤ b) (z : ℕ) :
    |D t (i+1) z| ≤ 54 * 3^i * (1-t) * b := by
  by_cases hz : z % 3 = 0
  · rw [(D_level ht ht' (i+1)).off _ hz, abs_zero]
    have := sub_pos.mpr ht'
    positivity
  let v := fun j : ℕ => mask (D t i) (2^(j+1)*z)
  have e : ∑ j ∈ range (period (i+2)), v j = 0 :=
    (turn (D_level ht ht' i) z hz).trans (D_mean ht ht' i)
  have a (j : ℕ) : |v j| ≤ b := by
    unfold v mask
    split
    · exact bd _
    · rwa [abs_zero]
  have w := weighted_zero _ ht ht' _ e hb a
  apply le_of_mul_le_mul_right _ (W_pos (period_pos (i+2)) ht)
  rw [← abs_of_pos (W_pos (period_pos (i+2)) ht), ← abs_mul,
    abs_of_pos (W_pos (period_pos (i+2)) ht), D_next ht ht', (D_level ht ht' i).block ht ht',
    abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
  apply (mul_le_mul_of_nonneg_left w (by norm_num : (0:ℝ) ≤ 3)).trans
  unfold period
  push_cast
  rw [pow_add (3:ℝ)]
  exact le_of_eq (by ring)

lemma Level.lift (hf : Level n f) {m : ℕ} (hn : n ≤ m) : Level m f :=
  ⟨fun h => hf.rep (Nat.ModEq.of_dvd (pow_dvd_pow 3 hn) h),hf.off⟩

lemma Level.dominate (hf : Level n f) (hq : Level n q) (ht : 0 ≤ t) (ht' : t < 1)
    {b : ℝ} (h : ∀ x, |f x| ≤ b * q x) (z : ℕ) :
    |P t f z| ≤ b * P t q z := by
  have hW := W_pos (period_pos n) ht
  apply le_of_mul_le_mul_right _ hW
  rw [← abs_of_pos hW, ← abs_mul, abs_of_pos hW, mul_assoc b,
    hf.block ht ht', hq.block ht ht', abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
    mul_left_comm b (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (abs_sum_le_sum_abs _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht _), mul_left_comm b]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht _)
  unfold mask
  split
  · exact h _
  · simp

lemma propagate (ht : 0 ≤ t) (ht' : t < 1) {m : ℕ} {b : ℝ}
    (bd : ∀ x, |D t m x| ≤ b) (i : ℕ) (z : ℕ) :
    |D t (m+i) z| ≤ b * F t i z := by
  induction i generalizing z with
  | zero =>
    by_cases hz : z % 3 = 0
    · rw [Nat.add_zero, (D_level ht ht' m).off z hz, abs_zero, F, χ, ite_eq_left hz, mul_zero]
    · rw [F, χ, ite_eq_right hz, mul_one]
      exact bd z
  | succ i ih =>
    rw [← Nat.add_assoc, D_next ht ht', F]
    exact (D_level ht ht' (m+i)).dominate
      ((F_level ht ht' i).lift (by omega)) ht ht' ih z

open Real

def B (δ : ℝ) (i : ℕ) : ℝ := 12*δ *
  exp ((i:ℝ)*((4 + (i:ℝ)/2)*log 3 - log (1/δ)))

variable {δ η : ℝ}

lemma B_pos (hδ : 0 < δ) (i : ℕ) : 0 < B δ i := by
  unfold B
  positivity

lemma B_zero (δ : ℝ) : B δ 0 = 12*δ := by simp [B]

private lemma neg_log (hδ : 0 < δ) : exp (-log (1/δ)) = δ := by
  rw [one_div, log_inv, neg_neg, exp_log hδ]

lemma B_two (hδ : 0 < δ) : B δ 2 = 12 * 3^10 * δ^3 := by
  unfold B
  rw [show ((2:ℕ):ℝ)*((4+((2:ℕ):ℝ)/2)*log 3-log (1/δ)) =
      ((10:ℕ):ℝ)*log 3 + ((2:ℕ):ℝ)*(-log (1/δ)) by push_cast; ring,
    exp_add, exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 3), neg_log hδ]
  ring

lemma B_step (δ : ℝ) (i : ℕ) :
    B δ (i+1) = exp (((i:ℝ)+9/2)*log 3 - log (1/δ)) * B δ i := by
  unfold B
  rw [mul_left_comm _ (12*δ), ← exp_add]
  push_cast
  ring_nf

lemma B_major (hδ : 0 < δ) (h1 : δ < 1) (i z : ℕ) : |D (1-δ) i z| ≤ B δ i := by
  have ht : 0 ≤ 1-δ := by linarith
  have ht' : 1-δ < 1 := by linarith
  induction i generalizing z with
  | zero =>
    rw [B_zero]
    exact (D_base ht ht' z).trans (by linarith)
  | succ i ih =>
    apply (D_contract ht ht' i (B_pos hδ i).le ih z).trans
    rw [B_step, sub_sub_cancel]
    apply mul_le_mul_of_nonneg_right _ (B_pos hδ i).le
    have p : 0 < log 3 := log_pos (by norm_num)
    calc
      _ ≤ exp ((i:ℝ)*log 3 + ((4:ℕ):ℝ)*log 3 + -log (1/δ)) := by
        rw [exp_add, exp_add, exp_nat_mul, exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 3),
          neg_log hδ]
        nlinarith [mul_pos (pow_pos (by norm_num : (0:ℝ) < 3) i) hδ]
      _ ≤ _ := by rw [exp_le_exp]; push_cast; linarith

lemma B_half (hδ : 0 < δ) (i : ℕ)
    (hi : ((i:ℝ)+6)*log 3 ≤ log (1/δ)) : 2*B δ (i+1) ≤ B δ i := by
  have p : 0 < log 3 := log_pos (by norm_num)
  have a : exp (((i:ℝ)+9/2)*log 3 - log (1/δ)) ≤ (1:ℝ)/3 := by
    refine le_trans (b := exp (-log 3)) (exp_le_exp.mpr (by linarith)) ?_
    rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 3), one_div]
  rw [B_step, ← mul_assoc]
  exact mul_le_of_le_one_left (B_pos hδ i).le (by linarith)

lemma early (hδ : 0 < δ) (h1 : δ < 1) (a j : ℕ) (ha : a ≤ j)
    (hj : ((j:ℝ)+6)*log 3 ≤ log (1/δ)) (z : ℕ) :
    |F (1-δ) j z - F (1-δ) a z| ≤ 2 * B δ a - 2 * B δ j := by
  induction j,ha using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have p : 0 < log 3 := log_pos (by norm_num)
    push_cast at hj
    have e : ((j:ℝ)+6)*log 3 ≤ log (1/δ) := by linarith
    apply (abs_sub_le _ (F (1-δ) j z) _).trans
    have b := B_major hδ h1 j z
    unfold D at b
    linarith [B_half hδ j e, ih e]

def horizon (η δ : ℝ) := exp ((1 / (2 * log 3) - η) * (log (1/δ))^2)

private lemma cutoff_arith {u v : ℝ} (hv : 0 < v) (hη : 0 < η)
    (hu : 8*v ≤ u) (hu' : 7/η ≤ u) :
    ∃ m : ℕ, 2 ≤ m ∧ ((m:ℝ)+6)*v ≤ u ∧
      (1 / (2*v) - η)*u^2 + (m:ℝ)*((4 + (m:ℝ)/2)*v - u) ≤ -2*u := by
  let m := ⌊u/v⌋₊ - 6
  have h8 : 8 ≤ ⌊u/v⌋₊ := Nat.le_floor ((le_div_iff₀ hv).mpr (by norm_num; exact hu))
  have em : (m:ℝ) + 6 = (⌊u/v⌋₊ : ℝ) := by
    exact_mod_cast (show m+6 = ⌊u/v⌋₊ by unfold m; omega)
  have u0 : 0 ≤ u := by linarith
  have lo : ((m:ℝ)+6)*v ≤ u := by
    rw [em, ← le_div_iff₀ hv]
    exact Nat.floor_le (div_nonneg u0 hv.le)
  have hi : u ≤ ((m:ℝ)+7)*v := by
    rw [← div_le_iff₀ hv]
    linarith [Nat.lt_floor_add_one (u/v)]
  refine ⟨m,by unfold m; omega,lo,?_⟩
  have e : 1/(2*v)*u^2 ≤ ((m:ℝ)+7)*u/2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hi u0]
  have uη := (div_le_iff₀ hη).mp hu'
  have b : (4+(m:ℝ)/2)*v ≤ u/2+v := by linarith
  nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right uη u0]

lemma cutoff (hδ : 0 < δ) (hη : 0 < η)
    (hu : 8*log 3 ≤ log (1/δ)) (hu' : 7/η ≤ log (1/δ)) :
    ∃ m : ℕ, 2 ≤ m ∧ ((m:ℝ)+6)*log 3 ≤ log (1/δ) ∧
      horizon η δ * B δ m ≤ 12*δ^3 := by
  obtain ⟨m,hm,hlo,hhi⟩ := cutoff_arith (log_pos (by norm_num : (1:ℝ) < 3)) hη hu hu'
  refine ⟨m,hm,hlo,?_⟩
  unfold horizon B
  rw [mul_left_comm _ (12*δ), ← exp_add]
  apply (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hhi) (by positivity : 0 ≤ 12*δ)).trans
  rw [show -2*log (1/δ) = -log (1/δ) + -log (1/δ) by ring, exp_add, neg_log hδ]
  exact le_of_eq (by ring)

/-- A finite induction suffices to control all the powers needed in the tail. -/
theorem bootstrap (hδ : 0 < δ) (hs : δ < 1/100) {m : ℕ}
    (hm : ((m:ℝ)+6)*log 3 ≤ log (1/δ)) (tail : horizon η δ * B δ m ≤ 12*δ^3)
    (j : ℕ) (hj : (j:ℝ) ≤ horizon η δ) (z : ℕ) :
    |F (1-δ) j z| ≤ 2 ∧ ∀ a : ℕ, a ≤ j → a ≤ m →
      |F (1-δ) j z - F (1-δ) a z| ≤ 2 * B δ a + 2 * j * B δ m := by
  have h1 : δ < 1 := by linarith
  have ht : 0 ≤ 1-δ := by linarith
  have ht' : 1-δ < 1 := by linarith
  have bm := B_pos hδ m
  induction j using Nat.strong_induction_on generalizing z with
  | ind j ih =>
    have drift (a : ℕ) (ha : a ≤ j) (ha' : a ≤ m) :
        |F (1-δ) j z - F (1-δ) a z| ≤ 2 * B δ a + 2 * j * B δ m := by
      by_cases e : j ≤ m
      · have he := (mul_le_mul_of_nonneg_right
          (show (j:ℝ)+6 ≤ m+6 from by exact_mod_cast Nat.add_le_add_right e 6)
          (log_pos (by norm_num : (1:ℝ) < 3)).le).trans hm
        exact (early hδ h1 a j ha he z).trans
          (by nlinarith [B_pos hδ j, mul_nonneg (Nat.cast_nonneg j) bm.le])
      obtain ⟨i,ei⟩ : ∃ i, j = m+i+1 := ⟨j-m-1, by omega⟩
      have use (k : ℕ) (hk : k < j) :=
        ih k hk ((Nat.cast_le.mpr hk.le).trans hj) z
      have d := propagate ht ht' (B_major hδ h1 m) i z
      have p := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (use i (by omega)).1) bm.le
      have q := (use (m+i) (by omega)).2 a (by omega) ha'
      rw [ei]
      apply (abs_sub_le _ (F (1-δ) (m+i) z) _).trans
      unfold D at d
      push_cast at q ⊢
      linarith
    refine ⟨?_,drift⟩
    have e := drift 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [B_zero] at e
    have b0 : |F (1-δ) 0 z| ≤ 1 := by rw [F, χ]; split <;> norm_num
    have ht3 : δ^3 ≤ δ := by
      nlinarith [mul_le_mul_of_nonneg_left (show δ^2 ≤ 1 by nlinarith) hδ.le]
    have jle := (mul_le_mul_of_nonneg_right hj bm.le).trans tail
    have := (abs_sub_abs_le_abs_sub _ _).trans e
    linarith

/- The first two periods determine the coefficients. -/

abbrev good (b z : ℕ) : Prop := 2^b*z % 9 ∈ ({4,7} : Finset ℕ)
def child (b z : ℕ) : ℕ := (2^b*z-1)/3
def weight (bc : ℕ × ℕ) : ℕ := bc.1 + bc.2 - 2

private lemma shift_range (m : ℕ) (v : ℕ → ℝ) :
    ∑ j ∈ Icc 1 m, v j = ∑ j ∈ range m, v (j+1) := by
  refine sum_bij' (fun j _ => j-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [mem_Icc, mem_range] at *; omega
  · intro j hj; simp only [mem_Icc, mem_range] at *; omega
  · intro j hj; have := mem_Icc.mp hj; omega
  · intro i _; omega
  · intro j hj
    rw [Nat.sub_add_cancel (mem_Icc.mp hj).1]

private lemma block_Icc (hf : Level n f) (ht : 0 ≤ t) (ht' : t < 1) (z : ℕ) :
    P t f z * W (period n) t =
      3 * ∑ b ∈ Icc 1 (period n), if good b z then t^(b-1) * f (child b z) else 0 := by
  rw [hf.block ht ht', shift_range]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [hf.mask_eq, Nat.add_sub_cancel]
  unfold good child
  split <;> simp

private lemma first_form (ht : 0 ≤ t) (ht' : t < 1) (z : ℕ) :
    F t 1 z * W 6 t = 3 * ∑ b ∈ Icc (1:ℕ) 6, if good b z then t^(b-1) else 0 := by
  change P t χ z * W (period 1) t = _
  rw [block_Icc base_level ht ht', show period 1 = 6 by decide]
  congr 1
  apply sum_congr rfl
  intro b _
  split
  · rename_i e
    simp only [good, mem_insert, mem_singleton] at e
    rw [χ, child, ite_eq_right (by omega), mul_one]
  · rfl

theorem second_form (ht : 0 ≤ t) (ht' : t < 1) (z : ℕ) :
    F t 2 z * (W 18 t * W 6 t) = 9 * ∑ p ∈ L z, t^(weight p) := by
  change P t (F t 1) z * (W (period 2) t * W 6 t) = _
  rw [← mul_assoc, block_Icc (F_level ht ht' 1) ht ht', show period 2 = 18 by decide,
    L, sum_filter, sum_product, mul_assoc, sum_mul, mul_sum, mul_sum]
  apply sum_congr rfl
  intro b hb
  change 3 * ((if good b z then t^(b-1)*F t 1 (child b z) else 0)*W 6 t) =
    9 * ∑ d ∈ Icc (1:ℕ) 6, if good b z ∧ good d (child b z) then t^(weight (b,d)) else 0
  by_cases e : good b z
  · rw [ite_eq_left e, mul_assoc (t^(b-1)), first_form ht ht']
    simp only [e, true_and, mul_sum]
    apply sum_congr rfl
    intro d hd
    have eq : weight (b,d) = b-1 + (d-1) := by
      have := mem_Icc.mp hb
      have := mem_Icc.mp hd
      change b+d-2 = _
      omega
    rw [eq,pow_add]
    split <;> ring
  · simp [e]

private lemma reduction (z : ℕ) :
    g (z % 27) = g z ∧ L (z % 27) = L z := by
  have e (b : ℕ) : 2^b * (z % 27) ≡ 2^b * z [MOD 27] :=
    (show z % 27 ≡ z [MOD 27] by rw [Nat.ModEq,Nat.mod_mod]).mul_left _
  have u (b : ℕ) : 2^b * (z % 27) % 9 = 2^b*z % 9 :=
    Nat.ModEq.of_dvd (by decide : 9 ∣ 27) (e b)
  constructor
  · unfold g
    simp_rw [u]
  · unfold L
    ext ⟨b,d⟩
    simp only [mem_filter, u]
    by_cases a : 2^b*z % 9 ∈ ({4,7} : Finset ℕ)
    · have e' := e b
      unfold Nat.ModEq at e'
      simp only [mem_insert, mem_singleton] at a
      have t' : (2^b*(z % 27)-1)/3 ≡ (2^b*z-1)/3 [MOD 9] := by
        unfold Nat.ModEq
        omega
      rw [show 2^d*((2^b*(z % 27)-1)/3) % 9 = 2^d*((2^b*z-1)/3) % 9 from t'.mul_left _]
    · simp [a]

private lemma moments_table : ∀ z : Fin 27, z.val % 3 ≠ 0 →
    (L z.val).card = 12 ∧
    (∑ p ∈ L z.val, weight p) =
      90 + 6*((Icc 1 6).filter (fun b : ℕ => 2^b*z.val % 9 ∈ ({4,7} : Finset ℕ))).sum id := by
  decide

def Jet (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Continuous r ∧ ∀ x : ℝ, f x = a + b*x + c*x^2 + r x*x^3

namespace Jet

variable {f g : ℝ → ℝ} {a b c u v w : ℝ}

lemma const (a : ℝ) : Jet (fun _ => a) a 0 0 :=
  ⟨fun _ => 0, continuous_const, fun _ => by ring⟩

lemma add (hf : Jet f a b c) (hg : Jet g u v w) :
    Jet (fun x => f x + g x) (a+u) (b+v) (c+w) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  exact ⟨fun x => r x + s x, hr.add hs, fun x => by dsimp only; rw [er,es]; ring⟩

lemma mul (hf : Jet f a b c) (hg : Jet g u v w) :
    Jet (fun x => f x * g x) (a*u) (b*u+a*v) (c*u+b*v+a*w) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨s,hs,es⟩ := hg
  refine ⟨fun x => (b*w+c*v+c*w*x) + r x*(u+v*x+w*x^2+s x*x^3) +
    s x*(a+b*x+c*x^2), by fun_prop, ?_⟩
  intro x
  dsimp only
  rw [er,es]
  ring

lemma power (n : ℕ) :
    Jet (fun x => (1-x)^n) 1 (-(n:ℝ)) (n.choose 2) := by
  induction n with
  | zero => simpa using const 1
  | succ n ih =>
    have h : Jet (fun x => 1-x) 1 (-1) 0 :=
      ⟨fun _ => 0, continuous_const, fun _ => by ring⟩
    have u := ih.mul h
    rw [show (n+1).choose 2 = n + n.choose 2 by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]]
    push_cast
    simp only [pow_succ]
    convert u using 1 <;> ring

lemma total {α : Type} (s : Finset α) (e : α → ℕ) :
    Jet (fun x => ∑ i ∈ s, (1-x)^(e i)) s.card
      (-((∑ i ∈ s, e i : ℕ):ℝ)) ((∑ i ∈ s, (e i).choose 2 : ℕ):ℝ) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hs ih =>
    simp only [sum_insert hs, card_insert_of_notMem hs]
    simp only [Nat.cast_add,Nat.cast_one]
    convert (power (e i)).add ih using 1 <;> ring

lemma den :
    Jet (fun x => W 18 (1-x)*W 6 (1-x)) 108 (-1188) 7551 := by
  have u : Jet (fun x => W 18 (1-x)) 18 (-153) 816 := by
    have h := total (range 18) id
    rw [card_range,show ∑ i ∈ range 18, id i = 153 by decide,
      show (∑ i ∈ range 18, (id i).choose 2) = 816 by decide] at h
    norm_num at h
    exact h
  have v : Jet (fun x => W 6 (1-x)) 6 (-15) 20 := by
    have h := total (range 6) id
    rw [card_range,show ∑ i ∈ range 6, id i = 15 by decide,
      show (∑ i ∈ range 6, (id i).choose 2) = 20 by decide] at h
    norm_num at h
    exact h
  convert u.mul v using 1 <;> norm_num

lemma numerator (z : Fin 27) (hz : z.val % 3 ≠ 0) :
    Jet (fun x => 9 * ∑ p ∈ L z, (1-x)^(weight p)) 108
      (-1188+108*InvQuad.g z) (7551-1188*InvQuad.g z+108*InvQuad.c z) := by
  obtain ⟨hc,he⟩ := moments_table z hz
  have a := (const 9).mul (total (L z) weight)
  rw [hc,he] at a
  unfold InvQuad.c InvQuad.g
  unfold weight at a ⊢
  push_cast at a
  simp only [id_eq] at a
  convert a using 1 <;> ring

lemma quotient (z : ℕ) :
    Jet (fun x => W 18 (1-x)*W 6 (1-x)*(1+x*InvQuad.g z+x^2*InvQuad.c z))
      108 (-1188+108*InvQuad.g z) (7551-1188*InvQuad.g z+108*InvQuad.c z) := by
  have h : Jet (fun x => 1+x*InvQuad.g z+x^2*InvQuad.c z) 1 (InvQuad.g z) (InvQuad.c z) :=
    ⟨fun _ => 0,continuous_const,fun _ => by ring⟩
  convert den.mul h using 1 <;> ring

end Jet

private lemma W_one {m : ℕ} (hm : 0 < m) (ht : 0 ≤ t) : 1 ≤ W m t := by
  have e : t^0 ≤ W m t := single_le_sum (f := fun j => t^j)
    (fun _ _ => pow_nonneg ht _) (mem_range.mpr hm)
  rwa [pow_zero] at e

lemma local_second (z : Fin 27) (hz : z.val % 3 ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
      |F (1-δ) 2 z - 1 - δ*g z - δ^2*c z| ≤ K*δ^3 := by
  obtain ⟨r,hr,er⟩ := Jet.numerator z hz
  obtain ⟨s,hs,es⟩ := Jet.quotient z
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hr.sub hs).continuousOn
  refine ⟨K, (norm_nonneg _).trans (hK 0 (by simp)), ?_⟩
  intro δ hδ h1
  have ht : 0 ≤ 1-δ := by linarith
  have ht' : 1-δ < 1 := by linarith
  dsimp only at er es
  have e := er δ
  rw [← second_form ht ht'] at e
  let den := W 18 (1-δ)*W 6 (1-δ)
  have d1 : 1 ≤ den := one_le_mul_of_one_le_of_one_le
    (W_one (by decide) ht) (W_one (by decide) ht)
  have eq : (F (1-δ) 2 z - 1 - δ*g z - δ^2*c z)*den = (r δ-s δ)*δ^3 := by
    unfold den
    linear_combination e - es δ
  have h := hK δ ⟨hδ.le,h1.le⟩
  rw [Real.norm_eq_abs] at h
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) d1)
  rw [← abs_of_nonneg (show 0 ≤ den by linarith), ← abs_mul, eq, abs_mul,
    abs_of_nonneg (pow_nonneg hδ.le 3)]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem uniform_second :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (δ : ℝ) (z : ℕ), 0 < δ → δ < 1 → z % 3 ≠ 0 →
      |F (1-δ) 2 z - 1 - δ*g z - δ^2*c z| ≤ K*δ^3 := by
  have ex (z : Fin 27) : ∃ K : ℝ, 0 ≤ K ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → z.val % 3 ≠ 0 →
      |F (1-δ) 2 z - 1 - δ*g z - δ^2*c z| ≤ K*δ^3 := by
    by_cases hz : z.val % 3 ≠ 0
    · obtain ⟨K,hk,e⟩ := local_second z hz
      exact ⟨K,hk,fun d a b _ => e d a b⟩
    · exact ⟨0,le_rfl,fun _ _ _ h => (hz h).elim⟩
  choose K hk using ex
  refine ⟨∑ z, K z,sum_nonneg (fun i _ => (hk i).1),?_⟩
  intro δ z hδ h1 hz
  let i : Fin 27 := ⟨z % 27,Nat.mod_lt _ (by decide)⟩
  have hi : i.val % 3 ≠ 0 := by
    change z % 27 % 3 ≠ 0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 27)]
  have eq : F (1-δ) 2 z = F (1-δ) 2 i :=
    (F_level (by linarith : 0 ≤ 1-δ) (by linarith) 2).fold _
  have ge : g i = g z := (reduction z).1
  have ce : c i = c z := by
    unfold c
    rw [ge, show L i = L z from (reduction z).2]
  rw [eq, ← ge, ← ce]
  exact ((hk i).2 δ hδ h1 hi).trans
    (mul_le_mul_of_nonneg_right (single_le_sum (f := K) (fun j _ => (hk j).1) (mem_univ i))
      (by positivity))

theorem result :
    ∀ η : ℝ, 0 < η → η < 1 / (2 * Real.log 3) → ∃ ε K : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < K ∧
      ∀ (δ : ℝ) (j z : ℕ), 0 < δ → δ < ε → z % 3 ≠ 0 → 2 ≤ j →
      (j : ℝ) ≤ Real.exp ((1 / (2 * Real.log 3) - η) * (Real.log (1 / δ)) ^ 2) →
      |H (1 - δ) j z - 1 - δ * g z - δ^2 * c z| ≤ K * δ^3 := by
  intro η hη _
  obtain ⟨K,hK,u⟩ := uniform_second
  refine ⟨min (1/100) (exp (-(8*log 3 + 7/η))), K + 24*3^10 + 24,
    by positivity,lt_of_le_of_lt (min_le_left _ _) (by norm_num),by positivity,?_⟩
  intro δ j z hδ hs hz hj jle
  obtain ⟨hs',hlog⟩ := lt_min_iff.mp hs
  have h1 : δ < 1 := by linarith
  have ee := log_lt_log hδ hlog
  rw [log_exp] at ee
  have hh : 8*log 3+7/η ≤ log (1/δ) := by rw [one_div, log_inv]; linarith
  obtain ⟨m,hm,lo,tail⟩ := cutoff hδ hη
    (by linarith [show (0:ℝ) < 7/η by positivity])
    (by linarith [log_pos (by norm_num : (1:ℝ) < 3)])
  have drift := (bootstrap hδ hs' lo tail j jle z).2 2 hj hm
  rw [B_two hδ] at drift
  have jb := (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ horizon η δ from jle)
    (B_pos hδ m).le).trans tail
  have eq : H (1-δ) j = F (1-δ) j := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact H_eq _ _
  rw [eq, show F (1-δ) j z - 1 - δ*g z - δ^2*c z =
    (F (1-δ) j z - F (1-δ) 2 z) + (F (1-δ) 2 z - 1 - δ*g z - δ^2*c z) by ring]
  apply (abs_add_le _ _).trans
  linarith [u δ z hδ h1 hz]

end
end InvQuad

theorem Conjectures.Collatz.InverseQuadraticDepth : (by
  classical
  exact (let g : ℕ → ℝ := fun z => let A := (Finset.Icc 1 6).filter (fun b : ℕ => 2 ^ b * z % 9 ∈ ({4, 7} : Finset ℕ)); (7 - (A.sum (fun b => (b : ℝ)))) / 2; let P : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun t f z => 3 * (1 - t) * (∑' j : ℕ, if 2 ^ (j+1) * z % 9 ∈ ({4, 7} : Finset ℕ) then t ^ j * f ((2 ^ (j+1) * z - 1) / 3) else 0); let H : ℝ → ℕ → ℕ → ℝ := fun t k z => ((P t)^[k]) (fun _ : ℕ => (1 : ℝ)) z; 
    let L : ℕ → Finset (ℕ × ℕ) := fun z =>
      ((Finset.Icc 1 18 ×ˢ Finset.Icc 1 6) : Finset (ℕ × ℕ)).filter (fun bc =>
        2^bc.1 * z % 9 ∈ ({4, 7} : Finset ℕ) ∧
        2^bc.2 * ((2^bc.1 * z - 1) / 3) % 9 ∈ ({4, 7} : Finset ℕ));
    let c : ℕ → ℝ := fun z =>
      (9 * (∑ bc ∈ L z, (Nat.choose (bc.1 + bc.2 - 2) 2 : ℝ)) - 7551 + 1188 * g z) / 108;
    ∀ η : ℝ, 0 < η → η < 1 / (2 * Real.log 3) → ∃ ε K : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < K ∧
      ∀ (δ : ℝ) (j z : ℕ), 0 < δ → δ < ε → z % 3 ≠ 0 → 2 ≤ j →
      (j : ℝ) ≤ Real.exp ((1 / (2 * Real.log 3) - η) * (Real.log (1 / δ)) ^ 2) →
      |H (1 - δ) j z - 1 - δ * g z - δ^2 * c z| ≤ K * δ^3)) := by
  exact InvQuad.result
