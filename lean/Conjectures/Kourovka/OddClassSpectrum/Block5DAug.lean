import Conjectures.Kourovka.OddClassSpectrum.Block5DAugCore
import Conjectures.Kourovka.OddClassSpectrum.Bank.Shape

namespace OddSpectrum.Block5DAug

open scoped BigOperators Matrix

-- ============================================================
-- Part E: Soundness of the 6-Step Bit-Parallel (1+2c)^2 Evaluator
-- ============================================================

-- ------------------------------------------------------------
-- E1. Bit-Packing Toolkit (pack, packRec, packPos)
-- ------------------------------------------------------------

private theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private theorem nat_beq_eq (a b : ℕ) : Nat.beq a b = (a == b) := rfl
private theorem nat_lor_eq (a b : ℕ) : Nat.lor a b = (a ||| b) := rfl
private theorem nat_land_eq (a b : ℕ) : Nat.land a b = (a &&& b) := rfl
private theorem nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = (a <<< b) := rfl
private theorem nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = (a >>> b) := rfl

def pack (W n : ℕ) (f : Fin n → ℕ) : ℕ := ∑ i : Fin n, f i * 2 ^ (W * i.val)

theorem pack_congr {W n : ℕ} {f g : Fin n → ℕ} (h : ∀ i, f i = g i) : pack W n f = pack W n g :=
  Finset.sum_congr rfl fun i _ => by rw [h i]

theorem pack2D_congr {f g : Fin 40 → Fin 40 → ℕ} (h : ∀ j i, f j i = g j i) :
    pack 320 40 (fun j => pack 8 40 (f j)) = pack 320 40 (fun j => pack 8 40 (g j)) :=
  pack_congr fun j => pack_congr fun i => h j i

def packRec (W : ℕ) : (n : ℕ) → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => packRec W n f + f n * 2 ^ (W * n)

private theorem packRec_congr (W m : ℕ) {g1 g2 : ℕ → ℕ} (hg : ∀ i < m, g1 i = g2 i) :
    packRec W m g1 = packRec W m g2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [packRec]
    rw [ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)), hg m (Nat.lt_succ_self m)]

theorem pack_eq_packRec (W n : ℕ) (f : Fin n → ℕ) :
    pack W n f = packRec W n (fun i => if h : i < n then f ⟨i, h⟩ else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold pack; rw [Fin.sum_univ_castSucc]; dsimp only [packRec]
    have h1 : pack W n (fun i => f i.castSucc) = packRec W n (fun i => if h : i < n + 1 then f ⟨i, h⟩ else 0) :=
      (ih (fun i => f i.castSucc)).trans (packRec_congr W n fun i hi => by
        rw [dite_eq_left hi, dite_eq_left (Nat.lt_succ_of_lt hi)]; rfl)
    change pack W n (fun i => f i.castSucc) + f (Fin.last n) * 2 ^ (W * n) = _
    rw [h1, dite_eq_left (Nat.lt_succ_self n)]; rfl

theorem pack_lt {W n : ℕ} {f : Fin n → ℕ} (hf : ∀ i, f i < 2 ^ W) : pack W n f < 2 ^ (W * n) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    unfold pack; rw [Fin.sum_univ_castSucc]
    have h1 : pack W n (fun i => f i.castSucc) < 2 ^ (W * n) := ih fun i => hf i.castSucc
    have h2 : f (Fin.last n) + 1 ≤ 2 ^ W := hf (Fin.last n)
    have h3 : (f (Fin.last n) + 1) * 2 ^ (W * n) ≤ 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2
    have h4 : 2 ^ W * 2 ^ (W * n) = 2 ^ (W * (n + 1)) := by rw [← pow_add, mul_add, mul_one, Nat.add_comm]
    change pack W n (fun i => f i.castSucc) + f (Fin.last n) * 2 ^ (W * n) < _
    linarith [h1, h3, h4]

theorem pack_add {W n : ℕ} (f g : Fin n → ℕ) :
    pack W n f + pack W n g = pack W n (fun i => f i + g i) := by
  unfold pack; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => (Nat.add_mul _ _ _).symm

theorem pack_sub {W n : ℕ} {f g : Fin n → ℕ} (h : ∀ i, g i ≤ f i) :
    pack W n f - pack W n g = pack W n (fun i => f i - g i) := by
  apply Nat.sub_eq_of_eq_add; rw [pack_add]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (Nat.sub_add_cancel (h i)).symm

theorem pack_mul_left {W n : ℕ} (c : ℕ) (f : Fin n → ℕ) :
    c * pack W n f = pack W n (fun i => c * f i) := by
  unfold pack; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem pack_mul_right {W n : ℕ} (f : Fin n → ℕ) (c : ℕ) :
    pack W n f * c = pack W n (fun i => f i * c) := by
  rw [mul_comm, pack_mul_left]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem pack_sum {W m n : ℕ} (f : Fin m → Fin n → ℕ) :
    (∑ j : Fin m, pack W n (f j)) = pack W n (fun i => ∑ j : Fin m, f j i) := by
  unfold pack; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm

theorem pack_ones_mul (W n : ℕ) : pack W n (fun _ => 1) * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    unfold pack; rw [Fin.sum_univ_castSucc]
    change (pack W n (fun _ => 1) + 1 * 2 ^ (W * n)) * (2 ^ W - 1) = 2 ^ (W * (n + 1)) - 1
    rw [Nat.add_mul, ih, one_mul]
    have h1 : 1 ≤ 2 ^ (W * n) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ W := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 2 ^ (W * n) * 2 ^ W = 2 ^ (W * (n + 1)) := by rw [← pow_add, mul_add, mul_one]
    rw [← h3]
    have h12 : 1 ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_pos h1 h2
    zify [h1, h2, h12]; ring

private theorem testBit_add_mul_pow {A B s : ℕ} (hA : A < 2 ^ s) (b : ℕ) :
    (A + B * 2 ^ s).testBit b = if b < s then A.testBit b else B.testBit (b - s) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hbs : b < s
  · rw [ite_eq_left hbs, Nat.testBit_eq_decide_div_mod_eq]
    have hs : s = b + (s - b - 1) + 1 := by omega
    have h2s : 2 ^ s = (2 * 2 ^ (s - b - 1)) * 2 ^ b := by
      calc 2 ^ s = 2 ^ (b + (s - b - 1) + 1) := by rw [← hs]
        _ = 2 ^ b * 2 ^ (s - b - 1) * 2 := by rw [pow_succ, pow_add]
        _ = (2 * 2 ^ (s - b - 1)) * 2 ^ b := by ring
    rw [h2s, ← mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
    have hev : (A / 2 ^ b + B * (2 * 2 ^ (s - b - 1))) % 2 = (A / 2 ^ b) % 2 := by
      rw [show B * (2 * 2 ^ (s - b - 1)) = 2 * (B * 2 ^ (s - b - 1)) by ring, Nat.add_mul_mod_self_left]
    rw [hev]
  · rw [ite_eq_right hbs, Nat.testBit_eq_decide_div_mod_eq]
    have hb : b = s + (b - s) := by omega
    conv_lhs => rw [hb, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
      Nat.div_eq_of_lt hA, zero_add]

theorem testBit_pack {W n : ℕ} (hW : 0 < W) {f : Fin n → ℕ} (hf : ∀ i, f i < 2 ^ W) (b : ℕ) :
    (pack W n f).testBit b = if h : b / W < n then (f ⟨b / W, h⟩).testBit (b % W) else false := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    unfold pack; rw [Fin.sum_univ_castSucc]
    change (pack W n (fun i => f i.castSucc) + f (Fin.last n) * 2 ^ (W * n)).testBit b = _
    rw [testBit_add_mul_pow (pack_lt fun i => hf i.castSucc)]
    by_cases hbs : b < W * n
    · have hdiv : b / W < n := Nat.div_lt_of_lt_mul (mul_comm W n ▸ hbs)
      rw [ite_eq_left hbs, ih (fun i => hf i.castSucc), dite_eq_left hdiv, dite_eq_left (Nat.lt_succ_of_lt hdiv)]; rfl
    · rw [ite_eq_right hbs]
      by_cases hlt : b < W * (n + 1)
      · have hdiv : b / W = n := by
          have h1 : n ≤ b / W := (Nat.le_div_iff_mul_le hW).mpr (by rw [mul_comm]; omega)
          have h2 : b / W < n + 1 := Nat.div_lt_of_lt_mul (mul_comm W (n + 1) ▸ hlt)
          omega
        have hmod : b - W * n = b % W := by
          have := Nat.div_add_mod b W; rw [hdiv] at this; omega
        rw [dite_eq_left (by omega : b / W < n + 1), hmod]
        have hfin : (⟨b / W, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext hdiv
        rw [hfin]
      · have hdiv : ¬(b / W < n + 1) := by
          intro h; have := Nat.div_add_mod b W; have := Nat.mod_lt b hW; nlinarith
        have hmul : W * (n + 1) = W * n + W := by ring
        have hgeW : W ≤ b - W * n := by omega
        rw [dite_eq_right hdiv, Nat.testBit_lt_two_pow]
        calc f (Fin.last n) < 2 ^ W := hf (Fin.last n)
          _ ≤ 2 ^ (b - W * n) := Nat.pow_le_pow_right (by norm_num) hgeW

private theorem pack8_lt320 {f : Fin 40 → ℕ} (hf : ∀ i, f i < 256) : pack 8 40 f < 2 ^ 320 := by
  have h := pack_lt (W := 8) (n := 40) hf
  rwa [show 8 * 40 = 320 from rfl] at h

private theorem pack40_lt1600 {f : Fin 40 → ℕ} (hf : ∀ i, f i < 2 ^ 40) : pack 40 40 f < 2 ^ 1600 := by
  have h := pack_lt (W := 40) (n := 40) hf
  rwa [show 40 * 40 = 1600 from rfl] at h

theorem testBit_pack2D {f : Fin 40 → Fin 40 → ℕ} (hf : ∀ j i, f j i < 256) (b : ℕ) :
    (pack 320 40 (fun j => pack 8 40 (f j))).testBit b =
      if h : b / 320 < 40 then (f ⟨b / 320, h⟩ ⟨(b % 320) / 8, by omega⟩).testBit (b % 8) else false := by
  have hlt : ∀ j : Fin 40, pack 8 40 (f j) < 2 ^ 320 := fun j => pack8_lt320 (hf j)
  rw [testBit_pack (by norm_num) hlt b]
  by_cases h : b / 320 < 40
  · rw [dite_eq_left h, dite_eq_left h, testBit_pack (by norm_num) (fun i => hf ⟨b / 320, h⟩ i) (b % 320)]
    have hlt40 : (b % 320) / 8 < 40 := by omega
    rw [dite_eq_left hlt40, show (b % 320) % 8 = b % 8 by omega]
  · rw [dite_eq_right h, dite_eq_right h]

theorem pack_lor {W n : ℕ} (hW : 0 < W) {f g : Fin n → ℕ} (hf : ∀ i, f i < 2 ^ W) (hg : ∀ i, g i < 2 ^ W) :
    Nat.lor (pack W n f) (pack W n g) = pack W n (fun i => Nat.lor (f i) (g i)) := by
  have hfg : ∀ i, Nat.lor (f i) (g i) < 2 ^ W := fun i => Nat.or_lt_two_pow (hf i) (hg i)
  apply Nat.eq_of_testBit_eq; intro b
  change (pack W n f ||| pack W n g).testBit b = _
  rw [Nat.testBit_or, testBit_pack hW hf b, testBit_pack hW hg b, testBit_pack hW hfg b]
  split_ifs with h
  · exact (Nat.testBit_or ..).symm
  · rfl

theorem pack_land {W n : ℕ} (hW : 0 < W) {f g : Fin n → ℕ} (hf : ∀ i, f i < 2 ^ W) (hg : ∀ i, g i < 2 ^ W) :
    Nat.land (pack W n f) (pack W n g) = pack W n (fun i => Nat.land (f i) (g i)) := by
  have hfg : ∀ i, Nat.land (f i) (g i) < 2 ^ W := fun i => Nat.and_lt_two_pow _ (hg i)
  apply Nat.eq_of_testBit_eq; intro b
  change (pack W n f &&& pack W n g).testBit b = _
  rw [Nat.testBit_and, testBit_pack hW hf b, testBit_pack hW hg b, testBit_pack hW hfg b]
  split_ifs with h
  · exact (Nat.testBit_and ..).symm
  · rfl

theorem pack_lor2D {f g : Fin 40 → Fin 40 → ℕ} (hf : ∀ j i, f j i < 256) (hg : ∀ j i, g j i < 256) :
    Nat.lor (pack 320 40 (fun j => pack 8 40 (f j))) (pack 320 40 (fun j => pack 8 40 (g j))) =
      pack 320 40 (fun j => pack 8 40 (fun i => Nat.lor (f j i) (g j i))) := by
  have hf' : ∀ j : Fin 40, pack 8 40 (f j) < 2 ^ 320 := fun j => pack8_lt320 (hf j)
  have hg' : ∀ j : Fin 40, pack 8 40 (g j) < 2 ^ 320 := fun j => pack8_lt320 (hg j)
  rw [pack_lor (by norm_num) hf' hg']
  exact pack_congr fun j => pack_lor (by norm_num) (hf j) (hg j)

theorem pack_land2D {f g : Fin 40 → Fin 40 → ℕ} (hf : ∀ j i, f j i < 256) (hg : ∀ j i, g j i < 256) :
    Nat.land (pack 320 40 (fun j => pack 8 40 (f j))) (pack 320 40 (fun j => pack 8 40 (g j))) =
      pack 320 40 (fun j => pack 8 40 (fun i => Nat.land (f j i) (g j i))) := by
  have hf' : ∀ j : Fin 40, pack 8 40 (f j) < 2 ^ 320 := fun j => pack8_lt320 (hf j)
  have hg' : ∀ j : Fin 40, pack 8 40 (g j) < 2 ^ 320 := fun j => pack8_lt320 (hg j)
  rw [pack_land (by norm_num) hf' hg']
  exact pack_congr fun j => pack_land (by norm_num) (hf j) (hg j)

theorem pack_field {W n : ℕ} (hW : 0 < W) {f : Fin n → ℕ} (hf : ∀ i, f i < 2 ^ W) (i : Fin n) :
    Bank.field (pack W n f) (W * i.val) (2 ^ W - 1) = f i := by
  apply Nat.eq_of_testBit_eq; intro b
  change ((pack W n f >>> (W * i.val)) &&& (2 ^ W - 1)).testBit b = (f i).testBit b
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, testBit_pack hW hf]
  by_cases hb : b < W
  · have hdiv : (W * i.val + b) / W = i.val := by
      rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hmod : (W * i.val + b) % W = b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    rw [decide_eq_true hb, Bool.and_true, dite_eq_left (by omega : (W * i.val + b) / W < n), hmod]
    have hfin : (⟨(W * i.val + b) / W, by omega⟩ : Fin n) = i := Fin.ext hdiv
    rw [hfin]
  · rw [decide_eq_false hb, Bool.and_false, Nat.testBit_lt_two_pow]
    calc f i < 2 ^ W := hf i
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem pack_mod_pow_sub_one {W n : ℕ} (_hW : 0 < W) (f : Fin n → ℕ) (hsum : (∑ j : Fin n, f j) < 2 ^ W - 1) :
    (pack W n f) % (2 ^ W - 1) = ∑ j : Fin n, f j := by
  have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by norm_num)
  have hbase : 2 ^ W ≡ 1 [MOD (2 ^ W - 1)] := by
    rw [Nat.ModEq]; conv_lhs => arg 1; rw [show 2 ^ W = 1 + (2 ^ W - 1) by omega]
    rw [Nat.add_mod_right]
  have hpow : ∀ m : ℕ, 2 ^ (W * m) ≡ 1 [MOD (2 ^ W - 1)] := fun m => by
    rw [pow_mul]; simpa using hbase.pow m
  have hmod : pack W n f ≡ ∑ j : Fin n, f j [MOD (2 ^ W - 1)] := by
    unfold pack; exact Nat.ModEq.sum fun j _ => by simpa using (hpow j.val).mul_left (f j)
  rw [Nat.ModEq, Nat.mod_eq_of_lt hsum] at hmod; exact hmod

-- ------------------------------------------------------------
-- E2. Exact Verification of Bank.Shape Tables and Constants
-- ------------------------------------------------------------

def dot4Nat (v x : ℕ) : ℕ :=
  ((v % 3) * (x % 3) + ((v / 3) % 3) * ((x / 3) % 3) +
    ((v / 9) % 3) * ((x / 9) % 3) + ((v / 27) % 3) * ((x / 27) % 3)) % 3

theorem dot_vec4_val (v x : ℕ) : (vec4 v ⬝ᵥ vec4 x).val = dot4Nat v x := by
  have h0 : ∀ n, vec4 n 0 = ((n % 3 : ℕ) : K) := fun _ => rfl
  have h1 : ∀ n, vec4 n 1 = (((n / 3) % 3 : ℕ) : K) := fun _ => rfl
  have h2 : ∀ n, vec4 n 2 = (((n / 9) % 3 : ℕ) : K) := fun _ => rfl
  have h3 : ∀ n, vec4 n 3 = (((n / 27) % 3 : ℕ) : K) := fun _ => rfl
  unfold dot4Nat dotProduct
  rw [Fin.sum_univ_four, h0, h0, h1, h1, h2, h2, h3, h3]
  simp only [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod, Nat.mod_add_mod, Nat.add_mod_mod]

theorem rowMask_eq : Bank.rowMask = 2 ^ 320 - 1 := by decide +kernel
theorem laneMask_eq : Bank.laneMask = 2 ^ 40 - 1 := by decide +kernel
theorem mask1600_eq : Bank.mask1600 = 2 ^ 1600 - 1 := by decide +kernel

theorem rayTable_eq (i : Fin 40) : Bank.field Bank.rayTable (7 * i.val) 127 = ray4Code i := by
  revert i; decide +kernel

private theorem onesConst_eq_rec : Bank.onesConst = packRec 40 40 (fun _ => 1) := by decide +kernel

theorem onesConst_eq : Bank.onesConst = pack 40 40 (fun _ => 1) := by
  rw [onesConst_eq_rec, pack_eq_packRec]
  exact packRec_congr 40 40 fun i hi => by rw [dite_eq_left hi]

private def checkAll (P : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => checkAll P n && P n

private theorem checkAll_true {P : ℕ → Bool} {n : ℕ} (h : checkAll P n = true) :
    ∀ i < n, P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi; by_cases hlt : i < n
    · exact ih h.1 i hlt
    · have : i = n := by omega
      subst this; exact h.2

private def checkRowTable : Bool :=
  checkAll (fun v => Nat.beq (Bank.rowOf v)
    (packRec 8 40 (fun i => dot4Nat v (Bank.field Bank.rayTable (7 * i) 127)))) 81

private theorem checkRowTable_ok : checkRowTable = true := by decide +kernel

private theorem natRec_all_true (P : ℕ → Bool) (n : ℕ)
    (h : Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && P i) n = true) :
    ∀ i < n, P i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [Bool.and_eq_true] at h
    intro i hi; by_cases hlt : i < n
    · exact ih h.1 i hlt
    · have : i = n := by omega
      subst this; exact h.2

theorem rowOf_eq_pack {v : ℕ} (hv : v < 81) :
    Bank.rowOf v = pack 8 40 (fun i => (vec4 v ⬝ᵥ ray4 i).val) := by
  have hv' := checkAll_true checkRowTable_ok v hv
  rw [nat_beq_eq, beq_iff_eq] at hv'
  rw [hv', pack_eq_packRec]
  exact packRec_congr 8 40 fun i hi => by
    rw [dite_eq_left hi, rayTable_eq ⟨i, hi⟩, ← dot_vec4_val v (ray4Code ⟨i, hi⟩)]; rfl

private def checkMkU : Bool :=
  checkAll (fun r => Nat.beq (Bank.mkU r)
    (packRec 320 40 (fun j => ((Bank.field Bank.rayTable (7 * j) 127) / 3 ^ r) % 3))) 4

private theorem checkMkU_ok : checkMkU = true := by decide +kernel

theorem mkU_eq_pack (r : Fin 4) : Bank.mkU r.val = pack 320 40 (fun j => (ray4 j r).val) := by
  have hr := checkAll_true checkMkU_ok r.val r.isLt
  rw [nat_beq_eq, beq_iff_eq] at hr
  rw [hr, pack_eq_packRec]
  exact packRec_congr 320 40 fun j hj => by
    rw [dite_eq_left hj, rayTable_eq ⟨j, hj⟩]
    change (ray4Code ⟨j, hj⟩ / 3 ^ r.val) % 3 = (vec4 (ray4Code ⟨j, hj⟩) r).val
    fin_cases r <;> simp [vec4, ZMod.val_natCast]

private theorem shl_sub_one_div_pow (W n : ℕ) (hW : 0 < W) :
    Nat.div (Nat.sub (Nat.shiftLeft 1 (W * n)) 1) (2 ^ W - 1) = pack W n (fun _ => 1) := by
  rw [nat_div_eq, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.one_mul,
    ← pack_ones_mul W n, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))]

private theorem shl_sub_one_div_pow2 (W n m : ℕ) (hW : 0 < W) :
    Nat.div (Nat.sub (Nat.shiftLeft 1 (W * n * m)) 1) (2 ^ W - 1) =
      pack (W * n) m (fun _ => pack W n (fun _ => 1)) := by
  rw [nat_div_eq, nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have hmul : pack (W * n) m (fun _ => pack W n (fun _ => 1)) * (2 ^ W - 1) = 2 ^ (W * n * m) - 1 := by
    rw [pack_mul_right]
    have h1 : ∀ _ : Fin m, pack W n (fun _ => 1) * (2 ^ W - 1) = 1 * (2 ^ (W * n) - 1) := fun _ => by
      rw [Nat.one_mul]; exact pack_ones_mul W n
    rw [pack_congr h1, ← pack_mul_right (fun _ : Fin m => 1) (2 ^ (W * n) - 1)]
    exact pack_ones_mul (W * n) m
  rw [← hmul, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)))]

theorem ctx_rep_eq (z4 z5 : ℕ) : (Bank.mkKernelCtx z4 z5).rep = pack 320 40 (fun _ => 1) := by
  unfold Bank.mkKernelCtx; dsimp only
  rw [rowMask_eq, show (12800 : ℕ) = 320 * 40 from rfl]
  exact shl_sub_one_div_pow 320 40 (by omega)

theorem ctx_all_eq (z4 z5 : ℕ) :
    (Bank.mkKernelCtx z4 z5).all = pack 320 40 (fun _ => pack 8 40 (fun _ => 1)) := by
  unfold Bank.mkKernelCtx; dsimp only
  rw [show (12800 : ℕ) = 8 * 40 * 40 from rfl, show (255 : ℕ) = 2 ^ 8 - 1 from rfl]
  exact shl_sub_one_div_pow2 8 40 40 (by omega)

private def selColNat (x : ℕ) (incDrop : Bool) (c : ℕ) : ℕ :=
  let d := match c with | 0 => x % 3 | 1 => (x / 3) % 3 | 2 => (x / 9) % 3 | 3 => (x / 27) % 3 | _ => 0
  let p := match c with | 0 => 0 | 1 => x % 3 | 2 => (x / 3) % 3 | 3 => (x / 9) % 3 | _ => (x / 27) % 3
  if incDrop then (if d == 0 then 1 else 0) else (if d == 0 && p == 0 then 1 else 0)

private theorem selColNat_eq (i : Fin 40) (b : Bool) (c : Fin 5) :
    selColNat (ray4Code i) b c.val = if selCol (xExt (ray4 i)) b c then 1 else 0 := by
  revert i b c; decide +kernel

private def checkSelTabs : Bool :=
  checkAll (fun h0 =>
    let sh := h0 * 320
    Nat.beq (Bank.field Bank.selTab0 sh Bank.rowMask)
      (packRec 8 40 (fun i => selColNat (Bank.field Bank.rayTable (7 * i) 127) false h0)) &&
    Nat.beq (Bank.field Bank.selTab1 sh Bank.rowMask)
      (packRec 8 40 (fun i => selColNat (Bank.field Bank.rayTable (7 * i) 127) false (h0 + 1))) &&
    Nat.beq (Bank.field Bank.selTab2 sh Bank.rowMask)
      (packRec 8 40 (fun i => selColNat (Bank.field Bank.rayTable (7 * i) 127) true h0)) &&
    Nat.beq (Bank.field Bank.selTab3 sh Bank.rowMask)
      (packRec 8 40 (fun i => selColNat (Bank.field Bank.rayTable (7 * i) 127) true (h0 + 1)))) 4

private theorem checkSelTabs_ok : checkSelTabs = true := by decide +kernel

theorem selTab_eq_pack (h0 : Fin 4) :
    Bank.field Bank.selTab0 (h0.val * 320) Bank.rowMask =
      pack 8 40 (fun i => if selCol (xExt (ray4 i)) false h0.castSucc then 1 else 0) ∧
    Bank.field Bank.selTab1 (h0.val * 320) Bank.rowMask =
      pack 8 40 (fun i => if selCol (xExt (ray4 i)) false h0.succ then 1 else 0) ∧
    Bank.field Bank.selTab2 (h0.val * 320) Bank.rowMask =
      pack 8 40 (fun i => if selCol (xExt (ray4 i)) true h0.castSucc then 1 else 0) ∧
    Bank.field Bank.selTab3 (h0.val * 320) Bank.rowMask =
      pack 8 40 (fun i => if selCol (xExt (ray4 i)) true h0.succ then 1 else 0) := by
  have hall := checkAll_true checkSelTabs_ok h0.val h0.isLt
  simp only [Bool.and_eq_true, nat_beq_eq, beq_iff_eq] at hall
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hall.1.1.1, pack_eq_packRec]
    exact packRec_congr 8 40 fun i hi => by rw [dite_eq_left hi, rayTable_eq ⟨i, hi⟩]; exact selColNat_eq ⟨i, hi⟩ false h0.castSucc
  · rw [hall.1.1.2, pack_eq_packRec]
    exact packRec_congr 8 40 fun i hi => by rw [dite_eq_left hi, rayTable_eq ⟨i, hi⟩]; exact selColNat_eq ⟨i, hi⟩ false h0.succ
  · rw [hall.1.2, pack_eq_packRec]
    exact packRec_congr 8 40 fun i hi => by rw [dite_eq_left hi, rayTable_eq ⟨i, hi⟩]; exact selColNat_eq ⟨i, hi⟩ true h0.castSucc
  · rw [hall.2, pack_eq_packRec]
    exact packRec_congr 8 40 fun i hi => by rw [dite_eq_left hi, rayTable_eq ⟨i, hi⟩]; exact selColNat_eq ⟨i, hi⟩ true h0.succ

private theorem rayWeight_meta (i : Fin 40) (h0 : Fin 4) :
    let x := ray4Code i; let x1 := x % 3; let x2 := (x / 3) % 3; let x3 := (x / 9) % 3; let x4 := x / 27
    let zc := 1 + (bif x1 == 0 then 1 else 0) + (bif x2 == 0 then 1 else 0) +
      (bif x3 == 0 then 1 else 0) + (bif x4 == 0 then 1 else 0)
    let d2 := !(x1 == 0) && (x2 == 0); let d3 := !(x2 == 0) && (x3 == 0)
    let d4 := !(x3 == 0) && (x4 == 0); let d5 := !(x4 == 0)
    let nd := (bif d2 then 1 else 0) + (bif d3 then 1 else 0) + (bif d4 then 1 else 0) + (bif d5 then 1 else 0)
    let firstD := bif d2 then 2 else bif d3 then 3 else bif d4 then 4 else 5
    let lastD := bif d5 then 5 else bif d4 then 4 else bif d3 then 3 else 2
    let h := h0.val + 1; let h1 := h + 1
    let hit1 := (firstD == h) || (firstD == h1)
    let hit2 := (lastD == h) || (lastD == h1)
    let xr := xExt (ray4 i)
    Bank.pow9 (zc - 1) = 9 ^ (zeroCount xr - 1) ∧
    nd = dropCount xr ∧
    firstD = (firstDrop xr).val + 1 ∧
    lastD = (lastDrop xr).val + 1 ∧
    hit1 = isAtt h0 (firstDrop xr) ∧
    hit2 = isAtt h0 (lastDrop xr) := by
  revert i h0; decide +kernel

private theorem zVal_eq_zVal5 (z4 z5 : ℕ) (d : Fin 5) : Bank.zVal (d.val + 1) z4 z5 = zVal5 z4 z5 d := by
  fin_cases d <;> rfl

theorem rayWeight_eq (h0 : Fin 4) (z4 z5 : ℕ) (i : Fin 40) :
    Bank.rayWeight (ray4Code i) (h0.val + 1) z4 z5 =
      (wRay z4 z5 i - mRay h0 z4 z5 i, mRay h0 z4 z5 i) := by
  have hm := rayWeight_meta i h0
  dsimp only at hm
  unfold Bank.rayWeight wRay mRay
  dsimp only
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq, nat_beq_eq]
  rw [show (1 + ((bif ray4Code i % 3 == 0 then 1 else 0) + ((bif ray4Code i / 3 % 3 == 0 then 1 else 0) +
      ((bif ray4Code i / 9 % 3 == 0 then 1 else 0) + (bif ray4Code i / 27 == 0 then 1 else 0))))) =
      1 + (bif ray4Code i % 3 == 0 then 1 else 0) + (bif ray4Code i / 3 % 3 == 0 then 1 else 0) +
      (bif ray4Code i / 9 % 3 == 0 then 1 else 0) + (bif ray4Code i / 27 == 0 then 1 else 0) by omega]
  rw [show ((bif !(ray4Code i % 3 == 0) && (ray4Code i / 3 % 3 == 0) then 1 else 0) +
      ((bif !(ray4Code i / 3 % 3 == 0) && (ray4Code i / 9 % 3 == 0) then 1 else 0) +
        ((bif !(ray4Code i / 9 % 3 == 0) && (ray4Code i / 27 == 0) then 1 else 0) +
          (bif !(ray4Code i / 27 == 0) then 1 else 0)))) =
      (bif !(ray4Code i % 3 == 0) && (ray4Code i / 3 % 3 == 0) then 1 else 0) +
      (bif !(ray4Code i / 3 % 3 == 0) && (ray4Code i / 9 % 3 == 0) then 1 else 0) +
      (bif !(ray4Code i / 9 % 3 == 0) && (ray4Code i / 27 == 0) then 1 else 0) +
      (bif !(ray4Code i / 27 == 0) then 1 else 0) by omega]
  rw [hm.1, hm.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2, hm.2.2.1, hm.2.2.2.1, zVal_eq_zVal5, zVal_eq_zVal5]
  by_cases h2 : dropCount (xExt (ray4 i)) = 2
  · simp only [h2, beq_self_eq_true, Bool.cond_true, ite_true]
    cases isAtt h0 (firstDrop (xExt (ray4 i))) <;> cases isAtt h0 (lastDrop (xExt (ray4 i))) <;> rfl
  · simp only [beq_iff_eq.not.mpr h2, Bool.cond_false, ite_eq_right h2]
    cases isAtt h0 (firstDrop (xExt (ray4 i))) <;> rfl

theorem wRay_le_W0 {z4 z5 : ℕ} (i : Fin 40) : wRay z4 z5 i ≤ W0 z4 z5 := by
  rw [← sum_wRay z4 z5]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem W0_le_of_le13 {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) : W0 z4 z5 ≤ 883080 := by
  unfold W0; omega

private theorem lor_shiftLeft_eq_add {a b s : ℕ} (ha : ∀ k ≥ s, a.testBit k = false) :
    Nat.lor a (Nat.shiftLeft b s) = a + b * 2 ^ s := by
  have hlt : a < 2 ^ s := by
    have hmod : a % 2 ^ s = a := Nat.eq_of_testBit_eq fun k => by
      rw [Nat.testBit_mod_two_pow]; by_cases hk : k < s
      · simp [hk]
      · simp [hk, ha k (by omega)]
    rw [← hmod]; exact Nat.mod_lt a (Nat.two_pow_pos s)
  apply Nat.eq_of_testBit_eq; intro k
  change (a ||| (b <<< s)).testBit k = _
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, testBit_add_mul_pow hlt]
  by_cases hks : k < s
  · simp [hks, show ¬(s ≤ k) by omega]
  · simp [hks, show s ≤ k by omega, ha k (by omega)]

private theorem mkWeightH_rec_eq (h0 : Fin 4) {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) (n : ℕ) (hn : n ≤ 40) :
    Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
      (fun i acc =>
        let x := Bank.field Bank.rayTable (Nat.mul 7 i) 127
        let wm := Bank.rayWeight x (h0.val + 1) z4 z5
        let sh := Nat.mul 40 (Nat.sub 39 i)
        (Nat.lor acc.1 (Nat.shiftLeft wm.1 sh), Nat.lor acc.2 (Nat.shiftLeft wm.2 sh))) n =
    (∑ i : Fin 40, if i.val < n then (wRay z4 z5 i - mRay h0 z4 z5 i) * 2 ^ (40 * (39 - i.val)) else 0,
     ∑ i : Fin 40, if i.val < n then mRay h0 z4 z5 i * 2 ^ (40 * (39 - i.val)) else 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hlt40 : n < 40 := by omega
    have hstep : Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
        (fun i acc =>
          let x := Bank.field Bank.rayTable (Nat.mul 7 i) 127
          let wm := Bank.rayWeight x (h0.val + 1) z4 z5
          let sh := Nat.mul 40 (Nat.sub 39 i)
          (Nat.lor acc.1 (Nat.shiftLeft wm.1 sh), Nat.lor acc.2 (Nat.shiftLeft wm.2 sh))) (n + 1) =
        (let acc := Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
          (fun i acc =>
            let x := Bank.field Bank.rayTable (Nat.mul 7 i) 127
            let wm := Bank.rayWeight x (h0.val + 1) z4 z5
            let sh := Nat.mul 40 (Nat.sub 39 i)
            (Nat.lor acc.1 (Nat.shiftLeft wm.1 sh), Nat.lor acc.2 (Nat.shiftLeft wm.2 sh))) n
         let x := Bank.field Bank.rayTable (Nat.mul 7 n) 127
         let wm := Bank.rayWeight x (h0.val + 1) z4 z5
         let sh := Nat.mul 40 (Nat.sub 39 n)
         (Nat.lor acc.1 (Nat.shiftLeft wm.1 sh), Nat.lor acc.2 (Nat.shiftLeft wm.2 sh))) := rfl
    rw [hstep, ih (by omega)]
    dsimp only
    rw [nat_mul_eq, nat_mul_eq, nat_sub_eq, rayTable_eq ⟨n, hlt40⟩, rayWeight_eq h0 z4 z5 ⟨n, hlt40⟩]
    have hWlt : ∀ j : Fin 40, wRay z4 z5 j < 2 ^ 40 := fun j => by
      have := wRay_le_W0 (z4 := z4) (z5 := z5) j; have := W0_le_of_le13 hz4 hz5; omega
    have hlor_sum : ∀ (g : Fin 40 → ℕ), (∀ j, g j < 2 ^ 40) →
        Nat.lor (∑ j : Fin 40, if j.val < n then g j * 2 ^ (40 * (39 - j.val)) else 0)
          (Nat.shiftLeft (g ⟨n, hlt40⟩) (40 * (39 - n))) =
        ∑ j : Fin 40, if j.val < n + 1 then g j * 2 ^ (40 * (39 - j.val)) else 0 := fun g hg => by
      let f1 : Fin 40 → ℕ := fun r => if (Fin.rev r).val < n then g (Fin.rev r) else 0
      let f2 : Fin 40 → ℕ := fun r => if r = Fin.rev ⟨n, hlt40⟩ then g ⟨n, hlt40⟩ else 0
      let f3 : Fin 40 → ℕ := fun r => if (Fin.rev r).val < n + 1 then g (Fin.rev r) else 0
      have hf1 : ∀ r, f1 r < 2 ^ 40 := fun r => by unfold f1; split_ifs <;> [exact hg _; norm_num]
      have hf2 : ∀ r, f2 r < 2 ^ 40 := fun r => by unfold f2; split_ifs <;> [exact hg _; norm_num]
      have hs1 : (∑ j : Fin 40, if j.val < n then g j * 2 ^ (40 * (39 - j.val)) else 0) = pack 40 40 f1 := by
        rw [← Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl]; unfold pack f1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrev : 39 - (Fin.rev r).val = r.val := by simp [Fin.val_rev]; omega
        rw [Fin.revPerm_apply, hrev]; split_ifs <;> simp
      have hs2 : Nat.shiftLeft (g ⟨n, hlt40⟩) (40 * (39 - n)) = pack 40 40 f2 := by
        rw [nat_shl_eq, Nat.shiftLeft_eq]; unfold pack f2
        rw [Finset.sum_eq_single (Fin.rev ⟨n, hlt40⟩)]
        · rw [ite_eq_left rfl, Fin.val_rev, show 40 - (n + 1) = 39 - n by omega]
        · intro r _ hr; rw [ite_eq_right hr, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hs3 : (∑ j : Fin 40, if j.val < n + 1 then g j * 2 ^ (40 * (39 - j.val)) else 0) = pack 40 40 f3 := by
        rw [← Fintype.sum_equiv Fin.revPerm _ _ fun _ => rfl]; unfold pack f3
        refine Finset.sum_congr rfl fun r _ => ?_
        have hrev : 39 - (Fin.rev r).val = r.val := by simp [Fin.val_rev]; omega
        rw [Fin.revPerm_apply, hrev]; split_ifs <;> simp
      rw [hs1, hs2, hs3, pack_lor (by norm_num) hf1 hf2]
      refine pack_congr fun r => ?_
      unfold f1 f2 f3
      by_cases hlt : (Fin.rev r).val < n
      · have hne : r ≠ Fin.rev ⟨n, hlt40⟩ := fun h => by
          rw [h, Fin.rev_rev] at hlt; exact absurd hlt (Nat.lt_irrefl n)
        rw [ite_eq_left hlt, ite_eq_right hne, ite_eq_left (Nat.lt_succ_of_lt hlt)]; simp
      · by_cases heq : (Fin.rev r).val = n
        · have hre : r = Fin.rev ⟨n, hlt40⟩ := by
            have : Fin.rev r = ⟨n, hlt40⟩ := Fin.ext heq
            rw [← this, Fin.rev_rev]
          have hlt1 : (Fin.rev r).val < n + 1 := by omega
          have hfr : Fin.rev r = ⟨n, hlt40⟩ := Fin.ext heq
          rw [ite_eq_right hlt, ite_eq_left hre, ite_eq_left hlt1, hfr]; simp
        · have hne : r ≠ Fin.rev ⟨n, hlt40⟩ := fun h => by rw [h, Fin.rev_rev] at heq; exact heq rfl
          have hge : ¬((Fin.rev r).val < n + 1) := by omega
          rw [ite_eq_right hlt, ite_eq_right hne, ite_eq_right hge]; rfl
    refine Prod.ext (hlor_sum _ fun j => lt_of_le_of_lt (Nat.sub_le _ _) (hWlt j))
      (hlor_sum _ fun j => lt_of_le_of_lt (mRay_le_wRay h0 hz4 hz5 j) (hWlt j))

theorem mkWeightH_eq (h0 : Fin 4) {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) :
    Bank.mkWeightH (h0.val + 1) z4 z5 =
      (pack 40 40 (fun i => wRay z4 z5 (Fin.rev i) - mRay h0 z4 z5 (Fin.rev i)),
       pack 40 40 (fun i => mRay h0 z4 z5 (Fin.rev i))) := by
  unfold Bank.mkWeightH
  rw [mkWeightH_rec_eq h0 hz4 hz5 40 le_rfl]
  refine Prod.ext ?_ ?_
  · unfold pack
    exact Fintype.sum_equiv Fin.revPerm
      (fun i : Fin 40 => if i.val < 40 then (wRay z4 z5 i - mRay h0 z4 z5 i) * 2 ^ (40 * (39 - i.val)) else 0)
      (fun i : Fin 40 => (wRay z4 z5 (Fin.rev i) - mRay h0 z4 z5 (Fin.rev i)) * 2 ^ (40 * i.val))
      fun i => by
        have hrev : 39 - i.val = (Fin.rev i).val := by simp [Fin.val_rev]
        rw [ite_eq_left i.isLt, Fin.revPerm_apply, Fin.rev_rev, hrev]
  · unfold pack
    exact Fintype.sum_equiv Fin.revPerm
      (fun i : Fin 40 => if i.val < 40 then mRay h0 z4 z5 i * 2 ^ (40 * (39 - i.val)) else 0)
      (fun i : Fin 40 => mRay h0 z4 z5 (Fin.rev i) * 2 ^ (40 * i.val))
      fun i => by
        have hrev : 39 - i.val = (Fin.rev i).val := by simp [Fin.val_rev]
        rw [ite_eq_left i.isLt, Fin.revPerm_apply, Fin.rev_rev, hrev]

private theorem pack4_lor (W : ℕ) (f : Fin 4 → ℕ) (hf : ∀ t, f t < 2 ^ W) :
    Nat.lor (f 0) (Nat.lor (Nat.shiftLeft (f 1) W)
      (Nat.lor (Nat.shiftLeft (f 2) (2 * W)) (Nat.shiftLeft (f 3) (3 * W)))) = pack W 4 f := by
  have htb : ∀ a s, a < 2 ^ s → ∀ k ≥ s, a.testBit k = false := fun a s ha k hk =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hk))
  have h23 : Nat.lor (Nat.shiftLeft (f 2) (2 * W)) (Nat.shiftLeft (f 3) (3 * W)) =
      f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W) := by
    rw [nat_shl_eq (f 2), Nat.shiftLeft_eq (f 2), lor_shiftLeft_eq_add]
    intro k hk; apply Nat.testBit_lt_two_pow
    calc f 2 * 2 ^ (2 * W) < 2 ^ W * 2 ^ (2 * W) := Nat.mul_lt_mul_of_pos_right (hf 2) (Nat.two_pow_pos _)
      _ = 2 ^ (3 * W) := by rw [← pow_add, show W + 2 * W = 3 * W by ring]
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h123 : Nat.lor (Nat.shiftLeft (f 1) W) (f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W)) =
      f 1 * 2 ^ W + f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W) := by
    have hfactor : f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W) = Nat.shiftLeft (f 2 + f 3 * 2 ^ W) (2 * W) := by
      rw [nat_shl_eq, Nat.shiftLeft_eq, Nat.add_mul, mul_assoc, ← pow_add, show W + 2 * W = 3 * W by ring]
    rw [hfactor, nat_shl_eq (f 1), Nat.shiftLeft_eq (f 1), lor_shiftLeft_eq_add]
    · rw [Nat.add_mul, mul_assoc, ← pow_add, show W + 2 * W = 3 * W by ring, ← add_assoc]
    · intro k hk; apply Nat.testBit_lt_two_pow
      calc f 1 * 2 ^ W < 2 ^ W * 2 ^ W := Nat.mul_lt_mul_of_pos_right (hf 1) (Nat.two_pow_pos _)
        _ = 2 ^ (2 * W) := by rw [← pow_add, show W + W = 2 * W by ring]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h0123 : Nat.lor (f 0) (f 1 * 2 ^ W + f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W)) =
      f 0 + f 1 * 2 ^ W + f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W) := by
    have hfactor : f 1 * 2 ^ W + f 2 * 2 ^ (2 * W) + f 3 * 2 ^ (3 * W) =
        Nat.shiftLeft (f 1 + f 2 * 2 ^ W + f 3 * 2 ^ (2 * W)) W := by
      rw [nat_shl_eq, Nat.shiftLeft_eq, Nat.add_mul, Nat.add_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add,
        show W + W = 2 * W by ring, show 2 * W + W = 3 * W by ring]
    rw [hfactor, lor_shiftLeft_eq_add (htb (f 0) W (hf 0)), Nat.add_mul, Nat.add_mul, mul_assoc, mul_assoc,
      ← pow_add, ← pow_add, show W + W = 2 * W by ring, show 2 * W + W = 3 * W by ring, ← add_assoc, ← add_assoc]
  rw [h23, h123, h0123]; unfold pack; rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
    mul_zero, pow_zero, mul_one, mul_comm W 2, mul_comm W 3]

theorem mkWeights_field_eq (h0 : Fin 4) {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) :
    Bank.field (Bank.mkWeights z4 z5).1 (h0.val * 1600) Bank.mask1600 =
      pack 40 40 (fun i => wRay z4 z5 (Fin.rev i) - mRay h0 z4 z5 (Fin.rev i)) ∧
    Bank.field (Bank.mkWeights z4 z5).2 (h0.val * 1600) Bank.mask1600 =
      pack 40 40 (fun i => mRay h0 z4 z5 (Fin.rev i)) := by
  have hWlt : ∀ j : Fin 40, wRay z4 z5 j < 2 ^ 40 := fun j => by
    have := wRay_le_W0 (z4 := z4) (z5 := z5) j; have := W0_le_of_le13 hz4 hz5; omega
  have hlt1 : ∀ t : Fin 4, (Bank.mkWeightH (t.val + 1) z4 z5).1 < 2 ^ 1600 := fun t => by
    rw [mkWeightH_eq t hz4 hz5]; dsimp only
    exact pack40_lt1600 fun i => lt_of_le_of_lt (Nat.sub_le _ _) (hWlt _)
  have hlt2 : ∀ t : Fin 4, (Bank.mkWeightH (t.val + 1) z4 z5).2 < 2 ^ 1600 := fun t => by
    rw [mkWeightH_eq t hz4 hz5]; dsimp only
    exact pack40_lt1600 fun i => lt_of_le_of_lt (mRay_le_wRay t hz4 hz5 _) (hWlt _)
  let g1 : Fin 4 → ℕ := fun t => (Bank.mkWeightH (t.val + 1) z4 z5).1
  let g2 : Fin 4 → ℕ := fun t => (Bank.mkWeightH (t.val + 1) z4 z5).2
  change Bank.field (Nat.lor (g1 0) (Nat.lor (Nat.shiftLeft (g1 1) 1600) (Nat.lor (Nat.shiftLeft (g1 2) 3200) (Nat.shiftLeft (g1 3) 4800)))) (h0.val * 1600) Bank.mask1600 = _ ∧
    Bank.field (Nat.lor (g2 0) (Nat.lor (Nat.shiftLeft (g2 1) 1600) (Nat.lor (Nat.shiftLeft (g2 2) 3200) (Nat.shiftLeft (g2 3) 4800)))) (h0.val * 1600) Bank.mask1600 = _
  rw [show (3200 : ℕ) = 2 * 1600 from rfl, show (4800 : ℕ) = 3 * 1600 from rfl,
    pack4_lor 1600 g1 hlt1, pack4_lor 1600 g2 hlt2, mask1600_eq, mul_comm h0.val 1600,
    pack_field (by norm_num) hlt1 h0, pack_field (by norm_num) hlt2 h0]
  rw [mkWeightH_eq h0 hz4 hz5]; exact ⟨rfl, rfl⟩

-- ------------------------------------------------------------
-- E3. The 6 Bit-Parallel Algorithm Steps
-- ------------------------------------------------------------

theorem step1_mul_lanes (v : Fin 4 → ℕ) (hv : ∀ r, v r < 81) :
    (∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (v r)) =
      pack 320 40 (fun j => pack 8 40 (fun i => ∑ r : Fin 4, (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val)) ∧
    ∀ j i : Fin 40, (∑ r : Fin 4, (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val) ≤ 16 := by
  constructor
  · have hterm : ∀ r : Fin 4, Bank.mkU r.val * Bank.rowOf (v r) =
        pack 320 40 (fun j => pack 8 40 (fun i => (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val)) := fun r => by
      rw [mkU_eq_pack r, rowOf_eq_pack (hv r), pack_mul_right]
      exact pack_congr fun j => pack_mul_left _ _
    simp_rw [hterm]
    rw [pack_sum]; exact pack_congr fun j => pack_sum _
  · intro j i
    have hle : ∀ r : Fin 4, (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val ≤ 4 := fun r =>
      Nat.mul_le_mul (Nat.le_of_lt_succ (ZMod.val_lt _)) (Nat.le_of_lt_succ (ZMod.val_lt _))
    calc (∑ r : Fin 4, (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val)
        ≤ ∑ _ : Fin 4, 4 := Finset.sum_le_sum fun r _ => hle r
      _ = 16 := by decide

theorem step2_scalar_failures (d : ℕ) (hd : d ≤ 16) :
    Nat.land 1 (Nat.lor (Nat.shiftRight (Nat.mul d 11) 3) (Nat.shiftRight (Nat.mul d 11) 4)) =
      if d % 3 = 0 then 0 else 1 := by
  have : ∀ d : Fin 17, Nat.land 1 (Nat.lor (Nat.shiftRight (Nat.mul d.val 11) 3) (Nat.shiftRight (Nat.mul d.val 11) 4)) =
      if d.val % 3 = 0 then 0 else 1 := by decide
  exact this ⟨d, Nat.lt_succ_of_le hd⟩

theorem step2_failures (z4 z5 : ℕ) (d : Fin 40 → Fin 40 → ℕ) (hd : ∀ j i, d j i ≤ 16) :
    Bank.failures (Bank.mkKernelCtx z4 z5).all (pack 320 40 (fun j => pack 8 40 (d j))) =
      pack 320 40 (fun j => pack 8 40 (fun i => if d j i % 3 = 0 then 0 else 1)) := by
  unfold Bank.failures
  rw [ctx_all_eq]
  have h11 : Nat.mul (pack 320 40 (fun j => pack 8 40 (d j))) 11 =
      pack 320 40 (fun j => pack 8 40 (fun i => d j i * 11)) := by
    rw [nat_mul_eq, pack_mul_right]; exact pack_congr fun j => pack_mul_right _ _
  rw [h11]
  have hlt11 : ∀ j i, d j i * 11 < 256 := fun j i => by have := hd j i; omega
  have hlt1 : ∀ j i : Fin 40, (1 : ℕ) < 256 := fun _ _ => by norm_num
  have hltf : ∀ j i, (if d j i % 3 = 0 then 0 else 1) < 256 := fun j i => by split_ifs <;> norm_num
  apply Nat.eq_of_testBit_eq; intro b
  change ((pack 320 40 (fun _ => pack 8 40 (fun _ => 1))) &&&
    ((pack 320 40 (fun j => pack 8 40 (fun i => d j i * 11)) >>> 3) |||
     (pack 320 40 (fun j => pack 8 40 (fun i => d j i * 11)) >>> 4))).testBit b = _
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    testBit_pack2D hlt1, testBit_pack2D hltf]
  by_cases h1 : b / 320 < 40
  · rw [dite_eq_left h1, dite_eq_left h1]
    by_cases hb8 : b % 8 = 0
    · have h1_3 : (3 + b) / 320 = b / 320 := by omega
      have h1_4 : (4 + b) / 320 = b / 320 := by omega
      have h2_3 : ((3 + b) % 320) / 8 = (b % 320) / 8 := by omega
      have h2_4 : ((4 + b) % 320) / 8 = (b % 320) / 8 := by omega
      have h3_3 : (3 + b) % 8 = 3 := by omega
      have h3_4 : (4 + b) % 8 = 4 := by omega
      rw [testBit_pack2D hlt11 (3 + b), testBit_pack2D hlt11 (4 + b),
        dite_eq_left (by omega : (3 + b) / 320 < 40), dite_eq_left (by omega : (4 + b) / 320 < 40)]
      have hf3 : (⟨(3 + b) / 320, by omega⟩ : Fin 40) = ⟨b / 320, h1⟩ := Fin.ext h1_3
      have hf4 : (⟨(4 + b) / 320, by omega⟩ : Fin 40) = ⟨b / 320, h1⟩ := Fin.ext h1_4
      have hg3 : (⟨((3 + b) % 320) / 8, by omega⟩ : Fin 40) = ⟨(b % 320) / 8, by omega⟩ := Fin.ext h2_3
      have hg4 : (⟨((4 + b) % 320) / 8, by omega⟩ : Fin 40) = ⟨(b % 320) / 8, by omega⟩ := Fin.ext h2_4
      rw [hf3, hf4, hg3, hg4, h3_3, h3_4, hb8]
      have hsc := step2_scalar_failures (d ⟨b / 320, h1⟩ ⟨(b % 320) / 8, by omega⟩) (hd _ _)
      have hbt := congrArg (fun n => n.testBit 0) hsc
      simpa [nat_land_eq, nat_lor_eq, nat_shr_eq, nat_mul_eq, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight] using hbt
    · have h01 : (1 : ℕ).testBit (b % 8) = false := Nat.testBit_lt_two_pow (by
        calc (1 : ℕ) < 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (b % 8) := Nat.pow_le_pow_right (by norm_num) (by omega))
      have h0f : (if d ⟨b / 320, h1⟩ ⟨(b % 320) / 8, by omega⟩ % 3 = 0 then 0 else 1).testBit (b % 8) = false := by
        split_ifs
        · exact Nat.zero_testBit _
        · exact h01
      rw [h01, h0f, Bool.false_and]
  · rw [dite_eq_right h1, dite_eq_right h1, Bool.false_and]

theorem step3_mod_sum (z4 z5 : ℕ) (fail : Fin 40 → Fin 40 → ℕ) (hf : ∀ j i, fail j i ≤ 1) :
    Nat.mod (Nat.sub (Bank.mkKernelCtx z4 z5).all (pack 320 40 (fun j => pack 8 40 (fail j)))) Bank.rowMask =
      pack 8 40 (fun i => ∑ j : Fin 40, (1 - fail j i)) := by
  rw [ctx_all_eq, nat_sub_eq, nat_mod_eq, rowMask_eq]
  have hle : ∀ j : Fin 40, pack 8 40 (fail j) ≤ pack 8 40 (fun _ => 1) := fun j =>
    Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hf j i)
  rw [pack_sub hle]
  have hsub : ∀ j : Fin 40, pack 8 40 (fun _ => 1) - pack 8 40 (fail j) = pack 8 40 (fun i => 1 - fail j i) :=
    fun j => pack_sub (hf j)
  rw [pack_congr hsub]
  have hsum : (∑ j : Fin 40, pack 8 40 (fun i => 1 - fail j i)) = pack 8 40 (fun i => ∑ j : Fin 40, (1 - fail j i)) :=
    pack_sum _
  have hsum_lt : (∑ j : Fin 40, pack 8 40 (fun i => 1 - fail j i)) < 2 ^ 320 - 1 := by
    rw [hsum]
    have hlt41 : ∀ i : Fin 40, (∑ j : Fin 40, (1 - fail j i)) + 1 < 256 := fun i => by
      have : (∑ j : Fin 40, (1 - fail j i)) ≤ ∑ _ : Fin 40, 1 := Finset.sum_le_sum fun j _ => by omega
      simp at this; omega
    have h1 : pack 8 40 (fun i => ∑ j : Fin 40, (1 - fail j i)) + 1 ≤
        pack 8 40 (fun i => (∑ j : Fin 40, (1 - fail j i)) + 1) := by
      rw [← pack_add]; exact Nat.add_le_add_left (by
        have := Finset.single_le_sum (f := fun i : Fin 40 => 1 * 2 ^ (8 * i.val)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (0 : Fin 40))
        simpa [pack] using this) _
    have h2 : pack 8 40 (fun i => (∑ j : Fin 40, (1 - fail j i)) + 1) < 2 ^ 320 :=
      pack8_lt320 hlt41
    omega
  rw [pack_mod_pow_sub_one (by norm_num) _ hsum_lt, hsum]

open Classical in
theorem card_leftKer_eq_one_add_two_rays {m : ℕ} (M : Matrix (Fin 4) (Fin m) K) :
    let c := (Finset.univ.filter fun j : Fin 40 => ray4 j ∈ leftKer M).card
    Nat.card (leftKer M) = 1 + 2 * c ∧ c ∈ ({0, 1, 4, 13, 40} : Finset ℕ) := by
  dsimp only
  let S := {u : Fin 4 → K // u ≠ 0 ∧ u ∈ leftKer M}
  let R := {j : Fin 40 // ray4 j ∈ leftKer M}
  have hneg : ∀ u : Fin 4 → K, -u ∈ leftKer M ↔ u ∈ leftKer M := fun u =>
    ⟨fun h => by simpa using Submodule.neg_mem (leftKer M) h, fun h => Submodule.neg_mem (leftKer M) h⟩
  let e1 : leftKer M ≃ Option S :=
    { toFun := fun u => if h : u.val = 0 then none else some ⟨u.val, h, u.property⟩,
      invFun := fun o => match o with | none => ⟨0, Submodule.zero_mem _⟩ | some u => ⟨u.val, u.property.2⟩,
      left_inv := fun u => by by_cases h : u.val = 0 <;> simp [h]; exact Subtype.ext h.symm,
      right_inv := fun o => by cases o with | none => simp | some u => simp [u.property.1] }
  let e2 : R × Bool ≃ S :=
    { toFun := fun p => ⟨(equivNonzero4 (p.1.val, p.2)).val, (equivNonzero4 (p.1.val, p.2)).property, by
        cases p.2
        · exact p.1.property
        · exact (hneg _).mpr p.1.property⟩,
      invFun := fun u =>
        let p := equivNonzero4.symm ⟨u.val, u.property.1⟩
        have hmem : ray4 p.1 ∈ leftKer M := by
          have heq : (equivNonzero4 p).val = u.val := congrArg Subtype.val (equivNonzero4.apply_symm_apply ⟨u.val, u.property.1⟩)
          have hu : (equivNonzero4 p).val ∈ leftKer M := heq ▸ u.property.2
          cases hp : p.2
          · simpa [equivNonzero4, hp] using hu
          · exact (hneg _).mp (by simpa [equivNonzero4, hp] using hu)
        (⟨p.1, hmem⟩, p.2),
      left_inv := fun ⟨⟨j, hj⟩, b⟩ => by
        dsimp only
        have hsym : equivNonzero4.symm (equivNonzero4 (j, b)) = (j, b) := equivNonzero4.symm_apply_apply (j, b)
        have h1 : (equivNonzero4.symm (equivNonzero4 (j, b))).1 = j := congrArg Prod.fst hsym
        have h2 : (equivNonzero4.symm (equivNonzero4 (j, b))).2 = b := congrArg Prod.snd hsym
        exact Prod.ext (Subtype.ext h1) h2,
      right_inv := fun u => by
        dsimp only
        have hval : (equivNonzero4 (equivNonzero4.symm ⟨u.val, u.property.1⟩)).val = u.val :=
          congrArg Subtype.val (equivNonzero4.apply_symm_apply ⟨u.val, u.property.1⟩)
        exact Subtype.ext hval }
  have hcard : Nat.card (leftKer M) = 1 + 2 * (Finset.univ.filter fun j : Fin 40 => ray4 j ∈ leftKer M).card := by
    let : Fintype S := Fintype.ofFinite S
    have hbool : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card,
      Nat.card_congr e2.symm, Nat.card_prod, hbool, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.add_comm, mul_comm]
  refine ⟨hcard, ?_⟩
  have hpow : Nat.card (leftKer M) = 3 ^ (4 - M.rank) := card_leftKer_eq_pow M
  have hle : 4 - M.rank ≤ 4 := Nat.sub_le 4 M.rank
  generalize (Finset.univ.filter fun j : Fin 40 => ray4 j ∈ leftKer M).card = c at hcard ⊢
  generalize 4 - M.rank = r at hpow hle
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · rw [hpow] at hcard; norm_num at hcard; simp [show c = 0 by omega]
  · rw [hpow] at hcard; norm_num at hcard; simp [show c = 1 by omega]
  · rw [hpow] at hcard; norm_num at hcard; simp [show c = 4 by omega]
  · rw [hpow] at hcard; norm_num at hcard; simp [show c = 13 by omega]
  · rw [hpow] at hcard; norm_num at hcard; simp [show c = 40 by omega]

-- Step 4: Sparse-lane packing & 6-stage widen/spread proof

def packPos (n : ℕ) (pos : Fin n → ℕ) (c : Fin n → ℕ) : ℕ := ∑ i : Fin n, c i * 2 ^ (pos i)

private theorem packPos_lt {n : ℕ} {pos c : Fin n → ℕ} (hn : 0 < n)
    (hsep : ∀ i : Fin n, ∀ j : Fin n, i < j → pos i + 6 ≤ pos j) (hc : ∀ i, c i < 64) :
    packPos n pos c < 2 ^ (pos ⟨n - 1, by omega⟩ + 6) := by
  induction n with
  | zero => omega
  | succ m ih =>
    unfold packPos; rw [Fin.sum_univ_castSucc]
    cases m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      have h1 : c (Fin.last 0) < 2 ^ 6 := hc (Fin.last 0)
      calc c (Fin.last 0) * 2 ^ pos (Fin.last 0) < 2 ^ 6 * 2 ^ pos (Fin.last 0) :=
            Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
        _ = 2 ^ (pos (Fin.last 0) + 6) := by rw [← pow_add, Nat.add_comm]
    | succ m =>
      have hprev := ih (Nat.succ_pos m) (fun i j hij => hsep i.castSucc j.castSucc hij) (fun i => hc i.castSucc)
      have hgap : pos ⟨m, by omega⟩ + 6 ≤ pos (Fin.last (m + 1)) :=
        hsep ⟨m, by omega⟩ (Fin.last (m + 1)) (by simp [Fin.lt_def])
      have hlt_prev : packPos (m + 1) (fun i => pos i.castSucc) (fun i => c i.castSucc) < 2 ^ pos (Fin.last (m + 1)) :=
        lt_of_lt_of_le hprev (Nat.pow_le_pow_right (by norm_num) hgap)
      have h2 : c (Fin.last (m + 1)) + 1 ≤ 2 ^ 6 := hc (Fin.last (m + 1))
      have h3 : (c (Fin.last (m + 1)) + 1) * 2 ^ pos (Fin.last (m + 1)) ≤ 2 ^ 6 * 2 ^ pos (Fin.last (m + 1)) :=
        Nat.mul_le_mul_right _ h2
      have h4 : 2 ^ 6 * 2 ^ pos (Fin.last (m + 1)) = 2 ^ (pos (Fin.last (m + 1)) + 6) := by
        rw [← pow_add, Nat.add_comm]
      change packPos (m + 1) (fun i => pos i.castSucc) (fun i => c i.castSucc) +
        c (Fin.last (m + 1)) * 2 ^ pos (Fin.last (m + 1)) < 2 ^ (pos (Fin.last (m + 1)) + 6)
      linarith

private theorem testBit_packPos {n : ℕ} {pos c : Fin n → ℕ}
    (hsep : ∀ i j : Fin n, i < j → pos i + 6 ≤ pos j) (hc : ∀ i, c i < 64) (b : ℕ) :
    (packPos n pos c).testBit b = true ↔ ∃ i : Fin n, pos i ≤ b ∧ b < pos i + 6 ∧ (c i).testBit (b - pos i) = true := by
  induction n with
  | zero => simp [packPos]
  | succ m ih =>
    unfold packPos; rw [Fin.sum_univ_castSucc]
    cases m with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      rw [show c (Fin.last 0) * 2 ^ pos (Fin.last 0) = 0 + c (Fin.last 0) * 2 ^ pos (Fin.last 0) by simp,
        testBit_add_mul_pow (Nat.two_pow_pos _)]
      constructor
      · intro h
        by_cases hlt : b < pos (Fin.last 0)
        · rw [ite_eq_left hlt, Nat.zero_testBit] at h; exact Bool.noConfusion h
        · rw [ite_eq_right hlt] at h
          have hb6 : b - pos (Fin.last 0) < 6 := by
            by_contra hge
            have hltp : c (Fin.last 0) < 2 ^ (b - pos (Fin.last 0)) :=
              calc c (Fin.last 0) < 2 ^ 6 := hc (Fin.last 0)
                _ ≤ 2 ^ (b - pos (Fin.last 0)) := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [Nat.testBit_lt_two_pow hltp] at h; exact Bool.noConfusion h
          exact ⟨Fin.last 0, by omega, by omega, h⟩
      · rintro ⟨i, h1, _, h3⟩
        have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst hi; rw [ite_eq_right (by omega : ¬(b < pos (Fin.last 0)))]; exact h3
    | succ m =>
      have hprev := packPos_lt (Nat.succ_pos m) (fun i j hij => hsep i.castSucc j.castSucc hij) (fun i => hc i.castSucc)
      have hgap : pos ⟨m, by omega⟩ + 6 ≤ pos (Fin.last (m + 1)) :=
        hsep ⟨m, by omega⟩ (Fin.last (m + 1)) (by simp [Fin.lt_def])
      have hlt_prev : packPos (m + 1) (fun i => pos i.castSucc) (fun i => c i.castSucc) < 2 ^ pos (Fin.last (m + 1)) :=
        lt_of_lt_of_le hprev (Nat.pow_le_pow_right (by norm_num) hgap)
      change (packPos (m + 1) (fun i => pos i.castSucc) (fun i => c i.castSucc) +
        c (Fin.last (m + 1)) * 2 ^ pos (Fin.last (m + 1))).testBit b = true ↔ _
      rw [testBit_add_mul_pow hlt_prev]
      by_cases hlt : b < pos (Fin.last (m + 1))
      · rw [ite_eq_left hlt, ih (fun i j hij => hsep i.castSucc j.castSucc hij) (fun i => hc i.castSucc)]
        constructor
        · rintro ⟨i, h1, h2, h3⟩; exact ⟨i.castSucc, h1, h2, h3⟩
        · rintro ⟨i, h1, h2, h3⟩
          by_cases hi : i = Fin.last (m + 1)
          · subst hi; omega
          · have hilt : i.val < m + 1 := by have := i.isLt; have : i.val ≠ m + 1 := fun h => hi (Fin.ext h); omega
            exact ⟨⟨i.val, hilt⟩, h1, h2, h3⟩
      · rw [ite_eq_right hlt]
        constructor
        · intro h
          have hb6 : b - pos (Fin.last (m + 1)) < 6 := by
            by_contra hge
            have hltp : c (Fin.last (m + 1)) < 2 ^ (b - pos (Fin.last (m + 1))) :=
              calc c (Fin.last (m + 1)) < 2 ^ 6 := hc (Fin.last (m + 1))
                _ ≤ 2 ^ (b - pos (Fin.last (m + 1))) := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [Nat.testBit_lt_two_pow hltp] at h; exact Bool.noConfusion h
          exact ⟨Fin.last (m + 1), by omega, by omega, h⟩
        · rintro ⟨i, h1, h2, h3⟩
          by_cases hi : i = Fin.last (m + 1)
          · subst hi; exact h3
          · have hlti : i < Fin.last (m + 1) := by have := i.isLt; have : i.val ≠ m + 1 := fun h => hi (Fin.ext h); simp [Fin.lt_def]; omega
            have := hsep i (Fin.last (m + 1)) hlti
            omega

private theorem widen_packPos {pos pos' : Fin 40 → ℕ} {d m : ℕ}
    (hsep : ∀ i j : Fin 40, i < j → pos i + 6 ≤ pos j)
    (hsep' : ∀ i j : Fin 40, i < j → pos' i + 6 ≤ pos' j)
    (hm : m = packPos 40 pos' (fun _ => 63))
    (hstep : ∀ i : Fin 40, pos' i = pos i ∨ pos' i = pos i + d)
    (hnoov : ∀ i j : Fin 40,
      (pos j + 6 ≤ pos' i ∨ pos' i + 6 ≤ pos j ∨ (i = j ∧ pos' i = pos j)) ∧
      (pos j + d + 6 ≤ pos' i ∨ pos' i + 6 ≤ pos j + d ∨ (i = j ∧ pos' i = pos j + d)))
    {c : Fin 40 → ℕ} (hc : ∀ i, c i < 64) :
    Bank.widen (packPos 40 pos c) d m = packPos 40 pos' c := by
  have h63 : ∀ i : Fin 40, (63 : ℕ) < 64 := fun _ => by norm_num
  have h63tb : ∀ r < 6, (63 : ℕ).testBit r = true := by
    have : ∀ r : Fin 6, (63 : ℕ).testBit r.val = true := by decide
    intro r hr; exact this ⟨r, hr⟩
  apply Nat.eq_of_testBit_eq; intro b
  apply Bool.eq_iff_iff.mpr
  unfold Bank.widen
  change (((packPos 40 pos c ||| (packPos 40 pos c <<< d)) &&& m).testBit b = true) ↔ _
  rw [Nat.testBit_and, Bool.and_eq_true, hm, testBit_packPos hsep' h63, testBit_packPos hsep' hc]
  constructor
  · rintro ⟨hor, ⟨i, hi1, hi2, _⟩⟩
    refine ⟨i, hi1, hi2, ?_⟩
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      testBit_packPos hsep hc, testBit_packPos hsep hc] at hor
    rcases hor with ⟨j, hj1, hj2, hj3⟩ | ⟨hdb, ⟨j, hj1, hj2, hj3⟩⟩
    · rcases (hnoov i j).1 with h | h | ⟨rfl, heq⟩
      · omega
      · omega
      · rw [heq]; exact hj3
    · rcases (hnoov i j).2 with h | h | ⟨rfl, heq⟩
      · omega
      · omega
      · rw [heq, show b - (pos i + d) = b - d - pos i by omega]; exact hj3
  · rintro ⟨i, hi1, hi2, hi3⟩
    refine ⟨?_, ⟨i, hi1, hi2, h63tb _ (by omega)⟩⟩
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      testBit_packPos hsep hc, testBit_packPos hsep hc]
    rcases hstep i with heq | heq
    · left; exact ⟨i, by omega, by omega, by rwa [← heq]⟩
    · right; exact ⟨by omega, ⟨i, by omega, by omega, by rw [show b - d - pos i = b - pos' i by omega]; exact hi3⟩⟩

private def spreadPos (m : ℕ) (i : Fin 40) : ℕ := 8 * i.val + 32 * m * (i.val / m)

private def packPosRec (pos : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => packPosRec pos n + 63 * 2 ^ (pos n)

private theorem packPos_63_eq_rec (pos : Fin 40 → ℕ) (posN : ℕ → ℕ) (h : ∀ i : Fin 40, pos i = posN i.val) :
    packPos 40 pos (fun _ => 63) = packPosRec posN 40 := by
  have aux : ∀ n (hn : n ≤ 40), (∑ i : Fin n, 63 * 2 ^ pos ⟨i.val, by omega⟩) = packPosRec posN n := by
    intro n hn; induction n with
    | zero => rfl
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; dsimp only [packPosRec]
      rw [ih (by omega), h ⟨n, hn⟩]
  exact aux 40 le_rfl

private theorem spread_sep (m : ℕ) (hm : m = 64 ∨ m = 32 ∨ m = 16 ∨ m = 8 ∨ m = 4 ∨ m = 2 ∨ m = 1) :
    ∀ i j : Fin 40, i < j → spreadPos m i + 6 ≤ spreadPos m j := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem spread_invariants :
    (∀ i : Fin 40, spreadPos 32 i = spreadPos 64 i ∨ spreadPos 32 i = spreadPos 64 i + 1024) ∧
    (∀ i : Fin 40, spreadPos 16 i = spreadPos 32 i ∨ spreadPos 16 i = spreadPos 32 i + 512) ∧
    (∀ i : Fin 40, spreadPos 8 i = spreadPos 16 i ∨ spreadPos 8 i = spreadPos 16 i + 256) ∧
    (∀ i : Fin 40, spreadPos 4 i = spreadPos 8 i ∨ spreadPos 4 i = spreadPos 8 i + 128) ∧
    (∀ i : Fin 40, spreadPos 2 i = spreadPos 4 i ∨ spreadPos 2 i = spreadPos 4 i + 64) ∧
    (∀ i : Fin 40, spreadPos 1 i = spreadPos 2 i ∨ spreadPos 1 i = spreadPos 2 i + 32) := by
  decide +kernel

private theorem spread_noov_check (m1 m2 d : ℕ) (h :
    (m1 = 64 ∧ m2 = 32 ∧ d = 1024) ∨ (m1 = 32 ∧ m2 = 16 ∧ d = 512) ∨
    (m1 = 16 ∧ m2 = 8 ∧ d = 256) ∨ (m1 = 8 ∧ m2 = 4 ∧ d = 128) ∨
    (m1 = 4 ∧ m2 = 2 ∧ d = 64) ∨ (m1 = 2 ∧ m2 = 1 ∧ d = 32)) :
    ∀ i j : Fin 40,
      (spreadPos m1 j + 6 ≤ spreadPos m2 i ∨ spreadPos m2 i + 6 ≤ spreadPos m1 j ∨ (i = j ∧ spreadPos m2 i = spreadPos m1 j)) ∧
      (spreadPos m1 j + d + 6 ≤ spreadPos m2 i ∨ spreadPos m2 i + 6 ≤ spreadPos m1 j + d ∨ (i = j ∧ spreadPos m2 i = spreadPos m1 j + d)) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide +kernel

private theorem spread_mask_32 :
    0x3f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f =
    packPosRec (fun i => 8 * i + 32 * 32 * (i / 32)) 40 := by decide +kernel
private theorem spread_mask_16 :
    0x3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f3f3f3f3f3f3f3f3f =
    packPosRec (fun i => 8 * i + 32 * 16 * (i / 16)) 40 := by decide +kernel
private theorem spread_mask_8 :
    0x3f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f00000000000000000000000000000000000000000000000000000000000000003f3f3f3f3f3f3f3f =
    packPosRec (fun i => 8 * i + 32 * 8 * (i / 8)) 40 := by decide +kernel
private theorem spread_mask_4 :
    0x3f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f000000000000000000000000000000003f3f3f3f =
    packPosRec (fun i => 8 * i + 32 * 4 * (i / 4)) 40 := by decide +kernel
private theorem spread_mask_2 :
    0x3f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f00000000000000003f3f =
    packPosRec (fun i => 8 * i + 32 * 2 * (i / 2)) 40 := by decide +kernel
private theorem spread_mask_1 :
    0x3f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f000000003f =
    packPosRec (fun i => 8 * i + 32 * 1 * (i / 1)) 40 := by decide +kernel

theorem step4_spread {c : Fin 40 → ℕ} (hc : ∀ i, c i < 64) :
    Bank.spread (pack 8 40 c) = pack 40 40 c := by
  have h0 : pack 8 40 c = packPos 40 (spreadPos 64) c :=
    Finset.sum_congr rfl fun i _ => congrArg (c i * 2 ^ ·) (by unfold spreadPos; rw [Nat.div_eq_of_lt (show i.val < 64 by omega)]; omega)
  have h1 : packPos 40 (spreadPos 1) c = pack 40 40 c :=
    Finset.sum_congr rfl fun i _ => congrArg (c i * 2 ^ ·) (by unfold spreadPos; omega)
  unfold Bank.spread; dsimp only; rw [h0]
  rw [widen_packPos (spread_sep 64 (by omega)) (spread_sep 32 (by omega))
    (spread_mask_32.trans (packPos_63_eq_rec (spreadPos 32) _ fun _ => rfl).symm)
    spread_invariants.1 (spread_noov_check 64 32 1024 (by omega)) hc]
  rw [widen_packPos (spread_sep 32 (by omega)) (spread_sep 16 (by omega))
    (spread_mask_16.trans (packPos_63_eq_rec (spreadPos 16) _ fun _ => rfl).symm)
    spread_invariants.2.1 (spread_noov_check 32 16 512 (by omega)) hc]
  rw [widen_packPos (spread_sep 16 (by omega)) (spread_sep 8 (by omega))
    (spread_mask_8.trans (packPos_63_eq_rec (spreadPos 8) _ fun _ => rfl).symm)
    spread_invariants.2.2.1 (spread_noov_check 16 8 256 (by omega)) hc]
  rw [widen_packPos (spread_sep 8 (by omega)) (spread_sep 4 (by omega))
    (spread_mask_4.trans (packPos_63_eq_rec (spreadPos 4) _ fun _ => rfl).symm)
    spread_invariants.2.2.2.1 (spread_noov_check 8 4 128 (by omega)) hc]
  rw [widen_packPos (spread_sep 4 (by omega)) (spread_sep 2 (by omega))
    (spread_mask_2.trans (packPos_63_eq_rec (spreadPos 2) _ fun _ => rfl).symm)
    spread_invariants.2.2.2.2.1 (spread_noov_check 4 2 64 (by omega)) hc]
  rw [widen_packPos (spread_sep 2 (by omega)) (spread_sep 1 (by omega))
    (spread_mask_1.trans (packPos_63_eq_rec (spreadPos 1) _ fun _ => rfl).symm)
    spread_invariants.2.2.2.2.2 (spread_noov_check 2 1 32 (by omega)) hc, h1]

theorem step5_scalar_powers {c : ℕ} (hc : c ∈ ({0, 1, 4, 13, 40} : Finset ℕ)) :
    1 + 8 * Nat.land c 1 + 20 * Nat.land c 4 + 80 * Nat.land c 8 + 185 * Nat.land c 32 = (1 + 2 * c) ^ 2 := by
  fin_cases hc <;> decide

theorem step5_powers (z4 z5 : ℕ) (fail : Fin 40 → Fin 40 → ℕ) (hf : ∀ j i, fail j i ≤ 1)
    (hc : ∀ i : Fin 40, (∑ j : Fin 40, (1 - fail j i)) ∈ ({0, 1, 4, 13, 40} : Finset ℕ)) :
    Bank.powers (Bank.mkKernelCtx z4 z5).all (pack 320 40 (fun j => pack 8 40 (fail j))) =
      pack 40 40 (fun i => (1 + 2 * ∑ j : Fin 40, (1 - fail j i)) ^ 2) := by
  unfold Bank.powers
  let ci : Fin 40 → ℕ := fun i => ∑ j : Fin 40, (1 - fail j i)
  have hclt64 : ∀ i, ci i < 64 := fun i => by
    change ∑ j : Fin 40, (1 - fail j i) < 64
    have := hc i; simp only [Finset.mem_insert, Finset.mem_singleton] at this; omega
  have hclt40 : ∀ i, ci i < 2 ^ 40 := fun i => lt_trans (hclt64 i) (by norm_num)
  rw [step3_mod_sum z4 z5 fail hf, step4_spread hclt64]
  dsimp only
  have hsh : ∀ s : ℕ, s ≤ 5 → Nat.shiftLeft Bank.onesConst s = pack 40 40 (fun _ => 2 ^ s) := fun s _ => by
    rw [nat_shl_eq, onesConst_eq, Nat.shiftLeft_eq, pack_mul_right]
    exact pack_congr fun _ => one_mul _
  rw [hsh 2 (by omega), hsh 3 (by omega), hsh 5 (by omega), onesConst_eq]
  rw [pack_land (by norm_num) hclt40 (fun _ => by norm_num),
    pack_land (by norm_num) hclt40 (fun _ => by norm_num),
    pack_land (by norm_num) hclt40 (fun _ => by norm_num),
    pack_land (by norm_num) hclt40 (fun _ => by norm_num)]
  simp only [nat_add_eq, nat_mul_eq, pack_mul_left, pack_add]
  refine pack_congr fun i => ?_
  have hs := step5_scalar_powers (hc i)
  have h22 : (2 ^ 2 : ℕ) = 4 := rfl; have h23 : (2 ^ 3 : ℕ) = 8 := rfl; have h25 : (2 ^ 5 : ℕ) = 32 := rfl
  rw [h22, h23, h25]; linarith

theorem step6_convolve (B M P Q : Fin 40 → ℕ)
    (hP : ∀ i, P i ≤ 6561) (hQ : ∀ i, Q i ≤ 6561)
    (hBM : (∑ i : Fin 40, (B i + M i)) * 6561 < 2 ^ 40) :
    Bank.field (pack 40 40 (fun i => B (Fin.rev i)) * pack 40 40 P +
        pack 40 40 (fun i => M (Fin.rev i)) * pack 40 40 Q) 1560 Bank.laneMask =
      ∑ i : Fin 40, (B i * P i + M i * Q i) := by
  let F : Fin 79 → ℕ := fun t =>
    ∑ i : Fin 40, ∑ j : Fin 40, if i.val + j.val = t.val then B (Fin.rev i) * P j + M (Fin.rev i) * Q j else 0
  have hprod : pack 40 40 (fun i => B (Fin.rev i)) * pack 40 40 P +
      pack 40 40 (fun i => M (Fin.rev i)) * pack 40 40 Q = pack 40 79 F := by
    unfold pack F
    have hmul : ∀ (X Y : Fin 40 → ℕ),
        (∑ i : Fin 40, X i * 2 ^ (40 * i.val)) * (∑ j : Fin 40, Y j * 2 ^ (40 * j.val)) =
        ∑ i : Fin 40, ∑ j : Fin 40, (X i * Y j) * 2 ^ (40 * (i.val + j.val)) := fun X Y => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_add, pow_add]; ring
    rw [hmul, hmul, ← Finset.sum_add_distrib]
    have hpair : (∑ i : Fin 40, ((∑ j : Fin 40, B (Fin.rev i) * P j * 2 ^ (40 * (i.val + j.val))) +
        ∑ j : Fin 40, M (Fin.rev i) * Q j * 2 ^ (40 * (i.val + j.val)))) =
        ∑ i : Fin 40, ∑ j : Fin 40, (B (Fin.rev i) * P j + M (Fin.rev i) * Q j) * 2 ^ (40 * (i.val + j.val)) :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hpair]
    have hgroup : ∀ (g : Fin 40 → Fin 40 → ℕ),
        (∑ i : Fin 40, ∑ j : Fin 40, g i j * 2 ^ (40 * (i.val + j.val))) =
        ∑ t : Fin 79, (∑ i : Fin 40, ∑ j : Fin 40, if i.val + j.val = t.val then g i j else 0) * 2 ^ (40 * t.val) := fun g => by
      symm
      simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      have htlt : i.val + j.val < 79 := by omega
      rw [Finset.sum_eq_single ⟨i.val + j.val, htlt⟩]
      · rw [ite_eq_left rfl]
      · intro t _ hne; exact ite_eq_right fun heq => hne (Fin.ext heq.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hgroup _
  have hFlt : ∀ t : Fin 79, F t < 2 ^ 40 := fun t => by
    have hrow : ∀ i : Fin 40,
        (∑ j : Fin 40, if i.val + j.val = t.val then B (Fin.rev i) * P j + M (Fin.rev i) * Q j else 0) ≤
        (B (Fin.rev i) + M (Fin.rev i)) * 6561 := fun i => by
      by_cases hex : t.val ≥ i.val ∧ t.val - i.val < 40
      · let j0 : Fin 40 := ⟨t.val - i.val, hex.2⟩
        rw [Finset.sum_eq_single j0]
        · rw [ite_eq_left (by simp [j0]; omega)]
          calc B (Fin.rev i) * P j0 + M (Fin.rev i) * Q j0
              ≤ B (Fin.rev i) * 6561 + M (Fin.rev i) * 6561 :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (hP j0)) (Nat.mul_le_mul_left _ (hQ j0))
            _ = (B (Fin.rev i) + M (Fin.rev i)) * 6561 := by ring
        · intro j _ hne; exact ite_eq_right fun h => hne (Fin.ext (by simp [j0]; omega))
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact Nat.zero_le _
        · intro j _; exact ite_eq_right fun h => hex ⟨by omega, by omega⟩
    calc F t ≤ ∑ i : Fin 40, (B (Fin.rev i) + M (Fin.rev i)) * 6561 := Finset.sum_le_sum fun i _ => hrow i
      _ = (∑ i : Fin 40, (B (Fin.rev i) + M (Fin.rev i))) * 6561 := (Finset.sum_mul _ _ _).symm
      _ = (∑ i : Fin 40, (B i + M i)) * 6561 := by
        rw [Fintype.sum_equiv Fin.revPerm (fun i => B (Fin.rev i) + M (Fin.rev i)) (fun i => B i + M i) fun _ => rfl]
      _ < 2 ^ 40 := hBM
  rw [hprod, laneMask_eq, show (1560 : ℕ) = 40 * (⟨39, by omega⟩ : Fin 79).val by norm_num,
    pack_field (by norm_num) hFlt ⟨39, by omega⟩]
  unfold F; dsimp only
  have hdiag : ∀ i : Fin 40,
      (∑ j : Fin 40, if i.val + j.val = 39 then B (Fin.rev i) * P j + M (Fin.rev i) * Q j else 0) =
      B (Fin.rev i) * P (Fin.rev i) + M (Fin.rev i) * Q (Fin.rev i) := fun i => by
    rw [Finset.sum_eq_single (Fin.rev i)]
    · rw [ite_eq_left (by simp [Fin.val_rev]; omega)]
    · intro j _ hne; exact ite_eq_right fun h => hne (Fin.ext (by simp [Fin.val_rev]; omega))
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hdiag]
  exact Fintype.sum_equiv Fin.revPerm
    (fun i => B (Fin.rev i) * P (Fin.rev i) + M (Fin.rev i) * Q (Fin.rev i))
    (fun i => B i * P i + M i * Q i) fun _ => rfl

-- ------------------------------------------------------------
-- E4. Zero-Padding for 1 ≤ k ≤ 4 and Full Evaluator Bridge
-- ------------------------------------------------------------

def pad4 {k : ℕ} (_hk : k ≤ 4) (Q : AugParams k) : AugParams 4 where
  h0 := Q.h0
  N r s := if hr : r.val < k then if hs : s.val < k then Q.N ⟨r.val, hr⟩ ⟨s.val, hs⟩ else 0 else 0
  hN r s hsr := by
    by_cases hr : r.val < k
    · by_cases hs : s.val < k
      · simp only [dite_eq_left hr, dite_eq_left hs]; exact Q.hN ⟨r.val, hr⟩ ⟨s.val, hs⟩ hsr
      · simp [hr, hs]
    · simp [hr]
  L r := if hr : r.val < k then Q.L ⟨r.val, hr⟩ else 0
  M r := if hr : r.val < k then Q.M ⟨r.val, hr⟩ else 0

theorem card_leftKer_pad4 {k : ℕ} (hk : k ≤ 4) (Q : AugParams k) (b : Bool) (X : Fin 4 → K) :
    Nat.card (leftKer (augMat (pad4 hk Q) b X)) = 3 ^ (4 - k) * Nat.card (leftKer (augMat Q b X)) := by
  let e : leftKer (augMat (pad4 hk Q) b X) ≃ leftKer (augMat Q b X) × (Fin (4 - k) → K) :=
    { toFun := fun U =>
        (⟨fun r => U.val ⟨r.val, by omega⟩, (mem_leftKer_iff _ _).mpr fun j => by
          have hU := (mem_leftKer_iff _ _).mp U.property
          have hrow0 : ∀ r : Fin 4, ¬(r.val < k) → ∀ j4 : Fin 6, augMat (pad4 hk Q) b X r j4 = 0 := fun r hr j4 => by
            unfold augMat pad4; split_ifs <;> simp [hr]
          have hsum4 : ∀ j4 : Fin 6, (∑ r : Fin 4, U.val r * augMat (pad4 hk Q) b X r j4) =
              ∑ r : Fin k, U.val ⟨r.val, by omega⟩ * augMat (pad4 hk Q) b X ⟨r.val, by omega⟩ j4 := fun j4 => by
            let f (r : Fin 4) : K := U.val r * augMat (pad4 hk Q) b X r j4
            have hsub : (∑ r : Fin 4, f r) = ∑ r ∈ Finset.univ.filter (fun r : Fin 4 => r.val < k), f r := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin 4 => r.val < k) f]
              have hz : (∑ r ∈ Finset.univ.filter (fun r : Fin 4 => ¬(r.val < k)), f r) = 0 :=
                Finset.sum_eq_zero fun r hr => by simp [f, hrow0 r (Finset.mem_filter.mp hr).2 j4]
              rw [hz, add_zero]
            rw [hsub]
            refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) (fun _ _ => Finset.mem_univ _)
              (fun r1 _ r2 _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
              (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
              (fun _ _ => rfl)
          by_cases hj : j.val < k
          · have h4 := hU ⟨j.val, by omega⟩; rw [hsum4] at h4; rw [← h4]
            exact Finset.sum_congr rfl fun r _ => by simp [augMat, pad4, hj, show j.val < 4 by omega, r.isLt]
          · by_cases hjk : j.val = k
            · have h4 := hU ⟨4, by omega⟩; rw [hsum4] at h4; rw [← h4]
              exact Finset.sum_congr rfl fun r _ => by simp [augMat, pad4, hjk, r.isLt]
            · have h4 := hU ⟨5, by omega⟩; rw [hsum4] at h4; rw [← h4]
              exact Finset.sum_congr rfl fun r _ => by simp [augMat, pad4, hj, hjk, r.isLt]⟩,
         fun t => U.val ⟨k + t.val, by omega⟩),
      invFun := fun p =>
        ⟨fun r => if hr : r.val < k then p.1.val ⟨r.val, hr⟩ else p.2 ⟨r.val - k, by omega⟩,
         (mem_leftKer_iff _ _).mpr fun j4 => by
           have hU := (mem_leftKer_iff _ _).mp p.1.property
           have hsum : (∑ r : Fin 4, (if hr : r.val < k then p.1.val ⟨r.val, hr⟩ else p.2 ⟨r.val - k, by omega⟩) *
               augMat (pad4 hk Q) b X r j4) =
               ∑ r : Fin k, p.1.val r * augMat (pad4 hk Q) b X ⟨r.val, by omega⟩ j4 := by
             have hrow0 : ∀ r : Fin 4, ¬(r.val < k) → augMat (pad4 hk Q) b X r j4 = 0 := fun r hr => by
               unfold augMat pad4; split_ifs <;> simp [hr]
             rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin 4 => r.val < k)]
             have hz : (∑ r ∈ Finset.univ.filter (fun r : Fin 4 => ¬(r.val < k)),
                 (if hr : r.val < k then p.1.val ⟨r.val, hr⟩ else p.2 ⟨r.val - k, by omega⟩) *
                   augMat (pad4 hk Q) b X r j4) = 0 :=
               Finset.sum_eq_zero fun r hr => by simp [hrow0 r (Finset.mem_filter.mp hr).2]
             rw [hz, add_zero]
             refine Finset.sum_bij (fun r hr => ⟨r.val, (Finset.mem_filter.mp hr).2⟩) (fun _ _ => Finset.mem_univ _)
               (fun r1 _ r2 _ h => Fin.ext (congrArg (Fin.val (n := k)) h))
               (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩)
               (fun r hr => by simp [(Finset.mem_filter.mp hr).2])
           rw [hsum]
           by_cases hj : j4.val < k
           · rw [← hU ⟨j4.val, by omega⟩]
             exact Finset.sum_congr rfl fun r _ => by simp [augMat, pad4, hj, show j4.val < 4 by omega, r.isLt]
           · by_cases hj4 : j4.val < 4
             · exact Finset.sum_eq_zero fun r _ => by simp [augMat, pad4, hj, hj4, r.isLt]
             · by_cases hje4 : j4.val = 4
               · rw [← hU ⟨k, by omega⟩]
                 exact Finset.sum_congr rfl fun r _ => by simp [augMat, pad4, hje4, r.isLt]
               · rw [← hU ⟨k + 1, by omega⟩]
                 exact Finset.sum_congr rfl fun r _ => by
                   simp [augMat, pad4, hj4, hje4, show ¬(k + 1 < k) by omega, r.isLt]⟩,
      left_inv := fun U => Subtype.ext (by
        ext r; dsimp only; by_cases hr : r.val < k
        · simp [hr]
        · rw [dite_eq_right hr]; exact congrArg U.val (Fin.ext (by dsimp only; omega))),
      right_inv := fun ⟨⟨u, hu⟩, t⟩ => Prod.ext
        (Subtype.ext (by ext r; simp [r.isLt]))
        (by ext i; dsimp only; rw [dite_eq_right (show ¬(k + i.val < k) by omega)]; exact congrArg t (Fin.ext (by dsimp only; omega))) }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin, mul_comm]

theorem Rsum_pad4 {k : ℕ} (hk : k ≤ 4) (Q : AugParams k) (z4 z5 : ℕ) :
    Rsum (pad4 hk Q) z4 z5 = 9 ^ (4 - k) * Rsum Q z4 z5 := by
  have hP : ∀ X, Pmul (pad4 hk Q) X = 9 ^ (4 - k) * Pmul Q X := fun X => by
    unfold Pmul; rw [card_leftKer_pad4 hk Q false X, mul_pow, ← pow_mul, mul_comm (4 - k) 2, pow_mul]; norm_num
  have hQ : ∀ X, Qmul (pad4 hk Q) X = 9 ^ (4 - k) * Qmul Q X := fun X => by
    unfold Qmul; rw [card_leftKer_pad4 hk Q true X, mul_pow, ← pow_mul, mul_comm (4 - k) 2, pow_mul]; norm_num
  unfold Rsum; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (wRay z4 z5 i - mRay Q.h0 z4 z5 i) * Pmul (pad4 hk Q) (ray4 i) + mRay Q.h0 z4 z5 i * Qmul (pad4 hk Q) (ray4 i) = _
  rw [hP, hQ]; ring

def augParams4OfForms (h0 : Fin 4) (s : Fin 14 → ℕ) : AugParams 4 where
  h0 := h0
  N r s' :=
    match r.val, s'.val with
    | 0, 1 => vec4 (s 0)
    | 0, 2 => vec4 (s 1)
    | 0, 3 => vec4 (s 2)
    | 1, 2 => vec4 (s 3)
    | 1, 3 => vec4 (s 4)
    | 2, 3 => vec4 (s 5)
    | _, _ => 0
  hN r s' h := by fin_cases r <;> fin_cases s' <;> simp at h ⊢
  L := ![vec4 (s 6), vec4 (s 7), vec4 (s 8), vec4 (s 9)]
  M := ![vec4 (s 10), vec4 (s 11), vec4 (s 12), vec4 (s 13)]

private theorem dot_mod3_zero_iff (v : Fin 4 → ℕ) (j i : Fin 40) :
    (∑ r : Fin 4, (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val) % 3 = 0 ↔
      (∑ r : Fin 4, ray4 j r * (vec4 (v r) ⬝ᵥ ray4 i)) = 0 := by
  have hcast : ((∑ r : Fin 4, (ray4 j r).val * (vec4 (v r) ⬝ᵥ ray4 i).val : ℕ) : K) =
      ∑ r : Fin 4, ray4 j r * (vec4 (v r) ⬝ᵥ ray4 i) := by
    push_cast; exact Finset.sum_congr rfl fun r _ => by simp
  rw [← hcast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

private theorem failures_col (z4 z5 : ℕ) (v : Fin 4 → ℕ) (hv : ∀ r, v r < 81) :
    Bank.failures (Bank.mkKernelCtx z4 z5).all
      (∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (v r)) =
    pack 320 40 (fun j => pack 8 40 (fun i =>
      if (∑ r : Fin 4, ray4 j r * (vec4 (v r) ⬝ᵥ ray4 i)) = 0 then 0 else 1)) := by
  have h1 := step1_mul_lanes v hv
  rw [h1.1, step2_failures z4 z5 _ h1.2]
  refine pack2D_congr fun j i => ?_
  by_cases h0 : (∑ r : Fin 4, ray4 j r * (vec4 (v r) ⬝ᵥ ray4 i)) = 0
  · rw [ite_eq_left h0, ite_eq_left ((dot_mod3_zero_iff v j i).mpr h0)]
  · rw [ite_eq_right h0, ite_eq_right (mt (dot_mod3_zero_iff v j i).mp h0)]

private theorem lor_lt256 {a b : ℕ} (ha : a < 256) (hb : b < 256) : Nat.lor a b < 256 :=
  Nat.or_lt_two_pow (n := 8) ha hb

private theorem land_lt256 {a b : ℕ} (hb : b < 256) : Nat.land a b < 256 :=
  Nat.and_lt_two_pow (n := 8) a hb

theorem evalFromF_eq_Rsum4 (h0 : Fin 4) (s : Fin 14 → ℕ) (hs : ∀ t, s t < 81)
    {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) :
    let ctx := Bank.mkKernelCtx z4 z5
    let f0 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 0))
    let f1 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 1) + ctx.u1 * Bank.rowOf (s 3))
    let f2 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 2) + ctx.u1 * Bank.rowOf (s 4) + ctx.u2 * Bank.rowOf (s 5))
    let f3 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 6) + ctx.u1 * Bank.rowOf (s 7) + ctx.u2 * Bank.rowOf (s 8) + ctx.u3 * Bank.rowOf (s 9))
    let f4 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 10) + ctx.u1 * Bank.rowOf (s 11) + ctx.u2 * Bank.rowOf (s 12) + ctx.u3 * Bank.rowOf (s 13))
    Bank.evalFromF ctx h0.val f0 f1 f2 f3 f4 = Rsum (augParams4OfForms h0 s) z4 z5 := by
  classical
  dsimp only
  set Q := augParams4OfForms h0 s
  set ctx := Bank.mkKernelCtx z4 z5
  have hrow0 : Bank.rowOf 0 = 0 := rfl
  have hv0 : ∀ t : Fin 4, (![s 0, 0, 0, 0] : Fin 4 → ℕ) t < 81 := fun t => by fin_cases t <;> [exact hs 0; norm_num; norm_num; norm_num]
  have hv1 : ∀ t : Fin 4, (![s 1, s 3, 0, 0] : Fin 4 → ℕ) t < 81 := fun t => by fin_cases t <;> [exact hs 1; exact hs 3; norm_num; norm_num]
  have hv2 : ∀ t : Fin 4, (![s 2, s 4, s 5, 0] : Fin 4 → ℕ) t < 81 := fun t => by fin_cases t <;> [exact hs 2; exact hs 4; exact hs 5; norm_num]
  have hv3 : ∀ t : Fin 4, (![s 6, s 7, s 8, s 9] : Fin 4 → ℕ) t < 81 := fun t => by fin_cases t <;> [exact hs 6; exact hs 7; exact hs 8; exact hs 9]
  have hv4 : ∀ t : Fin 4, (![s 10, s 11, s 12, s 13] : Fin 4 → ℕ) t < 81 := fun t => by fin_cases t <;> [exact hs 10; exact hs 11; exact hs 12; exact hs 13]
  have hf0 : Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 0)) =
      pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.N r 1 ⬝ᵥ ray4 i)) = 0 then 0 else 1)) := by
    have hsum : ctx.u0 * Bank.rowOf (s 0) = ∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (![s 0, 0, 0, 0] r) := by
      simp [ctx, Bank.mkKernelCtx, Fin.sum_univ_four, hrow0]
    rw [hsum, failures_col z4 z5 _ hv0]
    refine pack2D_congr fun j i => ?_
    have heq : (∑ r : Fin 4, ray4 j r * (vec4 (![s 0, 0, 0, 0] r) ⬝ᵥ ray4 i)) = ∑ r : Fin 4, ray4 j r * (Q.N r 1 ⬝ᵥ ray4 i) := by
      simp [Fin.sum_univ_four, Q, augParams4OfForms, vec4]
    rw [heq]
  have hf1 : Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 1) + ctx.u1 * Bank.rowOf (s 3)) =
      pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.N r 2 ⬝ᵥ ray4 i)) = 0 then 0 else 1)) := by
    have hsum : ctx.u0 * Bank.rowOf (s 1) + ctx.u1 * Bank.rowOf (s 3) = ∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (![s 1, s 3, 0, 0] r) := by
      simp [ctx, Bank.mkKernelCtx, Fin.sum_univ_four, hrow0]
    rw [hsum, failures_col z4 z5 _ hv1]
    refine pack2D_congr fun j i => ?_
    have heq : (∑ r : Fin 4, ray4 j r * (vec4 (![s 1, s 3, 0, 0] r) ⬝ᵥ ray4 i)) = ∑ r : Fin 4, ray4 j r * (Q.N r 2 ⬝ᵥ ray4 i) := by
      simp [Fin.sum_univ_four, Q, augParams4OfForms, vec4]
    rw [heq]
  have hf2 : Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 2) + ctx.u1 * Bank.rowOf (s 4) + ctx.u2 * Bank.rowOf (s 5)) =
      pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.N r 3 ⬝ᵥ ray4 i)) = 0 then 0 else 1)) := by
    have hsum : ctx.u0 * Bank.rowOf (s 2) + ctx.u1 * Bank.rowOf (s 4) + ctx.u2 * Bank.rowOf (s 5) =
        ∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (![s 2, s 4, s 5, 0] r) := by
      simp [ctx, Bank.mkKernelCtx, Fin.sum_univ_four, hrow0]
    rw [hsum, failures_col z4 z5 _ hv2]
    refine pack2D_congr fun j i => ?_
    have heq : (∑ r : Fin 4, ray4 j r * (vec4 (![s 2, s 4, s 5, 0] r) ⬝ᵥ ray4 i)) = ∑ r : Fin 4, ray4 j r * (Q.N r 3 ⬝ᵥ ray4 i) := by
      simp [Fin.sum_univ_four, Q, augParams4OfForms, vec4]
    rw [heq]
  have hf3 : Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 6) + ctx.u1 * Bank.rowOf (s 7) + ctx.u2 * Bank.rowOf (s 8) + ctx.u3 * Bank.rowOf (s 9)) =
      pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.L r ⬝ᵥ ray4 i)) = 0 then 0 else 1)) := by
    have hsum : ctx.u0 * Bank.rowOf (s 6) + ctx.u1 * Bank.rowOf (s 7) + ctx.u2 * Bank.rowOf (s 8) + ctx.u3 * Bank.rowOf (s 9) =
        ∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (![s 6, s 7, s 8, s 9] r) := by
      simp [ctx, Bank.mkKernelCtx, Fin.sum_univ_four]
    rw [hsum, failures_col z4 z5 _ hv3]
    refine pack2D_congr fun j i => ?_
    have heq : (∑ r : Fin 4, ray4 j r * (vec4 (![s 6, s 7, s 8, s 9] r) ⬝ᵥ ray4 i)) = ∑ r : Fin 4, ray4 j r * (Q.L r ⬝ᵥ ray4 i) := by
      simp [Fin.sum_univ_four, Q, augParams4OfForms]
    rw [heq]
  have hf4 : Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 10) + ctx.u1 * Bank.rowOf (s 11) + ctx.u2 * Bank.rowOf (s 12) + ctx.u3 * Bank.rowOf (s 13)) =
      pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.M r ⬝ᵥ ray4 i)) = 0 then 0 else 1)) := by
    have hsum : ctx.u0 * Bank.rowOf (s 10) + ctx.u1 * Bank.rowOf (s 11) + ctx.u2 * Bank.rowOf (s 12) + ctx.u3 * Bank.rowOf (s 13) =
        ∑ r : Fin 4, Bank.mkU r.val * Bank.rowOf (![s 10, s 11, s 12, s 13] r) := by
      simp [ctx, Bank.mkKernelCtx, Fin.sum_univ_four]
    rw [hsum, failures_col z4 z5 _ hv4]
    refine pack2D_congr fun j i => ?_
    have heq : (∑ r : Fin 4, ray4 j r * (vec4 (![s 10, s 11, s 12, s 13] r) ⬝ᵥ ray4 i)) = ∑ r : Fin 4, ray4 j r * (Q.M r ⬝ᵥ ray4 i) := by
      simp [Fin.sum_univ_four, Q, augParams4OfForms]
    rw [heq]
  have hfail_comb : ∀ (b : Bool),
      let selA := Nat.mul (pack 8 40 (fun i => if selCol (xExt (ray4 i)) b h0.castSucc then 1 else 0)) ctx.rep
      let selB := Nat.mul (pack 8 40 (fun i => if selCol (xExt (ray4 i)) b h0.succ then 1 else 0)) ctx.rep
      Nat.lor (Nat.lor (pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.N r 1 ⬝ᵥ ray4 i)) = 0 then 0 else 1)))
        (Nat.lor (pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.N r 2 ⬝ᵥ ray4 i)) = 0 then 0 else 1)))
          (pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.N r 3 ⬝ᵥ ray4 i)) = 0 then 0 else 1)))))
        (Nat.lor (Nat.land selA (pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.L r ⬝ᵥ ray4 i)) = 0 then 0 else 1))))
          (Nat.land selB (pack 320 40 (fun j => pack 8 40 (fun i => if (∑ r : Fin 4, ray4 j r * (Q.M r ⬝ᵥ ray4 i)) = 0 then 0 else 1))))) =
      pack 320 40 (fun j => pack 8 40 (fun i => if ray4 j ∈ leftKer (augMat Q b (ray4 i)) then 0 else 1)) := fun b => by
    dsimp only
    have hrepA : ∀ (p : Fin 40 → ℕ), Nat.mul (pack 8 40 p) ctx.rep = pack 320 40 (fun _ => pack 8 40 p) := fun p => by
      rw [nat_mul_eq, ctx_rep_eq, pack_mul_left]; exact pack_congr fun _ => mul_one _
    rw [hrepA, hrepA]
    have h01 : ∀ P : Prop, [Decidable P] → (if P then (0 : ℕ) else 1) < 256 := fun _ _ => by split_ifs <;> norm_num
    have h10 : ∀ P : Prop, [Decidable P] → (if P then (1 : ℕ) else 0) < 256 := fun _ _ => by split_ifs <;> norm_num
    rw [pack_lor2D (fun _ _ => h01 _) (fun _ _ => h01 _),
      pack_lor2D (fun _ _ => h01 _) (fun _ _ => lor_lt256 (h01 _) (h01 _)),
      pack_land2D (fun _ _ => h10 _) (fun _ _ => h01 _),
      pack_land2D (fun _ _ => h10 _) (fun _ _ => h01 _),
      pack_lor2D (fun _ _ => land_lt256 (h01 _)) (fun _ _ => land_lt256 (h01 _)),
      pack_lor2D (fun _ _ => lor_lt256 (h01 _) (lor_lt256 (h01 _) (h01 _)))
        (fun _ _ => lor_lt256 (land_lt256 (h01 _)) (land_lt256 (h01 _)))]
    refine pack2D_congr fun j i => ?_
    have hmem : ray4 j ∈ leftKer (augMat Q b (ray4 i)) ↔
        (∑ r : Fin 4, ray4 j r * (Q.N r 1 ⬝ᵥ ray4 i)) = 0 ∧
        (∑ r : Fin 4, ray4 j r * (Q.N r 2 ⬝ᵥ ray4 i)) = 0 ∧
        (∑ r : Fin 4, ray4 j r * (Q.N r 3 ⬝ᵥ ray4 i)) = 0 ∧
        (selCol (xExt (ray4 i)) b h0.castSucc = true → (∑ r : Fin 4, ray4 j r * (Q.L r ⬝ᵥ ray4 i)) = 0) ∧
        (selCol (xExt (ray4 i)) b h0.succ = true → (∑ r : Fin 4, ray4 j r * (Q.M r ⬝ᵥ ray4 i)) = 0) := by
      rw [mem_leftKer_iff]; constructor
      · intro h
        refine ⟨?_, ?_, ?_, fun hs => ?_, fun hs => ?_⟩
        · simpa [augMat] using h 1
        · simpa [augMat] using h 2
        · simpa [augMat] using h 3
        · simpa [augMat, Q, augParams4OfForms, hs] using h 4
        · simpa [augMat, Q, augParams4OfForms, hs] using h 5
      · rintro ⟨h1, h2, h3, h4, h5⟩ t
        fin_cases t
        · exact Finset.sum_eq_zero fun r _ => by simp [augMat, Q.hN r 0 (Nat.zero_le _)]
        · simpa [augMat] using h1
        · simpa [augMat] using h2
        · simpa [augMat] using h3
        · have hQ0 : Q.h0 = h0 := rfl
          cases hs : selCol (xExt (ray4 i)) b h0.castSucc
          · simp [augMat, hQ0, hs]
          · simpa [augMat, hQ0, hs] using h4 hs
        · have hQ0 : Q.h0 = h0 := rfl
          cases hs : selCol (xExt (ray4 i)) b h0.succ
          · simp [augMat, hQ0, hs]
          · simpa [augMat, hQ0, hs] using h5 hs
    rw [hmem]
    by_cases c1 : (∑ r : Fin 4, ray4 j r * (Q.N r 1 ⬝ᵥ ray4 i)) = 0 <;>
    by_cases c2 : (∑ r : Fin 4, ray4 j r * (Q.N r 2 ⬝ᵥ ray4 i)) = 0 <;>
    by_cases c3 : (∑ r : Fin 4, ray4 j r * (Q.N r 3 ⬝ᵥ ray4 i)) = 0 <;>
    by_cases c4 : (∑ r : Fin 4, ray4 j r * (Q.L r ⬝ᵥ ray4 i)) = 0 <;>
    by_cases c5 : (∑ r : Fin 4, ray4 j r * (Q.M r ⬝ᵥ ray4 i)) = 0 <;>
    cases s1 : selCol (xExt (ray4 i)) b h0.castSucc <;>
    cases s2 : selCol (xExt (ray4 i)) b h0.succ <;>
    simp [c1, c2, c3, c4, c5]
  have hpow_b : ∀ (b : Bool),
      Bank.powers ctx.all (pack 320 40 (fun j => pack 8 40 (fun i => if ray4 j ∈ leftKer (augMat Q b (ray4 i)) then 0 else 1))) =
      pack 40 40 (fun i => Nat.card (leftKer (augMat Q b (ray4 i))) ^ 2) := fun b => by
    have hsum_c : ∀ i : Fin 40,
        (∑ j : Fin 40, (1 - if ray4 j ∈ leftKer (augMat Q b (ray4 i)) then 0 else 1)) =
        (Finset.univ.filter fun j : Fin 40 => ray4 j ∈ leftKer (augMat Q b (ray4 i))).card := fun i => by
      rw [Finset.card_filter]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl
    rw [step5_powers z4 z5 _ (fun j i => by split_ifs <;> omega) (fun i => by rw [hsum_c i]; exact (card_leftKer_eq_one_add_two_rays _).2)]
    refine pack_congr fun i => ?_
    rw [hsum_c i, (card_leftKer_eq_one_add_two_rays _).1]
  unfold Bank.evalFromF; dsimp only
  have hst := selTab_eq_pack h0
  rw [nat_mul_eq h0.val 320, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, hf0, hf1, hf2, hf3, hf4,
    hfail_comb false, hfail_comb true, hpow_b false, hpow_b true]
  have hmw := mkWeights_field_eq h0 hz4 hz5
  change Bank.field (Nat.add (Nat.mul (Bank.field (Bank.mkWeights z4 z5).1 (h0.val * 1600) Bank.mask1600) _)
    (Nat.mul (Bank.field (Bank.mkWeights z4 z5).2 (h0.val * 1600) Bank.mask1600) _)) 1560 Bank.laneMask = _
  rw [hmw.1, hmw.2, nat_add_eq, nat_mul_eq, nat_mul_eq]
  have hP6561 : ∀ i : Fin 40, Pmul Q (ray4 i) ≤ 6561 := fun i => by
    rw [Pmul_eq_pow9]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 4 _)
  have hQ6561 : ∀ i : Fin 40, Qmul Q (ray4 i) ≤ 6561 := fun i => by
    rw [Qmul_eq_pow9]; exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le 4 _)
  have hBM : (∑ i : Fin 40, ((wRay z4 z5 i - mRay h0 z4 z5 i) + mRay h0 z4 z5 i)) * 6561 < 2 ^ 40 := by
    rw [Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (mRay_le_wRay h0 hz4 hz5 i), sum_wRay]
    have := W0_le_of_le13 hz4 hz5; omega
  exact step6_convolve (fun i => wRay z4 z5 i - mRay h0 z4 z5 i) (fun i => mRay h0 z4 z5 i)
    (fun i => Pmul Q (ray4 i)) (fun i => Qmul Q (ray4 i)) hP6561 hQ6561 hBM

-- Bounds on Bank.Shape form decoders (step80, step40, step13, step26, stepM0, stepM)

private theorem checkTableLt81_elem {tbl n : ℕ} (h : Bank.checkTableLt81 tbl n = true) {i : ℕ} (hi : i < n) :
    Bank.field tbl (7 * i) 127 < 81 := by
  have hi' := natRec_all_true (fun i => Nat.ble (Bank.field tbl (Nat.mul 7 i) 127) 80) n h i hi
  have hle : Bank.field tbl (7 * i) 127 ≤ 80 := Nat.ble_eq.mp hi'
  omega

theorem step80_lt81 (n : ℕ) : (Bank.step80 n).1 < 81 := by
  unfold Bank.step80; cases Nat.beq (Nat.land n 1) 0 <;> simp only [Bool.cond_true, Bool.cond_false]
  · change 1 + (Nat.shiftRight n 1) % 80 < 81
    have := Nat.mod_lt (Nat.shiftRight n 1) (by norm_num : 0 < 80); omega
  · norm_num

theorem step40_lt81 (n : ℕ) : (Bank.step40 n).1 < 81 := by
  unfold Bank.step40; cases Nat.beq (Nat.land n 1) 0 <;> simp only [Bool.cond_true, Bool.cond_false]
  · exact checkTableLt81_elem Bank.tbl40_lt81 (Nat.mod_lt _ (by norm_num : 0 < 40))
  · norm_num

theorem step13_lt81 {s : ℕ} (hs : s < 4) (n : ℕ) : (Bank.step13 s n).1 < 81 := by
  unfold Bank.step13; cases Nat.beq (Nat.land n 1) 0 <;> simp only [Bool.cond_true, Bool.cond_false]
  · have hm := Nat.mod_lt (Nat.shiftRight n 1) (by norm_num : 0 < 13)
    exact checkTableLt81_elem Bank.tbl13_lt81 (by omega : 13 * s + (Nat.shiftRight n 1) % 13 < 52)
  · norm_num

theorem step26_lt81 {s : ℕ} (hs : s < 4) (n : ℕ) : (Bank.step26 s n).1 < 81 := by
  unfold Bank.step26; cases Nat.beq (Nat.land n 1) 0 <;> simp only [Bool.cond_true, Bool.cond_false]
  · have hm := Nat.mod_lt (Nat.shiftRight n 1) (by norm_num : 0 < 26)
    exact checkTableLt81_elem Bank.tbl26_lt81 (by omega : 26 * s + (Nat.shiftRight n 1) % 26 < 104)
  · norm_num

theorem stepM0_lt81 {h0 : ℕ} (hh : h0 < 4) (n : ℕ) : (Bank.stepM0 h0 n).1 < 81 := by
  unfold Bank.stepM0; by_cases h3 : h0 = 3
  · rw [h3]; exact step40_lt81 n
  · rw [nat_beq_eq, beq_eq_false_iff_ne.mpr h3, Bool.cond_false, nat_add_eq]; exact step13_lt81 (by omega) n

theorem stepM_lt81 {h0 : ℕ} (hh : h0 < 4) (n : ℕ) : (Bank.stepM h0 n).1 < 81 := by
  unfold Bank.stepM; by_cases h3 : h0 = 3
  · rw [h3]; exact step80_lt81 n
  · rw [nat_beq_eq, beq_eq_false_iff_ne.mpr h3, Bool.cond_false, nat_add_eq]; exact step26_lt81 (by omega) n

private theorem fail_zero (z4 z5 : ℕ) : Bank.failures (Bank.mkKernelCtx z4 z5).all 0 = 0 := by
  unfold Bank.failures; simp

private theorem eval_div_extract {r4 d div : ℕ}
    (h1 : 1 ≤ (bif Nat.beq (Nat.mod r4 div) 0 then Nat.div r4 div else 0))
    (heq : d = (bif Nat.beq (Nat.mod r4 div) 0 then Nat.div r4 div else 0)) :
    r4 = div * d := by
  by_cases hm : r4 % div = 0
  · rw [nat_mod_eq, nat_beq_eq, hm, beq_self_eq_true, Bool.cond_true, nat_div_eq] at heq
    rw [heq]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)).symm
  · rw [nat_mod_eq, nat_beq_eq, beq_eq_false_iff_ne.mpr hm, Bool.cond_false] at h1; omega

private theorem augParams_eq_pad4_k1 (h0 : Fin 4) (a0 a1 : ℕ) :
    let Q : AugParams 1 := ⟨h0, fun _ _ => 0, fun _ _ _ => rfl, ![vec4 a0], ![vec4 a1]⟩
    pad4 (by omega) Q = augParams4OfForms h0 ![0, 0, 0, 0, 0, 0, a0, 0, 0, 0, a1, 0, 0, 0] := by
  dsimp only; cases h0 with | mk hv hlt =>
  simp only [pad4, augParams4OfForms, AugParams.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · ext r s j; fin_cases r <;> fin_cases s <;> fin_cases j <;> simp [vec4]
  · ext r j; fin_cases r <;> fin_cases j <;> simp [vec4]
  · ext r j; fin_cases r <;> fin_cases j <;> simp [vec4]

private theorem augParams_eq_pad4_k2 (h0 : Fin 4) (a0 a1 a2 a3 a4 : ℕ) :
    let Q : AugParams 2 := ⟨h0, fun r s => if r.val = 0 ∧ s.val = 1 then vec4 a0 else 0,
      fun r s h => by fin_cases r <;> fin_cases s <;> simp at h ⊢,
      ![vec4 a1, vec4 a2], ![vec4 a3, vec4 a4]⟩
    pad4 (by omega) Q = augParams4OfForms h0 ![a0, 0, 0, 0, 0, 0, a1, a2, 0, 0, a3, a4, 0, 0] := by
  dsimp only; cases h0 with | mk hv hlt =>
  simp only [pad4, augParams4OfForms, AugParams.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · ext r s j; fin_cases r <;> fin_cases s <;> fin_cases j <;> simp [vec4]
  · ext r j; fin_cases r <;> fin_cases j <;> simp [vec4]
  · ext r j; fin_cases r <;> fin_cases j <;> simp [vec4]

private theorem augParams_eq_pad4_k3 (h0 : Fin 4) (a0 a1 a2 a3 a4 a5 a6 a7 a8 : ℕ) :
    let Q : AugParams 3 := ⟨h0,
      fun r s => match r.val, s.val with | 0, 1 => vec4 a0 | 0, 2 => vec4 a1 | 1, 2 => vec4 a2 | _, _ => 0,
      fun r s h => by fin_cases r <;> fin_cases s <;> simp at h ⊢,
      ![vec4 a3, vec4 a4, vec4 a5], ![vec4 a6, vec4 a7, vec4 a8]⟩
    pad4 (by omega) Q = augParams4OfForms h0 ![a0, a1, 0, a2, 0, 0, a3, a4, a5, 0, a6, a7, a8, 0] := by
  dsimp only; cases h0 with | mk hv hlt =>
  simp only [pad4, augParams4OfForms, AugParams.mk.injEq, true_and]
  refine ⟨?_, ?_, ?_⟩
  · ext r s j; fin_cases r <;> fin_cases s <;> fin_cases j <;> simp [vec4]
  · ext r j; fin_cases r <;> fin_cases j <;> simp [vec4]
  · ext r j; fin_cases r <;> fin_cases j <;> simp [vec4]

private theorem vec14_lt {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 n : ℕ}
    (h0 : a0 < n) (h1 : a1 < n) (h2 : a2 < n) (h3 : a3 < n) (h4 : a4 < n) (h5 : a5 < n) (h6 : a6 < n)
    (h7 : a7 < n) (h8 : a8 < n) (h9 : a9 < n) (h10 : a10 < n) (h11 : a11 < n) (h12 : a12 < n) (h13 : a13 < n) :
    ∀ t : Fin 14, (![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13] : Fin 14 → ℕ) t < n := by
  intro t; fin_cases t <;> assumption

private theorem vec14_eval (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 : ℕ) :
    let v : Fin 14 → ℕ := ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]
    v 0 = a0 ∧ v 1 = a1 ∧ v 2 = a2 ∧ v 3 = a3 ∧ v 4 = a4 ∧ v 5 = a5 ∧ v 6 = a6 ∧
    v 7 = a7 ∧ v 8 = a8 ∧ v 9 = a9 ∧ v 10 = a10 ∧ v 11 = a11 ∧ v 12 = a12 ∧ v 13 = a13 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem exists_augParams_of_readMark (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) (data : ℕ)
    (hpos : 1 ≤ (Bank.readMark k (Bank.mkKernelCtx z4 z5) data).1) :
    ∃ Q : AugParams k, Rsum Q z4 z5 = 24 * (Bank.readMark k (Bank.mkKernelCtx z4 z5) data).1 := by
  have hh0 : Nat.land data 3 < 4 := Nat.and_lt_two_pow data (by norm_num : 3 < 2 ^ 2)
  let h0 : Fin 4 := ⟨Nat.land data 3, hh0⟩
  have h0lt : (0 : ℕ) < 81 := by norm_num
  have hkcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hkcases with rfl | rfl | rfl | rfl
  · have hrm : Bank.readMark 1 (Bank.mkKernelCtx z4 z5) data = Bank.readMark1 (Bank.mkKernelCtx z4 z5) data := rfl
    rw [hrm] at hpos ⊢
    unfold Bank.readMark1 at hpos ⊢; dsimp only at hpos ⊢
    set ctx := Bank.mkKernelCtx z4 z5
    set s0 := Bank.step13 h0.val (Nat.shiftRight data 2)
    set s1 := Bank.stepM0 h0.val s0.2
    set r4 := Bank.evalFromF ctx (Nat.land data 3) 0 0 0
      (Bank.failures ctx.all (Nat.mul ctx.u0 (Bank.rowOf s0.1)))
      (Bank.failures ctx.all (Nat.mul ctx.u0 (Bank.rowOf s1.1)))
    set d := bif Nat.beq (Nat.mod r4 17496) 0 then Nat.div r4 17496 else 0
    let Q : AugParams 1 := ⟨h0, fun _ _ => 0, fun _ _ _ => rfl, ![vec4 s0.1], ![vec4 s1.1]⟩
    refine ⟨Q, ?_⟩
    have hdiv : r4 = 17496 * d := eval_div_extract hpos rfl
    have hs : ∀ t : Fin 14, (![0, 0, 0, 0, 0, 0, s0.1, 0, 0, 0, s1.1, 0, 0, 0] : Fin 14 → ℕ) t < 81 :=
      vec14_lt h0lt h0lt h0lt h0lt h0lt h0lt (step13_lt81 hh0 (Nat.shiftRight data 2)) h0lt h0lt h0lt (stepM0_lt81 hh0 s0.2) h0lt h0lt h0lt
    rcases vec14_eval 0 0 0 0 0 0 s0.1 0 0 0 s1.1 0 0 0 with
      ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
    have hev := evalFromF_eq_Rsum4 h0 ![0, 0, 0, 0, 0, 0, s0.1, 0, 0, 0, s1.1, 0, 0, 0] hs hz4 hz5
    dsimp only at hev
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, show Bank.rowOf 0 = 0 from rfl] at hev
    simp only [mul_zero, add_zero, fail_zero z4 z5] at hev
    rw [← augParams_eq_pad4_k1 h0 s0.1 s1.1, Rsum_pad4 (by omega) Q z4 z5] at hev
    have hr4 : r4 = 729 * Rsum Q z4 z5 := by
      dsimp only [r4]; simp only [nat_mul_eq]
      change Bank.evalFromF ctx h0.val 0 0 0 _ _ = _; exact hev
    rw [hr4] at hdiv; omega
  · have hrm : Bank.readMark 2 (Bank.mkKernelCtx z4 z5) data = Bank.readMark2 (Bank.mkKernelCtx z4 z5) data := rfl
    rw [hrm] at hpos ⊢
    unfold Bank.readMark2 at hpos ⊢; dsimp only at hpos ⊢
    set ctx := Bank.mkKernelCtx z4 z5
    set s0 := Bank.step40 (Nat.shiftRight data 2)
    set s1 := Bank.step13 h0.val s0.2; set s2 := Bank.step13 h0.val s1.2
    set s3 := Bank.stepM0 h0.val s2.2; set s4 := Bank.stepM h0.val s3.2
    set r4 := Bank.evalFromF ctx (Nat.land data 3)
      (Bank.failures ctx.all (Nat.mul ctx.u0 (Bank.rowOf s0.1))) 0 0
      (Bank.failures ctx.all (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s1.1)) (Nat.mul ctx.u1 (Bank.rowOf s2.1))))
      (Bank.failures ctx.all (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s3.1)) (Nat.mul ctx.u1 (Bank.rowOf s4.1))))
    set d := bif Nat.beq (Nat.mod r4 1944) 0 then Nat.div r4 1944 else 0
    let Q : AugParams 2 := ⟨h0, fun r s => if r.val = 0 ∧ s.val = 1 then vec4 s0.1 else 0,
      fun r s h => by fin_cases r <;> fin_cases s <;> simp at h ⊢, ![vec4 s1.1, vec4 s2.1], ![vec4 s3.1, vec4 s4.1]⟩
    refine ⟨Q, ?_⟩
    have hdiv : r4 = 1944 * d := eval_div_extract hpos rfl
    have hs : ∀ t : Fin 14, (![s0.1, 0, 0, 0, 0, 0, s1.1, s2.1, 0, 0, s3.1, s4.1, 0, 0] : Fin 14 → ℕ) t < 81 :=
      vec14_lt (step40_lt81 (Nat.shiftRight data 2)) h0lt h0lt h0lt h0lt h0lt (step13_lt81 hh0 s0.2) (step13_lt81 hh0 s1.2)
        h0lt h0lt (stepM0_lt81 hh0 s2.2) (stepM_lt81 hh0 s3.2) h0lt h0lt
    rcases vec14_eval s0.1 0 0 0 0 0 s1.1 s2.1 0 0 s3.1 s4.1 0 0 with
      ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
    have hev := evalFromF_eq_Rsum4 h0 ![s0.1, 0, 0, 0, 0, 0, s1.1, s2.1, 0, 0, s3.1, s4.1, 0, 0] hs hz4 hz5
    dsimp only at hev
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, show Bank.rowOf 0 = 0 from rfl] at hev
    simp only [mul_zero, add_zero, fail_zero z4 z5] at hev
    rw [← augParams_eq_pad4_k2 h0 s0.1 s1.1 s2.1 s3.1 s4.1, Rsum_pad4 (by omega) Q z4 z5] at hev
    have hr4 : r4 = 81 * Rsum Q z4 z5 := by
      dsimp only [r4]; simp only [nat_add_eq, nat_mul_eq]
      change Bank.evalFromF ctx h0.val _ 0 0 _ _ = _; exact hev
    rw [hr4] at hdiv; omega
  · have hrm : Bank.readMark 3 (Bank.mkKernelCtx z4 z5) data = Bank.readMark3 (Bank.mkKernelCtx z4 z5) data := rfl
    rw [hrm] at hpos ⊢
    unfold Bank.readMark3 at hpos ⊢; dsimp only at hpos ⊢
    set ctx := Bank.mkKernelCtx z4 z5
    set s0 := Bank.step40 (Nat.shiftRight data 2); set s1 := Bank.step80 s0.2; set s2 := Bank.step40 s1.2
    set s3 := Bank.step13 h0.val s2.2; set s4 := Bank.step13 h0.val s3.2; set s5 := Bank.step13 h0.val s4.2
    set s6 := Bank.stepM0 h0.val s5.2; set s7 := Bank.stepM h0.val s6.2; set s8 := Bank.stepM h0.val s7.2
    set r4 := Bank.evalFromF ctx (Nat.land data 3)
      (Bank.failures ctx.all (Nat.mul ctx.u0 (Bank.rowOf s0.1)))
      (Bank.failures ctx.all (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s1.1)) (Nat.mul ctx.u1 (Bank.rowOf s2.1)))) 0
      (Bank.failures ctx.all (Nat.add (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s3.1)) (Nat.mul ctx.u1 (Bank.rowOf s4.1))) (Nat.mul ctx.u2 (Bank.rowOf s5.1))))
      (Bank.failures ctx.all (Nat.add (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s6.1)) (Nat.mul ctx.u1 (Bank.rowOf s7.1))) (Nat.mul ctx.u2 (Bank.rowOf s8.1))))
    set d := bif Nat.beq (Nat.mod r4 216) 0 then Nat.div r4 216 else 0
    let Q : AugParams 3 := ⟨h0,
      fun r s => match r.val, s.val with | 0, 1 => vec4 s0.1 | 0, 2 => vec4 s1.1 | 1, 2 => vec4 s2.1 | _, _ => 0,
      fun r s h => by fin_cases r <;> fin_cases s <;> simp at h ⊢,
      ![vec4 s3.1, vec4 s4.1, vec4 s5.1], ![vec4 s6.1, vec4 s7.1, vec4 s8.1]⟩
    refine ⟨Q, ?_⟩
    have hdiv : r4 = 216 * d := eval_div_extract hpos rfl
    have hs : ∀ t : Fin 14, (![s0.1, s1.1, 0, s2.1, 0, 0, s3.1, s4.1, s5.1, 0, s6.1, s7.1, s8.1, 0] : Fin 14 → ℕ) t < 81 :=
      vec14_lt (step40_lt81 (Nat.shiftRight data 2)) (step80_lt81 s0.2) h0lt (step40_lt81 s1.2) h0lt h0lt
        (step13_lt81 hh0 s2.2) (step13_lt81 hh0 s3.2) (step13_lt81 hh0 s4.2) h0lt
        (stepM0_lt81 hh0 s5.2) (stepM_lt81 hh0 s6.2) (stepM_lt81 hh0 s7.2) h0lt
    rcases vec14_eval s0.1 s1.1 0 s2.1 0 0 s3.1 s4.1 s5.1 0 s6.1 s7.1 s8.1 0 with
      ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
    have hev := evalFromF_eq_Rsum4 h0 ![s0.1, s1.1, 0, s2.1, 0, 0, s3.1, s4.1, s5.1, 0, s6.1, s7.1, s8.1, 0] hs hz4 hz5
    dsimp only at hev
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, show Bank.rowOf 0 = 0 from rfl] at hev
    simp only [mul_zero, add_zero, fail_zero z4 z5] at hev
    rw [← augParams_eq_pad4_k3 h0 s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 s8.1, Rsum_pad4 (by omega) Q z4 z5] at hev
    have hr4 : r4 = 9 * Rsum Q z4 z5 := by
      dsimp only [r4]; simp only [nat_add_eq, nat_mul_eq]
      change Bank.evalFromF ctx h0.val _ _ 0 _ _ = _; exact hev
    rw [hr4] at hdiv; omega
  · have hrm : Bank.readMark 4 (Bank.mkKernelCtx z4 z5) data = Bank.readMark4 (Bank.mkKernelCtx z4 z5) data := rfl
    rw [hrm] at hpos ⊢
    unfold Bank.readMark4 at hpos ⊢; dsimp only at hpos ⊢
    set ctx := Bank.mkKernelCtx z4 z5
    set s0 := Bank.step40 (Nat.shiftRight data 2); set s1 := Bank.step80 s0.2; set s2 := Bank.step80 s1.2
    set s3 := Bank.step40 s2.2; set s4 := Bank.step80 s3.2; set s5 := Bank.step40 s4.2
    set s6 := Bank.step13 h0.val s5.2; set s7 := Bank.step13 h0.val s6.2; set s8 := Bank.step13 h0.val s7.2; set s9 := Bank.step13 h0.val s8.2
    set s10 := Bank.stepM0 h0.val s9.2; set s11 := Bank.stepM h0.val s10.2; set s12 := Bank.stepM h0.val s11.2; set s13 := Bank.stepM h0.val s12.2
    set r4 := Bank.evalFromF ctx (Nat.land data 3)
      (Bank.failures ctx.all (Nat.mul ctx.u0 (Bank.rowOf s0.1)))
      (Bank.failures ctx.all (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s1.1)) (Nat.mul ctx.u1 (Bank.rowOf s3.1))))
      (Bank.failures ctx.all (Nat.add (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s2.1)) (Nat.mul ctx.u1 (Bank.rowOf s4.1))) (Nat.mul ctx.u2 (Bank.rowOf s5.1))))
      (Bank.failures ctx.all (Nat.add (Nat.add (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s6.1)) (Nat.mul ctx.u1 (Bank.rowOf s7.1))) (Nat.mul ctx.u2 (Bank.rowOf s8.1))) (Nat.mul ctx.u3 (Bank.rowOf s9.1))))
      (Bank.failures ctx.all (Nat.add (Nat.add (Nat.add (Nat.mul ctx.u0 (Bank.rowOf s10.1)) (Nat.mul ctx.u1 (Bank.rowOf s11.1))) (Nat.mul ctx.u2 (Bank.rowOf s12.1))) (Nat.mul ctx.u3 (Bank.rowOf s13.1))))
    set d := bif Nat.beq (Nat.mod r4 24) 0 then Nat.div r4 24 else 0
    let forms : Fin 14 → ℕ := ![s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, s8.1, s9.1, s10.1, s11.1, s12.1, s13.1]
    refine ⟨augParams4OfForms h0 forms, ?_⟩
    have hdiv : r4 = 24 * d := eval_div_extract hpos rfl
    have hs : ∀ t : Fin 14, forms t < 81 :=
      vec14_lt (step40_lt81 (Nat.shiftRight data 2)) (step80_lt81 s0.2) (step80_lt81 s1.2)
        (step40_lt81 s2.2) (step80_lt81 s3.2) (step40_lt81 s4.2)
        (step13_lt81 hh0 s5.2) (step13_lt81 hh0 s6.2) (step13_lt81 hh0 s7.2) (step13_lt81 hh0 s8.2)
        (stepM0_lt81 hh0 s9.2) (stepM_lt81 hh0 s10.2) (stepM_lt81 hh0 s11.2) (stepM_lt81 hh0 s12.2)
    rcases vec14_eval s0.1 s1.1 s2.1 s3.1 s4.1 s5.1 s6.1 s7.1 s8.1 s9.1 s10.1 s11.1 s12.1 s13.1 with
      ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13⟩
    have hev := evalFromF_eq_Rsum4 h0 forms hs hz4 hz5
    dsimp only [forms] at hev
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13] at hev
    have hr4 : r4 = Rsum (augParams4OfForms h0 forms) z4 z5 := by
      dsimp only [r4]; simp only [nat_add_eq, nat_mul_eq]
      change Bank.evalFromF ctx h0.val _ _ _ _ _ = _; exact hev
    rw [hr4] at hdiv; exact hdiv

theorem hasCount_of_readMark (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4)
    (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (data : ℕ)
    {A0 J0 dPos : ℕ}
    (hA0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0 = A0)
    (hJ0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 1 + 18 * J0 = A0)
    (hread : (Bank.readMark k (Bank.mkKernelCtx (zCount (P.d 3)) (zCount (P.d 4))) data).1 = dPos)
    (hdpos : 1 ≤ dPos)
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {Ahat t : ℕ}
    (hAhat : Ahat + 2 * W0 (zCount (P.d 3)) (zCount (P.d 4)) =
      A0 + (9 ^ k - 1) * 59049 * (755 + 16 * kappa P) + 48 * dPos)
    (ht : t + 48 * f * (J0 + (9 ^ k - 1) * 59049 * u0 P) = m * Ahat) :
    HasCount t := by
  obtain ⟨Q, hQ⟩ := exists_augParams_of_readMark k hk1 hk4 (zCount_le_13 (P.d 3)) (zCount_le_13 (P.d 4)) data (hread ▸ hdpos)
  rw [hread] at hQ
  exact hasCount_aug5_dPos P hV hz1 hz2 Q hA0 hJ0 hQ m f hm hf hlt hq hAhat ht

theorem exists_augParams_of_bitParallel {k : ℕ} (hk : k ≤ 4) (Q : AugParams k)
    (s : Fin 14 → ℕ) (hs : ∀ t, s t < 81) (hpad : pad4 hk Q = augParams4OfForms Q.h0 s)
    {z4 z5 : ℕ} (hz4 : z4 ≤ 13) (hz5 : z5 ≤ 13) (D : ℤ)
    (heval :
      let ctx := Bank.mkKernelCtx z4 z5
      let f0 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 0))
      let f1 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 1) + ctx.u1 * Bank.rowOf (s 3))
      let f2 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 2) + ctx.u1 * Bank.rowOf (s 4) + ctx.u2 * Bank.rowOf (s 5))
      let f3 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 6) + ctx.u1 * Bank.rowOf (s 7) + ctx.u2 * Bank.rowOf (s 8) + ctx.u3 * Bank.rowOf (s 9))
      let f4 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 10) + ctx.u1 * Bank.rowOf (s 11) + ctx.u2 * Bank.rowOf (s 12) + ctx.u3 * Bank.rowOf (s 13))
      (Bank.evalFromF ctx Q.h0.val f0 f1 f2 f3 f4 : ℤ) = (9 ^ (4 - k) : ℤ) * (24 * D + 9 * (W0 z4 z5 : ℤ))) :
    24 * D + 9 * (W0 z4 z5 : ℤ) = (Rsum Q z4 z5 : ℤ) := by
  have hev := evalFromF_eq_Rsum4 Q.h0 s hs hz4 hz5
  dsimp only at hev heval
  rw [← hpad, Rsum_pad4 hk Q z4 z5] at hev
  rw [hev] at heval; push_cast at heval
  have hpos : (0 : ℤ) < 9 ^ (4 - k) := by positivity
  linarith [mul_left_cancel₀ (ne_of_gt hpos) heval.symm]

theorem hasCount_of_bitParallel (P : Params5) (hV : Valid5 P)
    (hz1 : zCount (P.d 1) = 4) (hz2 : zCount (P.d 2) = 4)
    {k : ℕ} (hk : k ≤ 4) (Q : AugParams k) (s : Fin 14 → ℕ) (hs : ∀ t, s t < 81)
    (hpad : pad4 hk Q = augParams4OfForms Q.h0 s)
    {A0 J0 : ℕ} (D : ℤ)
    (hA0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 0 = A0)
    (hJ0 : Orthog.mass (B5Aug P augZero) (h5Aug P 0) 1 + 18 * J0 = A0)
    (heval :
      let ctx := Bank.mkKernelCtx (zCount (P.d 3)) (zCount (P.d 4))
      let f0 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 0))
      let f1 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 1) + ctx.u1 * Bank.rowOf (s 3))
      let f2 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 2) + ctx.u1 * Bank.rowOf (s 4) + ctx.u2 * Bank.rowOf (s 5))
      let f3 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 6) + ctx.u1 * Bank.rowOf (s 7) + ctx.u2 * Bank.rowOf (s 8) + ctx.u3 * Bank.rowOf (s 9))
      let f4 := Bank.failures ctx.all (ctx.u0 * Bank.rowOf (s 10) + ctx.u1 * Bank.rowOf (s 11) + ctx.u2 * Bank.rowOf (s 12) + ctx.u3 * Bank.rowOf (s 13))
      (Bank.evalFromF ctx Q.h0.val f0 f1 f2 f3 f4 : ℤ) =
        (9 ^ (4 - k) : ℤ) * (24 * D + 9 * (W0 (zCount (P.d 3)) (zCount (P.d 4)) : ℤ)))
    (m f : ℕ) (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    {Ahat t : ℕ}
    (hAhat : (Ahat : ℤ) = (A0 : ℤ) + ((9 ^ k - 1) * 59049 * (755 + 16 * kappa P) : ℕ) +
      16 * (W0 (zCount (P.d 3)) (zCount (P.d 4)) : ℤ) + 48 * D)
    (ht : t + 48 * f * (J0 + (9 ^ k - 1) * 59049 * u0 P) = m * Ahat) :
    HasCount t :=
  hasCount_aug5 P hV hz1 hz2 Q D hA0 hJ0
    (exists_augParams_of_bitParallel hk Q s hs hpad (zCount_le_13 (P.d 3)) (zCount_le_13 (P.d 4)) D heval)
    m f hm hf hlt hq hAhat ht

end OddSpectrum.Block5DAug
