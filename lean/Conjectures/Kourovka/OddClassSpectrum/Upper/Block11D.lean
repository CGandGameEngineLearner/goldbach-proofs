import Conjectures.Kourovka.OddClassSpectrum.Upper.Block11DSum

namespace OddSpectrum.Upper.Block11D

open OddSpectrum.Upper
open Matrix

section Eq6AndModes
open scoped Classical

-- Section 5.1: Character formula eq. (6) over F_3

def alphaZ (t : K) : ℤ := if t = 0 then 2 else -1

theorem alphaZ_indicator (t : K) : (if t = 0 then (3 : ℤ) else 0) = 1 + alphaZ t := by
  fin_cases t <;> decide

theorem sum_nzk_alphaZ (t a : K) :
    (∑ s : NZK, alphaZ (t + a * s.1)) = alphaZ t * alphaZ a := by
  fin_cases t <;> fin_cases a <;> decide +kernel

theorem sum_alphaZ_linear {m : ℕ} (g : K) (c : Fin m → K) :
    (∑ t : Fin m → NZK, alphaZ (g + ∑ i : Fin m, c i * (t i).1)) =
      alphaZ g * ∏ i : Fin m, alphaZ (c i) := by
  induction m generalizing g with
  | zero =>
    simp [Finset.univ_unique]
  | succ k ih =>
    let e : (Fin (k + 1) → NZK) ≃ NZK × (Fin k → NZK) :=
      { toFun := fun t => (t 0, fun i => t i.succ)
        invFun := fun p => Fin.cases p.1 p.2
        left_inv := fun t => by ext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit (s : NZK) (r : Fin k → NZK) :
        g + ∑ i : Fin (k + 1), c i * (e.symm (s, r) i).1 =
          (g + c 0 * s.1) + ∑ i : Fin k, c i.succ * (r i).1 := by
      rw [Fin.sum_univ_succ, add_assoc]; rfl
    simp_rw [hsplit, ih]
    rw [← Finset.sum_mul, sum_nzk_alphaZ, Fin.prod_univ_succ, mul_assoc]

theorem three_mul_card_linear_zero {m : ℕ} (g : K) (c : Fin m → K) :
    3 * ((Finset.univ.filter (fun t : Fin m → NZK => g + ∑ i : Fin m, c i * (t i).1 = 0)).card : ℤ) =
      (2 : ℤ) ^ m + alphaZ g * ∏ i : Fin m, alphaZ (c i) := by
  have h1 : (∑ t : Fin m → NZK, if g + ∑ i : Fin m, c i * (t i).1 = 0 then (3 : ℤ) else 0) =
      3 * ((Finset.univ.filter (fun t : Fin m → NZK => g + ∑ i : Fin m, c i * (t i).1 = 0)).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  rw [← h1]
  simp_rw [alphaZ_indicator, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, sum_alphaZ_linear]
  have hcard : Fintype.card (Fin m → NZK) = 2 ^ m := by
    rw [Fintype.card_fun, card_nzk, Fintype.card_fin]
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat]

theorem eq6_noDrop_card {n : ℕ} (wDir : Fin n → Fin 8) (coeff : Fin n → Fin 9 → K)
    (lamMat : Fin 3 → Fin 11 → K) (k : Fin 12) (j : Fin n) :
    let e : Fin 8 := ordZeroCol k
    let e11 : Fin 11 := ⟨e.val, by omega⟩
    let e9 : Fin 9 := ⟨e.val, by omega⟩
    3 * ((Finset.univ.filter (fun x : Fin n → K =>
      isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0)).card : ℤ) =
    (2 : ℤ) ^ (n - j.val) +
      alphaZ (lamVec lamMat (ordRay k) e11) * alphaZ (coeff j e9) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => j < i), alphaZ (coeff i e9 - 1) := by
  intro e e11 e9
  have hd_nz : ∀ i : Fin n, dirAt wDir i e11 ≠ 0 := fun i =>
    dir_ne_zero ⟨(wDir i).val, by omega⟩ e9
  let c : Fin (n - j.val) → K := fun r =>
    if r.val = 0 then coeff j e9 else coeff ⟨j.val + r.val, by omega⟩ e9 - 1
  let eBij : {x : Fin n → K // isNoDropNZ x j} ≃ (Fin (n - j.val) → NZK) :=
    { toFun := fun x r =>
        ⟨dirAt wDir ⟨j.val + r.val, by omega⟩ e11 * x.1 ⟨j.val + r.val, by omega⟩,
         mul_ne_zero (hd_nz _) (x.2.2 _ (by show j.val ≤ j.val + r.val; omega))⟩
      invFun := fun t =>
        ⟨fun i => if h : j.val ≤ i.val then dirAt wDir i e11 * (t ⟨i.val - j.val, by omega⟩).1 else 0,
         fun i hi => by
           dsimp only
           have hge : ¬j.val ≤ i.val := by show ¬j.val ≤ i.val; have : i.val < j.val := hi; omega
           rw [dite_eq_right hge],
         fun i hi => by
           dsimp only
           have hle : j.val ≤ i.val := hi
           rw [dite_eq_left hle]
           exact mul_ne_zero (hd_nz i) (t ⟨i.val - j.val, by omega⟩).2⟩
      left_inv := fun x => by
        apply Subtype.ext; ext i; dsimp only
        by_cases h : j.val ≤ i.val
        · rw [dite_eq_left h]
          have hfin : (⟨j.val + (i.val - j.val), by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rw [hfin, ← mul_assoc, K_sq_one_of_ne_zero (hd_nz i), one_mul]
        · rw [dite_eq_right h]; exact (x.2.1 i (by show i.val < j.val; omega)).symm
      right_inv := fun t => by
        ext r
        have h : j.val ≤ j.val + r.val := by omega
        change dirAt wDir ⟨j.val + r.val, _⟩ e11 *
          (if h' : j.val ≤ j.val + r.val then dirAt wDir ⟨j.val + r.val, _⟩ e11 *
            (t ⟨j.val + r.val - j.val, _⟩).1 else 0) = (t r).1
        rw [dite_eq_left h, ← mul_assoc, K_sq_one_of_ne_zero (hd_nz _), one_mul]
        exact congrArg (fun u => (t u).1) (Fin.ext (by show j.val + r.val - j.val = r.val; omega)) }
  have hval (x : {x : Fin n → K // isNoDropNZ x j}) :
      rEffNoDrop wDir coeff lamMat x.1 (ordRay k) j e11 =
        lamVec lamMat (ordRay k) e11 + ∑ r : Fin (n - j.val), c r * (eBij x r).1 := by
    rw [rEffNoDrop_at_col wDir coeff lamMat x.2 (ordRay k) e, add_assoc]
    congr 1
    have hpos : 0 < n - j.val := by omega
    let r0 : Fin (n - j.val) := ⟨0, hpos⟩
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0)]
    refine congrArg₂ (· + ·) ?_ ?_
    · dsimp only [c, r0, eBij]
      simp only [↓reduceIte]; rfl
    · rw [← Finset.sum_filter]
      symm
      refine Finset.sum_nbij (fun r => (⟨j.val + r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro r hr
        have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
        have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show j.val < j.val + r.val; omega⟩
      · intro r1 _ r2 _ he
        exact Fin.ext (by have := congrArg (fun u : Fin n => u.val) he; dsimp only at this; omega)
      · intro i hi
        have hlt : j < i := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val - j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h0 => by
          have := congrArg (fun u : Fin (n - j.val) => u.val) h0
          dsimp only [r0] at this; have : j.val < i.val := hlt; omega, Finset.mem_univ _⟩,
          Fin.ext (by dsimp only; have : j.val < i.val := hlt; omega)⟩
      · intro r hr
        have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
        have hrne : r.val ≠ 0 := fun h0 => hne (Fin.ext h0)
        dsimp only [c, eBij]; rw [ite_eq_right hrne]; rfl
  have hcard_eq : (Finset.univ.filter (fun x : Fin n → K =>
        isNoDropNZ x j ∧ rEffNoDrop wDir coeff lamMat x (ordRay k) j e11 = 0)).card =
      (Finset.univ.filter (fun t : Fin (n - j.val) → NZK =>
        lamVec lamMat (ordRay k) e11 + ∑ r : Fin (n - j.val), c r * (t r).1 = 0)).card := by
    refine Finset.card_bij (fun x hx => eBij ⟨x, (Finset.mem_filter.mp hx).2.1⟩) ?_ ?_ ?_
    · intro x hx
      have hm := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hval ⟨x, hm.1⟩).symm.trans hm.2⟩
    · intro x1 hx1 x2 hx2 he
      have hsub := eBij.injective he
      exact congrArg Subtype.val hsub
    · intro t ht
      let x := eBij.symm t
      refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2, ?_⟩, eBij.apply_symm_apply t⟩
      rw [hval x, eBij.apply_symm_apply t]
      exact (Finset.mem_filter.mp ht).2
  have hprod : (∏ r : Fin (n - j.val), alphaZ (c r)) =
      alphaZ (coeff j e9) * ∏ i ∈ Finset.univ.filter (fun i : Fin n => j < i), alphaZ (coeff i e9 - 1) := by
    have hpos : 0 < n - j.val := by omega
    let r0 : Fin (n - j.val) := ⟨0, hpos⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r0)]
    refine congrArg₂ (· * ·) ?_ ?_
    · dsimp only [c, r0]; simp only [↓reduceIte]
    · refine Finset.prod_nbij (fun r => (⟨j.val + r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro r hr
        have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
        have hrpos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hne (Fin.ext h0))
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show j.val < j.val + r.val; omega⟩
      · intro r1 _ r2 _ he
        exact Fin.ext (by have := congrArg (fun u : Fin n => u.val) he; dsimp only at this; omega)
      · intro i hi
        have hlt : j < i := (Finset.mem_filter.mp hi).2
        refine ⟨⟨i.val - j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun h0 => by
          have := congrArg (fun u : Fin (n - j.val) => u.val) h0
          dsimp only [r0] at this; have : j.val < i.val := hlt; omega, Finset.mem_univ _⟩,
          Fin.ext (by dsimp only; have : j.val < i.val := hlt; omega)⟩
      · intro r hr
        have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
        have hrne : r.val ≠ 0 := fun h0 => hne (Fin.ext h0)
        dsimp only [c]; rw [ite_eq_right hrne]
  rw [hcard_eq, three_mul_card_linear_zero, hprod, mul_assoc]

-- Section 5.2: Mode decoding (0..19), base coefficients, and Lib02.rayTailVal bridge

def modeFree (mode : ℕ) : Bool := Nat.ble 16 mode
def modeM (mode : ℕ) : ℕ := if modeFree mode then mode - 4 else mode
def modeX (mode : ℕ) : ℕ := Nat.land (Nat.shiftRight (modeM mode) 3) 1
def modeY (mode : ℕ) : ℕ := Nat.land (Nat.shiftRight (modeM mode) 2) 1
def modeH (mode : ℕ) : ℕ := Nat.land (Nat.shiftRight (modeM mode) 1) 1
def modeZ (mode : ℕ) : ℕ := Nat.land (modeM mode) 1

theorem mode_bits_le (mode : ℕ) (hm : mode < 20) :
    modeX mode ≤ 1 ∧ modeY mode ≤ 1 ∧ modeH mode ≤ 1 ∧ modeZ mode ≤ 1 ∧
    (modeFree mode = true → modeX mode = 1 ∧ modeY mode = 1) := by
  have hfin : ∀ m : Fin 20, modeX m.val ≤ 1 ∧ modeY m.val ≤ 1 ∧ modeH m.val ≤ 1 ∧ modeZ m.val ≤ 1 ∧
      (modeFree m.val = true → modeX m.val = 1 ∧ modeY m.val = 1) := by decide +kernel
  exact hfin ⟨mode, hm⟩

def modeLamMat (mode : ℕ) : Fin 3 → Fin 11 → K :=
  fun m e =>
    match m.val, e.val with
    | 0, 0 => ((1 - modeX mode : ℕ) : K)
    | 0, 1 => ((1 - modeY mode : ℕ) : K)
    | 0, 9 => if modeFree mode then 0 else 1
    | 1, 2 => 1
    | 1, 5 => (modeH mode : K)
    | 1, 7 => 1
    | _, _ => 0

theorem modeLamMat_col8 (mode : ℕ) (m : Fin 3) : modeLamMat mode m 8 = 0 := by
  fin_cases m <;> rfl

theorem modeLamMat_exc_spec (mode : ℕ) (hm : mode < 20) :
    if modeFree mode then lamVec (modeLamMat mode) excRay = 0
    else ∃ r0 : Fin 11 → K, E11_U *ᵥ r0 = 0 ∧ dotProduct (lamVec (modeLamMat mode) excRay) r0 ≠ 0 := by
  have hbits := mode_bits_le mode hm
  have hlv : ∀ e : Fin 11, lamVec (modeLamMat mode) excRay e = modeLamMat mode 0 e := by
    intro e; unfold lamVec excRay; rw [Fin.sum_univ_three]; simp [modeLamMat]
  cases hf : modeFree mode with
  | true =>
    simp only [↓reduceIte]
    have hxy := hbits.2.2.2.2 hf
    ext e; rw [hlv e]; fin_cases e <;> simp [modeLamMat, hf, hxy.1, hxy.2]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨excKerVec 5, funext (excKerVec_mem 5), ?_⟩
    rw [dotProduct, sum_fin11_expand]
    have hf0 : excKerVec 5 0 = 0 := excKerVec_free 5 0
    have hf1 : excKerVec 5 1 = 0 := excKerVec_free 5 1
    have hf9 : excKerVec 5 9 = 1 := excKerVec_free 5 5
    have h2 : lamVec (modeLamMat mode) excRay 2 = 0 := by rw [hlv 2]; rfl
    have h3 : lamVec (modeLamMat mode) excRay 3 = 0 := by rw [hlv 3]; rfl
    have h4 : lamVec (modeLamMat mode) excRay 4 = 0 := by rw [hlv 4]; rfl
    have h5 : lamVec (modeLamMat mode) excRay 5 = 0 := by rw [hlv 5]; rfl
    have h6 : lamVec (modeLamMat mode) excRay 6 = 0 := by rw [hlv 6]; rfl
    have h7 : lamVec (modeLamMat mode) excRay 7 = 0 := by rw [hlv 7]; rfl
    have h8 : lamVec (modeLamMat mode) excRay 8 = 0 := by rw [hlv 8]; rfl
    have h10 : lamVec (modeLamMat mode) excRay 10 = 0 := by rw [hlv 10]; rfl
    have h9 : lamVec (modeLamMat mode) excRay 9 = 1 := by rw [hlv 9]; simp [modeLamMat, hf]
    rw [hf0, hf1, hf9, h2, h3, h4, h5, h6, h7, h8, h9, h10]
    simp only [mul_zero, zero_mul, add_zero, zero_add, one_mul]
    decide

theorem lamVec_modeLamMat_ord (mode : ℕ) (hm : mode < 20) (k : Fin 12) :
    lamVec (modeLamMat mode) (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ =
      ((modeG (modeX mode) (modeY mode) (modeH mode) (getRayU k.val) (getRayV k.val) (getRayE k.val) : ℕ) : K) ∧
    modeG (modeX mode) (modeY mode) (modeH mode) (getRayU k.val) (getRayV k.val) (getRayE k.val) < 3 := by
  have hfin : ∀ (m : Fin 20) (r : Fin 12),
      lamVec (modeLamMat m.val) (ordRay r) ⟨(ordZeroCol r).val, lt_trans (ordZeroCol r).isLt (by decide)⟩ =
        ((modeG (modeX m.val) (modeY m.val) (modeH m.val) (getRayU r.val) (getRayV r.val) (getRayE r.val) : ℕ) : K) ∧
      modeG (modeX m.val) (modeY m.val) (modeH m.val) (getRayU r.val) (getRayV r.val) (getRayE r.val) < 3 := by
    decide +kernel
  exact hfin ⟨mode, hm⟩ k

def baseColG0 (h e : ℕ) : ℕ :=
  match e with
  | 2 => 1 | 5 => h | 7 => 2 | _ => 0

def baseCoeffNat (L mode : ℕ) (i : Fin (L + 1)) (e : Fin 8) : ℕ :=
  let h := modeH mode; let z := modeZ mode
  let k0 := modeK h z e.val
  if i.val = L then k0 else csBit L e.val (baseColG0 h e.val) k0 i.val

def baseCoeff (L mode : ℕ) (i : Fin (L + 1)) (e : Fin 9) : K :=
  if h : e.val < 8 then (baseCoeffNat L mode i ⟨e.val, h⟩ : K) else 1

def flipCoeff (L mode : ℕ) (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (i : Fin (L + 1)) (e : Fin 9) : K :=
  if h : e.val < 8 then
    let e8 : Fin 8 := ⟨e.val, h⟩
    let c0 := baseCoeffNat L mode i e8
    if hi : i.val < L then
      if flipLow ⟨i.val, hi⟩ e8 then ((2 - c0 : ℕ) : K) else (c0 : K)
    else
      if flipTop e8 then ((2 - c0 : ℕ) : K) else (c0 : K)
  else 1

theorem flipCoeff_col8 (L mode : ℕ) (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (i : Fin (L + 1)) : flipCoeff L mode flipLow flipTop i 8 = 1 := by
  unfold flipCoeff; simp

theorem baseCoeffNat_low_mem (L mode : ℕ) (i : Fin (L + 1)) (hi : i.val < L) (e : Fin 8) :
    baseCoeffNat L mode i e = 0 ∨ baseCoeffNat L mode i e = 2 := by
  unfold baseCoeffNat csBit
  rw [ite_eq_right (Nat.ne_of_lt hi)]
  dsimp only
  split_ifs <;> simp

theorem baseCoeffNat_top_le (L mode : ℕ) (_hm : mode < 20) (e : Fin 8) :
    baseCoeffNat L mode (Fin.last L) e ≤ 2 := by
  unfold baseCoeffNat
  simp only [Fin.val_last, ↓reduceIte]
  fin_cases e <;> simp [modeK]

theorem csBit_eq_baseCol (L mode : ℕ) (hm : mode < 20) (k : Fin 12) (j : ℕ) :
    let h := modeH mode; let z := modeZ mode; let e := getRayE k.val
    csBit L e (modeG (modeX mode) (modeY mode) h (getRayU k.val) (getRayV k.val) e) (modeK h z e) j =
      csBit L e (baseColG0 h e) (modeK h z e) j := by
  have hfin : ∀ (m : Fin 20) (r : Fin 12),
      let e := getRayE r.val
      (if Nat.ble e 1 then true else Nat.beq (modeG (modeX m.val) (modeY m.val) (modeH m.val) (getRayU r.val) (getRayV r.val) e % 3) 0) =
      (if Nat.ble e 1 then true else Nat.beq (baseColG0 (modeH m.val) e % 3) 0) := by
    decide +kernel
  have heq := hfin ⟨mode, hm⟩ k
  dsimp only at heq ⊢
  unfold csBit; rw [heq]

theorem alphaZ_flip_sub_one (L mode : ℕ) (hm : mode < 20)
    (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (i : Fin (L + 1)) (e : Fin 8) :
    alphaZ (flipCoeff L mode flipLow flipTop i ⟨e.val, by omega⟩ - 1) =
      if i.val < L then -1 else alphaZ ((modeK (modeH mode) (modeZ mode) e.val : K) - 1) := by
  unfold flipCoeff
  rw [dite_eq_left e.isLt]
  by_cases hi : i.val < L
  · rw [dite_eq_left hi, ite_eq_left hi]
    rcases baseCoeffNat_low_mem L mode i hi e with h0 | h2
    · rw [h0]; cases flipLow ⟨i.val, hi⟩ e <;> decide
    · rw [h2]; cases flipLow ⟨i.val, hi⟩ e <;> decide
  · rw [dite_eq_right hi, ite_eq_right hi]
    have heqL : i = Fin.last L := Fin.ext (by simp only [Fin.val_last]; omega)
    subst heqL
    have hk : baseCoeffNat L mode (Fin.last L) e = modeK (modeH mode) (modeZ mode) e.val := by
      unfold baseCoeffNat; simp
    have hle : modeK (modeH mode) (modeZ mode) e.val ≤ 2 := hk ▸ baseCoeffNat_top_le L mode hm e
    rw [hk]
    cases flipTop e
    · rfl
    · have hc : modeK (modeH mode) (modeZ mode) e.val = 0 ∨ modeK (modeH mode) (modeZ mode) e.val = 1 ∨
          modeK (modeH mode) (modeZ mode) e.val = 2 := by omega
      rcases hc with h | h | h <;> rw [h] <;> decide

theorem prod_tail_alphaZ (L mode : ℕ) (hm : mode < 20)
    (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (e : Fin 8) (j : Fin (L + 1)) :
    (∏ i ∈ Finset.univ.filter (fun i : Fin (L + 1) => j < i),
      alphaZ (flipCoeff L mode flipLow flipTop i ⟨e.val, by omega⟩ - 1)) =
    if j.val = L then 1
    else (-1 : ℤ) ^ (L - 1 - j.val) * alphaZ ((modeK (modeH mode) (modeZ mode) e.val : K) - 1) := by
  by_cases hjL : j.val = L
  · rw [ite_eq_left hjL]
    have hemp : Finset.univ.filter (fun i : Fin (L + 1) => j < i) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hlt; have : j.val < i.val := hlt; omega
    rw [hemp, Finset.prod_empty]
  · rw [ite_eq_right hjL]
    have hlast_mem : Fin.last L ∈ Finset.univ.filter (fun i : Fin (L + 1) => j < i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show j.val < L; omega⟩
    rw [← Finset.mul_prod_erase _ _ hlast_mem,
      alphaZ_flip_sub_one L mode hm flipLow flipTop (Fin.last L) e,
      ite_eq_right (show ¬(Fin.last L).val < L by simp), mul_comm]
    congr 1
    have hall : ∀ i ∈ (Finset.univ.filter (fun i : Fin (L + 1) => j < i)).erase (Fin.last L),
        alphaZ (flipCoeff L mode flipLow flipTop i ⟨e.val, by omega⟩ - 1) = -1 := by
      intro i hi
      have hne : i ≠ Fin.last L := (Finset.mem_erase.mp hi).1
      have hiL : i.val < L := by
        have : i.val ≠ L := fun h => hne (Fin.ext h)
        omega
      rw [alphaZ_flip_sub_one L mode hm flipLow flipTop i e, ite_eq_left hiL]
    rw [Finset.prod_congr rfl hall, Finset.prod_const]
    congr 1
    rw [Finset.card_erase_of_mem hlast_mem]
    have hcard : (Finset.univ.filter (fun i : Fin (L + 1) => j < i)).card = L - j.val := by
      rw [← Fintype.card_fin (L - j.val), ← Finset.card_univ]
      refine Finset.card_bij (fun i hi => (⟨i.val - j.val - 1, by
        have : j.val < i.val := (Finset.mem_filter.mp hi).2; omega⟩ : Fin (L - j.val))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 h1 i2 h2 he
        have h1' : j.val < i1.val := (Finset.mem_filter.mp h1).2
        have h2' : j.val < i2.val := (Finset.mem_filter.mp h2).2
        have hv := congrArg (fun u : Fin (L - j.val) => u.val) he
        dsimp only at hv; exact Fin.ext (by omega)
      · intro t _
        refine ⟨⟨j.val + 1 + t.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          show j.val < j.val + 1 + t.val; omega⟩, Fin.ext (by dsimp only; omega)⟩
    omega

private theorem alphaZ_signed_eq (x : ℕ) :
    (if alphaSign x then -(alphaMag x : ℤ) else (alphaMag x : ℤ)) = alphaZ (x : K) := by
  unfold alphaSign alphaMag alphaZ
  have hmod : (x : K) = 0 ↔ x % 3 = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero
  by_cases h0 : x % 3 = 0
  · have hb : Nat.beq (x % 3) 0 = true := Nat.beq_eq.mpr h0
    rw [hb, ite_eq_left (hmod.mpr h0)]; rfl
  · have hb : Nat.beq (x % 3) 0 = false := Bool.eq_false_iff.mpr fun h => h0 (Nat.eq_of_beq_eq_true h)
    rw [hb, ite_eq_right (fun h => h0 (hmod.mp h))]; rfl

private theorem signed_mul (s1 s2 : Bool) (m1 m2 : ℕ) :
    (if xor s1 s2 then -((m1 * m2 : ℕ) : ℤ) else ((m1 * m2 : ℕ) : ℤ)) =
      (if s1 then -(m1 : ℤ) else (m1 : ℤ)) * (if s2 then -(m2 : ℤ) else (m2 : ℤ)) := by
  cases s1 <;> cases s2 <;> simp [Nat.cast_mul]

private theorem tail_signed_eq (k0 p : ℕ) (hk0 : k0 ≤ 2) :
    (if xor (Nat.beq (p % 2) 1) (!(Nat.beq k0 1)) then -((if Nat.beq k0 1 then 2 else 1 : ℕ) : ℤ)
      else ((if Nat.beq k0 1 then 2 else 1 : ℕ) : ℤ)) =
      (-1 : ℤ) ^ p * alphaZ ((k0 : K) - 1) := by
  have hpar : (if Nat.beq (p % 2) 1 then (-1 : ℤ) else 1) = (-1 : ℤ) ^ p := by
    have hlt : p % 2 = 0 ∨ p % 2 = 1 := by omega
    rcases hlt with h0 | h1
    · have hb : Nat.beq (p % 2) 1 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.eq_of_beq_eq_true h; omega
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hev : Even p := Nat.even_iff.mpr h0
      exact hev.neg_one_pow.symm
    · have hb : Nat.beq (p % 2) 1 = true := Nat.beq_eq.mpr h1
      rw [hb]; simp only [↓reduceIte]
      have hodd : Odd p := Nat.odd_iff.mpr h1
      exact hodd.neg_one_pow.symm
  have hk_eq : (if !(Nat.beq k0 1) then -((if Nat.beq k0 1 then 2 else 1 : ℕ) : ℤ)
      else ((if Nat.beq k0 1 then 2 else 1 : ℕ) : ℤ)) = alphaZ ((k0 : K) - 1) := by
    have hc : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> decide
  have hm := signed_mul (Nat.beq (p % 2) 1) (!(Nat.beq k0 1)) 1 (if Nat.beq k0 1 then 2 else 1)
  simp only [one_mul, Nat.cast_one] at hm
  rw [hm, hpar, hk_eq]

theorem ordRayZ_base_eq_rayTailVal {L : ℕ} (word : Fin L → Fin 8) (mode : ℕ) (hm : mode < 20) (k : Fin 12) :
    let x := modeX mode; let y := modeY mode; let h := modeH mode; let z := modeZ mode
    let e := getRayE k.val
    let g := modeG x y h (getRayU k.val) (getRayV k.val) e
    let k0 := modeK h z e
    ordRayZ (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) k =
      (rayTailVal L e g k0).1 := by
  intro x y h z e g k0
  have hge_eq : (ordZeroCol k).val = e := rfl
  have hbase_flip : baseCoeff L mode = flipCoeff L mode (fun _ _ => false) (fun _ => false) := by
    ext i e9
    unfold baseCoeff flipCoeff
    by_cases h8 : e9.val < 8
    · rw [dite_eq_left h8, dite_eq_left h8]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
    · rw [dite_eq_right h8, dite_eq_right h8]
  have hlam := lamVec_modeLamMat_ord mode hm k
  have hg_zero : (lamVec (modeLamMat mode) (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0) ↔ Nat.beq g 0 = true := by
    rw [hlam.1, Nat.beq_eq, ZMod.natCast_eq_zero_iff]
    constructor
    · intro hd; exact Nat.eq_zero_of_dvd_of_lt hd hlam.2
    · intro h0; dsimp only [g] at h0; rw [h0]; exact dvd_zero 3
  have hfirst : (if lamVec (modeLamMat mode) (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ (L + 1) else 0) =
      if Nat.beq g 0 = true then 9 ^ (L + 1) else 0 := by
    by_cases h0 : Nat.beq g 0 = true
    · rw [ite_eq_left (hg_zero.mpr h0), ite_eq_left h0]
    · rw [ite_eq_right (fun hc => h0 (hg_zero.mp hc)), ite_eq_right h0]
  have hloop : ∀ (m : ℕ) (hmL : m ≤ L + 1),
      (rayTailLoop L e g k0 m).1 =
        ∑ j : Fin m, 9 ^ j.val *
          (Finset.univ.filter (fun vx : Fin (L + 1) → K =>
            isNoDropNZ vx ⟨j.val, by omega⟩ ∧
              rEffNoDrop (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) vx (ordRay k)
                ⟨j.val, by omega⟩ ⟨(ordZeroCol k).val, by omega⟩ = 0)).card := by
    intro m hmL
    induction m with
    | zero => simp [rayTailLoop]
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      unfold rayTailLoop
      dsimp only
      rw [ih (by omega)]
      congr 1
      have hcard_eq : (let n := L + 1
          let c := if Nat.beq r L then k0 else csBit L e g k0 r
          let s0 := alphaSign g; let m0 := alphaMag g
          let s1 := xor s0 (alphaSign c); let m1 := m0 * alphaMag c
          let tailNeg := if Nat.beq r L then false else xor (Nat.beq ((L - 1 - r) % 2) 1) (!(Nat.beq k0 1))
          let tailMag := if Nat.beq r L then 1 else (if Nat.beq k0 1 then 2 else 1)
          let sTot := xor s1 tailNeg; let mTot := m1 * tailMag
          let p2 := 2 ^ (n - r)
          let z0 := if sTot then p2 - mTot else p2 + mTot
          z0 / 3) =
          (Finset.univ.filter (fun vx : Fin (L + 1) → K =>
            isNoDropNZ vx ⟨r, by omega⟩ ∧
              rEffNoDrop (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) vx (ordRay k)
                ⟨r, by omega⟩ ⟨(ordZeroCol k).val, by omega⟩ = 0)).card := by
        dsimp only
        let j : Fin (L + 1) := ⟨r, by omega⟩
        let c := if Nat.beq r L then k0 else csBit L e g k0 r
        let s0 := alphaSign g; let m0 := alphaMag g
        let s1 := xor s0 (alphaSign c); let m1 := m0 * alphaMag c
        let tailNeg := if Nat.beq r L then false else xor (Nat.beq ((L - 1 - r) % 2) 1) (!(Nat.beq k0 1))
        let tailMag := if Nat.beq r L then 1 else (if Nat.beq k0 1 then 2 else 1)
        let sTot := xor s1 tailNeg; let mTot := m1 * tailMag
        let cardN := (Finset.univ.filter (fun vx : Fin (L + 1) → K =>
          isNoDropNZ vx j ∧ rEffNoDrop (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) vx (ordRay k) j
            ⟨(ordZeroCol k).val, by omega⟩ = 0)).card
        have heq6 := eq6_noDrop_card (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) k j
        dsimp only at heq6
        rw [hbase_flip] at heq6
        rw [prod_tail_alphaZ L mode hm (fun _ _ => false) (fun _ => false) (ordZeroCol k) j] at heq6
        rw [← hbase_flip] at heq6
        have hc_eq : baseCoeff L mode j ⟨(ordZeroCol k).val, by omega⟩ = (c : K) := by
          unfold baseCoeff baseCoeffNat; rw [dite_eq_left (ordZeroCol k).isLt]
          dsimp only [j, c]
          by_cases hrL : r = L
          · subst hrL; simp [k0, hge_eq]; rfl
          · have hnb : Nat.beq r L = false := Bool.eq_false_iff.mpr fun hc => hrL (Nat.eq_of_beq_eq_true hc)
            rw [ite_eq_right hrL, hnb]; simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; exact (csBit_eq_baseCol L mode hm k r).symm
        have htail_eq : (if tailNeg then -(tailMag : ℤ) else (tailMag : ℤ)) =
            if r = L then 1 else (-1 : ℤ) ^ (L - 1 - r) * alphaZ ((k0 : K) - 1) := by
          dsimp only [tailNeg, tailMag]
          by_cases hrL : r = L
          · subst hrL; simp
          · have hnb : Nat.beq r L = false := Bool.eq_false_iff.mpr fun hc => hrL (Nat.eq_of_beq_eq_true hc)
            simp only [hnb, Bool.false_eq_true, ↓reduceIte, ite_eq_right hrL]
            have hk0_le : k0 ≤ 2 := by
              have h1 := baseCoeffNat_top_le L mode hm (ordZeroCol k)
              unfold baseCoeffNat at h1; simpa [k0, hge_eq] using h1
            exact tail_signed_eq k0 (L - 1 - r) hk0_le
        have hsgn : (if sTot then -(mTot : ℤ) else (mTot : ℤ)) =
            alphaZ (g : K) * alphaZ (c : K) *
              (if r = L then 1 else (-1 : ℤ) ^ (L - 1 - r) * alphaZ ((k0 : K) - 1)) := by
          dsimp only [sTot, mTot, s1, m1]
          rw [signed_mul, signed_mul, alphaZ_signed_eq g, alphaZ_signed_eq c, htail_eq]
        have hk0' : modeK (modeH mode) (modeZ mode) (ordZeroCol k).val = k0 := rfl
        rw [hlam.1, hc_eq, hk0'] at heq6
        have h3c : (3 : ℤ) * (cardN : ℤ) = (2 : ℤ) ^ (L + 1 - r) + (if sTot then -(mTot : ℤ) else (mTot : ℤ)) := by
          rw [hsgn]; exact heq6
        change (if sTot = true then 2 ^ (L + 1 - r) - mTot else 2 ^ (L + 1 - r) + mTot) / 3 = cardN
        cases hs : sTot
        · rw [hs] at h3c; simp only [Bool.false_eq_true, ↓reduceIte] at h3c ⊢
          have hnat : 3 * cardN = 2 ^ (L + 1 - r) + mTot := by exact_mod_cast h3c
          rw [← hnat, Nat.mul_div_cancel_left _ (by decide)]
        · rw [hs] at h3c; simp only [↓reduceIte] at h3c ⊢
          have hle : mTot ≤ 2 ^ (L + 1 - r) := by
            have : (0 : ℤ) ≤ (2 : ℤ) ^ (L + 1 - r) - (mTot : ℤ) := by linarith [Int.natCast_nonneg cardN]
            exact_mod_cast sub_nonneg.mp this
          have hnat : 3 * cardN = 2 ^ (L + 1 - r) - mTot := by zify [hle]; linarith
          rw [← hnat, Nat.mul_div_cancel_left _ (by decide)]
      rw [hcard_eq]; rfl
  unfold ordRayZ rayTailVal
  dsimp only
  rw [hfirst, hloop (L + 1) le_rfl, add_comm]

-- Section 5.3: Flip delta identities, redundant base-9 rectangles, and Lib02.closedAB bridge

def deltaLowVal (mode : ℕ) (k : Fin 12) : ℤ :=
  match k.val with
  | 0 => 2
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | 4 => if modeX mode = 1 then 2 else -1
  | 5 => if modeX mode = 1 then 2 else -1
  | 6 => if modeY mode = 1 then 4 else -2
  | 7 => 4
  | 8 => (2 : ℤ) - (modeH mode : ℤ)
  | 9 => if modeY mode = 1 then 4 else -2
  | 10 => 2
  | _ => 1

def deltaTopVal (mode : ℕ) (k : Fin 12) : ℤ :=
  match k.val with
  | 2 => 1
  | 3 => 2
  | 8 => (2 : ℤ) - (modeH mode : ℤ)
  | 10 => 2
  | 11 => 1
  | _ => 0

theorem deltaLow_eq_alpha (L mode : ℕ) (hm : mode < 20) (k : Fin 12) (j : Fin L) :
    let e := ordZeroCol k
    let c0 := baseCoeffNat L mode j.castSucc e
    let g := lamVec (modeLamMat mode) (ordRay k) ⟨e.val, by omega⟩
    let k0 := modeK (modeH mode) (modeZ mode) e.val
    (alphaZ ((2 - c0 : ℕ) : K) - alphaZ (c0 : K)) * alphaZ g *
        ((-1 : ℤ) ^ (L - 1 - j.val) * alphaZ ((k0 : K) - 1)) =
      3 * deltaLowVal mode k := by
  have hbits := mode_bits_le mode hm
  have hlam := (lamVec_modeLamMat_ord mode hm k).1
  set par := (L - 1 - j.val) % 2
  have hpow : (-1 : ℤ) ^ (L - 1 - j.val) = if par = 0 then 1 else -1 := by
    have hlt : par = 0 ∨ par = 1 := by omega
    rcases hlt with h0 | h1
    · rw [ite_eq_left h0]; exact (Nat.even_iff.mpr h0).neg_one_pow
    · rw [ite_eq_right (by omega)]; exact (Nat.odd_iff.mpr h1).neg_one_pow
  dsimp only
  rw [hlam, hpow]
  have hc0 : baseCoeffNat L mode j.castSucc (ordZeroCol k) =
      let h := modeH mode; let z := modeZ mode; let e := (ordZeroCol k).val
      let k0 := modeK h z e
      let a0 := if Nat.ble e 1 then true else Nat.beq (baseColG0 h e % 3) 0
      let sgPos := (a0 == Nat.beq k0 1)
      let parEven := Nat.beq par 0
      if sgPos == parEven then 2 else 0 := by
    unfold baseCoeffNat csBit
    rw [Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt j.isLt)]
  rw [hc0]
  have hfin : ∀ (m : Fin 20) (r : Fin 12) (p : Fin 2),
      let h := modeH m.val; let z := modeZ m.val; let e := (ordZeroCol r).val
      let k0 := modeK h z e
      let a0 := if Nat.ble e 1 then true else Nat.beq (baseColG0 h e % 3) 0
      let c0 := if ((a0 == Nat.beq k0 1) == Nat.beq p.val 0) then 2 else 0
      let g : K := ((modeG (modeX m.val) (modeY m.val) h (getRayU r.val) (getRayV r.val) (getRayE r.val) : ℕ) : K)
      (alphaZ ((2 - c0 : ℕ) : K) - alphaZ (c0 : K)) * alphaZ g *
        ((if p.val = 0 then (1 : ℤ) else -1) * alphaZ ((k0 : K) - 1)) =
      3 * deltaLowVal m.val r := by
    decide +kernel
  exact hfin ⟨mode, hm⟩ k ⟨par, Nat.mod_lt _ (by decide)⟩

theorem deltaTop_eq_alpha (mode : ℕ) (hm : mode < 20) (k : Fin 12)
    (htop : (ordZeroCol k).val ≠ 0 ∧ (ordZeroCol k).val ≠ 1 ∧ (ordZeroCol k).val ≠ 4) :
    let e := ordZeroCol k
    let k0 := modeK (modeH mode) (modeZ mode) e.val
    let g := lamVec (modeLamMat mode) (ordRay k) ⟨e.val, by omega⟩
    (alphaZ ((2 - k0 : ℕ) : K) - alphaZ (k0 : K)) * alphaZ g = 3 * deltaTopVal mode k := by
  have hfin : ∀ (m : Fin 20) (r : Fin 12),
      (ordZeroCol r).val ≠ 0 → (ordZeroCol r).val ≠ 1 → (ordZeroCol r).val ≠ 4 →
      let k0 := modeK (modeH m.val) (modeZ m.val) (ordZeroCol r).val
      let g := lamVec (modeLamMat m.val) (ordRay r) ⟨(ordZeroCol r).val, lt_trans (ordZeroCol r).isLt (by decide)⟩
      (alphaZ ((2 - k0 : ℕ) : K) - alphaZ (k0 : K)) * alphaZ g = 3 * deltaTopVal m.val r := by
    decide +kernel
  exact hfin ⟨mode, hm⟩ k htop.1 htop.2.1 htop.2.2

private theorem flipCoeff_low_eq (L mode : ℕ) (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (j : Fin L) (e : Fin 8) :
    flipCoeff L mode flipLow flipTop j.castSucc ⟨e.val, by omega⟩ =
      if flipLow j e then ((2 - baseCoeffNat L mode j.castSucc e : ℕ) : K)
      else baseCoeff L mode j.castSucc ⟨e.val, by omega⟩ := by
  unfold flipCoeff baseCoeff
  rw [dite_eq_left e.isLt, dite_eq_left e.isLt]
  dsimp only
  have hlt : j.castSucc.val < L := j.isLt
  rw [dite_eq_left hlt]
  have hj : (⟨j.castSucc.val, hlt⟩ : Fin L) = j := Fin.ext rfl
  have he : (⟨e.val, e.isLt⟩ : Fin 8) = e := Fin.ext rfl
  rw [hj, he]

private theorem flipCoeff_top_eq (L mode : ℕ) (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (e : Fin 8) :
    flipCoeff L mode flipLow flipTop (Fin.last L) ⟨e.val, by omega⟩ =
      if flipTop e then ((2 - baseCoeffNat L mode (Fin.last L) e : ℕ) : K)
      else baseCoeff L mode (Fin.last L) ⟨e.val, by omega⟩ := by
  unfold flipCoeff baseCoeff
  rw [dite_eq_left e.isLt, dite_eq_left e.isLt]
  dsimp only
  have hge : ¬(Fin.last L).val < L := by simp
  rw [dite_eq_right hge]

theorem ordRayZ_flip_diff {L : ℕ} (word : Fin L → Fin 8) (mode : ℕ) (hm : mode < 20)
    (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (ht0 : flipTop 0 = false) (ht1 : flipTop 1 = false) (ht4 : flipTop 4 = false) (k : Fin 12) :
    (ordRayZ (wordDirVec word) (flipCoeff L mode flipLow flipTop) (modeLamMat mode) k : ℤ) -
      (ordRayZ (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) k : ℤ) =
    (∑ j : Fin L, if flipLow j (ordZeroCol k) then deltaLowVal mode k * (9 : ℤ) ^ j.val else 0) +
      (if flipTop (ordZeroCol k) then deltaTopVal mode k * (9 : ℤ) ^ L else 0) := by
  set e := ordZeroCol k
  have hbase_flip : baseCoeff L mode = flipCoeff L mode (fun _ _ => false) (fun _ => false) := by
    ext i e9; unfold baseCoeff flipCoeff
    by_cases h8 : e9.val < 8
    · rw [dite_eq_left h8, dite_eq_left h8]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> rfl
    · rw [dite_eq_right h8, dite_eq_right h8]
  unfold ordRayZ
  push_cast
  rw [add_sub_add_left_eq_sub, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_sub_add_comm,
    ← Finset.sum_sub_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := eq6_noDrop_card (wordDirVec word) (flipCoeff L mode flipLow flipTop) (modeLamMat mode) k j.castSucc
    have h2 := eq6_noDrop_card (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) k j.castSucc
    dsimp only at h1 h2
    rw [prod_tail_alphaZ L mode hm flipLow flipTop e j.castSucc] at h1
    rw [hbase_flip] at h2
    rw [prod_tail_alphaZ L mode hm (fun _ _ => false) (fun _ => false) e j.castSucc] at h2
    rw [← hbase_flip] at h2
    rw [Fin.val_castSucc, ite_eq_right (Nat.ne_of_lt j.isLt)] at h1 h2
    have hsub3 : (3 : ℤ) * (((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x j.castSucc ∧ rEffNoDrop (wordDirVec word) (flipCoeff L mode flipLow flipTop)
            (modeLamMat mode) x (ordRay k) j.castSucc ⟨e.val, by omega⟩ = 0)).card : ℤ) -
        ((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x j.castSucc ∧ rEffNoDrop (wordDirVec word) (baseCoeff L mode)
            (modeLamMat mode) x (ordRay k) j.castSucc ⟨e.val, by omega⟩ = 0)).card : ℤ)) =
        3 * (if flipLow j e then deltaLowVal mode k else 0) := by
      rw [mul_sub, h1, h2, flipCoeff_low_eq]
      cases hf : flipLow j e
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; ring
      · simp only [↓reduceIte]
        have hcb : baseCoeff L mode j.castSucc ⟨e.val, by omega⟩ =
            (baseCoeffNat L mode j.castSucc e : K) := by
          unfold baseCoeff; rw [dite_eq_left e.isLt]
        rw [hcb]
        have hd := deltaLow_eq_alpha L mode hm k j
        dsimp only at hd
        linear_combination hd
    have hsub : ((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x j.castSucc ∧ rEffNoDrop (wordDirVec word) (flipCoeff L mode flipLow flipTop)
            (modeLamMat mode) x (ordRay k) j.castSucc ⟨e.val, by omega⟩ = 0)).card : ℤ) -
        ((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x j.castSucc ∧ rEffNoDrop (wordDirVec word) (baseCoeff L mode)
            (modeLamMat mode) x (ordRay k) j.castSucc ⟨e.val, by omega⟩ = 0)).card : ℤ) =
        if flipLow j e then deltaLowVal mode k else 0 := by omega
    rw [← mul_sub, hsub, Fin.val_castSucc]
    cases flipLow j e <;> simp [mul_comm]
  · have h1 := eq6_noDrop_card (wordDirVec word) (flipCoeff L mode flipLow flipTop) (modeLamMat mode) k (Fin.last L)
    have h2 := eq6_noDrop_card (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) k (Fin.last L)
    dsimp only at h1 h2
    rw [prod_tail_alphaZ L mode hm flipLow flipTop e (Fin.last L)] at h1
    rw [hbase_flip] at h2
    rw [prod_tail_alphaZ L mode hm (fun _ _ => false) (fun _ => false) e (Fin.last L)] at h2
    rw [← hbase_flip] at h2
    simp only [Fin.val_last, ↓reduceIte, mul_one] at h1 h2
    have hsub3 : (3 : ℤ) * (((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x (Fin.last L) ∧ rEffNoDrop (wordDirVec word) (flipCoeff L mode flipLow flipTop)
            (modeLamMat mode) x (ordRay k) (Fin.last L) ⟨e.val, by omega⟩ = 0)).card : ℤ) -
        ((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x (Fin.last L) ∧ rEffNoDrop (wordDirVec word) (baseCoeff L mode)
            (modeLamMat mode) x (ordRay k) (Fin.last L) ⟨e.val, by omega⟩ = 0)).card : ℤ)) =
        3 * (if flipTop e then deltaTopVal mode k else 0) := by
      rw [mul_sub, h1, h2, flipCoeff_top_eq]
      cases hf : flipTop e
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]; ring
      · have hne0 : e.val ≠ 0 := fun h0 => by have he0 : e = 0 := Fin.ext h0; rw [he0, ht0] at hf; exact absurd hf (by decide)
        have hne1 : e.val ≠ 1 := fun h1 => by have he1 : e = 1 := Fin.ext h1; rw [he1, ht1] at hf; exact absurd hf (by decide)
        have hne4 : e.val ≠ 4 := fun h4 => by have he4 : e = 4 := Fin.ext h4; rw [he4, ht4] at hf; exact absurd hf (by decide)
        have hk0 : baseCoeffNat L mode (Fin.last L) (ordZeroCol k) = modeK (modeH mode) (modeZ mode) (ordZeroCol k).val := by
          unfold baseCoeffNat; simp
        have hcb : baseCoeff L mode (Fin.last L) ⟨(ordZeroCol k).val, by omega⟩ =
            (modeK (modeH mode) (modeZ mode) (ordZeroCol k).val : K) := by
          unfold baseCoeff; rw [dite_eq_left (ordZeroCol k).isLt, hk0]
        simp only [↓reduceIte]
        rw [hk0, hcb]
        have hd := deltaTop_eq_alpha mode hm k ⟨hne0, hne1, hne4⟩
        dsimp only at hd
        linear_combination hd
    have hsub : ((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x (Fin.last L) ∧ rEffNoDrop (wordDirVec word) (flipCoeff L mode flipLow flipTop)
            (modeLamMat mode) x (ordRay k) (Fin.last L) ⟨e.val, by omega⟩ = 0)).card : ℤ) -
        ((Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x (Fin.last L) ∧ rEffNoDrop (wordDirVec word) (baseCoeff L mode)
            (modeLamMat mode) x (ordRay k) (Fin.last L) ⟨e.val, by omega⟩ = 0)).card : ℤ) =
        if flipTop e then deltaTopVal mode k else 0 := by omega
    rw [← mul_sub, hsub, Fin.val_last]
    cases flipTop e <;> simp [mul_comm]

-- Base values for all L >= 1 and mode < 20

def baseZ (L mode : ℕ) (k : Fin 12) : ℕ :=
  let x := modeX mode; let y := modeY mode; let h := modeH mode; let z := modeZ mode
  let e := getRayE k.val
  (rayTailVal L e (modeG x y h (getRayU k.val) (getRayV k.val) e) (modeK h z e)).1

def baseP (L : ℕ) : ℕ := (9 ^ L - 1) / 8

def baseX (L mode : ℕ) : ℕ :=
  let n := L + 1
  let H := geomH n
  let R := 11 ^ n - 9 ^ n - H
  let S := 9 ^ n + H + R / 9
  let C0 := 9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R
  let Cexc := 9 ^ (n + 3 + if modeFree mode then 1 else 0) + 9 ^ 3 * H + 9 ^ 2 * R
  let cP := (4 * modeX mode + 8 * modeY mode) * baseP L
  C0 + 2 * Cexc + 2 * (∑ k : Fin 12, (S + 8 * baseZ L mode k)) + 16 * cP

def baseY (L mode : ℕ) : ℕ :=
  let n := L + 1
  let H := geomH n
  let R := 11 ^ n - 9 ^ n - H
  let S := 9 ^ n + H + R / 9
  let C0 := 9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R
  C0 + 2 * ∑ k : Fin 12, if k.val < 4 then S + 8 * baseZ L mode k else 0

def baseK (L mode : ℕ) : ℕ :=
  let cP := (4 * modeX mode + 8 * modeY mode) * baseP L
  (if modeFree mode then 9 ^ (L + 4) else 0) +
    (∑ k : Fin 12, if ¬k.val < 4 then baseZ L mode k else 0) + cP

def baseI (L : ℕ) : ℕ := 9 * baseP L + 3 * 9 ^ L

def baseJ (L mode : ℕ) : ℕ :=
  let N := 9 ^ L; let P := baseP L
  let h := modeH mode
  let cP := (4 * modeX mode + 8 * modeY mode) * P
  let dP := (2 * (1 - modeX mode) + 4 * (1 - modeY mode)) * P
  let Q := (9 - h) * P + (5 - h) * N
  Q - cP - dP

theorem eight_mul_baseP (L : ℕ) : 8 * baseP L + 1 = 9 ^ L := by
  have hdvd : 8 ∣ 9 ^ L - 1 := by
    induction L with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨q, hq⟩
      have h1 : 1 ≤ 9 ^ m := Nat.one_le_pow m 9 (by decide)
      refine ⟨9 * q + 1, ?_⟩
      rw [pow_succ]; omega
  unfold baseP
  have h1 : 1 ≤ 9 ^ L := Nat.one_le_pow L 9 (by decide)
  rw [Nat.mul_div_cancel' hdvd]; omega

theorem sum_nine_pow_eq_baseP (L : ℕ) : (∑ j : Fin L, 9 ^ j.val) = baseP L := by
  induction L with
  | zero => simp [baseP]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have h1 := eight_mul_baseP m
    have h2 := eight_mul_baseP (m + 1)
    rw [pow_succ] at h2
    omega

-- Redundant base-9 representations

theorem exists_base9_low (L M q : ℕ) (hM : 8 ≤ M) (hq : q ≤ M * baseP L) :
    ∃ d : Fin L → ℕ, (∀ j : Fin L, d j ≤ M) ∧ (∑ j : Fin L, d j * 9 ^ j.val) = q := by
  induction L generalizing q with
  | zero =>
    simp [baseP] at hq
    exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp [hq]⟩
  | succ m ih =>
    have hP : baseP (m + 1) = 9 * baseP m + 1 := by
      have h1 := eight_mul_baseP m; have h2 := eight_mul_baseP (m + 1); rw [pow_succ] at h2; omega
    let q' := min (q / 9) (M * baseP m)
    let d0 := q - 9 * q'
    have hq'_le : q' ≤ M * baseP m := min_le_right _ _
    have h9q'_le : 9 * q' ≤ q := by
      have h1 : q' ≤ q / 9 := min_le_left _ _
      omega
    have hd0_le : d0 ≤ M := by
      dsimp only [d0, q']
      by_cases hle : q / 9 ≤ M * baseP m
      · rw [min_eq_left hle]; omega
      · rw [min_eq_right (le_of_not_ge hle)]
        rw [hP] at hq
        have hmul : M * (9 * baseP m + 1) = 9 * (M * baseP m) + M := by ring
        omega
    obtain ⟨dRest, hdRest, hsumRest⟩ := ih q' hq'_le
    refine ⟨Fin.cases d0 dRest, fun j => Fin.cases hd0_le hdRest j, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.val_zero, pow_zero, mul_one, Fin.cases_succ, Fin.val_succ]
    have hshift : (∑ j : Fin m, dRest j * 9 ^ (j.val + 1)) = 9 * ∑ j : Fin m, dRest j * 9 ^ j.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring
    rw [hshift, hsumRest]
    dsimp only [d0]; omega

theorem exists_base9_with_top (L M T q : ℕ) (hM : 8 ≤ M) (hq : q ≤ M * baseP L + T * 9 ^ L) :
    ∃ (d : Fin L → ℕ) (t : ℕ), (∀ j : Fin L, d j ≤ M) ∧ t ≤ T ∧
      (∑ j : Fin L, d j * 9 ^ j.val) + t * 9 ^ L = q := by
  let N := 9 ^ L
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by positivity)
  have hP8 : 8 * baseP L + 1 = N := eight_mul_baseP L
  let t := min (q / N) T
  let qLow := q - t * N
  have htT : t ≤ T := min_le_right _ _
  have htN_le : t * N ≤ q := by
    have h1 : t ≤ q / N := min_le_left _ _
    calc t * N ≤ (q / N) * N := Nat.mul_le_mul_right N h1
      _ ≤ q := Nat.div_mul_le_self q N
  have hqLow : qLow ≤ M * baseP L := by
    dsimp only [qLow, t]
    by_cases hle : q / N ≤ T
    · rw [min_eq_left hle]
      have hmod : q - (q / N) * N = q % N := by
        have := Nat.div_add_mod q N; rw [mul_comm] at this; omega
      have hlt : q % N < N := Nat.mod_lt q hNpos
      have hle8 : q % N ≤ 8 * baseP L := by omega
      exact le_trans (by omega) (Nat.mul_le_mul_right (baseP L) hM)
    · rw [min_eq_right (le_of_not_ge hle)]; dsimp only [N]; omega
  obtain ⟨d, hd, hsum⟩ := exists_base9_low L M qLow hM hqLow
  exact ⟨d, t, hd, htT, by rw [hsum]; dsimp only [qLow, N] at htN_le ⊢; omega⟩

private theorem low_digit_decomp (d : ℕ) (hd : d ≤ 9) :
    ∃ b0 b1 b2 b3 : Bool,
      (if b0 then 2 else 0) + (if b1 then 4 else 0) + (if b2 then 1 else 0) + (if b3 then 2 else 0) = d := by
  have hfin : ∀ x : Fin 10, ∃ b0 b1 b2 b3 : Bool,
      (if b0 then 2 else 0) + (if b1 then 4 else 0) + (if b2 then 1 else 0) + (if b3 then 2 else 0) = x.val := by
    decide +kernel
  exact hfin ⟨d, by omega⟩

private theorem low_top_decomp (t : ℕ) (ht : t ≤ 3) :
    ∃ t2 t3 : Bool, (if t2 then 1 else 0) + (if t3 then 2 else 0) = t := by
  have hfin : ∀ x : Fin 4, ∃ t2 t3 : Bool, (if t2 then 1 else 0) + (if t3 then 2 else 0) = x.val := by
    decide +kernel
  exact hfin ⟨t, by omega⟩

private theorem hi_digit_decomp (h d : ℕ) (hh : h ≤ 1) (hd : d ≤ 9 - h) :
    ∃ b4 b5 b6 b7 : Bool,
      (if b4 then 4 else 0) + (if b5 then 2 - h else 0) + (if b6 then 2 else 0) + (if b7 then 1 else 0) = d := by
  have hfin : ∀ (hv : Fin 2) (dv : Fin 10), dv.val ≤ 9 - hv.val →
      ∃ b4 b5 b6 b7 : Bool,
        (if b4 then 4 else 0) + (if b5 then 2 - hv.val else 0) + (if b6 then 2 else 0) + (if b7 then 1 else 0) = dv.val := by
    decide +kernel
  exact hfin ⟨h, by omega⟩ ⟨d, by omega⟩ hd

private theorem hi_top_decomp (h t : ℕ) (hh : h ≤ 1) (ht : t ≤ 5 - h) :
    ∃ t5 t6 t7 : Bool,
      (if t5 then 2 - h else 0) + (if t6 then 2 else 0) + (if t7 then 1 else 0) = t := by
  have hfin : ∀ (hv : Fin 2) (tv : Fin 6), tv.val ≤ 5 - hv.val →
      ∃ t5 t6 t7 : Bool,
        (if t5 then 2 - hv.val else 0) + (if t6 then 2 else 0) + (if t7 then 1 else 0) = tv.val := by
    decide +kernel
  exact hfin ⟨h, by omega⟩ ⟨t, by omega⟩ ht

-- Helper: construct flip bits realizing exact u0-sum = i and u1-sum = cP + j

private def rayFlipStep {L : ℕ} (mode : ℕ) (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool)
    (k : Fin 12) : ℤ :=
  (∑ r : Fin L, if flipLow r (ordZeroCol k) then deltaLowVal mode k * (9 : ℤ) ^ r.val else 0) +
    (if flipTop (ordZeroCol k) then deltaTopVal mode k * (9 : ℤ) ^ L else 0)

private theorem exists_flip_sums {L : ℕ} (hL : 1 ≤ L) (mode : ℕ) (hm : mode < 20)
    (i j : ℕ) (hi : i ≤ baseI L) (hj : j ≤ baseJ L mode) :
    ∃ (flipLow : Fin L → Fin 8 → Bool) (flipTop : Fin 8 → Bool),
      flipTop 0 = false ∧ flipTop 1 = false ∧ flipTop 4 = false ∧
      rayFlipStep mode flipLow flipTop 0 + rayFlipStep mode flipLow flipTop 1 +
        rayFlipStep mode flipLow flipTop 2 + rayFlipStep mode flipLow flipTop 3 = (i : ℤ) ∧
      rayFlipStep mode flipLow flipTop 4 + rayFlipStep mode flipLow flipTop 5 +
        rayFlipStep mode flipLow flipTop 6 + rayFlipStep mode flipLow flipTop 7 +
        rayFlipStep mode flipLow flipTop 8 + rayFlipStep mode flipLow flipTop 9 +
        rayFlipStep mode flipLow flipTop 10 + rayFlipStep mode flipLow flipTop 11 =
        (((4 * modeX mode + 8 * modeY mode) * baseP L : ℕ) : ℤ) + (j : ℤ) := by
  have hbits := mode_bits_le mode hm
  set x := modeX mode
  set y := modeY mode
  set h := modeH mode
  let N := 9 ^ L; let P := baseP L
  let cP := (4 * x + 8 * y) * P
  let dP := (2 * (1 - x) + 4 * (1 - y)) * P
  let Q := (9 - h) * P + (5 - h) * N
  obtain ⟨dLow, tLow, hdLow, htLow, hsumLow⟩ := exists_base9_with_top L 9 3 i (by decide) hi
  have hdecLow : ∀ r : Fin L, ∃ b0 b1 b2 b3 : Bool,
      (if b0 then 2 else 0) + (if b1 then 4 else 0) + (if b2 then 1 else 0) + (if b3 then 2 else 0) = dLow r :=
    fun r => low_digit_decomp (dLow r) (hdLow r)
  choose b0 b1 b2 b3 hbLow using hdecLow
  obtain ⟨t2, t3, htLowEq⟩ := low_top_decomp tLow htLow
  let i0 : ℕ := ∑ r : Fin L, (if b0 r then 2 else 0) * 9 ^ r.val
  let i1 : ℕ := ∑ r : Fin L, (if b1 r then 4 else 0) * 9 ^ r.val
  have hi0_le : i0 ≤ 2 * P := by
    calc i0 ≤ ∑ r : Fin L, 2 * 9 ^ r.val := Finset.sum_le_sum fun r _ => by cases b0 r <;> simp
      _ = 2 * ∑ r : Fin L, 9 ^ r.val := (Finset.mul_sum _ _ _).symm
      _ = 2 * P := by rw [sum_nine_pow_eq_baseP]
  have hi1_le : i1 ≤ 4 * P := by
    calc i1 ≤ ∑ r : Fin L, 4 * 9 ^ r.val := Finset.sum_le_sum fun r _ => by cases b1 r <;> simp
      _ = 4 * ∑ r : Fin L, 9 ^ r.val := (Finset.mul_sum _ _ _).symm
      _ = 4 * P := by rw [sum_nine_pow_eq_baseP]
  let E : ℤ := (if x = 1 then 2 * (i0 : ℤ) else -(i0 : ℤ)) + (if y = 1 then 2 * (i1 : ℤ) else -(i1 : ℤ))
  have hE_upper : E ≤ (cP : ℤ) := by
    dsimp only [E, cP]
    have hx01 : x = 0 ∨ x = 1 := by omega
    have hy01 : y = 0 ∨ y = 1 := by omega
    rcases hx01 with hx | hx <;> rcases hy01 with hy | hy <;> simp [hx, hy] <;> omega
  have hE_lower : -(dP : ℤ) ≤ E := by
    dsimp only [E, dP]
    have hx01 : x = 0 ∨ x = 1 := by omega
    have hy01 : y = 0 ∨ y = 1 := by omega
    rcases hx01 with hx | hx <;> rcases hy01 with hy | hy <;> simp [hx, hy] <;> omega
  have hcd_le_Q : cP + dP ≤ Q := by
    have hP8 : 8 * P + 1 = N := eight_mul_baseP L
    have hP1 : 1 ≤ P := by
      have hN9 : 9 ≤ N := by
        calc 9 = 9 ^ 1 := by decide
          _ ≤ 9 ^ L := Nat.pow_le_pow_right (by decide) hL
      omega
    dsimp only [cP, dP, Q]
    have hx01 : x = 0 ∨ x = 1 := by omega
    have hy01 : y = 0 ∨ y = 1 := by omega
    have hh01 : h = 0 ∨ h = 1 := by omega
    rcases hx01 with hx | hx <;> rcases hy01 with hy | hy <;> rcases hh01 with hh | hh <;>
      simp [hx, hy, hh] <;> omega
  let qHiZ : ℤ := (cP : ℤ) + (j : ℤ) - E
  have hqHi_nonneg : 0 ≤ qHiZ := by dsimp only [qHiZ]; omega
  let qHi : ℕ := qHiZ.toNat
  have hqHi_cast : (qHi : ℤ) = (cP : ℤ) + (j : ℤ) - E := Int.toNat_of_nonneg hqHi_nonneg
  have hqHi_le : qHi ≤ Q := by
    have hj' : j ≤ Q - cP - dP := hj
    omega
  obtain ⟨dHi, tHi, hdHi, htHi, hsumHi⟩ := exists_base9_with_top L (9 - h) (5 - h) qHi (by omega) hqHi_le
  have hdecHi : ∀ r : Fin L, ∃ b4 b5 b6 b7 : Bool,
      (if b4 then 4 else 0) + (if b5 then 2 - h else 0) + (if b6 then 2 else 0) + (if b7 then 1 else 0) = dHi r :=
    fun r => hi_digit_decomp h (dHi r) hbits.2.2.1 (hdHi r)
  choose b4 b5 b6 b7 hbHi using hdecHi
  obtain ⟨t5, t6, t7, htHiEq⟩ := hi_top_decomp h tHi hbits.2.2.1 htHi
  let flipLow : Fin L → Fin 8 → Bool := fun r e =>
    match e.val with
    | 0 => b0 r | 1 => b1 r | 2 => b2 r | 3 => b3 r
    | 4 => b4 r | 5 => b5 r | 6 => b6 r | _ => b7 r
  let flipTop : Fin 8 → Bool := fun e =>
    match e.val with
    | 2 => t2 | 3 => t3 | 5 => t5 | 6 => t6 | 7 => t7 | _ => false
  refine ⟨flipLow, flipTop, rfl, rfl, rfl, ?_, ?_⟩
  · unfold rayFlipStep
    have hl : (∑ r : Fin L, if flipLow r (ordZeroCol 0) then deltaLowVal mode 0 * (9 : ℤ) ^ r.val else 0) +
        (∑ r : Fin L, if flipLow r (ordZeroCol 1) then deltaLowVal mode 1 * (9 : ℤ) ^ r.val else 0) +
        (∑ r : Fin L, if flipLow r (ordZeroCol 2) then deltaLowVal mode 2 * (9 : ℤ) ^ r.val else 0) +
        (∑ r : Fin L, if flipLow r (ordZeroCol 3) then deltaLowVal mode 3 * (9 : ℤ) ^ r.val else 0) =
        ∑ r : Fin L, (dLow r : ℤ) * (9 : ℤ) ^ r.val := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      change (if b0 r then 2 * (9 : ℤ) ^ r.val else 0) + (if b1 r then 4 * (9 : ℤ) ^ r.val else 0) +
        (if b2 r then 1 * (9 : ℤ) ^ r.val else 0) + (if b3 r then 2 * (9 : ℤ) ^ r.val else 0) = _
      have hbool : ∀ (c0 c1 c2 c3 : Bool) (w : ℤ),
          (if c0 then 2 * w else 0) + (if c1 then 4 * w else 0) +
            (if c2 then 1 * w else 0) + (if c3 then 2 * w else 0) =
          (((if c0 then 2 else 0) + (if c1 then 4 else 0) + (if c2 then 1 else 0) + (if c3 then 2 else 0) : ℕ) : ℤ) * w := by
        intro c0 c1 c2 c3 w; cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> simp <;> ring
      rw [hbool (b0 r) (b1 r) (b2 r) (b3 r) ((9 : ℤ) ^ r.val), hbLow r]
    have ht : (if flipTop (ordZeroCol 0) then deltaTopVal mode 0 * (9 : ℤ) ^ L else 0) +
        (if flipTop (ordZeroCol 1) then deltaTopVal mode 1 * (9 : ℤ) ^ L else 0) +
        (if flipTop (ordZeroCol 2) then deltaTopVal mode 2 * (9 : ℤ) ^ L else 0) +
        (if flipTop (ordZeroCol 3) then deltaTopVal mode 3 * (9 : ℤ) ^ L else 0) =
        (tLow : ℤ) * (9 : ℤ) ^ L := by
      change (if false then 0 * (9 : ℤ) ^ L else 0) + (if false then 0 * (9 : ℤ) ^ L else 0) +
        (if t2 then 1 * (9 : ℤ) ^ L else 0) + (if t3 then 2 * (9 : ℤ) ^ L else 0) = _
      cases t2 <;> cases t3 <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, zero_add, add_zero] at htLowEq ⊢; rw [← htLowEq]; push_cast; ring)
    have hiZ : (∑ r : Fin L, (dLow r : ℤ) * (9 : ℤ) ^ r.val) + (tLow : ℤ) * (9 : ℤ) ^ L = (i : ℤ) := by
      exact_mod_cast hsumLow
    linarith
  · have h45 : rayFlipStep mode flipLow flipTop 4 + rayFlipStep mode flipLow flipTop 5 =
        if x = 1 then 2 * (i0 : ℤ) else -(i0 : ℤ) := by
      unfold rayFlipStep
      change ((∑ r : Fin L, if b0 r then (if x = 1 then (2 : ℤ) else -1) * (9 : ℤ) ^ r.val else 0) +
          if false then 0 * (9 : ℤ) ^ L else 0) +
        ((∑ r : Fin L, if b0 r then (if x = 1 then (2 : ℤ) else -1) * (9 : ℤ) ^ r.val else 0) +
          if false then 0 * (9 : ℤ) ^ L else 0) = _
      dsimp only [i0]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      push_cast
      rw [← Finset.sum_add_distrib]
      have hx01 : x = 0 ∨ x = 1 := by omega
      have hbool2 : ∀ (c0 : Bool) (w : ℤ),
          (if c0 then -1 * w else 0) + (if c0 then -1 * w else 0) = -((if c0 then (2 : ℕ) else 0 : ℕ) * w) := by
        intro c0 w; cases c0; · simp
        · simp; ring
      have hbool4 : ∀ (c0 : Bool) (w : ℤ),
          (if c0 then 2 * w else 0) + (if c0 then 2 * w else 0) = 2 * ((if c0 then (2 : ℕ) else 0 : ℕ) * w) := by
        intro c0 w; cases c0; · simp
        · simp; ring
      rcases hx01 with hx0 | hx1
      · simp only [hx0, show ¬(0 : ℕ) = 1 by decide, ↓reduceIte, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by
          have := hbool2 (b0 r) ((9 : ℤ) ^ r.val); simpa using this
      · simp only [hx1, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by
          have := hbool4 (b0 r) ((9 : ℤ) ^ r.val); simpa using this
    have h69 : rayFlipStep mode flipLow flipTop 6 + rayFlipStep mode flipLow flipTop 9 =
        if y = 1 then 2 * (i1 : ℤ) else -(i1 : ℤ) := by
      unfold rayFlipStep
      change ((∑ r : Fin L, if b1 r then (if y = 1 then (4 : ℤ) else -2) * (9 : ℤ) ^ r.val else 0) +
          if false then 0 * (9 : ℤ) ^ L else 0) +
        ((∑ r : Fin L, if b1 r then (if y = 1 then (4 : ℤ) else -2) * (9 : ℤ) ^ r.val else 0) +
          if false then 0 * (9 : ℤ) ^ L else 0) = _
      dsimp only [i1]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      push_cast
      rw [← Finset.sum_add_distrib]
      have hy01 : y = 0 ∨ y = 1 := by omega
      have hbool2 : ∀ (c1 : Bool) (w : ℤ),
          (if c1 then -2 * w else 0) + (if c1 then -2 * w else 0) = -((if c1 then (4 : ℕ) else 0 : ℕ) * w) := by
        intro c1 w; cases c1; · simp
        · simp; ring
      have hbool4 : ∀ (c1 : Bool) (w : ℤ),
          (if c1 then 4 * w else 0) + (if c1 then 4 * w else 0) = 2 * ((if c1 then (4 : ℕ) else 0 : ℕ) * w) := by
        intro c1 w; cases c1; · simp
        · simp; ring
      rcases hy01 with hy0 | hy1
      · simp only [hy0, show ¬(0 : ℕ) = 1 by decide, ↓reduceIte, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun r _ => by
          have := hbool2 (b1 r) ((9 : ℤ) ^ r.val); simpa using this
      · simp only [hy1, ↓reduceIte, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by
          have := hbool4 (b1 r) ((9 : ℤ) ^ r.val); simpa using this
    have hhi : rayFlipStep mode flipLow flipTop 7 + rayFlipStep mode flipLow flipTop 8 +
        rayFlipStep mode flipLow flipTop 10 + rayFlipStep mode flipLow flipTop 11 = (qHi : ℤ) := by
      unfold rayFlipStep
      have hl : (∑ r : Fin L, if flipLow r (ordZeroCol 7) then deltaLowVal mode 7 * (9 : ℤ) ^ r.val else 0) +
          (∑ r : Fin L, if flipLow r (ordZeroCol 8) then deltaLowVal mode 8 * (9 : ℤ) ^ r.val else 0) +
          (∑ r : Fin L, if flipLow r (ordZeroCol 10) then deltaLowVal mode 10 * (9 : ℤ) ^ r.val else 0) +
          (∑ r : Fin L, if flipLow r (ordZeroCol 11) then deltaLowVal mode 11 * (9 : ℤ) ^ r.val else 0) =
          ∑ r : Fin L, (dHi r : ℤ) * (9 : ℤ) ^ r.val := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (if b4 r then 4 * (9 : ℤ) ^ r.val else 0) +
          (if b5 r then ((2 : ℤ) - (h : ℤ)) * (9 : ℤ) ^ r.val else 0) +
          (if b6 r then 2 * (9 : ℤ) ^ r.val else 0) +
          (if b7 r then 1 * (9 : ℤ) ^ r.val else 0) = _
        have hbool : ∀ (hv : ℕ) (_ : hv ≤ 1) (c4 c5 c6 c7 : Bool) (w : ℤ),
            (if c4 then 4 * w else 0) + (if c5 then ((2 : ℤ) - (hv : ℤ)) * w else 0) +
              (if c6 then 2 * w else 0) + (if c7 then 1 * w else 0) =
            (((if c4 then 4 else 0) + (if c5 then 2 - hv else 0) + (if c6 then 2 else 0) + (if c7 then 1 else 0) : ℕ) : ℤ) * w := by
          intro hv hhv c4 c5 c6 c7 w
          have : hv = 0 ∨ hv = 1 := by omega
          rcases this with rfl | rfl <;> cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> simp <;> ring
        rw [hbool h hbits.2.2.1 (b4 r) (b5 r) (b6 r) (b7 r) ((9 : ℤ) ^ r.val), hbHi r]
      have ht : (if flipTop (ordZeroCol 7) then deltaTopVal mode 7 * (9 : ℤ) ^ L else 0) +
          (if flipTop (ordZeroCol 8) then deltaTopVal mode 8 * (9 : ℤ) ^ L else 0) +
          (if flipTop (ordZeroCol 10) then deltaTopVal mode 10 * (9 : ℤ) ^ L else 0) +
          (if flipTop (ordZeroCol 11) then deltaTopVal mode 11 * (9 : ℤ) ^ L else 0) =
          (tHi : ℤ) * (9 : ℤ) ^ L := by
        change (if false then 0 * (9 : ℤ) ^ L else 0) +
          (if t5 then ((2 : ℤ) - (h : ℤ)) * (9 : ℤ) ^ L else 0) +
          (if t6 then 2 * (9 : ℤ) ^ L else 0) + (if t7 then 1 * (9 : ℤ) ^ L else 0) = _
        have hh01 : h = 0 ∨ h = 1 := by omega
        rcases hh01 with hh0 | hh1
        · have ht' : (if t5 then 2 else 0) + (if t6 then 2 else 0) + (if t7 then 1 else 0) = tHi := by
            simpa [hh0] using htHiEq
          rw [hh0]; cases t5 <;> cases t6 <;> cases t7 <;> simp at ht' ⊢ <;> rw [← ht'] <;> push_cast <;> ring
        · have ht' : (if t5 then 1 else 0) + (if t6 then 2 else 0) + (if t7 then 1 else 0) = tHi := by
            simpa [hh1] using htHiEq
          rw [hh1]; cases t5 <;> cases t6 <;> cases t7 <;> simp at ht' ⊢ <;> rw [← ht'] <;> push_cast <;> ring
      have hqZ : (∑ r : Fin L, (dHi r : ℤ) * (9 : ℤ) ^ r.val) + (tHi : ℤ) * (9 : ℤ) ^ L = (qHi : ℤ) := by
        exact_mod_cast hsumHi
      linarith
    linarith [h45, h69, hhi, hqHi_cast]

-- Main digit-rectangle realization theorem for ALL L >= 1 and mode < 20

theorem exists_pencil_rect {L : ℕ} (hL : 1 ≤ L) (word : Fin L → Fin 8)
    (hvalid : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x))
    {a b : ℕ} (hA_loss : rawDropLossA word = 1296 * a) (hB_loss : rawDropLossB word = 1296 * b)
    (mode : ℕ) (hm : mode < 20)
    (ha_le : 16 * a ≤ baseX L mode) (hb_le : 16 * b ≤ baseY L mode)
    (i j : ℕ) (hi : i ≤ baseI L) (hj : j ≤ baseJ L mode) :
    ∃ coeff : Fin (L + 1) → Fin 9 → K,
      Orthog.mass (pencilB (wordDirVec word) coeff (modeLamMat mode)) 0 0 =
        (baseX L mode - 16 * a) + 16 * (i + j) ∧
      B0Sum (wordDirVec word) coeff (modeLamMat mode) =
        (baseY L mode - 16 * b) + 16 * i ∧
      Orthog.mass (pencilB (wordDirVec word) coeff (modeLamMat mode)) (centralH (L + 1)) 1 +
        18 * (baseK L mode + j) =
        (baseX L mode - 16 * a) + 16 * (i + j) := by
  obtain ⟨flipLow, flipTop, ht0, ht1, ht4, hsum_u0, hsum_u1⟩ := exists_flip_sums hL mode hm i j hi hj
  let coeff := flipCoeff L mode flipLow flipTop
  refine ⟨coeff, ?_⟩
  let cP : ℕ := (4 * modeX mode + 8 * modeY mode) * baseP L
  have hdiff (k : Fin 12) :
      (ordRayZ (wordDirVec word) coeff (modeLamMat mode) k : ℤ) - (baseZ L mode k : ℤ) =
        rayFlipStep mode flipLow flipTop k := by
    have hbz : baseZ L mode k = ordRayZ (wordDirVec word) (baseCoeff L mode) (modeLamMat mode) k :=
      (ordRayZ_base_eq_rayTailVal word mode hm k).symm
    rw [hbz]
    exact ordRayZ_flip_diff word mode hm flipLow flipTop ht0 ht1 ht4 k
  have hsum12_expand (f : Fin 12 → ℤ) :
      (∑ k : Fin 12, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + 0))))))))))) = _
    ring
  have hZ_u0 : (∑ k : Fin 12, if k.val < 4 then ordRayZ (wordDirVec word) coeff (modeLamMat mode) k else 0) =
      (∑ k : Fin 12, if k.val < 4 then baseZ L mode k else 0) + i := by
    have hZ : ((∑ k : Fin 12, if k.val < 4 then ordRayZ (wordDirVec word) coeff (modeLamMat mode) k else 0 : ℕ) : ℤ) -
        ((∑ k : Fin 12, if k.val < 4 then baseZ L mode k else 0 : ℕ) : ℤ) = (i : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib, hsum12_expand]
      have hterm (k : Fin 12) :
          (if k.val < 4 then (ordRayZ (wordDirVec word) coeff (modeLamMat mode) k : ℤ) else 0) -
            (if k.val < 4 then (baseZ L mode k : ℤ) else 0) =
          if k.val < 4 then rayFlipStep mode flipLow flipTop k else 0 := by
        by_cases hk : k.val < 4 <;> simp [hk, hdiff k]
      simp only [hterm]
      norm_num
      linarith
    omega
  have hZ_u1 : (∑ k : Fin 12, if ¬k.val < 4 then ordRayZ (wordDirVec word) coeff (modeLamMat mode) k else 0) =
      (∑ k : Fin 12, if ¬k.val < 4 then baseZ L mode k else 0) + cP + j := by
    have hZ : ((∑ k : Fin 12, if ¬k.val < 4 then ordRayZ (wordDirVec word) coeff (modeLamMat mode) k else 0 : ℕ) : ℤ) -
        ((∑ k : Fin 12, if ¬k.val < 4 then baseZ L mode k else 0 : ℕ) : ℤ) = (cP : ℤ) + (j : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib, hsum12_expand]
      have hterm (k : Fin 12) :
          (if ¬k.val < 4 then (ordRayZ (wordDirVec word) coeff (modeLamMat mode) k : ℤ) else 0) -
            (if ¬k.val < 4 then (baseZ L mode k : ℤ) else 0) =
          if ¬k.val < 4 then rayFlipStep mode flipLow flipTop k else 0 := by
        by_cases hk : k.val < 4 <;> simp [hk, hdiff k]
      simp only [hterm]
      norm_num
      linarith
    omega
  have hZ_all : (∑ k : Fin 12, ordRayZ (wordDirVec word) coeff (modeLamMat mode) k) =
      (∑ k : Fin 12, baseZ L mode k) + cP + i + j := by
    have hsplit (f : Fin 12 → ℕ) : (∑ k : Fin 12, f k) =
        (∑ k : Fin 12, if k.val < 4 then f k else 0) + (∑ k : Fin 12, if ¬k.val < 4 then f k else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by by_cases hk : k.val < 4 <;> simp [hk]
    rw [hsplit, hsplit (baseZ L mode), hZ_u0, hZ_u1]; ring
  have hmass := pencilB_mass_eq word coeff (modeLamMat mode) (modeFree mode)
    (flipCoeff_col8 L mode flipLow flipTop) (modeLamMat_col8 mode)
    (modeLamMat_exc_spec mode hm) hvalid
  have hB0 := pencilB_B0_eq word coeff (modeLamMat mode)
    (flipCoeff_col8 L mode flipLow flipTop) (modeLamMat_col8 mode) hvalid
  have hcent := pencilB_central_eq word coeff (modeLamMat mode) (modeFree mode)
    (flipCoeff_col8 L mode flipLow flipTop) (modeLamMat_col8 mode)
    (modeLamMat_exc_spec mode hm)
  dsimp only at hmass hB0
  rw [hA_loss] at hmass
  rw [hB_loss] at hB0
  have hA_eq : Orthog.mass (pencilB (wordDirVec word) coeff (modeLamMat mode)) 0 0 =
      (baseX L mode - 16 * a) + 16 * (i + j) := by
    have hS1 (f : Fin 12 → ℕ) (S : ℕ) : (∑ k : Fin 12, (S + 8 * f k)) = 12 * S + 8 * ∑ k : Fin 12, f k := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    rw [hS1, hZ_all] at hmass
    have hbx : baseX L mode =
        9 ^ (L + 1 + 6) + 9 ^ 5 * geomH (L + 1) + 9 ^ 4 * (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) +
        2 * (9 ^ (L + 1 + 3 + if modeFree mode then 1 else 0) + 9 ^ 3 * geomH (L + 1) +
          9 ^ 2 * (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1))) +
        2 * (12 * (9 ^ (L + 1) + geomH (L + 1) + (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) / 9) +
          8 * ∑ k : Fin 12, baseZ L mode k) +
        16 * cP := by
      unfold baseX; dsimp only; rw [hS1]
    set P0 := 9 ^ (L + 1 + 6) + 9 ^ 5 * geomH (L + 1) + 9 ^ 4 * (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) +
      2 * (9 ^ (L + 1 + 3 + if modeFree mode then 1 else 0) + 9 ^ 3 * geomH (L + 1) +
        9 ^ 2 * (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)))
    set S0 := 9 ^ (L + 1) + geomH (L + 1) + (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) / 9
    set Z0 := ∑ k : Fin 12, baseZ L mode k
    set M0 := Orthog.mass (pencilB (wordDirVec word) coeff (modeLamMat mode)) 0 0
    have h1296 : 1296 * a = 81 * (16 * a) := by ring
    rw [h1296] at hmass
    change 81 * M0 + 81 * (16 * a) = 81 * (P0 + 2 * (12 * S0 + 8 * (Z0 + cP + i + j))) at hmass
    rw [hbx] at ha_le ⊢
    change 16 * a ≤ P0 + 2 * (12 * S0 + 8 * Z0) + 16 * cP at ha_le
    change M0 = (P0 + 2 * (12 * S0 + 8 * Z0) + 16 * cP - 16 * a) + 16 * (i + j)
    omega
  have hB0_eq : B0Sum (wordDirVec word) coeff (modeLamMat mode) =
      (baseY L mode - 16 * b) + 16 * i := by
    have hS4 (f : Fin 12 → ℕ) (S : ℕ) : (∑ k : Fin 12, if k.val < 4 then S + 8 * f k else 0) =
        4 * S + 8 * ∑ k : Fin 12, if k.val < 4 then f k else 0 := by
      have hterm (k : Fin 12) : (if k.val < 4 then S + 8 * f k else 0) =
          (if k.val < 4 then S else 0) + 8 * (if k.val < 4 then f k else 0) := by
        by_cases hk : k.val < 4 <;> simp [hk]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const,
        smul_eq_mul, mul_zero, add_zero]
      have hc4 : (Finset.univ.filter (fun k : Fin 12 => k.val < 4)).card = 4 := by decide +kernel
      rw [hc4]
    rw [hS4, hZ_u0] at hB0
    have hby : baseY L mode =
        9 ^ (L + 1 + 6) + 9 ^ 5 * geomH (L + 1) + 9 ^ 4 * (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) +
        2 * (4 * (9 ^ (L + 1) + geomH (L + 1) + (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) / 9) +
          8 * ∑ k : Fin 12, if k.val < 4 then baseZ L mode k else 0) := by
      unfold baseY; dsimp only; rw [hS4]
    set P1 := 9 ^ (L + 1 + 6) + 9 ^ 5 * geomH (L + 1) + 9 ^ 4 * (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1))
    set S0 := 9 ^ (L + 1) + geomH (L + 1) + (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) / 9
    set Zu := ∑ k : Fin 12, if k.val < 4 then baseZ L mode k else 0
    set B0 := B0Sum (wordDirVec word) coeff (modeLamMat mode)
    have h1296 : 1296 * b = 81 * (16 * b) := by ring
    rw [h1296] at hB0
    change 81 * B0 + 81 * (16 * b) = 81 * (P1 + 2 * (4 * S0 + 8 * (Zu + i))) at hB0
    rw [hby] at hb_le ⊢
    change 16 * b ≤ P1 + 2 * (4 * S0 + 8 * Zu) at hb_le
    change B0 = (P1 + 2 * (4 * S0 + 8 * Zu) - 16 * b) + 16 * i
    omega
  have hC_eq : Orthog.mass (pencilB (wordDirVec word) coeff (modeLamMat mode)) (centralH (L + 1)) 1 +
      18 * (baseK L mode + j) = (baseX L mode - 16 * a) + 16 * (i + j) := by
    rw [hA_eq, hZ_u1] at hcent
    unfold baseK; dsimp only [cP] at hcent ⊢
    have hKeq : (if modeFree mode = true then 9 ^ (L + 4) else 0) +
        ((∑ k : Fin 12, if ¬k.val < 4 then baseZ L mode k else 0) + (4 * modeX mode + 8 * modeY mode) * baseP L + j) =
        (if modeFree mode = true then 9 ^ (L + 4) else 0) +
        (∑ k : Fin 12, if ¬k.val < 4 then baseZ L mode k else 0) + (4 * modeX mode + 8 * modeY mode) * baseP L + j := by ring
    rw [hKeq] at hcent
    exact hcent
  exact ⟨hA_eq, hB0_eq, hC_eq⟩

-- Bridge Lib02.raySumAB / Lib02.raySumK / Lib02.closedAB / Lib02.closedK to baseX / baseY / baseK / baseI / baseJ

theorem raySumAB_eq_base (L mode : ℕ) (hm : mode < 20) :
    let rs := raySumAB L mode
    rs.1 = baseX L mode ∧ rs.2.1 = baseY L mode ∧ rs.2.2.1 = baseI L ∧ rs.2.2.2.1 = baseJ L mode := by
  have hbits := mode_bits_le mode hm
  let n := L + 1; let H := geomH n; let R := 11 ^ n - 9 ^ n - H; let S := 9 ^ n + H + R / 9
  have hloop : ∀ (m : ℕ) (hm12 : m ≤ 12),
      (raySumABLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) S m).1 =
        2 * (∑ k : Fin m, (S + 8 * baseZ L mode ⟨k.val, by omega⟩)) ∧
      (raySumABLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) S m).2.1 =
        2 * (∑ k : Fin m, if k.val < 4 then S + 8 * baseZ L mode ⟨k.val, by omega⟩ else 0) := by
    intro m hm12
    induction m with
    | zero => simp [raySumABLoop]
    | succ r ih =>
      unfold raySumABLoop; dsimp only
      have hih := ih (by omega)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      constructor
      · rw [hih.1]; unfold baseZ; ring
      · rw [hih.2]
        have hu : Nat.beq (getRayU r) 0 = true ↔ r < 4 := by
          have hfin : ∀ t : Fin 12, Nat.beq (getRayU t.val) 0 = true ↔ t.val < 4 := by decide +kernel
          exact hfin ⟨r, by omega⟩
        by_cases hr4 : r < 4
        · rw [ite_eq_left (hu.mpr hr4), ite_eq_left hr4]; unfold baseZ; ring
        · rw [ite_eq_right (fun h => hr4 (hu.mp h)), ite_eq_right hr4]; ring
  have hl12 := hloop 12 le_rfl
  have hl1 : (raySumABLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) S 12).1 =
      2 * ∑ k : Fin 12, (S + 8 * baseZ L mode k) := hl12.1
  have hl2 : (raySumABLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) S 12).2.1 =
      2 * ∑ k : Fin 12, if k.val < 4 then S + 8 * baseZ L mode k else 0 := hl12.2
  have hQ : (if Nat.beq (modeH mode) 1 = true then 5 * 9 ^ L - 1 else 5 * 9 ^ L + 9 * baseP L) =
      (9 - modeH mode) * baseP L + (5 - modeH mode) * 9 ^ L := by
    have hP8 := eight_mul_baseP L
    have hh01 : modeH mode = 0 ∨ modeH mode = 1 := by omega
    rcases hh01 with hh0 | hh1
    · rw [hh0]; simp only [show Nat.beq 0 1 = false by decide, Bool.false_eq_true, ↓reduceIte,
        Nat.sub_zero]; ring
    · rw [hh1]; simp only [show Nat.beq 1 1 = true by decide, ↓reduceIte]
      omega
  refine ⟨?_, ?_, rfl, ?_⟩
  · change (9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R +
        2 * (9 ^ (n + 3 + if modeFree mode then 1 else 0) + 9 ^ 3 * H + 9 ^ 2 * R) +
        (raySumABLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) S 12).1 +
        16 * ((4 * modeX mode + 8 * modeY mode) * baseP L)) =
      baseX L mode
    rw [hl1]; rfl
  · change (9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R +
        (raySumABLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) S 12).2.1) =
      baseY L mode
    rw [hl2]; rfl
  · change ((if Nat.beq (modeH mode) 1 = true then 5 * 9 ^ L - 1 else 5 * 9 ^ L + 9 * baseP L) -
        (4 * modeX mode + 8 * modeY mode) * baseP L -
        (2 * (1 - modeX mode) + 4 * (1 - modeY mode)) * baseP L) = baseJ L mode
    rw [hQ]; rfl

theorem raySumK_eq_base (L mode : ℕ) (_hm : mode < 20) :
    (raySumK L mode).1 = baseK L mode := by
  have hloop : ∀ (m : ℕ) (hm12 : m ≤ 12),
      (raySumKLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) m).1 =
        ∑ k : Fin m, if ¬k.val < 4 then baseZ L mode ⟨k.val, by omega⟩ else 0 := by
    intro m hm12
    induction m with
    | zero => simp [raySumKLoop]
    | succ r ih =>
      unfold raySumKLoop; dsimp only
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hu : Nat.beq (getRayU r) 0 = true ↔ r < 4 := by
        have hfin : ∀ t : Fin 12, Nat.beq (getRayU t.val) 0 = true ↔ t.val < 4 := by decide +kernel
        exact hfin ⟨r, by omega⟩
      by_cases hr4 : r < 4
      · rw [ite_eq_left (hu.mpr hr4), ite_eq_right (not_not.mpr hr4), add_zero]
        exact ih (by omega)
      · rw [ite_eq_right (fun h => hr4 (hu.mp h)), ite_eq_left hr4, ih (by omega)]; rfl
  have hl12 : (raySumKLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) 12).1 =
      ∑ k : Fin 12, if ¬k.val < 4 then baseZ L mode k else 0 := hloop 12 le_rfl
  change ((raySumKLoop L (modeX mode) (modeY mode) (modeH mode) (modeZ mode) 12).1 +
      (4 * modeX mode + 8 * modeY mode) * baseP L +
      if modeFree mode = true then 9 ^ (L + 1 + 3) else 0) = baseK L mode
  rw [hl12]
  unfold baseK
  have hpow : L + 1 + 3 = L + 4 := by omega
  rw [hpow]; ring

theorem closedAB_eq_base (L mode : ℕ) (hL : 5 ≤ L) (hL' : L ≤ 10) (hm : mode < 20) :
    closedAB L mode = (baseX L mode, baseY L mode, baseI L, baseJ L mode) ∧
    closedK L mode = baseK L mode := by
  have hchk := closedAB_eq_raySum L mode hL hL' hm
  unfold checkBaseMode at hchk
  simp only [Bool.and_eq_true] at hchk
  have hrs := raySumAB_eq_base L mode hm
  have hrk := raySumK_eq_base L mode hm
  have h1 : (closedAB L mode).1 = baseX L mode := (Nat.eq_of_beq_eq_true hchk.1.1.1.1.1.2).symm.trans hrs.1
  have h2 : (closedAB L mode).2.1 = baseY L mode := (Nat.eq_of_beq_eq_true hchk.1.1.1.1.2).symm.trans hrs.2.1
  have h3 : (closedAB L mode).2.2.1 = baseI L := (Nat.eq_of_beq_eq_true hchk.1.1.1.2).symm.trans hrs.2.2.1
  have h4 : (closedAB L mode).2.2.2 = baseJ L mode := (Nat.eq_of_beq_eq_true hchk.1.1.2).symm.trans hrs.2.2.2
  have hK : closedK L mode = baseK L mode := (Nat.eq_of_beq_eq_true hchk.1.2).symm.trans hrk
  exact ⟨Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)), hK⟩

end Eq6AndModes

section PublicExports
open scoped Classical

-- Section 6: Public HasCount wrappers (F/E/U-prime, U-norm/Sec 8, C-central) and L >= 1 all-zero bounds

theorem hasCount_upper_extra_prime {L : ℕ} (hL : 1 ≤ L) (word : Fin L → Fin 8)
    (hvalid : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x))
    {a b : ℕ} (hA_loss : rawDropLossA word = 1296 * a) (hB_loss : rawDropLossB word = 1296 * b)
    (mode : ℕ) (hm : mode < 20)
    (ha_le : 16 * a ≤ baseX L mode) (hb_le : 16 * b ≤ baseY L mode)
    (r f : ℕ) (hr6 : r % 6 = 3) (hf : Odd f) (h9f : 9 * f < r)
    (hq : (1 + f * (r - 9 * f)).Prime)
    (i j : ℕ) (hi : i ≤ baseI L) (hj : j ≤ baseJ L mode) :
    HasCount ((r - 8 * f) * (baseX L mode - 16 * a) + 8 * f * (baseY L mode - 16 * b) +
      16 * (r * i + (r - 8 * f) * j)) := by
  obtain ⟨coeff, hA, hB0, _⟩ :=
    exists_pencil_rect hL word hvalid hA_loss hB_loss mode hm ha_le hb_le i j hi hj
  let m := r / 3
  have hr3m : r = 3 * m := by omega
  have hmOdd : Odd m := Nat.odd_iff.mpr (by omega)
  have hlt : 3 * f < m := by omega
  have hq' : (1 + 3 * f * (m - 3 * f)).Prime := by
    have heq : 1 + 3 * f * (m - 3 * f) = 1 + f * (r - 9 * f) := by
      have : 3 * (m - 3 * f) = r - 9 * f := by omega
      rw [← this]; ring
    rwa [heq]
  have hc := hasCount_prime_aux_extra
    (pencilB (wordDirVec word) coeff (modeLamMat mode))
    (uVec (L + 1)) (uVec_ne_zero (L + 1))
    (pencilB_alt (wordDirVec word) coeff (modeLamMat mode))
    m f hmOdd hf hlt hq' hA hB0
  have heq_t : (3 * m - 8 * f) * ((baseX L mode - 16 * a) + 16 * (i + j)) +
      8 * f * ((baseY L mode - 16 * b) + 16 * i) =
      (r - 8 * f) * (baseX L mode - 16 * a) + 8 * f * (baseY L mode - 16 * b) +
        16 * (r * i + (r - 8 * f) * j) := by
    rw [← hr3m]
    have hle : 8 * f ≤ r := by omega
    zify [hle]; ring
  rwa [heq_t] at hc

theorem hasCount_upper_extra_norm {L : ℕ} (hL : 1 ≤ L) (word : Fin L → Fin 8)
    (hvalid : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x))
    {a b : ℕ} (hA_loss : rawDropLossA word = 1296 * a) (hB_loss : rawDropLossB word = 1296 * b)
    (mode : ℕ) (hm : mode < 20)
    (ha_le : 16 * a ≤ baseX L mode) (hb_le : 16 * b ≤ baseY L mode)
    (U V0 : ℕ) (hs1 : 1 < U * U + 3 * V0 * V0) (hcop : Nat.Coprime (U * U + 3 * V0 * V0) 6)
    (i j : ℕ) (hi : i ≤ baseI L) (hj : j ≤ baseJ L mode) :
    let s := U * U + 3 * V0 * V0
    HasCount (s * (baseX L mode - 16 * a) + 8 * (baseY L mode - 16 * b) +
      16 * ((s + 8) * i + s * j)) := by
  intro s
  obtain ⟨coeff, hA, hB0, _⟩ :=
    exists_pencil_rect hL word hvalid hA_loss hB_loss mode hm ha_le hb_le i j hi hj
  have hc := hasCount_norm_aux_extra
    (pencilB (wordDirVec word) coeff (modeLamMat mode))
    (uVec (L + 1)) (uVec_ne_zero (L + 1))
    (pencilB_alt (wordDirVec word) coeff (modeLamMat mode))
    U V0 hs1 hcop hA hB0
  have heq_t : s * ((baseX L mode - 16 * a) + 16 * (i + j)) + 8 * ((baseY L mode - 16 * b) + 16 * i) =
      s * (baseX L mode - 16 * a) + 8 * (baseY L mode - 16 * b) + 16 * ((s + 8) * i + s * j) := by ring
  rwa [heq_t] at hc

theorem hasCount_upper_central_prime {L : ℕ} (hL : 1 ≤ L) (word : Fin L → Fin 8)
    (hvalid : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec word) x))
    {a b : ℕ} (hA_loss : rawDropLossA word = 1296 * a) (hB_loss : rawDropLossB word = 1296 * b)
    (mode : ℕ) (hm : mode < 20)
    (ha_le : 16 * a ≤ baseX L mode) (hb_le : 16 * b ≤ baseY L mode)
    (hK_le : 16 * baseK L mode ≤ baseX L mode - 16 * a)
    (m f : ℕ) (hmOdd : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    (i j : ℕ) (hi : i ≤ baseI L) (hj : j ≤ baseJ L mode) :
    let X := baseX L mode - 16 * a
    let Yp := X - 16 * baseK L mode
    HasCount ((m - 3 * f) * X + 3 * f * Yp + 16 * (m * i + (m - 3 * f) * j)) := by
  intro X Yp
  obtain ⟨coeff, hA, _, hC⟩ :=
    exists_pencil_rect hL word hvalid hA_loss hB_loss mode hm ha_le hb_le i j hi hj
  have hA_cent : Orthog.mass (pencilB (wordDirVec word) coeff (modeLamMat mode)) (centralH (L + 1)) 0 =
      X + 16 * (i + j) := by
    rw [Orthog.mass_zero (dualW (L + 1)), ← Orthog.mass_zero (dualW (L + 1)) _ 0]; exact hA
  refine hasCount_prime_aux_central
    (pencilB (wordDirVec word) coeff (modeLamMat mode)) (centralH (L + 1))
    (pencilB_alt (wordDirVec word) coeff (modeLamMat mode)) (Or.inr (centralH_ne_zero (L + 1)))
    m f hmOdd hf hlt hq hA_cent hC ?_
  have h3fm : 3 * f ≤ m := by omega
  dsimp only [X, Yp]
  zify [hK_le, h3fm]
  ring

-- Verified Lib02 word wrappers (5 <= L <= 10, mode < 20, wid < wordCount L)

theorem hasCount_upper_word_extra_prime {L mode wid : ℕ}
    (hL : 5 ≤ L) (hL' : L ≤ 10) (hm : mode < 20) (hwid : wid < wordCount L)
    (ha_le : 16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1)
    (hb_le : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1)
    (r f : ℕ) (hr6 : r % 6 = 3) (hf : Odd f) (h9f : 9 * f < r)
    (hq : (1 + f * (r - 9 * f)).Prime)
    (i j : ℕ) (hi : i ≤ (closedAB L mode).2.2.1) (hj : j ≤ (closedAB L mode).2.2.2) :
    let entry := wordLossEntry (wordLossTable L) wid
    let X := (closedAB L mode).1 - 16 * wordLossA entry
    let Y := (closedAB L mode).2.1 - 16 * wordLossB entry
    HasCount ((r - 8 * f) * X + 8 * f * Y + 16 * (r * i + (r - 8 * f) * j)) := by
  have hcl := (closedAB_eq_base L mode hL hL' hm).1
  have hwl := wordLoss_sound L wid hL hL' hwid
  rw [hcl] at ha_le hb_le hi hj ⊢
  exact hasCount_upper_extra_prime (by omega) _ hwl.1 hwl.2.1 hwl.2.2 mode hm
    ha_le hb_le r f hr6 hf h9f hq i j hi hj

theorem hasCount_upper_word_extra_norm {L mode wid : ℕ}
    (hL : 5 ≤ L) (hL' : L ≤ 10) (hm : mode < 20) (hwid : wid < wordCount L)
    (ha_le : 16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1)
    (hb_le : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1)
    (U V0 : ℕ) (hs1 : 1 < U * U + 3 * V0 * V0) (hcop : Nat.Coprime (U * U + 3 * V0 * V0) 6)
    (i j : ℕ) (hi : i ≤ (closedAB L mode).2.2.1) (hj : j ≤ (closedAB L mode).2.2.2) :
    let entry := wordLossEntry (wordLossTable L) wid
    let X := (closedAB L mode).1 - 16 * wordLossA entry
    let Y := (closedAB L mode).2.1 - 16 * wordLossB entry
    let s := U * U + 3 * V0 * V0
    HasCount (s * X + 8 * Y + 16 * ((s + 8) * i + s * j)) := by
  have hcl := (closedAB_eq_base L mode hL hL' hm).1
  have hwl := wordLoss_sound L wid hL hL' hwid
  rw [hcl] at ha_le hb_le hi hj ⊢
  exact hasCount_upper_extra_norm (by omega) _ hwl.1 hwl.2.1 hwl.2.2 mode hm
    ha_le hb_le U V0 hs1 hcop i j hi hj

theorem hasCount_upper_word_central_prime {L mode wid : ℕ}
    (hL : 5 ≤ L) (hL' : L ≤ 10) (hm : mode < 20) (hwid : wid < wordCount L)
    (ha_le : 16 * wordLossA (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).1)
    (hb_le : 16 * wordLossB (wordLossEntry (wordLossTable L) wid) ≤ (closedAB L mode).2.1)
    (hK_le : 16 * closedK L mode ≤ (closedAB L mode).1 - 16 * wordLossA (wordLossEntry (wordLossTable L) wid))
    (m f : ℕ) (hmOdd : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    (i j : ℕ) (hi : i ≤ (closedAB L mode).2.2.1) (hj : j ≤ (closedAB L mode).2.2.2) :
    let entry := wordLossEntry (wordLossTable L) wid
    let X := (closedAB L mode).1 - 16 * wordLossA entry
    let Yp := X - 16 * closedK L mode
    HasCount ((m - 3 * f) * X + 3 * f * Yp + 16 * (m * i + (m - 3 * f) * j)) := by
  have hcl := closedAB_eq_base L mode hL hL' hm
  have hwl := wordLoss_sound L wid hL hL' hwid
  rw [hcl.1] at ha_le hb_le hK_le hi hj ⊢
  rw [hcl.2] at hK_le ⊢
  exact hasCount_upper_central_prime (by omega) _ hwl.1 hwl.2.1 hwl.2.2 mode hm
    ha_le hb_le hK_le m f hmOdd hf hlt hq i j hi hj

-- All-zero-word L >= 1 family and exact arithmetic bounds for the L >= 11 infinite tail

def allZeroX (L : ℕ) : ℕ := baseX L 0
def allZeroY (L : ℕ) : ℕ := baseY L 0

theorem hasCount_upper_allzero_norm {L : ℕ} (hL : 1 ≤ L)
    (U V0 : ℕ) (hs1 : 1 < U * U + 3 * V0 * V0) (hcop : Nat.Coprime (U * U + 3 * V0 * V0) 6)
    (i j : ℕ) (hi : i ≤ 9 * ((9 ^ L - 1) / 8) + 3 * 9 ^ L)
    (hj : j ≤ 3 * ((9 ^ L - 1) / 8) + 5 * 9 ^ L) :
    let s := U * U + 3 * V0 * V0
    HasCount (s * allZeroX L + 8 * allZeroY L + 16 * ((s + 8) * i + s * j)) := by
  intro s
  let w0 : Fin L → Fin 8 := fun _ => 0
  have hvalid0 : ∀ x : Fin (L + 1) → K, (dropIdxSet x).Nonempty →
      validDirSet (dropDirSet (wordDirVec w0) x) := by
    intro x hx
    have hS : dropDirSet (wordDirVec w0) x = {0} := by
      ext t; simp only [dropDirSet, Finset.mem_image, Finset.mem_singleton]
      constructor
      · rintro ⟨r, _, rfl⟩; refine Fin.cases rfl (fun _ => rfl) r
      · rintro rfl; rcases hx with ⟨r, hr⟩; exact ⟨r, hr, Fin.cases rfl (fun _ => rfl) r⟩
    rw [hS]; unfold validDirSet; refine ⟨by simp, by simp, ?_, ?_⟩
    · have : ({0} : Finset (Fin 8)).filter (fun s : Fin 8 => s.val % 3 = 1) = ∅ := by
        ext t; simp; rintro rfl; decide
      rw [this]; simp
    · have : ({0} : Finset (Fin 8)).filter (fun s : Fin 8 => s.val % 3 = 2) = ∅ := by
        ext t; simp; rintro rfl; decide
      rw [this]; simp
  have hloss := rawDropLoss_allzero L
  have hj0 : j ≤ baseJ L 0 := by
    unfold baseJ baseP
    have h0 : modeFree 0 = false ∧ modeX 0 = 0 ∧ modeY 0 = 0 ∧ modeH 0 = 0 := by decide
    simp only [h0.2.1, h0.2.2.1, h0.2.2.2, mul_zero, add_zero, Nat.sub_zero, mul_one]
    omega
  have hc := hasCount_upper_extra_norm hL w0 hvalid0
    (show rawDropLossA w0 = 1296 * 0 by simpa using hloss.1)
    (show rawDropLossB w0 = 1296 * 0 by simpa using hloss.2)
    0 (by decide) (by simp) (by simp) U V0 hs1 hcop i j hi hj0
  simpa only [allZeroX, allZeroY, mul_zero, Nat.sub_zero] using hc

theorem allzero_X_ge (L : ℕ) : 9 ^ 7 * 9 ^ L ≤ allZeroX L := by
  unfold allZeroX baseX
  dsimp only
  have hpow : 9 ^ 7 * 9 ^ L = 9 ^ (L + 1 + 6) := by rw [← pow_add]; congr 1; omega
  omega

theorem allzero_Y_pos (L : ℕ) : 0 < allZeroY L := by
  unfold allZeroY baseY
  dsimp only
  have h1 : 0 < 9 ^ (L + 1 + 6) := by positivity
  omega

theorem allzero_Y_le_X (L : ℕ) : allZeroY L ≤ allZeroX L := by
  unfold allZeroY allZeroX baseY baseX
  dsimp only
  have hsum : (∑ k : Fin 12, if k.val < 4 then
        9 ^ (L + 1) + geomH (L + 1) + (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) / 9 + 8 * baseZ L 0 k else 0) ≤
      ∑ k : Fin 12,
        (9 ^ (L + 1) + geomH (L + 1) + (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) / 9 + 8 * baseZ L 0 k) :=
    Finset.sum_le_sum fun k _ => by by_cases hk : k.val < 4 <;> simp [hk]
  omega

private theorem geomH_even (n : ℕ) : Even (geomH n) := by
  have h7 : 7 * geomH n = 2 * (9 ^ n - 2 ^ n) := by
    cases n with
    | zero => simp [geomH]
    | succ m =>
      have hsum := geomH_eq_sum (m + 1)
      have h7s : 7 * (∑ j : Fin (m + 1), 2 ^ (m + 1 - j.val) * 9 ^ j.val) = 2 * (9 ^ (m + 1) - 2 ^ (m + 1)) := by
        clear hsum
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Fin.sum_univ_castSucc]
          have hstep : (∑ j : Fin (r + 1), 2 ^ (r + 2 - j.castSucc.val) * 9 ^ j.castSucc.val) =
              2 * ∑ j : Fin (r + 1), 2 ^ (r + 1 - j.val) * 9 ^ j.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have heq : r + 2 - j.val = (r + 1 - j.val) + 1 := by omega
            simp only [Fin.val_castSucc, heq, pow_succ]; ring
          rw [hstep, mul_add, ← mul_assoc, mul_comm 7 2, mul_assoc, ih]
          simp only [Fin.val_last, show r + 2 - (r + 1) = 1 by omega, pow_one]
          have hle1 : 2 ^ (r + 1) ≤ 9 ^ (r + 1) := Nat.pow_le_pow_left (by decide) _
          have hle2 : 2 ^ (r + 2) ≤ 9 ^ (r + 2) := Nat.pow_le_pow_left (by decide) _
          zify [hle1, hle2]; rw [pow_succ, pow_succ]; ring
      rw [hsum]; exact h7s
  rw [Nat.even_iff]; omega

theorem allzero_X_odd (L : ℕ) : Odd (allZeroX L) := by
  unfold allZeroX baseX
  dsimp only
  have hHev : geomH (L + 1) % 2 = 0 := Nat.even_iff.mp (geomH_even (L + 1))
  have h11 : 11 ^ (L + 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 11).pow)
  have h9 : 9 ^ (L + 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 9).pow)
  have h97 : 9 ^ (L + 1 + 6) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 9).pow)
  have hle : 9 ^ (L + 1) + geomH (L + 1) ≤ 11 ^ (L + 1) := by
    have := sum_drop_nine_pow (L + 1); omega
  have hRev : (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) % 2 = 0 := by omega
  rw [Nat.odd_iff]; omega

theorem allzero_Y_odd (L : ℕ) : Odd (allZeroY L) := by
  unfold allZeroY baseY
  dsimp only
  have hHev : geomH (L + 1) % 2 = 0 := Nat.even_iff.mp (geomH_even (L + 1))
  have h11 : 11 ^ (L + 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 11).pow)
  have h9 : 9 ^ (L + 1) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 9).pow)
  have h97 : 9 ^ (L + 1 + 6) % 2 = 1 := Nat.odd_iff.mp ((by decide : Odd 9).pow)
  have hle : 9 ^ (L + 1) + geomH (L + 1) ≤ 11 ^ (L + 1) := by
    have := sum_drop_nine_pow (L + 1); omega
  have hRev : (11 ^ (L + 1) - 9 ^ (L + 1) - geomH (L + 1)) % 2 = 0 := by omega
  rw [Nat.odd_iff]; omega

private theorem baseZ_le_nine_add_H (L mode : ℕ) (hm : mode < 20) (k : Fin 12) :
    baseZ L mode k ≤ 9 ^ (L + 1) + geomH (L + 1) := by
  unfold baseZ
  rw [← ordRayZ_base_eq_rayTailVal (fun _ : Fin L => (0 : Fin 8)) mode hm k]
  unfold ordRayZ
  have h1 : (if lamVec (modeLamMat mode) (ordRay k) ⟨(ordZeroCol k).val, by omega⟩ = 0 then 9 ^ (L + 1) else 0) ≤
      9 ^ (L + 1) := by
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  have h2 : (∑ j : Fin (L + 1), 9 ^ j.val *
        (Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x j ∧ rEffNoDrop (wordDirVec (fun _ : Fin L => (0 : Fin 8))) (baseCoeff L mode)
            (modeLamMat mode) x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0)).card) ≤
      geomH (L + 1) := by
    rw [geomH_eq_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hsub : (Finset.univ.filter (fun x : Fin (L + 1) → K =>
          isNoDropNZ x j ∧ rEffNoDrop (wordDirVec (fun _ : Fin L => (0 : Fin 8))) (baseCoeff L mode)
            (modeLamMat mode) x (ordRay k) j ⟨(ordZeroCol k).val, by omega⟩ = 0)).card ≤
        (Finset.univ.filter (fun x : Fin (L + 1) → K => isNoDropNZ x j)).card :=
      Finset.card_le_card (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
    have hnd_card : (Finset.univ.filter (fun x : Fin (L + 1) → K => isNoDropNZ x j)).card = 2 ^ (L + 1 - j.val) := by
      let e : {x : Fin (L + 1) → K // isNoDropNZ x j} ≃ (Fin (L + 1 - j.val) → NZK) :=
        { toFun := fun x t => ⟨x.1 ⟨j.val + t.val, by omega⟩, x.2.2 _ (by show j.val ≤ j.val + t.val; omega)⟩
          invFun := fun f => ⟨fun i => if h : j.val ≤ i.val then (f ⟨i.val - j.val, by omega⟩).1 else 0,
            fun i hi => by
              dsimp only
              have hge : ¬j.val ≤ i.val := by have : i.val < j.val := hi; omega
              rw [dite_eq_right hge],
            fun i hi => by
              dsimp only
              have hle : j.val ≤ i.val := hi
              rw [dite_eq_left hle]; exact (f _).2⟩
          left_inv := fun x => by
            apply Subtype.ext; ext i; dsimp only
            by_cases h : j.val ≤ i.val
            · rw [dite_eq_left h]; exact congrArg x.1 (Fin.ext (by dsimp only; omega))
            · rw [dite_eq_right h]; exact (x.2.1 i (by show i.val < j.val; omega)).symm
          right_inv := fun f => by
            ext t; change (if h : j.val ≤ j.val + t.val then (f ⟨j.val + t.val - j.val, _⟩).1 else 0) = (f t).1
            rw [dite_eq_left (by omega)]
            exact congrArg (fun u => (f u).1) (Fin.ext (by show j.val + t.val - j.val = t.val; omega)) }
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_pi]
      simp only [Nat.card_eq_fintype_card, card_nzk, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm (2 ^ (L + 1 - j.val))]
    exact Nat.mul_le_mul_left _ (hnd_card ▸ hsub)
  dsimp only
  exact Nat.add_le_add h1 h2

private theorem three_allZeroX_identity (L : ℕ) :
    let N := 9 ^ L
    let H := geomH (L + 1)
    let b := 3 * (9 ^ 7 + 2 * 9 ^ 4) - 9 * 20177
    3 * allZeroX L =
      20177 * 11 ^ (L + 1) + b * N + (3 * (9 ^ 5 + 2 * 9 ^ 3) - 20177) * H +
        3 * (24 * (9 * N + H) + 16 * ∑ k : Fin 12, baseZ L 0 k) := by
  intro N H b
  let n := L + 1
  let R := 11 ^ n - 9 ^ n - H
  have hR_sum : R + 9 ^ n + H = 11 ^ n := by
    have hsd := sum_drop_nine_pow (L + 1)
    have hle : 9 ^ (L + 1) + geomH (L + 1) ≤ 11 ^ (L + 1) := by omega
    dsimp only [R, H, n]; omega
  have h9R : 9 * (R / 9) = R := by
    have hdiv : 9 ∣ R := by
      have hdrop : (∑ x ∈ Finset.univ.filter (fun x : Fin (L + 1) → K => (dropIdxSet x).Nonempty),
          9 ^ (zeroIdxSet x).card) = R := by
        have hsd := sum_drop_nine_pow (L + 1); dsimp only [R, H, n]; omega
      rw [← hdrop]
      refine Finset.dvd_sum fun x hx => ?_
      rcases (Finset.mem_filter.mp hx).2 with ⟨i0, hi0⟩
      have hz1 : 1 ≤ (zeroIdxSet x).card :=
        Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, (Finset.mem_filter.mp hi0).2.1⟩⟩
      exact dvd_pow_self 9 (by omega)
    exact Nat.mul_div_cancel' hdiv
  have h9n : 9 ^ n = 9 * N := by dsimp only [n, N]; rw [pow_succ]; ring
  have h9n6 : 9 ^ (n + 6) = 9 ^ 7 * N := by dsimp only [n, N]; rw [show L + 1 + 6 = L + 7 by omega, pow_add]; ring
  have h9n3 : 9 ^ (n + 3) = 9 ^ 4 * N := by dsimp only [n, N]; rw [show L + 1 + 3 = L + 4 by omega, pow_add]; ring
  have h0 : modeFree 0 = false ∧ modeX 0 = 0 ∧ modeY 0 = 0 := by decide
  unfold allZeroX baseX
  simp only [h0.1, h0.2.1, h0.2.2, Bool.false_eq_true, ↓reduceIte, add_zero, mul_zero, zero_mul]
  have hS12 : (∑ k : Fin 12, (9 ^ n + H + R / 9 + 8 * baseZ L 0 k)) =
      12 * (9 ^ n + H + R / 9) + 8 * ∑ k : Fin 12, baseZ L 0 k := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
  change 3 * (9 ^ (n + 6) + 9 ^ 5 * H + 9 ^ 4 * R +
      2 * (9 ^ (n + 3) + 9 ^ 3 * H + 9 ^ 2 * R) +
      2 * (∑ k : Fin 12, (9 ^ n + H + R / 9 + 8 * baseZ L 0 k))) = _
  rw [hS12, h9n6, h9n3, h9n]
  have h11 : 11 ^ (L + 1) = R + 9 * N + H := by rw [← hR_sum, h9n]
  rw [h11]
  have hR24 : 3 * (2 * (12 * (R / 9))) = 8 * R := by omega
  dsimp only [b]
  omega

theorem allzero_X_lower (L : ℕ) :
    3 * (4700000 * 9 ^ L) + 20177 * 11 ^ (L + 1) ≤ 3 * allZeroX L := by
  have hid := three_allZeroX_identity L
  dsimp only at hid
  rw [hid]
  omega

theorem allzero_X_upper (L : ℕ) :
    3 * allZeroX L ≤ 3 * (4880000 * 9 ^ L) + 20177 * 11 ^ (L + 1) := by
  have hid := three_allZeroX_identity L
  dsimp only at hid
  have h7H : 7 * geomH (L + 1) ≤ 18 * 9 ^ L := by
    have h7 : 7 * geomH (L + 1) = 2 * (9 ^ (L + 1) - 2 ^ (L + 1)) := by
      have hge := geomH_eq_sum (L + 1)
      have h7s : 7 * (∑ j : Fin (L + 1), 2 ^ (L + 1 - j.val) * 9 ^ j.val) = 2 * (9 ^ (L + 1) - 2 ^ (L + 1)) := by
        clear hid hge
        induction L with
        | zero => simp
        | succ r ih =>
          rw [Fin.sum_univ_castSucc]
          have hstep : (∑ j : Fin (r + 1), 2 ^ (r + 2 - j.castSucc.val) * 9 ^ j.castSucc.val) =
              2 * ∑ j : Fin (r + 1), 2 ^ (r + 1 - j.val) * 9 ^ j.val := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            have heq : r + 2 - j.val = (r + 1 - j.val) + 1 := by omega
            simp only [Fin.val_castSucc, heq, pow_succ]; ring
          rw [hstep, mul_add, ← mul_assoc, mul_comm 7 2, mul_assoc, ih]
          simp only [Fin.val_last, show r + 2 - (r + 1) = 1 by omega, pow_one]
          have hle1 : 2 ^ (r + 1) ≤ 9 ^ (r + 1) := Nat.pow_le_pow_left (by decide) _
          have hle2 : 2 ^ (r + 2) ≤ 9 ^ (r + 2) := Nat.pow_le_pow_left (by decide) _
          zify [hle1, hle2]; rw [pow_succ, pow_succ]; ring
      rw [hge]; exact h7s
    have h9 : 9 ^ (L + 1) = 9 * 9 ^ L := by rw [pow_succ]; ring
    calc 7 * geomH (L + 1) = 2 * (9 ^ (L + 1) - 2 ^ (L + 1)) := h7
      _ ≤ 2 * 9 ^ (L + 1) := Nat.mul_le_mul_left 2 (Nat.sub_le _ _)
      _ = 18 * 9 ^ L := by rw [h9]; ring
  have hsumZ : (∑ k : Fin 12, baseZ L 0 k) ≤ 12 * (9 * 9 ^ L + geomH (L + 1)) := by
    have h9 : 9 ^ (L + 1) = 9 * 9 ^ L := by rw [pow_succ]; ring
    calc (∑ k : Fin 12, baseZ L 0 k)
        ≤ ∑ _k : Fin 12, (9 ^ (L + 1) + geomH (L + 1)) :=
          Finset.sum_le_sum fun k _ => baseZ_le_nine_add_H L 0 (by decide) k
      _ = 12 * (9 * 9 ^ L + geomH (L + 1)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h9]
  have hc1 : 3 * (9 ^ 7 + 2 * 9 ^ 4) - 9 * 20177 = 14206680 := by decide
  have hc2 : 3 * (9 ^ 5 + 2 * 9 ^ 3) - 20177 = 161344 := by decide
  rw [hc1, hc2] at hid
  have h7ineq : 7 * (3 * allZeroX L) ≤ 7 * (3 * (4880000 * 9 ^ L) + 20177 * 11 ^ (L + 1)) := by
    linarith [hid, h7H, hsumZ]
  exact Nat.le_of_mul_le_mul_left h7ineq (by decide)

end PublicExports

end OddSpectrum.Upper.Block11D
