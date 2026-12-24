import Conjectures.Kourovka.OddClassSpectrum.Block5D
import Conjectures.Kourovka.OddClassSpectrum.Mid.Proof
import Conjectures.Kourovka.OddClassSpectrum.Dig.Shared03
import Conjectures.Kourovka.OddClassSpectrum.Dig.W01
import Conjectures.Kourovka.OddClassSpectrum.Dig.W02
import Conjectures.Kourovka.OddClassSpectrum.Dig.W03
import Conjectures.Kourovka.OddClassSpectrum.Dig.W04
import Conjectures.Kourovka.OddClassSpectrum.Dig.W05
import Conjectures.Kourovka.OddClassSpectrum.Dig.W06
import Conjectures.Kourovka.OddClassSpectrum.Dig.W07
import Conjectures.Kourovka.OddClassSpectrum.Dig.W08
import Conjectures.Kourovka.OddClassSpectrum.Dig.W09
import Conjectures.Kourovka.OddClassSpectrum.Dig.W10
import Conjectures.Kourovka.OddClassSpectrum.Dig.W11
import Conjectures.Kourovka.OddClassSpectrum.Dig.W12
import Conjectures.Kourovka.OddClassSpectrum.Dig.W13
import Conjectures.Kourovka.OddClassSpectrum.Dig.W14
import Conjectures.Kourovka.OddClassSpectrum.Dig.W15
import Conjectures.Kourovka.OddClassSpectrum.Dig.W16
import Conjectures.Kourovka.OddClassSpectrum.Dig.W17
import Conjectures.Kourovka.OddClassSpectrum.Dig.W18
import Conjectures.Kourovka.OddClassSpectrum.Dig.W19
import Conjectures.Kourovka.OddClassSpectrum.Dig.W20
import Conjectures.Kourovka.OddClassSpectrum.Dig.W21
import Conjectures.Kourovka.OddClassSpectrum.Dig.W22
import Conjectures.Kourovka.OddClassSpectrum.Dig.W23
import Conjectures.Kourovka.OddClassSpectrum.Dig.W24
import Conjectures.Kourovka.OddClassSpectrum.Dig.W25
import Conjectures.Kourovka.OddClassSpectrum.Dig.W26
import Conjectures.Kourovka.OddClassSpectrum.Dig.W27
import Conjectures.Kourovka.OddClassSpectrum.Dig.W28
import Conjectures.Kourovka.OddClassSpectrum.Dig.W29

open BigOperators Finset

namespace OddSpectrum.Dig

-- Sec 0: Bitwise helpers

@[local simp] private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[local simp] private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[local simp] private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[local simp] private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
@[local simp] private theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
@[local simp] private theorem nat_beq_eq (a b : Nat) : Nat.beq a b = decide (a = b) :=
  Bool.eq_iff_iff.mpr (by rw [Nat.beq_eq, decide_eq_true_eq])
@[local simp] private theorem nat_blt_eq (a b : Nat) : Nat.blt a b = decide (a < b) :=
  Bool.eq_iff_iff.mpr (by rw [Nat.blt_eq, decide_eq_true_eq])
@[local simp] private theorem nat_ble_eq (a b : Nat) : Nat.ble a b = decide (a ≤ b) :=
  Bool.eq_iff_iff.mpr (by rw [Nat.ble_eq, decide_eq_true_eq])

private theorem land_one_eq_mod2 (n : Nat) : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n

private theorem testBit_zero_eq_mod2 (n : Nat) : n.testBit 0 = decide (n % 2 ≠ 0) := by
  rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

private theorem testBit_land_eq (a b k : Nat) :
    (Nat.land a b).testBit k = (a.testBit k && b.testBit k) := Nat.testBit_and a b k

private theorem testBit_lor_eq (a b k : Nat) :
    (Nat.lor a b).testBit k = (a.testBit k || b.testBit k) := Nat.testBit_or a b k

private theorem testBit_shiftLeft_eq (a s k : Nat) :
    (Nat.shiftLeft a s).testBit k = (decide (s ≤ k) && a.testBit (k - s)) := by
  change (a <<< s).testBit k = _; rw [Nat.testBit_shiftLeft]

private theorem testBit_shiftRight_eq (a s k : Nat) :
    (Nat.shiftRight a s).testBit k = a.testBit (s + k) := by
  change (a >>> s).testBit k = _; exact Nat.testBit_shiftRight a

private theorem testBit_one_iff (k : Nat) : (1 : Nat).testBit k = true ↔ k = 0 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.testBit_succ]; change (0 : Nat).testBit m = true ↔ _; simp

private theorem testBit_one_shiftLeft (j k : Nat) :
    (Nat.shiftLeft 1 j).testBit k = decide (j = k) := by
  rw [testBit_shiftLeft_eq]
  by_cases h : j ≤ k
  · by_cases heq : j = k
    · subst heq; simp
    · have h0 : (1 : Nat).testBit (k - j) = false :=
        Bool.eq_false_iff.mpr fun ht => heq (by have := (testBit_one_iff _).mp ht; omega)
      simp [h, heq, h0]
  · have hne : j ≠ k := by omega
    simp [h, hne]

private theorem testBit_mask_eq (n k : Nat) : (mask n).testBit k = decide (k < n) := by
  unfold mask
  have hsh : Nat.shiftLeft 1 n = 2 ^ n := by change 1 <<< n = 2 ^ n; rw [Nat.shiftLeft_eq, one_mul]
  rw [hsh]; exact Nat.testBit_two_pow_sub_one n k

private theorem land_two_pow_sub_one (a n : Nat) : Nat.land a (2 ^ n - 1) = a % 2 ^ n :=
  Nat.and_two_pow_sub_one_eq_mod a n

private theorem exists_testBit_of_ne_zero {n : Nat} (hn : n ≠ 0) : ∃ k : Nat, n.testBit k = true := by
  by_contra h; push Not at h
  exact hn (Nat.eq_of_testBit_eq fun k => by rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (h k))

private theorem land_ne_zero_iff (a b : Nat) :
    Nat.land a b ≠ 0 ↔ ∃ k : Nat, a.testBit k = true ∧ b.testBit k = true := by
  constructor
  · intro h; obtain ⟨k, hk⟩ := exists_testBit_of_ne_zero h
    rw [testBit_land_eq, Bool.and_eq_true] at hk; exact ⟨k, hk⟩
  · rintro ⟨k, ha, hb⟩ h0
    have htb : (Nat.land a b).testBit k = true := by rw [testBit_land_eq, ha, hb]; rfl
    rw [h0, Nat.zero_testBit] at htb; cases htb

private theorem shiftRight_eq_div (a s : Nat) : Nat.shiftRight a s = a / 2 ^ s :=
  Nat.shiftRight_eq_div_pow a s

private theorem shiftLeft_eq_mul (a s : Nat) : Nat.shiftLeft a s = a * 2 ^ s := Nat.shiftLeft_eq a s

private theorem land_shiftRight_one_iff (n k : Nat) :
    Nat.land (Nat.shiftRight n k) 1 = 1 ↔ n.testBit k = true := by
  rw [Nat.testBit, land_one_eq_mod2, shiftRight_eq_div, Nat.shiftRight_eq_div_pow,
    Nat.and_comm, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with h | h <;> simp [h]

private theorem odd_of_land_one {n : Nat} (h : Nat.land n 1 = 1) : Odd n := by
  rw [Nat.odd_iff, ← land_one_eq_mod2]; exact h

-- Sec 1: Primality wheels & validMF

private theorem checkWheelAux_sound (G : Nat) :
    ∀ B, checkWheelAux G B = true → ∀ n, 2 ≤ n → n ≤ B → 2 ≤ Nat.gcd n (G % n)
  | 0, _, _, hn, hle => by omega
  | 1, _, _, hn, hle => by omega
  | m + 2, h, n, hn, hle => by
    change (Nat.ble 2 (Nat.gcd (m + 2) (G % (m + 2))) && checkWheelAux G (m + 1)) = true at h
    simp only [Bool.and_eq_true, nat_ble_eq, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact h.1
    · exact checkWheelAux_sound G (m + 1) h.2 n hn (by omega)

private theorem mfPrimeOk_sound {m f : Nat} (h : mfPrimeOk m f = true) :
    Odd m ∧ Odd f ∧ 3 * f < m ∧ (1 + 3 * f * (m - 3 * f)).Prime := by
  unfold mfPrimeOk at h
  simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, nat_mod_eq, nat_beq_eq, nat_blt_eq,
    Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hm, hf⟩, hlt⟩, hq⟩
  refine ⟨odd_of_land_one hm, odd_of_land_one hf, hlt, ?_⟩
  rcases hq with ⟨⟨h32, h1089⟩, hg⟩ | ⟨⟨h837, h702⟩, hg⟩
  · exact OddSpectrum.prime_of_gcd_ge_two (B := 32) (G := G32) (by omega) (by omega)
      (checkWheelAux_sound G32 32 wheel32_ok) hg
  · exact OddSpectrum.prime_of_gcd_ge_two (B := 837) (G := G837) (by omega) (by omega)
      (checkWheelAux_sound G837 837 wheel837_ok) hg

private theorem checkMaskBits_sound (m : Nat) :
    ∀ fuel idx msk, checkMaskBits m fuel idx msk = true →
      ∀ k, msk.testBit k = true → mfPrimeOk m (2 * (idx + k) + 1) = true
  | 0, _, msk, h, k, hk => by
    simp only [checkMaskBits, nat_beq_eq, decide_eq_true_eq] at h; rw [h, Nat.zero_testBit] at hk; cases hk
  | fuel + 1, idx, msk, h, k, hk => by
    unfold checkMaskBits at h
    simp only [nat_add_eq, nat_mul_eq, nat_beq_eq] at h
    by_cases hz : msk = 0
    · rw [hz, Nat.zero_testBit] at hk; cases hk
    · simp only [hz, decide_false, Bool.cond_false, Bool.and_eq_true] at h
      cases k with
      | zero =>
        rw [testBit_zero_eq_mod2, decide_eq_true_eq, ← land_one_eq_mod2] at hk
        have h1 := h.1; simp only [hk, decide_false, Bool.cond_false] at h1
        simpa using h1
      | succ k' =>
        have hk' : (Nat.shiftRight msk 1).testBit k' = true := by
          rw [testBit_shiftRight_eq, Nat.add_comm]; exact hk
        have hrec := checkMaskBits_sound m fuel (idx + 1) (Nat.shiftRight msk 1) h.2 k' hk'
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

private theorem checkMFTree_sound :
    ∀ t : MFTree, checkMFTree t = true →
      ∀ m k, (mfMaskOf t m).testBit k = true → mfPrimeOk m (2 * k + 1) = true
  | MFTree.leaf, _, _, _, hk => by simp [mfMaskOf] at hk
  | MFTree.node km vm l r, h, m, k, hk => by
    unfold checkMFTree at h; simp only [Bool.and_eq_true] at h
    unfold mfMaskOf at hk; simp only [nat_beq_eq, nat_blt_eq] at hk
    by_cases heq : m = km
    · subst heq; simp only [decide_true, Bool.cond_true] at hk
      simpa using checkMaskBits_sound m 170 0 vm h.1.1 k hk
    · simp only [heq, decide_false, Bool.cond_false] at hk
      by_cases hlt : m < km
      · simp only [hlt, decide_true, Bool.cond_true] at hk; exact checkMFTree_sound l h.1.2 m k hk
      · simp only [hlt, decide_false, Bool.cond_false] at hk; exact checkMFTree_sound r h.2 m k hk

private theorem validMF_sound {m f : Nat} (h : validMF m f = true) :
    Odd m ∧ Odd f ∧ 3 * f < m ∧ (1 + 3 * f * (m - 3 * f)).Prime := by
  unfold validMF at h
  simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have hf_odd : f % 2 = 1 := by rw [← land_one_eq_mod2]; exact h.1.2
  have hbit : (mfMaskOf mfTree m).testBit (Nat.shiftRight f 1) = true :=
    (land_shiftRight_one_iff _ _).mp h.2
  have hmp := checkMFTree_sound mfTree mfTree_ok m (Nat.shiftRight f 1) hbit
  have hf_eq : 2 * Nat.shiftRight f 1 + 1 = f := by rw [shiftRight_eq_div]; omega
  rw [hf_eq] at hmp; exact mfPrimeOk_sound hmp

-- Sec 2: ZMod 3 vectors, zOf, dirAdj -> Compatible5

private abbrev K3 := Block5D.K
private abbrev V3 := Block5D.Vec3
private abbrev V5 := Block5D.Vec5

private def dec3 (y : Nat) : V3 := fun i => ((c3 y i.val : Nat) : K3)
private def dec5 (v : Nat) : V5 := fun i => ((c5 v i.val : Nat) : K3)
private def dec5u (u : Nat × Nat × Nat × Nat × Nat) : V5 :=
  ![(u.1 : K3), (u.2.1 : K3), (u.2.2.1 : K3), (u.2.2.2.1 : K3), (u.2.2.2.2 : K3)]
private def dec3u (u : Nat × Nat × Nat) : V3 := ![(u.1 : K3), (u.2.1 : K3), (u.2.2 : K3)]
private def enc5 (v : V5) : Nat :=
  81 * (v 0).val + 27 * (v 1).val + 9 * (v 2).val + 3 * (v 3).val + (v 4).val

private theorem mk5_lt243 (a0 a1 a2 a3 a4 : Nat) : mk5 a0 a1 a2 a3 a4 < 243 := by
  unfold mk5; simp only [nat_add_eq, nat_mul_eq, nat_mod_eq]; omega

private theorem c5_0 (v : Nat) : c5 v 0 = v / 81 % 3 := rfl
private theorem c5_1 (v : Nat) : c5 v 1 = v / 27 % 3 := rfl
private theorem c5_2 (v : Nat) : c5 v 2 = v / 9 % 3 := rfl
private theorem c5_3 (v : Nat) : c5 v 3 = v / 3 % 3 := rfl
private theorem c5_4 (v : Nat) : c5 v 4 = v % 3 := rfl

private theorem enc5_dec5 {v : Nat} (hv : v < 243) : enc5 (dec5 v) = v := by
  unfold enc5 dec5
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, c5_0, c5_1, c5_2, c5_3, c5_4, ZMod.val_natCast]
  omega

private theorem dec5_inj {a b : Nat} (ha : a < 243) (hb : b < 243) (h : dec5 a = dec5 b) : a = b := by
  have := congrArg enc5 h; rwa [enc5_dec5 ha, enc5_dec5 hb] at this

private theorem dec5_zero : dec5 0 = 0 := by ext i; fin_cases i <;> rfl

private theorem dec5_eq_zero_iff {v : Nat} (hv : v < 243) : dec5 v = 0 ↔ v = 0 :=
  ⟨fun h => dec5_inj hv (by decide) (h.trans dec5_zero.symm), fun h => h ▸ dec5_zero⟩

private theorem dec5_mk5 (a0 a1 a2 a3 a4 : Nat) :
    dec5 (mk5 a0 a1 a2 a3 a4) = ![(a0 : K3), (a1 : K3), (a2 : K3), (a3 : K3), (a4 : K3)] := by
  have h : mk5 a0 a1 a2 a3 a4 / 81 % 3 = a0 % 3 ∧ mk5 a0 a1 a2 a3 a4 / 27 % 3 = a1 % 3 ∧
      mk5 a0 a1 a2 a3 a4 / 9 % 3 = a2 % 3 ∧ mk5 a0 a1 a2 a3 a4 / 3 % 3 = a3 % 3 ∧
      mk5 a0 a1 a2 a3 a4 % 3 = a4 % 3 := by
    unfold mk5; simp only [nat_add_eq, nat_mul_eq, nat_mod_eq]; omega
  ext i; fin_cases i
  · change ((c5 _ 0 : Nat) : K3) = _; rw [c5_0, h.1, ZMod.natCast_mod]; rfl
  · change ((c5 _ 1 : Nat) : K3) = _; rw [c5_1, h.2.1, ZMod.natCast_mod]; rfl
  · change ((c5 _ 2 : Nat) : K3) = _; rw [c5_2, h.2.2.1, ZMod.natCast_mod]; rfl
  · change ((c5 _ 3 : Nat) : K3) = _; rw [c5_3, h.2.2.2.1, ZMod.natCast_mod]; rfl
  · change ((c5 _ 4 : Nat) : K3) = _; rw [c5_4, h.2.2.2.2, ZMod.natCast_mod]; rfl

private theorem dec5_vAdd5 (a b : Nat) : dec5 (vAdd5 a b) = dec5 a + dec5 b := by
  unfold vAdd5; rw [dec5_mk5]; ext i; fin_cases i <;> simp [dec5]

private theorem dec5_vSub5 (a b : Nat) : dec5 (vSub5 a b) = dec5 a - dec5 b := by
  unfold vSub5; rw [dec5_mk5]
  have h2 : (2 : K3) = -1 := by decide
  ext i; fin_cases i <;> simp [dec5, h2, sub_eq_add_neg]

private theorem dec5_vScale5 (s a : Nat) : dec5 (vScale5 s a) = (s : K3) • dec5 a := by
  unfold vScale5; rw [dec5_mk5]; ext i; fin_cases i <;> simp [dec5]

private theorem dec5_vNeg5 (a : Nat) : dec5 (vNeg5 a) = -dec5 a := by
  unfold vNeg5; rw [dec5_vScale5]
  have h2 : (2 : K3) = -1 := by decide
  change (2 : K3) • dec5 a = -dec5 a; rw [h2, neg_one_smul]

private theorem cast_vDot5 (a b : Nat) : ((vDot5 a b : Nat) : K3) = dec5 a ⬝ᵥ dec5 b := by
  unfold vDot5; simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, ZMod.natCast_mod]
  simp [dotProduct, Fin.sum_univ_five, dec5, add_assoc]

private theorem vDot5_eq_zero_iff (a b : Nat) : vDot5 a b = 0 ↔ dec5 a ⬝ᵥ dec5 b = 0 := by
  rw [← cast_vDot5]
  have hlt : vDot5 a b < 3 := Nat.mod_lt _ (by decide)
  exact ⟨fun h => by simp [h], fun h => by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at this⟩

private theorem cast_vDot3 (a b : Nat) : ((vDot3 a b : Nat) : K3) = dec3 a ⬝ᵥ dec3 b := by
  unfold vDot3; simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, ZMod.natCast_mod]
  simp [dotProduct, Fin.sum_univ_three, dec3, add_assoc]

private theorem vDot3_eq_zero_iff (a b : Nat) : vDot3 a b = 0 ↔ dec3 a ⬝ᵥ dec3 b = 0 := by
  rw [← cast_vDot3]
  have hlt : vDot3 a b < 3 := Nat.mod_lt _ (by decide)
  exact ⟨fun h => by simp [h], fun h => by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at this⟩

private theorem dec5_rayG (y : Nat) : dec5 (rayG y) = Block5D.g5 (dec3 y) := by
  unfold rayG Block5D.g5; rw [dec5_mk5]
  have h2 : (2 : K3) = -1 := by decide
  ext i; fin_cases i <;> simp [dec3, sq, h2, sub_eq_add_neg]

private theorem dec5u_unpack5 {v : Nat} (hv : v < 243) : dec5u (unpack5 v) = dec5 v := by
  have h : (unpack5 v).1 = c5 v 0 ∧ (unpack5 v).2.1 = c5 v 1 ∧ (unpack5 v).2.2.1 = c5 v 2 ∧
      (unpack5 v).2.2.2.1 = c5 v 3 ∧ (unpack5 v).2.2.2.2 = c5 v 4 := by
    rw [c5_0, c5_1, c5_2, c5_3, c5_4]; unfold unpack5; simp only [nat_mul_eq, nat_sub_eq, nat_div_eq]; omega
  ext i; fin_cases i
  · exact congrArg (fun n : Nat => (n : K3)) h.1
  · exact congrArg (fun n : Nat => (n : K3)) h.2.1
  · exact congrArg (fun n : Nat => (n : K3)) h.2.2.1
  · exact congrArg (fun n : Nat => (n : K3)) h.2.2.2.1
  · exact congrArg (fun n : Nat => (n : K3)) h.2.2.2.2

private theorem cast_dot5u (a b : Nat × Nat × Nat × Nat × Nat) :
    ((dot5u a b : Nat) : K3) = dec5u a ⬝ᵥ dec5u b := by
  unfold dot5u; simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, ZMod.natCast_mod]
  simp [dotProduct, Fin.sum_univ_five, dec5u, add_assoc]

private theorem dot5u_eq_zero_iff (a b : Nat × Nat × Nat × Nat × Nat) :
    dot5u a b = 0 ↔ dec5u a ⬝ᵥ dec5u b = 0 := by
  rw [← cast_dot5u]
  have hlt : dot5u a b < 3 := Nat.mod_lt _ (by decide)
  exact ⟨fun h => by simp [h], fun h => by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at this⟩

private theorem dec3u_form3u (a b : Nat × Nat × Nat × Nat × Nat) :
    dec3u (form3u a b) = Block5D.form3 (dec5u a) (dec5u b) := by
  have h2 : (2 : K3) = -1 := by decide
  ext i; fin_cases i <;> (simp [dec3u, form3u, Block5D.form3, dec5u, h2]; ring)

private theorem cast_det3 (p q t : Nat × Nat × Nat) :
    ((det3 p q t : Nat) : K3) = Block5D.det3 (dec3u p) (dec3u q) (dec3u t) := by
  have h2 : (2 : K3) = -1 := by decide
  unfold det3 Block5D.det3 dec3u
  simp only [nat_add_eq, nat_mul_eq, nat_mod_eq, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [h2]; ring

private theorem rays13_nodup : (rays13.map dec3).Nodup := by decide
private theorem rays13_mem : ∀ y : V3, y ∈ rays13.map dec3 ↔ Block5D.isRay3 y := by decide
private theorem nzY26_nodup : (nzY26.map dec3).Nodup := by decide
private theorem nzY26_mem : ∀ y : V3, y ∈ nzY26.map dec3 ↔ y ≠ 0 := by decide

private theorem sum_rays13_eq (f : V3 → Nat) :
    (rays13.map (fun y => f (dec3 y))).sum = ∑ y : V3, if Block5D.isRay3 y then f y else 0 := by
  have h1 : (rays13.map (fun y => f (dec3 y))).sum = ((rays13.map dec3).map f).sum := by
    rw [List.map_map]; rfl
  rw [h1, ← List.sum_toFinset f rays13_nodup]
  have hfs : (rays13.map dec3).toFinset = Finset.univ.filter Block5D.isRay3 := by
    ext y; simp [rays13_mem]
  rw [hfs, Finset.sum_filter]

private theorem sum_nzY26_eq (f : V3 → Nat) :
    (nzY26.map (fun y => f (dec3 y))).sum = ∑ y : V3, if y ≠ 0 then f y else 0 := by
  have h1 : (nzY26.map (fun y => f (dec3 y))).sum = ((nzY26.map dec3).map f).sum := by
    rw [List.map_map]; rfl
  rw [h1, ← List.sum_toFinset f nzY26_nodup]
  have hfs : (nzY26.map dec3).toFinset = Finset.univ.filter (fun y : V3 => y ≠ 0) := by
    ext y; simp [nzY26_mem]
  rw [hfs, Finset.sum_filter]

private theorem foldl_congr {α β : Type} (l : List α) {f g : β → α → β} (init : β)
    (h : ∀ b a, a ∈ l → f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact ih _ fun b a ha => h b a (List.mem_cons_of_mem x ha)

private theorem foldl_add_eq {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem zCount_eq (d : Nat) : zCount d = Block5D.zCount (dec5 d) := by
  unfold zCount Block5D.zCount
  rw [foldl_congr rays13 0 (g := fun acc y => acc + if dec5 d ⬝ᵥ Block5D.g5 (dec3 y) = 0 then 1 else 0)
    (fun acc y _ => by
      simp only [nat_add_eq, nat_beq_eq, vDot5_eq_zero_iff, dec5_rayG]
      by_cases h : dec5 d ⬝ᵥ Block5D.g5 (dec3 y) = 0 <;> simp [h]),
    foldl_add_eq, Nat.zero_add,
    sum_rays13_eq (fun y => if dec5 d ⬝ᵥ Block5D.g5 y = 0 then 1 else 0)]
  refine Finset.sum_congr rfl fun y _ => by
    by_cases hr : Block5D.isRay3 y <;> by_cases hd : dec5 d ⬝ᵥ Block5D.g5 y = 0 <;> simp [hr, hd]

private theorem checkZPack_sound : ∀ n, checkZPack n = true → ∀ d < n, zOf d = zCount d
  | 0, _, _, hd => by omega
  | n + 1, h, d, hd => by
    unfold checkZPack at h; simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hlt | rfl
    · exact checkZPack_sound n h.2 d hlt
    · exact h.1

private theorem zOf_eq_zCount {d : Nat} (hd : d < 243) : zOf d = Block5D.zCount (dec5 d) := by
  rw [checkZPack_sound 243 zPack_ok d hd, zCount_eq]

private theorem checkDirBijection_sound :
    ∀ n, checkDirBijection n = true → ∀ a, 1 ≤ a → a ≤ n → dirIdx a < 121 ∧ dirVec (dirIdx a) = vCanon a
  | 0, _, _, h1, h2 => by omega
  | n + 1, h, a, h1, h2 => by
    unfold checkDirBijection at h
    simp only [nat_add_eq, nat_blt_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h2 with rfl | hlt
    · exact h.1
    · exact checkDirBijection_sound n h.2 a h1 (by omega)

private theorem dirBijection_spec {a : Nat} (h0 : 0 < a) (hlt : a < 243) :
    dirIdx a < 121 ∧ dirVec (dirIdx a) = vCanon a :=
  checkDirBijection_sound 242 dirBijection_ok a h0 (by omega)

private theorem dirVec_props :
    ∀ i : Fin 121, 0 < dirVec i.val ∧ dirVec i.val < 243 ∧ vCanon (dirVec i.val) = dirVec i.val := by
  decide

private theorem dirVec_strictMono : ∀ i : Fin 120, dirVec i.val < dirVec (i.val + 1) := by decide

private theorem dirVec_lt_of_lt {i j : Nat} (hij : i < j) (hj : j < 121) : dirVec i < dirVec j := by
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
    · exact dirVec_strictMono ⟨i, by omega⟩
    · exact Nat.lt_trans (ih hlt (by omega)) (dirVec_strictMono ⟨k, by omega⟩)

private theorem canon_ne_neg {a b : Nat} (ha : a < 243) (hb : b < 243)
    (hca : vCanon a = a) (hcb : vCanon b = b) (hne : a ≠ b) (heq : dec5 a = -dec5 b) : False := by
  rw [← dec5_vNeg5] at heq
  have hab : a = vNeg5 b := dec5_inj ha (mk5_lt243 _ _ _ _ _) heq
  have hba : b = vNeg5 a :=
    dec5_inj hb (mk5_lt243 _ _ _ _ _) (by rw [dec5_vNeg5, heq, dec5_vNeg5, neg_neg])
  have hle1 : a ≤ b := by
    unfold vCanon at hca; rw [← hba] at hca; simp only [nat_ble_eq] at hca
    by_cases h : a ≤ b
    · exact h
    · simp only [h, decide_false, Bool.cond_false] at hca; exact absurd hca.symm hne
  have hle2 : b ≤ a := by
    unfold vCanon at hcb; rw [← hab] at hcb; simp only [nat_ble_eq] at hcb
    by_cases h : b ≤ a
    · exact h
    · simp only [h, decide_false, Bool.cond_false] at hcb; exact absurd hcb hne
  exact hne (Nat.le_antisymm hle1 hle2)

private theorem linearIndependent_of_canon {a b : Nat}
    (ha0 : 0 < a) (ha : a < 243) (hb0 : 0 < b) (hb : b < 243)
    (hca : vCanon a = a) (hcb : vCanon b = b) (hne : a ≠ b) :
    LinearIndependent K3 ![dec5 a, dec5 b] := by
  rw [Block5D.linearIndependent_pair_iff]
  intro c1 c2 hsum
  have hda : dec5 a ≠ 0 := fun h => by have := (dec5_eq_zero_iff ha).mp h; omega
  have hdb : dec5 b ≠ 0 := fun h => by have := (dec5_eq_zero_iff hb).mp h; omega
  have h2 : ∀ v : V5, (2 : K3) • v = -v := fun v => by
    have : (2 : K3) = -1 := by decide
    rw [this, neg_one_smul]
  have hz3 : ∀ z : K3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases hz3 c1 with rfl | rfl | rfl <;> rcases hz3 c2 with rfl | rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp [hdb] at hsum
  · simp [h2, hdb] at hsum
  · simp [hda] at hsum
  · exact absurd (eq_neg_of_add_eq_zero_left (by simpa using hsum)) (canon_ne_neg ha hb hca hcb hne)
  · exact absurd (dec5_inj ha hb (sub_eq_zero.mp (by simpa [h2, sub_eq_add_neg] using hsum))) hne
  · simp [h2, hda] at hsum
  · exact absurd (dec5_inj ha hb (sub_eq_zero.mp (by simpa [h2, sub_eq_add_neg, add_comm] using hsum)).symm) hne
  · have h1 : dec5 a + dec5 b = 0 := by rw [h2, h2, ← neg_add, neg_eq_zero] at hsum; exact hsum
    exact absurd (eq_neg_of_add_eq_zero_left h1) (canon_ne_neg ha hb hca hcb hne)

private theorem compatDirsU_sound {a b : Nat} (ha : a < 243) (hb : b < 243)
    (hli : LinearIndependent K3 ![dec5 a, dec5 b])
    (hc : compatDirsU (unpack5 a) (unpack5 b) = true) :
    Block5D.Compatible5 (dec5 a) (dec5 b) := by
  unfold compatDirsU at hc
  dsimp only at hc
  simp only [nat_beq_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hd0a, hd0b⟩, hd1a⟩, hd1b⟩, hd2a⟩, hd2b⟩, hdet⟩
  set au := unpack5 a
  set bu := unpack5 b
  set i := firstNz5u au
  set a0 := scale5u (get5u au i) au
  set r := sub5u bu (scale5u (get5u bu i) a0)
  set j := firstNz5u r
  set b2 := scale5u (get5u r j) r
  set a2 := sub5u a0 (scale5u (get5u a0 j) b2)
  set np := nonPivots i j
  set w0 := basisVec5u i j np.1 a2 b2
  set w1 := basisVec5u i j np.2.1 a2 b2
  set w2 := basisVec5u i j np.2.2 a2 b2
  refine Block5D.compatible5_of_basis_det (v0 := dec5u w0) (v1 := dec5u w1) (v2 := dec5u w2) hli ?_ ?_ ?_
  · exact ⟨by rw [← dec5u_unpack5 ha]; exact (dot5u_eq_zero_iff _ _).mp hd0a,
           by rw [← dec5u_unpack5 ha]; exact (dot5u_eq_zero_iff _ _).mp hd1a,
           by rw [← dec5u_unpack5 ha]; exact (dot5u_eq_zero_iff _ _).mp hd2a⟩
  · exact ⟨by rw [← dec5u_unpack5 hb]; exact (dot5u_eq_zero_iff _ _).mp hd0b,
           by rw [← dec5u_unpack5 hb]; exact (dot5u_eq_zero_iff _ _).mp hd1b,
           by rw [← dec5u_unpack5 hb]; exact (dot5u_eq_zero_iff _ _).mp hd2b⟩
  · intro hz
    rw [← dec3u_form3u, ← dec3u_form3u, ← dec3u_form3u, ← cast_det3] at hz
    have hlt : det3 (form3u w0 w1) (form3u w0 w2) (form3u w1 w2) < 3 := Nat.mod_lt _ (by decide)
    have hv := congrArg ZMod.val hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ZMod.val_zero] at hv
    exact hdet hv

private theorem checkDirAdjRow_sound (i : Nat) (au : Nat × Nat × Nat × Nat × Nat) :
    ∀ k msk, k ≤ 121 → checkDirAdjRow i au k msk = true →
      ∀ t, msk.testBit t = true →
        t < k ∧
        ((i < 121 - k + t ∧ compatDirsU au (unpack5 (dirVec (121 - k + t))) = true) ∨
         (121 - k + t < i ∧ (dirAdjRow (121 - k + t)).testBit i = true))
  | 0, msk, _, h, t, ht => by
    simp only [checkDirAdjRow, nat_beq_eq, decide_eq_true_eq] at h
    rw [h, Nat.zero_testBit] at ht; cases ht
  | k + 1, msk, hk, h, t, ht => by
    unfold checkDirAdjRow at h
    simp only [nat_sub_eq, nat_beq_eq, nat_blt_eq] at h
    by_cases hz : msk = 0
    · rw [hz, Nat.zero_testBit] at ht; cases ht
    · simp only [hz, decide_false, Bool.cond_false, Bool.and_eq_true] at h
      cases t with
      | zero =>
        rw [testBit_zero_eq_mod2, decide_eq_true_eq, ← land_one_eq_mod2] at ht
        have h1 := h.1; simp only [ht, decide_false, Bool.cond_false] at h1
        have hj : 120 - k = 121 - (k + 1) + 0 := by omega
        rw [hj] at h1
        refine ⟨Nat.succ_pos k, ?_⟩
        by_cases hlt : i < 121 - (k + 1) + 0
        · simp only [hlt, decide_true, Bool.cond_true] at h1; exact Or.inl ⟨hlt, h1⟩
        · simp only [hlt, decide_false, Bool.cond_false] at h1
          by_cases heq : i = 121 - (k + 1) + 0
          · simp [heq] at h1
          · simp only [heq, decide_false, Bool.cond_false, decide_eq_true_eq] at h1
            exact Or.inr ⟨by omega, (land_shiftRight_one_iff _ _).mp h1⟩
      | succ t' =>
        have ht' : (Nat.shiftRight msk 1).testBit t' = true := by
          rw [testBit_shiftRight_eq, Nat.add_comm]; exact ht
        have hrec := checkDirAdjRow_sound i au k (Nat.shiftRight msk 1) (by omega) h.2 t' ht'
        have hidx : 121 - k + t' = 121 - (k + 1) + (t' + 1) := by omega
        rw [hidx] at hrec; exact ⟨Nat.succ_lt_succ hrec.1, hrec.2⟩

private theorem checkDirAdjAux_sound :
    ∀ k, k ≤ 121 → checkDirAdjAux k = true →
      ∀ i, 121 - k ≤ i → i < 121 → checkDirAdjRow i (unpack5 (dirVec i)) 121 (dirAdjRow i) = true
  | 0, _, _, _, h1, h2 => by omega
  | k + 1, hk, h, i, h1, h2 => by
    unfold checkDirAdjAux at h; simp only [nat_sub_eq, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with hEq | hLt
    · have hi : i = 120 - k := by omega
      rw [hi]; exact h.1
    · exact checkDirAdjAux_sound k (by omega) h.2 i (by omega) h2

private theorem dirAdj_compat_lt {i j : Nat} (hij : i < j) (hj : j < 121)
    (hc : compatDirsU (unpack5 (dirVec i)) (unpack5 (dirVec j)) = true) :
    Block5D.Compatible5 (dec5 (dirVec i)) (dec5 (dirVec j)) := by
  have pi := dirVec_props ⟨i, by omega⟩; have pj := dirVec_props ⟨j, hj⟩
  exact compatDirsU_sound pi.2.1 pj.2.1
    (linearIndependent_of_canon pi.1 pi.2.1 pj.1 pj.2.1 pi.2.2 pj.2.2 (Nat.ne_of_lt (dirVec_lt_of_lt hij hj))) hc

private theorem dirAdj_sound {i j : Nat} (hi : i < 121) (hb : (dirAdjRow i).testBit j = true) :
    Block5D.Compatible5 (dec5 (dirVec i)) (dec5 (dirVec j)) := by
  have hrow := checkDirAdjAux_sound 121 (le_refl 121) dirAdj_ok i (by omega) hi
  have hres := checkDirAdjRow_sound i (unpack5 (dirVec i)) 121 (dirAdjRow i) (le_refl 121) hrow j hb
  simp only [Nat.sub_self, Nat.zero_add] at hres
  rcases hres.2 with ⟨hlt, hc⟩ | ⟨hlt, hsym⟩
  · exact dirAdj_compat_lt hlt hres.1 hc
  · have hrowj := checkDirAdjAux_sound 121 (le_refl 121) dirAdj_ok j (by omega) hres.1
    have hresj := checkDirAdjRow_sound j (unpack5 (dirVec j)) 121 (dirAdjRow j) (le_refl 121) hrowj i hsym
    simp only [Nat.sub_self, Nat.zero_add] at hresj
    rcases hresj.2 with ⟨_, hc⟩ | ⟨hlt', _⟩
    · exact (dirAdj_compat_lt hlt hi hc).symm
    · omega

private theorem dec5_eq_smul_dirVec {a : Nat} (h0 : 0 < a) (hlt : a < 243) :
    ∃ c : K3, c ≠ 0 ∧ dec5 a = c • dec5 (dirVec (dirIdx a)) := by
  rw [(dirBijection_spec h0 hlt).2]; unfold vCanon; simp only [nat_ble_eq]
  by_cases hle : a ≤ vNeg5 a
  · exact ⟨1, by decide, by simp [hle]⟩
  · refine ⟨2, by decide, ?_⟩
    simp only [hle, decide_false, Bool.cond_false, dec5_vNeg5]
    have h2 : (2 : K3) = -1 := by decide
    rw [h2, neg_one_smul, neg_neg]

private theorem dirAdj_compat_vecs {d1 d3 : Nat}
    (h10 : 0 < d1) (h1lt : d1 < 243) (h30 : 0 < d3) (h3lt : d3 < 243)
    (hb : (dirAdjRow (dirIdx d1)).testBit (dirIdx d3) = true) :
    Block5D.Compatible5 (dec5 d1) (dec5 d3) := by
  have hcomp := dirAdj_sound (dirBijection_spec h10 h1lt).1 hb
  obtain ⟨c1, hc1, hd1⟩ := dec5_eq_smul_dirVec h10 h1lt
  obtain ⟨c3, hc3, hd3⟩ := dec5_eq_smul_dirVec h30 h3lt
  rw [hd1, hd3]; exact hcomp.smul hc1 hc3

-- Sec 3: Templates, LUTs, witnesses

private def linMap (ls : List Nat) : V3 →ₗ[K3] V5 where
  toFun y := y 0 • dec5 (ls.getD 0 0) + y 1 • dec5 (ls.getD 1 0) + y 2 • dec5 (ls.getD 2 0)
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_add, smul_smul]

private theorem dec5_linL (ls : List Nat) (y : Nat) : dec5 (linL ls y) = linMap ls (dec3 y) := by
  unfold linL linMap; simp only [LinearMap.coe_mk, AddHom.coe_mk, dec5_vAdd5, dec5_vScale5, dec3]; abel

private theorem foldl_pair_eq {α : Type} (l : List α) (f1 f2 : α → Nat) (a1 a2 : Nat) :
    l.foldl (fun (acc : Nat × Nat) x => (acc.1 + f1 x, acc.2 + f2 x)) (a1, a2) =
      (a1 + (l.map f1).sum, a2 + (l.map f2).sum) := by
  induction l generalizing a1 a2 with
  | nil => simp
  | cons x tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; exact Prod.ext (by omega) (by omega)

private theorem foldl_triple_eq {α : Type} (l : List α) (f0 f1 f2 : α → Nat) (a0 a1 a2 : Nat) :
    l.foldl (fun (acc : Nat × Nat × Nat) x => (acc.1 + f0 x, acc.2.1 + f1 x, acc.2.2 + f2 x)) (a0, a1, a2) =
      (a0 + (l.map f0).sum, a1 + (l.map f1).sum, a2 + (l.map f2).sum) := by
  induction l generalizing a0 a1 a2 with
  | nil => simp
  | cons x tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    exact Prod.ext (by omega) (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private theorem checkKU_sound {tp : TmplSpec} (h : checkKU tp = true) :
    tp.k = Block5D.kappa (linMap tp.ls) ∧
    tp.u0 = Block5D.u0 (linMap tp.ls) (dec3 tp.e) ∧
    tp.base + 12288 * (if tp.isFour then 4 else 3) =
      (if tp.isFour then 5266739 else 577145) + 16 * ((if tp.isFour then 6561 else 729) * tp.k) ∧
    tp.scale = (if tp.isFour then 6561 else 729) * tp.u0 := by
  unfold checkKU at h
  have hfold :
      rays13.foldl (fun (acc : Nat × Nat) y =>
        bif Nat.beq (vDot5 (linL tp.ls y) (rayG y)) 0 then
          (Nat.add acc.1 1, bif Nat.beq (vDot3 y tp.e) 0 then acc.2 else Nat.add acc.2 1)
        else acc) (0, 0) =
      (Block5D.kappa (linMap tp.ls), Block5D.u0 (linMap tp.ls) (dec3 tp.e)) := by
    rw [foldl_congr rays13 (0, 0) (g := fun (acc : Nat × Nat) y =>
      (acc.1 + (if linMap tp.ls (dec3 y) ⬝ᵥ Block5D.g5 (dec3 y) = 0 then 1 else 0),
       acc.2 + (if linMap tp.ls (dec3 y) ⬝ᵥ Block5D.g5 (dec3 y) = 0 ∧
          dec3 y ⬝ᵥ dec3 tp.e ≠ 0 then 1 else 0))) (fun acc y _ => by
      simp only [nat_add_eq, nat_beq_eq, vDot5_eq_zero_iff, vDot3_eq_zero_iff, dec5_linL, dec5_rayG]
      by_cases h1 : linMap tp.ls (dec3 y) ⬝ᵥ Block5D.g5 (dec3 y) = 0 <;>
        by_cases h2 : dec3 y ⬝ᵥ dec3 tp.e = 0 <;> simp [h1, h2]),
      foldl_pair_eq, Nat.zero_add, Nat.zero_add]
    apply Prod.ext <;> dsimp only
    · rw [sum_rays13_eq (fun y => if linMap tp.ls y ⬝ᵥ Block5D.g5 y = 0 then 1 else 0)]
      unfold Block5D.kappa Block5D.Q
      exact Finset.sum_congr rfl fun y _ => by
        by_cases hr : Block5D.isRay3 y <;> by_cases hd : linMap tp.ls y ⬝ᵥ Block5D.g5 y = 0 <;> simp [hr, hd]
    · rw [sum_rays13_eq (fun y => if linMap tp.ls y ⬝ᵥ Block5D.g5 y = 0 ∧ y ⬝ᵥ dec3 tp.e ≠ 0 then 1 else 0)]
      unfold Block5D.u0
      exact Finset.sum_congr rfl fun y _ => by
        by_cases hr : Block5D.isRay3 y <;> by_cases hd : linMap tp.ls y ⬝ᵥ Block5D.g5 y = 0 <;>
          by_cases he : y ⬝ᵥ dec3 tp.e ≠ 0 <;> simp [hr, hd, he]
  rw [hfold] at h
  simp only [nat_add_eq, nat_mul_eq, nat_sub_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hk, hu⟩, hbase⟩, hscale⟩
  cases hf4 : tp.isFour <;> simp only [hf4, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ↓reduceIte] at hbase hscale ⊢
  · exact ⟨hk.symm, hu.symm, by omega, hscale⟩
  · exact ⟨hk.symm, hu.symm, by omega, hscale⟩

private theorem baseEntry_spec (ls : List Nat) (e a : Nat) (ha : a < 243) :
    let v := baseEntry (mkYInfo ls e) a
    let lam := linMap ls
    let ev := dec3 e
    v < 2 ^ 28 ∧
    Nat.land v 127 = ∑ y : V3, Block5D.eta lam (dec5 a) y ∧
    ∀ ph : Nat, ph < 3 →
      Nat.land (Nat.shiftRight v (7 * (1 + ph))) 127 =
        ∑ y : V3, if (ph : K3) + y ⬝ᵥ ev ≠ 0 then Block5D.eta lam (dec5 a) y else 0 := by
  dsimp only
  set lam := linMap ls; set ev := dec3 e; set av := dec5 a
  set g0 : V3 → Nat := fun y => if y ⬝ᵥ ev = 0 then Block5D.eta lam av y else 0
  set g1 : V3 → Nat := fun y => if y ⬝ᵥ ev = 1 then Block5D.eta lam av y else 0
  set g2 : V3 → Nat := fun y => if y ⬝ᵥ ev = 2 then Block5D.eta lam av y else 0
  have hcond : ∀ y : Nat,
      (dot5u (unpack5 a) (unpack5 (rayG y)) = (3 - vDot5 (linL ls y) (rayG y)) % 3) ↔
        (lam (dec3 y) + av) ⬝ᵥ Block5D.g5 (dec3 y) = 0 := by
    intro y
    have hgt : rayG y < 243 := mk5_lt243 _ _ _ _ _
    have hdlt : dot5u (unpack5 a) (unpack5 (rayG y)) < 3 := Nat.mod_lt _ (by decide)
    have htlt : (3 - vDot5 (linL ls y) (rayG y)) % 3 < 3 := Nat.mod_lt _ (by decide)
    have hcd : ((dot5u (unpack5 a) (unpack5 (rayG y)) : Nat) : K3) = av ⬝ᵥ Block5D.g5 (dec3 y) := by
      rw [cast_dot5u, dec5u_unpack5 ha, dec5u_unpack5 hgt, dec5_rayG]
    have hct : (((3 - vDot5 (linL ls y) (rayG y)) % 3 : Nat) : K3) = -(lam (dec3 y) ⬝ᵥ Block5D.g5 (dec3 y)) := by
      have hvl : vDot5 (linL ls y) (rayG y) ≤ 3 := Nat.le_of_lt (Nat.mod_lt _ (by decide))
      rw [ZMod.natCast_mod, Nat.cast_sub hvl, cast_vDot5, dec5_linL, dec5_rayG]
      have h3 : ((3 : Nat) : K3) = 0 := by decide
      rw [h3, zero_sub]
    constructor
    · intro heq; have hc := congrArg (fun n : Nat => (n : K3)) heq
      rw [hcd, hct] at hc; rw [add_dotProduct, hc, add_neg_cancel]
    · intro hadd
      have hc : av ⬝ᵥ Block5D.g5 (dec3 y) = -(lam (dec3 y) ⬝ᵥ Block5D.g5 (dec3 y)) :=
        eq_neg_of_add_eq_zero_right (by rwa [add_dotProduct] at hadd)
      rw [← hcd, ← hct] at hc
      have hv := congrArg ZMod.val hc
      rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt htlt] at hv
  have h01 : (0 : K3) ≠ 1 := by decide
  have h02 : (0 : K3) ≠ 2 := by decide
  have h12 : (1 : K3) ≠ 2 := by decide
  have hfold :
      (mkYInfo ls e).foldl (fun (acc : Nat × Nat × Nat) info =>
        let (gu, tgt, q) := info
        bif Nat.beq (dot5u (unpack5 a) gu) tgt then
          bif Nat.beq q 0 then (Nat.add acc.1 1, acc.2.1, acc.2.2)
          else bif Nat.beq q 1 then (acc.1, Nat.add acc.2.1 1, acc.2.2)
          else (acc.1, acc.2.1, Nat.add acc.2.2 1)
        else acc) (bif Nat.beq a 0 then 81 else 0, 0, 0) =
      (∑ y : V3, g0 y, ∑ y : V3, g1 y, ∑ y : V3, g2 y) := by
    unfold mkYInfo; rw [List.foldl_map]
    rw [foldl_congr nzY26 (bif Nat.beq a 0 then 81 else 0, 0, 0)
      (g := fun (acc : Nat × Nat × Nat) y => (acc.1 + g0 (dec3 y), acc.2.1 + g1 (dec3 y), acc.2.2 + g2 (dec3 y)))
      (fun acc y hy => by
        dsimp only
        have hyne : dec3 y ≠ 0 := (nzY26_mem (dec3 y)).mp (List.mem_map_of_mem hy)
        have hqlt : vDot3 y e < 3 := Nat.mod_lt _ (by decide)
        have hcd := cast_vDot3 y e
        simp only [nat_add_eq, nat_sub_eq, nat_mod_eq, nat_beq_eq, hcond y]
        by_cases hdot : (lam (dec3 y) + av) ⬝ᵥ Block5D.g5 (dec3 y) = 0
        · have heta : Block5D.eta lam av (dec3 y) = 1 := by simp only [Block5D.eta, hyne, hdot, ↓reduceIte]
          have hcases : vDot3 y e = 0 ∨ vDot3 y e = 1 ∨ vDot3 y e = 2 := by omega
          rcases hcases with hv | hv | hv <;> rw [hv] at hcd ⊢
          · have hye : dec3 y ⬝ᵥ ev = 0 := by simpa [ev] using hcd.symm
            simp only [hdot, decide_true, Bool.cond_true, g0, g1, g2, heta, hye, h01, h02, ↓reduceIte, Nat.add_zero]
          · have hye : dec3 y ⬝ᵥ ev = 1 := by simpa [ev] using hcd.symm
            simp only [hdot, show (1 : Nat) ≠ 0 by decide, decide_false, decide_true, Bool.cond_false, Bool.cond_true,
              g0, g1, g2, heta, hye, h01.symm, h12, ↓reduceIte, Nat.add_zero]
          · have hye : dec3 y ⬝ᵥ ev = 2 := by simpa [ev] using hcd.symm
            simp only [hdot, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, decide_false, decide_true,
              Bool.cond_false, Bool.cond_true, g0, g1, g2, heta, hye, h02.symm, h12.symm, ↓reduceIte, Nat.add_zero]
        · have heta : Block5D.eta lam av (dec3 y) = 0 := by simp only [Block5D.eta, hyne, hdot, ↓reduceIte]
          simp only [hdot, decide_false, Bool.cond_false, g0, g1, g2, heta, ite_self, Nat.add_zero]),
      foldl_triple_eq, sum_nzY26_eq g0, sum_nzY26_eq g1, sum_nzY26_eq g2, Nat.zero_add, Nat.zero_add]
    have hsplit : ∀ f : V3 → Nat, (∑ y : V3, f y) = f 0 + ∑ y : V3, if y ≠ 0 then f y else 0 := fun f => by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V3))]
      exact congrArg (f 0 + ·) (by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext y; simp [Finset.mem_erase]) (fun _ _ => rfl))
    have hinit : (bif Nat.beq a 0 then 81 else 0) = g0 0 := by
      simp only [g0, zero_dotProduct, ↓reduceIte, Block5D.eta, nat_beq_eq, av, dec5_eq_zero_iff ha]
      by_cases ha0 : a = 0 <;> simp [ha0]
    exact Prod.ext (by rw [hsplit g0, hinit])
      (Prod.ext (by rw [hsplit g1]; simp [g1, h01]) (by rw [hsplit g2]; simp [g2, h02]))
  unfold baseEntry; dsimp only; rw [hfold]
  set f0 := ∑ y : V3, g0 y; set f1 := ∑ y : V3, g1 y; set f2 := ∑ y : V3, g2 y
  have hz3 : ∀ z : K3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  have hsum_all : f0 + (f1 + f2) = ∑ y : V3, Block5D.eta lam av y := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by
      rcases hz3 (y ⬝ᵥ ev) with h | h | h <;>
        simp [g0, g1, g2, h, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have htot_lt : f0 + (f1 + f2) < 128 := by
    rw [hsum_all]
    have hle : (∑ y : V3, Block5D.eta lam av y) ≤ ∑ y : V3, if y = 0 then 81 else 1 :=
      Finset.sum_le_sum fun y _ => by unfold Block5D.eta; split_ifs <;> omega
    have htop : (∑ y : V3, if y = 0 then 81 else 1) = 107 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : V3))]; simp only [↓reduceIte]
      have hrest : (∑ y ∈ Finset.univ.erase (0 : V3), if y = 0 then (81 : Nat) else 1) = 26 := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : Nat)) fun y hy => by simp [(Finset.mem_erase.mp hy).1],
          Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Block5D.card_vec3]; rfl
      omega
    omega
  set tot := f0 + (f1 + f2); set y0 := tot - f0; set y1 := tot - f2; set y2 := tot - f1
  have hpack : tot + Nat.shiftLeft (y0 + Nat.shiftLeft (y1 + Nat.shiftLeft y2 7) 7) 7 =
      tot + 128 * (y0 + 128 * (y1 + 128 * y2)) := by simp only [shiftLeft_eq_mul]; ring
  have hy_eq : ∀ ph : Nat, ph < 3 →
      (if ph = 0 then y0 else if ph = 1 then y1 else y2) =
        ∑ y : V3, if (ph : K3) + y ⬝ᵥ ev ≠ 0 then Block5D.eta lam av y else 0 := by
    have h11 : (1 : K3) + 1 ≠ 0 := by decide
    have h12z : (1 : K3) + 2 = 0 := by decide
    have h21z : (2 : K3) + 1 = 0 := by decide
    have h22 : (2 : K3) + 2 ≠ 0 := by decide
    intro ph hph
    have hcases : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · have : y0 = f1 + f2 := by omega
      simp only [↓reduceIte, this, f1, f2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        rcases hz3 (y ⬝ᵥ ev) with h | h | h <;> simp [g1, g2, h, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · have : y1 = f0 + f1 := by omega
      simp only [one_ne_zero, ↓reduceIte, this, f0, f1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        rcases hz3 (y ⬝ᵥ ev) with h | h | h <;>
          simp [g0, g1, h, h01, h01.symm, h02.symm, h12.symm, h11, h12z]
    · have : y2 = f0 + f2 := by omega
      simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte, this, f0, f2,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => by
        rcases hz3 (y ⬝ᵥ ev) with h | h | h <;>
          simp [g0, g2, h, h02, h12, h01.symm, h02.symm, h21z, h22]
  refine ⟨?_, ?_, ?_⟩
  · simp only [nat_add_eq, nat_sub_eq]; rw [hpack]; omega
  · simp only [nat_add_eq, nat_sub_eq]; change Nat.land _ (2 ^ 7 - 1) = _
    rw [land_two_pow_sub_one, hpack, ← hsum_all]; omega
  · intro ph hph; simp only [nat_add_eq, nat_sub_eq]
    change Nat.land (Nat.shiftRight _ (7 * (1 + ph))) (2 ^ 7 - 1) = _
    rw [land_two_pow_sub_one, shiftRight_eq_div, hpack, ← hy_eq ph hph]
    have h3 : (tot + 128 * (y0 + 128 * (y1 + 128 * y2))) / 128 % 128 = y0 ∧
        (tot + 128 * (y0 + 128 * (y1 + 128 * y2))) / 16384 % 128 = y1 ∧
        (tot + 128 * (y0 + 128 * (y1 + 128 * y2))) / 2097152 % 128 = y2 := by
      have hy0 : y0 < 128 := by omega
      have hy1 : y1 < 128 := by omega
      have hy2 : y2 < 128 := by omega
      generalize tot = t0 at htot_lt ⊢; generalize y0 = t1 at hy0 ⊢
      generalize y1 = t2 at hy1 ⊢; generalize y2 = t3 at hy2 ⊢; omega
    have hcases : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · rw [show 2 ^ (7 * (1 + 0)) = 128 from rfl]; simp only [↓reduceIte]; exact h3.1
    · rw [show 2 ^ (7 * (1 + 1)) = 16384 from rfl]; simp only [one_ne_zero, ↓reduceIte]; exact h3.2.1
    · rw [show 2 ^ (7 * (1 + 2)) = 2097152 from rfl]
      simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; exact h3.2.2

private theorem baseLookup_lor_shiftLeft (acc v : Nat) (hv : v < 2 ^ 28) (k : Nat) :
    baseLookup (Nat.lor (Nat.shiftLeft acc 28) v) k = if k = 0 then v else baseLookup acc (k - 1) := by
  have hdisj : Nat.lor (Nat.shiftLeft acc 28) v = acc * 2 ^ 28 + v := by
    change (acc <<< 28 ||| v) = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt hv acc, Nat.shiftLeft_eq]
  unfold baseLookup
  change Nat.land (Nat.shiftRight _ (28 * k)) (2 ^ 28 - 1) = _
  rw [hdisj, land_two_pow_sub_one, shiftRight_eq_div]
  cases k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.div_one, ↓reduceIte]
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  | succ k' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    change (acc * 2 ^ 28 + v) / 2 ^ (28 * (k' + 1)) % 2 ^ 28 = Nat.land (Nat.shiftRight acc (28 * k')) (2 ^ 28 - 1)
    rw [land_two_pow_sub_one, shiftRight_eq_div]
    have hpow : 2 ^ (28 * (k' + 1)) = 2 ^ 28 * 2 ^ (28 * k') := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, mul_comm acc (2 ^ 28),
      Nat.add_mul_div_left _ _ (pow_pos (by decide : 0 < 2) 28), Nat.div_eq_of_lt hv, Nat.zero_add]

private theorem baseLookup_mkBasePackAux (yinfo : List ((Nat × Nat × Nat × Nat × Nat) × Nat × Nat))
    (hb : ∀ a < 243, baseEntry yinfo a < 2 ^ 28) :
    ∀ n ≤ 243, ∀ acc a,
      baseLookup (mkBasePackAux yinfo n acc) a = if a < n then baseEntry yinfo a else baseLookup acc (a - n)
  | 0, _, _, _ => by simp [mkBasePackAux]
  | n + 1, hn, acc, a => by
    unfold mkBasePackAux
    rw [baseLookup_mkBasePackAux yinfo hb n (by omega) _ a]
    by_cases hlt : a < n
    · simp [hlt, show a < n + 1 by omega]
    · simp only [hlt, ↓reduceIte, baseLookup_lor_shiftLeft acc _ (hb n (by omega))]
      by_cases heq : a = n
      · subst heq; simp
      · simp [show a - n ≠ 0 by omega, show ¬ a < n + 1 by omega, show a - n - 1 = a - (n + 1) by omega]

private theorem baseLookup_mkBasePack (tp : TmplSpec) {a : Nat} (ha : a < 243) :
    baseLookup (mkBasePack tp) a = baseEntry (mkYInfo tp.ls tp.e) a := by
  unfold mkBasePack
  simpa [ha] using baseLookup_mkBasePackAux (mkYInfo tp.ls tp.e)
    (fun x hx => (baseEntry_spec tp.ls tp.e x hx).1) 243 (le_refl 243) 0 a

private theorem makeTails_snd_lt3 (hs ss : List Nat) (h0 : ss.getD 0 0 < 3) :
    ∀ k, ∀ tl ∈ makeTails hs ss k, tl.2 < 3
  | 0, tl, hmem => by simp only [makeTails, List.mem_singleton] at hmem; rw [hmem]; exact h0
  | k + 1, tl, hmem => by
    unfold makeTails at hmem
    have hfold : ∀ (l acc : List (Nat × Nat)), (∀ x ∈ acc, x.2 < 3) →
        ∀ x ∈ l.foldr (fun (p : Nat × Nat) a =>
          (vAdd5 p.1 (hs.getD k 0), Nat.mod (Nat.add p.2 (ss.getD (Nat.add k 1) 0)) 3) ::
          (vAdd5 p.1 (vScale5 2 (hs.getD k 0)), Nat.mod (Nat.add p.2 (Nat.mul 2 (ss.getD (Nat.add k 1) 0))) 3) :: a) acc,
        x.2 < 3 := by
      intro l acc hacc x hx
      induction l with
      | nil => exact hacc x hx
      | cons p ps ih =>
        simp only [List.foldr_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx'
        · exact Nat.mod_lt _ (by decide)
        · exact Nat.mod_lt _ (by decide)
        · exact ih hx'
    exact hfold _ [] (fun _ h => by cases h) tl hmem

private theorem sum_makeTails (hs ss : List Nat) :
    ∀ k (F : V5 → K3 → Nat),
      ((makeTails hs ss k).map (fun tl => F (dec5 tl.1) (tl.2 : K3))).sum =
        ∑ eps : Fin k → Bool,
          F (∑ r : Fin k, Block5D.signK (eps r) • dec5 (hs.getD r.val 0))
            ((ss.getD 0 0 : K3) + ∑ r : Fin k, Block5D.signK (eps r) * (ss.getD (r.val + 1) 0 : K3))
  | 0, F => by simp [makeTails, dec5_zero]
  | k + 1, F => by
    unfold makeTails
    have hfold : ∀ l : List (Nat × Nat),
        ((l.foldr (fun (p : Nat × Nat) acc =>
          (vAdd5 p.1 (hs.getD k 0), Nat.mod (Nat.add p.2 (ss.getD (Nat.add k 1) 0)) 3) ::
          (vAdd5 p.1 (vScale5 2 (hs.getD k 0)), Nat.mod (Nat.add p.2 (Nat.mul 2 (ss.getD (Nat.add k 1) 0))) 3) :: acc) []).map
          (fun tl => F (dec5 tl.1) (tl.2 : K3))).sum =
        (l.map (fun p =>
          F (dec5 p.1 + (1 : K3) • dec5 (hs.getD k 0)) ((p.2 : K3) + (1 : K3) * (ss.getD (k + 1) 0 : K3)) +
          F (dec5 p.1 + (2 : K3) • dec5 (hs.getD k 0)) ((p.2 : K3) + (2 : K3) * (ss.getD (k + 1) 0 : K3)))).sum := by
      intro l; induction l with
      | nil => rfl
      | cons p ps ih =>
        rw [List.foldr_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, nat_add_eq, nat_mul_eq, nat_mod_eq,
          dec5_vAdd5, dec5_vScale5, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          one_smul, one_mul]; omega
    rw [hfold]
    set G : V5 → K3 → Nat := fun v ph =>
      F (v + (1 : K3) • dec5 (hs.getD k 0)) (ph + (1 : K3) * (ss.getD (k + 1) 0 : K3)) +
      F (v + (2 : K3) • dec5 (hs.getD k 0)) (ph + (2 : K3) * (ss.getD (k + 1) 0 : K3))
    change ((makeTails hs ss k).map (fun tl => G (dec5 tl.1) (tl.2 : K3))).sum = _
    rw [sum_makeTails hs ss k G]
    let e : ((Fin k → Bool) × Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.snoc (α := fun _ => Bool) p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last k))
        left_inv := fun ⟨f, b⟩ => Prod.ext (by ext i; simp [Fin.init, Fin.snoc]) (by simp [Fin.snoc])
        right_inv := fun f => by ext i; refine Fin.lastCases (by simp [Fin.snoc]) (fun j => by simp [Fin.init, Fin.snoc]) i }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun eps _ => ?_
    rw [Fintype.sum_bool]; dsimp only [G, e]
    have hsn1 : ∀ b : Bool, (∑ r : Fin (k + 1), Block5D.signK (Fin.snoc (α := fun _ => Bool) eps b r) • dec5 (hs.getD r.val 0)) =
        (∑ r : Fin k, Block5D.signK (eps r) • dec5 (hs.getD r.val 0)) + Block5D.signK b • dec5 (hs.getD k 0) :=
      fun b => by rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hsn2 : ∀ b : Bool, (∑ r : Fin (k + 1), Block5D.signK (Fin.snoc (α := fun _ => Bool) eps b r) * (ss.getD (r.val + 1) 0 : K3)) =
        (∑ r : Fin k, Block5D.signK (eps r) * (ss.getD (r.val + 1) 0 : K3)) + Block5D.signK b * (ss.getD (k + 1) 0 : K3) :=
      fun b => by rw [Fin.sum_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
    simp only [Equiv.coe_fn_mk, hsn1, hsn2]
    simp only [Block5D.signK, ↓reduceIte, Bool.false_eq_true, ← add_assoc]

private def tmplH (n : Nat) (tp : TmplSpec) : Fin n → V5 :=
  fun i => if i.val = 0 then 0 else dec5 (tp.hs.getD (i.val - 1) 0)

private def tmplSigma (n : Nat) (tp : TmplSpec) : Fin n → K3 :=
  fun i => ((tp.ss.getD i.val 0 : Nat) : K3)

private theorem sum_gt_equiv {n : Nat} {M : Type} [AddCommMonoid M]
    (j : Fin n) (g : {i : Fin n // j < i} → M) :
    (∑ i : {i : Fin n // j < i}, g i) = ∑ i : Fin n, if h : j < i then g ⟨i, h⟩ else 0 := by
  let s := Finset.univ.filter (fun i : Fin n => j < i)
  have h1 : (∑ i : {i : Fin n // j < i}, g i) = ∑ i ∈ s.attach, g ⟨i.val, (Finset.mem_filter.mp i.property).2⟩ :=
    Fintype.sum_equiv
      { toFun := fun i => ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
        invFun := fun i => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      _ _ fun _ => rfl
  rw [h1]
  have h2 : (∑ i ∈ s.attach, g ⟨i.val, (Finset.mem_filter.mp i.property).2⟩) =
      ∑ i ∈ s, if h : j < i then g ⟨i, h⟩ else 0 := by
    rw [← Finset.sum_attach s (fun i => if h : j < i then g ⟨i, h⟩ else 0)]
    exact Finset.sum_congr rfl fun i _ => by simp [(Finset.mem_filter.mp i.property).2]
  rw [h2, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases h : j < i <;> simp [h]

private theorem sum_rowTails_eq {n : Nat} (tp : TmplSpec)
    (hn : n = if tp.isFour then 4 else 3) (j : Fin n) (F : V5 → K3 → Nat) :
    ((rowTails tp j.val).map (fun tl => F (dec5 tl.1) (tl.2 : K3))).sum =
      ∑ eps : {i : Fin n // j < i} → Bool,
        F (Block5D.tailSum (tmplH n tp) j eps) (Block5D.tailPhase (tmplSigma n tp) j eps) := by
  unfold rowTails; simp only [nat_sub_eq]
  have hrem : (bif tp.isFour then 3 else 2) - j.val = n - 1 - j.val := by
    cases hf : tp.isFour <;> simp [hf] at hn ⊢ <;> omega
  rw [hrem, sum_makeTails]
  let idxE : Fin (n - 1 - j.val) ≃ {i : Fin n // j < i} :=
    { toFun := fun r => ⟨⟨j.val + 1 + r.val, by have := r.isLt; omega⟩, by change j.val < j.val + 1 + r.val; omega⟩
      invFun := fun i => ⟨i.val.val - j.val - 1, by have := i.property; have := i.val.isLt; omega⟩
      left_inv := fun ⟨r, _⟩ => Fin.ext (by change j.val + 1 + r - j.val - 1 = r; omega)
      right_inv := fun ⟨⟨i, _⟩, hi⟩ => Subtype.ext (Fin.ext (by change j.val + 1 + (i - j.val - 1) = i; have : j.val < i := hi; omega)) }
  let e : (Fin (n - 1 - j.val) → Bool) ≃ ({i : Fin n // j < i} → Bool) := Equiv.arrowCongr idxE (Equiv.refl Bool)
  have hdrop : ∀ (l : List Nat) (a b : Nat), (l.drop a).getD b 0 = l.getD (a + b) 0 :=
    fun l a b => by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  refine Fintype.sum_equiv e _ _ fun eps => ?_
  have hsumV : (∑ r : Fin (n - 1 - j.val), Block5D.signK (eps r) • dec5 ((tp.hs.drop j.val).getD r.val 0)) =
      Block5D.tailSum (tmplH n tp) j (e eps) := by
    unfold Block5D.tailSum
    rw [← sum_gt_equiv j (fun i => Block5D.signK (e eps i) • tmplH n tp i.val)]
    refine Fintype.sum_equiv idxE _ _ fun r => ?_
    have hev : e eps (idxE r) = eps r := by simp [e]
    rw [hev, hdrop]; unfold tmplH
    change Block5D.signK (eps r) • dec5 (tp.hs.getD (j.val + r.val) 0) =
      Block5D.signK (eps r) • if j.val + 1 + r.val = 0 then 0 else dec5 (tp.hs.getD (j.val + 1 + r.val - 1) 0)
    have hne : j.val + 1 + r.val ≠ 0 := by omega
    simp only [hne, ↓reduceIte, show j.val + 1 + r.val - 1 = j.val + r.val by omega]
  have hsumPh : (((tp.ss.drop j.val).getD 0 0 : K3) +
      ∑ r : Fin (n - 1 - j.val), Block5D.signK (eps r) * ((tp.ss.drop j.val).getD (r.val + 1) 0 : K3)) =
      Block5D.tailPhase (tmplSigma n tp) j (e eps) := by
    unfold Block5D.tailPhase
    rw [show ((tp.ss.drop j.val).getD 0 0 : K3) = tmplSigma n tp j by rw [hdrop, Nat.add_zero]; rfl]
    congr 1; rw [← sum_gt_equiv j (fun i => Block5D.signK (e eps i) * tmplSigma n tp i.val)]
    refine Fintype.sum_equiv idxE _ _ fun r => ?_
    have hev : e eps (idxE r) = eps r := by simp [e]
    rw [hev, hdrop]; unfold tmplSigma
    rw [show j.val + (r.val + 1) = j.val + 1 + r.val by omega]; rfl
  rw [hsumV, hsumPh]

private theorem evalScoreOff_rx_ry {n : Nat} (tp : TmplSpec) (bpack : Nat)
    (hbpack : ∀ a < 243, baseLookup bpack a = baseEntry (mkYInfo tp.ls tp.e) a)
    (hn : n = if tp.isFour then 4 else 3)
    (hss : tp.ss.all (fun s => Nat.blt s 3) = true)
    (j : Fin n) (c : Nat) :
    (rowTails tp j.val).foldl (fun (acc : Nat × Nat) tl =>
      let e := baseLookup bpack (vAdd5 c tl.1)
      let dx := Nat.land e 127
      let dy := Nat.land (Nat.shiftRight e (Nat.mul 7 (Nat.add 1 tl.2))) 127
      (Nat.add acc.1 dx, Nat.add acc.2 dy)) (0, 0) =
    (Block5D.pDigit (linMap tp.ls) (tmplH n tp) (dec5 c) j,
     Block5D.bDigit (linMap tp.ls) (tmplH n tp) (dec5 c) (tmplSigma n tp) (dec3 tp.e) j) := by
  have hss0 : (tp.ss.drop j.val).getD 0 0 < 3 := by
    have hdrop : (tp.ss.drop j.val).getD 0 0 = tp.ss.getD j.val 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [hdrop, List.getD_eq_getElem?_getD]
    cases hget : tp.ss[j.val]? with
    | none => simp
    | some v =>
      simp only [Option.getD_some]
      have := List.all_eq_true.mp hss v (List.mem_of_getElem? hget)
      simpa using this
  have hlt3 : ∀ tl ∈ rowTails tp j.val, tl.2 < 3 := makeTails_snd_lt3 _ _ hss0 _
  rw [foldl_congr (rowTails tp j.val) (0, 0)
    (g := fun (acc : Nat × Nat) tl =>
      (acc.1 + ∑ y : V3, Block5D.eta (linMap tp.ls) (dec5 c + dec5 tl.1) y,
       acc.2 + ∑ y : V3, if (tl.2 : K3) + y ⬝ᵥ dec3 tp.e ≠ 0
         then Block5D.eta (linMap tp.ls) (dec5 c + dec5 tl.1) y else 0))
    (fun acc tl htl => by
      simp only [nat_add_eq, nat_mul_eq]
      have htl3 : tl.2 < 3 := hlt3 tl htl
      have hv_lt : vAdd5 c tl.1 < 243 := mk5_lt243 _ _ _ _ _
      have hbs := baseEntry_spec tp.ls tp.e (vAdd5 c tl.1) hv_lt
      rw [hbpack _ hv_lt, hbs.2.1, hbs.2.2 tl.2 htl3, dec5_vAdd5]),
    foldl_pair_eq, Nat.zero_add, Nat.zero_add]
  exact Prod.ext
    (sum_rowTails_eq tp hn j (fun v _ => ∑ y : V3, Block5D.eta (linMap tp.ls) (dec5 c + v) y))
    (sum_rowTails_eq tp hn j (fun v ph => ∑ y : V3, if ph + y ⬝ᵥ dec3 tp.e ≠ 0
      then Block5D.eta (linMap tp.ls) (dec5 c + v) y else 0))

private theorem checkWitGroup_sound (bpack : Nat) (tails : List (Nat × Nat))
    (isFour : Bool) (j hPrev xOff yVal : Nat) :
    ∀ cnt wit dmask wit' dmask',
      checkWitGroup bpack tails isFour j hPrev xOff yVal cnt wit dmask = (true, wit', dmask') →
      (0 < cnt → ∃ c < 243, evalScoreOff bpack tails isFour j hPrev c = (true, xOff, yVal)) ∧
      (∀ idx, dmask'.testBit idx = true →
        dmask.testBit idx = true ∨
        (isFour = true ∧ (j = 1 ∨ j = 3) ∧
          ∃ c < 243, evalScoreOff bpack tails isFour j hPrev c = (true, xOff, yVal) ∧
            vSub5 c hPrev ≠ 0 ∧ dirIdx (vSub5 c hPrev) = idx))
  | 0, _, dmask, _, dmask', h => by
    simp only [checkWitGroup, Prod.mk.injEq] at h; rcases h with ⟨_, _, rfl⟩
    exact ⟨fun h0 => by omega, fun _ hb => Or.inl hb⟩
  | cnt + 1, wit, dmask, wit', dmask', h => by
    unfold checkWitGroup at h; dsimp only at h
    set c := Nat.land wit 255
    cases hev : evalScoreOff bpack tails isFour j hPrev c with
    | mk okS rest =>
    cases rest with
    | mk ex ey =>
    rw [hev] at h; dsimp only at h
    set d := vSub5 c hPrev
    set condD := isFour && (Nat.beq j 1 || Nat.beq j 3) && !(Nat.beq d 0)
    set dm := bif condD then Nat.lor dmask (Nat.shiftLeft 1 (dirIdx d)) else dmask
    cases hok : (Nat.blt c 243 && okS && Nat.beq ex xOff && Nat.beq ey yVal) with
    | false => simp only [hok, Bool.cond_false, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
    | true =>
      simp only [hok, Bool.cond_true] at h
      simp only [nat_blt_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hc_lt : c < 243 := hok.1.1.1
      have hev_eq : evalScoreOff bpack tails isFour j hPrev c = (true, xOff, yVal) := by
        rw [hev, hok.1.1.2, hok.1.2, hok.2]
      have hrec := checkWitGroup_sound bpack tails isFour j hPrev xOff yVal
        cnt (Nat.shiftRight wit 8) dm wit' dmask' h
      refine ⟨fun _ => ⟨c, hc_lt, hev_eq⟩, fun idx hidx => ?_⟩
      rcases hrec.2 idx hidx with hdm | hfound
      · cases hcd : condD with
        | false => simp only [dm, hcd, Bool.cond_false] at hdm; exact Or.inl hdm
        | true =>
          simp only [dm, hcd, Bool.cond_true, testBit_lor_eq, testBit_one_shiftLeft,
            Bool.or_eq_true, decide_eq_true_eq] at hdm
          rcases hdm with hold | hdir
          · exact Or.inl hold
          · simp only [condD, nat_beq_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              decide_eq_true_eq, decide_eq_false_iff_not] at hcd
            exact Or.inr ⟨hcd.1.1, hcd.1.2, c, hc_lt, hev_eq, hcd.2, hdir⟩
      · exact Or.inr hfound

private theorem checkRowWitAux_acc_sub (bpack : Nat) (tails : List (Nat × Nat))
    (isFour : Bool) (j hPrev mod3 : Nat) :
    ∀ fuel lut wit acc acc',
      checkRowWitAux bpack tails isFour j hPrev mod3 fuel lut wit acc = (true, acc') →
      ∀ x ∈ acc, x ∈ acc'
  | 0, _, _, _, _, h, x, hx => by simp only [checkRowWitAux, Prod.mk.injEq] at h; rw [← h.2]; exact hx
  | fuel + 1, lut, wit, acc, acc', h, x, hx => by
    unfold checkRowWitAux at h; dsimp only at h
    cases hz : Nat.beq lut 0 with
    | true => simp only [hz, Bool.cond_true, Prod.mk.injEq] at h; rw [← h.2]; exact hx
    | false =>
      simp only [hz, Bool.cond_false] at h
      cases hok1 : (Nat.blt 0 (Nat.land wit 255) &&
          Nat.ble (Nat.shiftRight (Nat.land lut 17179869183) 17) (Nat.land (Nat.land lut 17179869183) 131071) &&
          Nat.beq (Nat.mod (Nat.land (Nat.land lut 17179869183) 131071) 3) mod3) with
      | false => simp only [hok1, Bool.cond_false, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
      | true =>
        simp only [hok1, Bool.cond_true] at h
        cases hgr : checkWitGroup bpack tails isFour j hPrev
            (Nat.land (Nat.land lut 17179869183) 131071)
            (Nat.shiftRight (Nat.land lut 17179869183) 17)
            (Nat.land wit 255) (Nat.shiftRight wit 8) 0 with
        | mk okG rest =>
        cases rest with
        | mk wit2 dm =>
        rw [hgr] at h
        cases okG with
        | false => simp at h
        | true =>
          simp only [Bool.cond_true] at h
          exact checkRowWitAux_acc_sub bpack tails isFour j hPrev mod3
            fuel (Nat.shiftRight lut 34) wit2 (dm :: acc) acc' h x (List.mem_cons_of_mem dm hx)

private theorem checkRowWitAux_sound (bpack : Nat) (tails : List (Nat × Nat))
    (isFour : Bool) (j hPrev mod3 : Nat) :
    ∀ fuel lut wit acc acc',
      checkRowWitAux bpack tails isFour j hPrev mod3 fuel lut wit acc = (true, acc') →
      ∀ code ∈ unpackLutAux fuel lut,
        let xOff := Nat.land code 131071
        let yVal := Nat.shiftRight code 17
        (∃ c < 243, evalScoreOff bpack tails isFour j hPrev c = (true, xOff, yVal)) ∧
        (∃ dm ∈ acc', ∀ idx, dm.testBit idx = true →
          isFour = true ∧ (j = 1 ∨ j = 3) ∧
          ∃ c < 243, evalScoreOff bpack tails isFour j hPrev c = (true, xOff, yVal) ∧
            vSub5 c hPrev ≠ 0 ∧ dirIdx (vSub5 c hPrev) = idx)
  | 0, _, _, _, _, _, _, hmem => by simp [unpackLutAux] at hmem
  | fuel + 1, lut, wit, acc, acc', h, code, hmem => by
    unfold checkRowWitAux at h; dsimp only at h
    unfold unpackLutAux at hmem
    cases hz : Nat.beq lut 0 with
    | true => simp only [hz, Bool.cond_true, List.not_mem_nil] at hmem
    | false =>
      simp only [hz, Bool.cond_false] at h hmem
      set slot := Nat.land lut 17179869183
      set xOff := Nat.land slot 131071
      set yVal := Nat.shiftRight slot 17
      set cnt := Nat.land wit 255
      cases hok1 : (Nat.blt 0 cnt && Nat.ble yVal xOff && Nat.beq (Nat.mod xOff 3) mod3) with
      | false => simp only [hok1, Bool.cond_false, Prod.mk.injEq, Bool.false_eq_true, false_and] at h
      | true =>
        simp only [hok1, Bool.cond_true] at h
        simp only [nat_blt_eq, nat_ble_eq, nat_mod_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hok1
        cases hgrp : checkWitGroup bpack tails isFour j hPrev xOff yVal cnt (Nat.shiftRight wit 8) 0 with
        | mk okG rest =>
        cases rest with
        | mk wit2 dmask =>
        rw [hgrp] at h
        cases okG with
        | false => simp at h
        | true =>
          simp only [Bool.cond_true] at h
          rcases List.mem_cons.mp hmem with rfl | htail
          · have hwg := checkWitGroup_sound bpack tails isFour j hPrev xOff yVal cnt (Nat.shiftRight wit 8) 0 wit2 dmask hgrp
            have hmem_dm := checkRowWitAux_acc_sub bpack tails isFour j hPrev mod3 fuel
              (Nat.shiftRight lut 34) wit2 (dmask :: acc) acc' h dmask (List.mem_cons_self ..)
            refine ⟨hwg.1 hok1.1.1, dmask, hmem_dm, fun idx hidx => ?_⟩
            rcases hwg.2 idx hidx with h0 | hres
            · simp at h0
            · exact hres
          · exact checkRowWitAux_sound bpack tails isFour j hPrev mod3
              fuel (Nat.shiftRight lut 34) wit2 (dmask :: acc) acc' h code htail

private theorem supportOf_sound :
    ∀ k ≤ 121, ∀ m acc j,
      (supportOf k m acc).testBit j = true →
      acc.testBit j = true ∨
        ∃ i < 121, 121 - k ≤ i ∧ m.testBit (i - (121 - k)) = true ∧ (dirAdjRow i).testBit j = true
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, hk, m, acc, j, h => by
    unfold supportOf at h; simp only [nat_sub_eq, nat_beq_eq] at h
    by_cases hm0 : m = 0
    · simp only [hm0, decide_true, Bool.cond_true] at h; exact Or.inl h
    · simp only [hm0, decide_false, Bool.cond_false] at h
      rcases supportOf_sound k (by omega) (Nat.shiftRight m 1) _ j h with hacc2 | ⟨i, hi121, hilo, hmbit, hadj⟩
      · by_cases hm1 : Nat.land m 1 = 0
        · simp only [hm1, decide_true, Bool.cond_true] at hacc2; exact Or.inl hacc2
        · simp only [hm1, decide_false, Bool.cond_false, testBit_lor_eq, Bool.or_eq_true] at hacc2
          rcases hacc2 with hold | hdir
          · exact Or.inl hold
          · refine Or.inr ⟨120 - k, by omega, by omega, ?_, hdir⟩
            rw [show 120 - k - (121 - (k + 1)) = 0 by omega, testBit_zero_eq_mod2, ← land_one_eq_mod2]
            exact decide_eq_true hm1
      · refine Or.inr ⟨i, hi121, by omega, ?_, hadj⟩
        rw [testBit_shiftRight_eq] at hmbit
        rwa [show 1 + (i - (121 - k)) = i - (121 - (k + 1)) by omega] at hmbit

private theorem checkCompat4_sound {ms1 ms3 : List Nat} (h : checkCompat4 ms1 ms3 = true)
    {m1 m3 : Nat} (hm1 : m1 ∈ ms1) (hm3 : m3 ∈ ms3) :
    ∃ idx1 idx3 : Nat, idx1 < 121 ∧ m1.testBit idx1 = true ∧ m3.testBit idx3 = true ∧
      (dirAdjRow idx1).testBit idx3 = true := by
  have h3 := List.all_eq_true.mp (List.all_eq_true.mp h m1 hm1) m3 hm3
  simp only [nat_beq_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h3
  obtain ⟨idx3, hm3b, hsup⟩ := (land_ne_zero_iff _ _).mp h3
  rcases supportOf_sound 121 (le_refl 121) m1 0 idx3 hsup with h0 | ⟨idx1, hlt, _, hm1b, hadj⟩
  · simp at h0
  · simp only [Nat.sub_self, Nat.sub_zero] at hm1b; exact ⟨idx1, idx3, hlt, hm1b, hm3b, hadj⟩

private theorem dec5_ite_zero {d : Nat} (hd : d < 243) (c : Nat) :
    (bif Nat.beq d 0 then c else 0) = if dec5 d = 0 then c else 0 := by
  simp only [nat_beq_eq, dec5_eq_zero_iff hd]; by_cases h : d = 0 <;> simp [h]

private theorem checkTmpl3_sound {tp : TmplSpec} {l0 l1 l2 w0 w1 w2 : Nat}
    (hf4 : tp.isFour = false)
    (hss : tp.ss.all (fun s => Nat.blt s 3) = true)
    (hchk : checkTmpl3 tp l0 l1 l2 w0 w1 w2 = true)
    {c0 c1 c2 : Nat}
    (hc0 : c0 ∈ unpackLut l0) (hc1 : c1 ∈ unpackLut l1) (hc2 : c2 ∈ unpackLut l2)
    {m f t : Nat} (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    (ht : t + 48 * f * (tp.scale + ((c0 >>> 17) + (c1 >>> 17) + (c2 >>> 17))) =
      m * (tp.base + 16 * ((c0 &&& 131071) + (c1 &&& 131071) + (c2 &&& 131071)))) :
    HasCount t := by
  unfold checkTmpl3 at hchk
  have hku := checkKU_sound (Bool.and_eq_true _ _ |>.mp hchk).1
  simp only [hf4, Bool.false_eq_true, ↓reduceIte] at hku
  have hrest := (Bool.and_eq_true _ _ |>.mp hchk).2
  have hbpack : ∀ a < 243, baseLookup (mkBasePack tp) a = baseEntry (mkYInfo tp.ls tp.e) a :=
    fun a ha => baseLookup_mkBasePack tp ha
  generalize mkBasePack tp = bp at hrest hbpack
  cases hr0 : checkRowWitAux bp (rowTails tp 0) false 0 0 (tp.mod3s.getD 0 0) 128 l0 w0 [] with
  | mk ok0 acc0 =>
  cases hr1 : checkRowWitAux bp (rowTails tp 1) false 1 (tp.hs.getD 0 0) (tp.mod3s.getD 1 0) 128 l1 w1 [] with
  | mk ok1 acc1 =>
  cases hr2 : checkRowWitAux bp (rowTails tp 2) false 2 (tp.hs.getD 1 0) (tp.mod3s.getD 2 0) 128 l2 w2 [] with
  | mk ok2 acc2 =>
  simp only [hr0, hr1, hr2, Bool.and_eq_true] at hrest
  obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, hok0⟩, hok1⟩, hok2⟩ := hrest
  subst hok0; subst hok1; subst hok2
  obtain ⟨w0v, _, hev0⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr0 c0 hc0).1
  obtain ⟨w1v, _, hev1⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr1 c1 hc1).1
  obtain ⟨w2v, _, hev2⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr2 c2 hc2).1
  have hn3 : (3 : Nat) = if tp.isFour then 4 else 3 := by simp [hf4]
  set lam := linMap tp.ls; set sig := tmplSigma 3 tp; set ev := dec3 tp.e
  set cv : Fin 3 → V5 := ![dec5 w0v, dec5 w1v, dec5 w2v]
  set d1n := vSub5 w1v (tp.hs.getD 0 0); set d2n := vSub5 w2v (tp.hs.getD 1 0)
  set dv : Fin 3 → V5 := ![dec5 w0v, dec5 d1n, dec5 d2n]
  have hH : ∀ i : Fin 3, (0 : Fin 3) < i → cv i - dv i = tmplH 3 tp i := fun i hi => by
    fin_cases i
    · exact absurd hi (lt_irrefl _)
    · change dec5 w1v - dec5 (vSub5 w1v (tp.hs.getD 0 0)) = dec5 (tp.hs.getD 0 0); rw [dec5_vSub5]; abel
    · change dec5 w2v - dec5 (vSub5 w2v (tp.hs.getD 1 0)) = dec5 (tp.hs.getD 1 0); rw [dec5_vSub5]; abel
  have hpd : ∀ j : Fin 3, Block5D.pDigit lam (fun i => cv i - dv i) (cv j) j =
      Block5D.pDigit lam (tmplH 3 tp) (cv j) j := fun j =>
    Block5D.pDigit_congr_H lam (cv j) (fun i hi => hH i (lt_of_le_of_lt (Fin.zero_le j) hi))
  have hbd : ∀ j : Fin 3, Block5D.bDigit lam (fun i => cv i - dv i) (cv j) sig ev j =
      Block5D.bDigit lam (tmplH 3 tp) (cv j) sig ev j := fun j =>
    Block5D.bDigit_congr_H lam (cv j) sig ev (fun i hi => hH i (lt_of_le_of_lt (Fin.zero_le j) hi))
  have hrr0 := evalScoreOff_rx_ry tp bp hbpack hn3 hss 0 w0v
  have hrr1 := evalScoreOff_rx_ry tp bp hbpack hn3 hss 1 w1v
  have hrr2 := evalScoreOff_rx_ry tp bp hbpack hn3 hss 2 w2v
  dsimp only [Fin.val_zero] at hrr0; dsimp only [Fin.val_one] at hrr1; dsimp only [Fin.val_two] at hrr2
  unfold evalScoreOff at hev0 hev1 hev2
  rw [hrr0] at hev0; rw [hrr1] at hev1; rw [hrr2] at hev2
  simp only [show Nat.beq 0 0 = true from rfl, show Nat.beq 1 0 = false from rfl,
    show Nat.beq 1 1 = true from rfl, show Nat.beq 2 0 = false from rfl,
    show Nat.beq 2 1 = false from rfl, show Nat.beq 2 2 = true from rfl,
    Bool.cond_true, Bool.cond_false, nat_add_eq, nat_mul_eq, Prod.mk.injEq] at hev0 hev1 hev2
  have hd1_lt : d1n < 243 := mk5_lt243 _ _ _ _ _
  have hd2_lt : d2n < 243 := mk5_lt243 _ _ _ _ _
  have hA : tp.base + 16 * ((c0 &&& 131071) + (c1 &&& 131071) + (c2 &&& 131071)) = Block5D.blockA3 lam cv dv := by
    unfold Block5D.blockA3
    have hx0 : c0 &&& 131071 = 1 * Block5D.pDigit lam (tmplH 3 tp) (cv 0) 0 + 768 := hev0.2.1.symm
    have hx1 : c1 &&& 131071 = 9 * Block5D.pDigit lam (tmplH 3 tp) (cv 1) 1 +
        (22 * zOf d1n + ((if dec5 d1n = 0 then 891 else 0) + 768)) := by
      have := hev1.2.1.symm; rwa [← dec5_ite_zero hd1_lt 891]
    have hx2 : c2 &&& 131071 = 81 * Block5D.pDigit lam (tmplH 3 tp) (cv 2) 2 +
        (22 * zOf d2n + ((if dec5 d2n = 0 then 891 else 0) + 768)) := by
      have := hev2.2.1.symm; rwa [← dec5_ite_zero hd2_lt 891]
    rw [hx0, hx1, hx2, zOf_eq_zCount hd1_lt, zOf_eq_zCount hd2_lt, ← hpd 0, ← hpd 1, ← hpd 2]
    have hbase := hku.2.2.1; rw [hku.1] at hbase
    change _ = 577145 + 16 * (729 * Block5D.kappa lam +
      (Block5D.pDigit lam (fun i => cv i - dv i) (cv 0) 0 +
       9 * Block5D.pDigit lam (fun i => cv i - dv i) (cv 1) 1 +
       81 * Block5D.pDigit lam (fun i => cv i - dv i) (cv 2) 2) +
      (22 * Block5D.zCount (dec5 d1n) + 22 * Block5D.zCount (dec5 d2n))) +
      (if dec5 d1n = 0 then 648 * 22 else 0) + (if dec5 d2n = 0 then 648 * 22 else 0)
    split_ifs <;> linarith
  have hJ : tp.scale + ((c0 >>> 17) + (c1 >>> 17) + (c2 >>> 17)) = Block5D.blockJ3 lam cv dv sig ev := by
    unfold Block5D.blockJ3
    change tp.scale + (Nat.shiftRight c0 17 + Nat.shiftRight c1 17 + Nat.shiftRight c2 17) = _
    rw [hev0.2.2.symm, hev1.2.2.symm, hev2.2.2.symm]
    change tp.scale + (1 * Block5D.bDigit lam (tmplH 3 tp) (cv 0) sig ev 0 +
      9 * Block5D.bDigit lam (tmplH 3 tp) (cv 1) sig ev 1 +
      81 * Block5D.bDigit lam (tmplH 3 tp) (cv 2) sig ev 2) = _
    rw [← hbd 0, ← hbd 1, ← hbd 2, hku.2.2.2, hku.2.1]; ring
  rw [hA, hJ] at ht
  exact Block5D.hasCount_block3 lam cv dv sig ev m f hm hf hlt hq ht

private theorem checkTmpl4_sound {tp : TmplSpec} {l0 l1 l2 l3 w0 w1 w2 w3 : Nat}
    (hf4 : tp.isFour = true)
    (hss : tp.ss.all (fun s => Nat.blt s 3) = true)
    (hchk : checkTmpl4 tp l0 l1 l2 l3 w0 w1 w2 w3 = true)
    {c0 c1 c2 c3 : Nat}
    (hc0 : c0 ∈ unpackLut l0) (hc1 : c1 ∈ unpackLut l1)
    (hc2 : c2 ∈ unpackLut l2) (hc3 : c3 ∈ unpackLut l3)
    {m f t : Nat} (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m)
    (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    (ht : t + 48 * f * (tp.scale + ((c0 >>> 17) + (c1 >>> 17) + (c2 >>> 17) + (c3 >>> 17))) =
      m * (tp.base + 16 * ((c0 &&& 131071) + (c1 &&& 131071) + (c2 &&& 131071) + (c3 &&& 131071)))) :
    HasCount t := by
  unfold checkTmpl4 at hchk
  have hku := checkKU_sound (Bool.and_eq_true _ _ |>.mp hchk).1
  simp only [hf4, ↓reduceIte] at hku
  have hrest := (Bool.and_eq_true _ _ |>.mp hchk).2
  have hbpack : ∀ a < 243, baseLookup (mkBasePack tp) a = baseEntry (mkYInfo tp.ls tp.e) a :=
    fun a ha => baseLookup_mkBasePack tp ha
  generalize mkBasePack tp = bp at hrest hbpack
  cases hr0 : checkRowWitAux bp (rowTails tp 0) true 0 0 (tp.mod3s.getD 0 0) 128 l0 w0 [] with
  | mk ok0 acc0 =>
  cases hr1 : checkRowWitAux bp (rowTails tp 1) true 1 (tp.hs.getD 0 0) (tp.mod3s.getD 1 0) 128 l1 w1 [] with
  | mk ok1 acc1 =>
  cases hr2 : checkRowWitAux bp (rowTails tp 2) true 2 (tp.hs.getD 1 0) (tp.mod3s.getD 2 0) 128 l2 w2 [] with
  | mk ok2 acc2 =>
  cases hr3 : checkRowWitAux bp (rowTails tp 3) true 3 (tp.hs.getD 2 0) (tp.mod3s.getD 3 0) 128 l3 w3 [] with
  | mk ok3 acc3 =>
  simp only [hr0, hr1, hr2, hr3, Bool.and_eq_true] at hrest
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hok0⟩, hok1⟩, hok2⟩, hok3⟩, hcmp⟩ := hrest
  subst hok0; subst hok1; subst hok2; subst hok3
  obtain ⟨w0v, _, hev0⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr0 c0 hc0).1
  obtain ⟨dm1, hdm1_mem, hdm1_spec⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr1 c1 hc1).2
  obtain ⟨w2v, _, hev2⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr2 c2 hc2).1
  obtain ⟨dm3, hdm3_mem, hdm3_spec⟩ := (checkRowWitAux_sound _ _ _ _ _ _ _ _ _ _ _ hr3 c3 hc3).2
  obtain ⟨idx1, idx3, _, hbit1, hbit3, hadj⟩ := checkCompat4_sound hcmp hdm1_mem hdm3_mem
  obtain ⟨_, _, w1v, _, hev1, hd1ne, hdir1⟩ := hdm1_spec idx1 hbit1
  obtain ⟨_, _, w3v, _, hev3, hd3ne, hdir3⟩ := hdm3_spec idx3 hbit3
  have hn4 : (4 : Nat) = if tp.isFour then 4 else 3 := by simp [hf4]
  set lam := linMap tp.ls; set sig := tmplSigma 4 tp; set ev := dec3 tp.e
  set cv : Fin 4 → V5 := ![dec5 w0v, dec5 w1v, dec5 w2v, dec5 w3v]
  set d1n := vSub5 w1v (tp.hs.getD 0 0); set d2n := vSub5 w2v (tp.hs.getD 1 0); set d3n := vSub5 w3v (tp.hs.getD 2 0)
  set dv : Fin 4 → V5 := ![dec5 w0v, dec5 d1n, dec5 d2n, dec5 d3n]
  have hd1_lt : d1n < 243 := mk5_lt243 _ _ _ _ _
  have hd2_lt : d2n < 243 := mk5_lt243 _ _ _ _ _
  have hd3_lt : d3n < 243 := mk5_lt243 _ _ _ _ _
  have h13 : Block5D.Compatible5 (dv 1) (dv 3) :=
    dirAdj_compat_vecs (Nat.pos_of_ne_zero hd1ne) hd1_lt (Nat.pos_of_ne_zero hd3ne) hd3_lt (by rwa [hdir1, hdir3])
  have hH : ∀ i : Fin 4, (0 : Fin 4) < i → cv i - dv i = tmplH 4 tp i := fun i hi => by
    fin_cases i
    · exact absurd hi (lt_irrefl _)
    · change dec5 w1v - dec5 (vSub5 w1v (tp.hs.getD 0 0)) = dec5 (tp.hs.getD 0 0); rw [dec5_vSub5]; abel
    · change dec5 w2v - dec5 (vSub5 w2v (tp.hs.getD 1 0)) = dec5 (tp.hs.getD 1 0); rw [dec5_vSub5]; abel
    · change dec5 w3v - dec5 (vSub5 w3v (tp.hs.getD 2 0)) = dec5 (tp.hs.getD 2 0); rw [dec5_vSub5]; abel
  have hpd : ∀ j : Fin 4, Block5D.pDigit lam (fun i => cv i - dv i) (cv j) j =
      Block5D.pDigit lam (tmplH 4 tp) (cv j) j := fun j =>
    Block5D.pDigit_congr_H lam (cv j) (fun i hi => hH i (lt_of_le_of_lt (Fin.zero_le j) hi))
  have hbd : ∀ j : Fin 4, Block5D.bDigit lam (fun i => cv i - dv i) (cv j) sig ev j =
      Block5D.bDigit lam (tmplH 4 tp) (cv j) sig ev j := fun j =>
    Block5D.bDigit_congr_H lam (cv j) sig ev (fun i hi => hH i (lt_of_le_of_lt (Fin.zero_le j) hi))
  have hrr0 := evalScoreOff_rx_ry tp bp hbpack hn4 hss 0 w0v
  have hrr1 := evalScoreOff_rx_ry tp bp hbpack hn4 hss 1 w1v
  have hrr2 := evalScoreOff_rx_ry tp bp hbpack hn4 hss 2 w2v
  have hrr3 := evalScoreOff_rx_ry tp bp hbpack hn4 hss 3 w3v
  dsimp only [Fin.val_zero] at hrr0; dsimp only [Fin.val_one] at hrr1
  dsimp only [Fin.val_two] at hrr2; rw [show (3 : Fin 4).val = 3 from rfl] at hrr3
  unfold evalScoreOff at hev0 hev1 hev2 hev3
  rw [hrr0] at hev0; rw [hrr1] at hev1; rw [hrr2] at hev2; rw [hrr3] at hev3
  simp only [show Nat.beq 0 0 = true from rfl, show Nat.beq 1 0 = false from rfl,
    show Nat.beq 1 1 = true from rfl, show Nat.beq 1 2 = false from rfl,
    show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl,
    show Nat.beq 2 2 = true from rfl, show Nat.beq 3 0 = false from rfl,
    show Nat.beq 3 1 = false from rfl, show Nat.beq 3 2 = false from rfl,
    Bool.cond_true, Bool.cond_false, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_ble_eq,
    Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at hev0 hev1 hev2 hev3
  have hge1 : 824 ≤ 9 * Block5D.pDigit lam (tmplH 4 tp) (cv 1) 1 + (206 * zOf d1n + 768) := hev1.1.2
  have hge2 : 968 ≤ 81 * Block5D.pDigit lam (tmplH 4 tp) (cv 2) 2 +
      (242 * zOf d2n + ((if dec5 d2n = 0 then 9801 else 0) + 768)) := by
    have := hev2.1; rwa [← dec5_ite_zero hd2_lt 9801]
  have hge3 : 824 ≤ 729 * Block5D.pDigit lam (tmplH 4 tp) (cv 3) 3 + (206 * zOf d3n + 768) := hev3.1.2
  have hA : tp.base + 16 * ((c0 &&& 131071) + (c1 &&& 131071) + (c2 &&& 131071) + (c3 &&& 131071)) =
      Block5D.blockA4 lam cv dv := by
    unfold Block5D.blockA4
    have hx0 : c0 &&& 131071 = 1 * Block5D.pDigit lam (tmplH 4 tp) (cv 0) 0 + 768 := hev0.2.1.symm
    have hx1 : c1 &&& 131071 = (9 * Block5D.pDigit lam (tmplH 4 tp) (cv 1) 1 + (206 * zOf d1n + 768)) - 824 :=
      hev1.2.1.symm
    have hx2 : c2 &&& 131071 = (81 * Block5D.pDigit lam (tmplH 4 tp) (cv 2) 2 +
        (242 * zOf d2n + ((if dec5 d2n = 0 then 9801 else 0) + 768))) - 968 := by
      have := hev2.2.1.symm; rwa [← dec5_ite_zero hd2_lt 9801]
    have hx3 : c3 &&& 131071 = (729 * Block5D.pDigit lam (tmplH 4 tp) (cv 3) 3 + (206 * zOf d3n + 768)) - 824 :=
      hev3.2.1.symm
    rw [hx0, hx1, hx2, hx3]
    rw [zOf_eq_zCount hd1_lt, ← hpd 1] at hge1
    rw [zOf_eq_zCount hd2_lt, ← hpd 2] at hge2
    rw [zOf_eq_zCount hd3_lt, ← hpd 3] at hge3
    rw [zOf_eq_zCount hd1_lt, zOf_eq_zCount hd2_lt, zOf_eq_zCount hd3_lt,
      ← hpd 0, ← hpd 1, ← hpd 2, ← hpd 3]
    have hbase := hku.2.2.1; rw [hku.1] at hbase
    change _ = 5224883 + 16 * (6561 * Block5D.kappa lam +
      (Block5D.pDigit lam (fun i => cv i - dv i) (cv 0) 0 +
       9 * Block5D.pDigit lam (fun i => cv i - dv i) (cv 1) 1 +
       81 * Block5D.pDigit lam (fun i => cv i - dv i) (cv 2) 2 +
       729 * Block5D.pDigit lam (fun i => cv i - dv i) (cv 3) 3) +
      (206 * Block5D.zCount (dec5 d1n) + 242 * Block5D.zCount (dec5 d2n) + 206 * Block5D.zCount (dec5 d3n))) +
      (if dec5 d2n = 0 then 648 * 242 else 0)
    split_ifs at hge2 ⊢ <;>
      (have hs1 := Nat.sub_add_cancel hge1; have hs2 := Nat.sub_add_cancel hge2;
       have hs3 := Nat.sub_add_cancel hge3; linarith)
  have hJ : tp.scale + ((c0 >>> 17) + (c1 >>> 17) + (c2 >>> 17) + (c3 >>> 17)) = Block5D.blockJ4 lam cv dv sig ev := by
    unfold Block5D.blockJ4
    change tp.scale + (Nat.shiftRight c0 17 + Nat.shiftRight c1 17 + Nat.shiftRight c2 17 + Nat.shiftRight c3 17) = _
    rw [hev0.2.2.symm, hev1.2.2.symm, hev2.2.2.symm, hev3.2.2.symm]
    change tp.scale + (1 * Block5D.bDigit lam (tmplH 4 tp) (cv 0) sig ev 0 +
      9 * Block5D.bDigit lam (tmplH 4 tp) (cv 1) sig ev 1 +
      81 * Block5D.bDigit lam (tmplH 4 tp) (cv 2) sig ev 2 +
      729 * Block5D.bDigit lam (tmplH 4 tp) (cv 3) sig ev 3) = _
    rw [← hbd 0, ← hbd 1, ← hbd 2, ← hbd 3, hku.2.2.2, hku.2.1]; ring
  rw [hA, hJ] at ht
  exact Block5D.hasCount_block4 lam cv dv sig ev h13 m f hm hf hlt hq ht

-- Sec 4: DAG recipes, folded, stage, piece, combine

private def NodeInv (b m f : Nat) (qs : List Nat) (shs : List (List (Nat × Nat))) : Prop :=
  qs.length = shs.length ∧
  ∀ idx < qs.length, ∀ k, (qs.getD idx 0).testBit k = true →
    ∃ k0 pt, b.testBit k0 = true ∧ pt ∈ shs.getD idx [] ∧ k + f * pt.2 = k0 + m * pt.1 + 8192 * f

private def expandStep (st : Bool × List (List (Nat × Nat))) (p : Nat) :
    Bool × List (List (Nat × Nat)) :=
  bif !st.1 then st
  else
    let shs := st.2
    let l := Nat.land p 7
    let r := field p 3 3
    let dy := field p 6 13
    let dx := Nat.shiftRight p 19
    bif Nat.blt l shs.length && Nat.blt r shs.length &&
        Nat.ble dy (Nat.add (Nat.mul 3 dx) 2048) then
      let shL := shs.getD l []
      let shR := shs.getD r []
      bif shR.all (fun pt => Nat.ble 2048 (Nat.add pt.2 dy)) then
        let shifted := shR.map (fun pt => (Nat.add pt.1 dx, Nat.sub (Nat.add pt.2 dy) 2048))
        (true, (shL ++ shifted) :: shs)
      else (false, [])
    else (false, [])

private theorem expandStep_false (ns : List Nat) (shs : List (List (Nat × Nat))) :
    (ns.foldl expandStep (false, shs)).1 = false := by
  induction ns generalizing shs with
  | nil => rfl
  | cons p tl ih => simp only [List.foldl_cons, expandStep, Bool.not_false, Bool.cond_true]; exact ih shs

private theorem expandStep_true (shs : List (List (Nat × Nat))) (p : Nat) :
    expandStep (true, shs) p =
      let l := Nat.land p 7; let r := field p 3 3; let dy := field p 6 13; let dx := Nat.shiftRight p 19
      bif Nat.blt l shs.length && Nat.blt r shs.length && Nat.ble dy (Nat.add (Nat.mul 3 dx) 2048) then
        let shL := shs.getD l []; let shR := shs.getD r []
        bif shR.all (fun pt => Nat.ble 2048 (Nat.add pt.2 dy)) then
          (true, (shL ++ shR.map (fun pt => (Nat.add pt.1 dx, Nat.sub (Nat.add pt.2 dy) 2048))) :: shs)
        else (false, [])
      else (false, []) := rfl

private theorem expandNodes_foldl_inv (b m f : Nat) (hlt : 3 * f < m) :
    ∀ (nodes qs : List Nat) (shs : List (List (Nat × Nat))),
      NodeInv b m f qs shs →
      (nodes.foldl expandStep (true, shs)).1 = true →
      NodeInv b m f (nodes.foldl (nextNode m f) qs) (nodes.foldl expandStep (true, shs)).2
  | [], _, _, hinv, _ => hinv
  | p :: rest, qs, shs, hinv, hok => by
    simp only [List.foldl_cons] at hok ⊢
    rw [expandStep_true] at hok ⊢; dsimp only at hok ⊢
    set l := Nat.land p 7; set r := field p 3 3; set dy := field p 6 13; set dx := Nat.shiftRight p 19
    cases hc1 : (Nat.blt l shs.length && Nat.blt r shs.length && Nat.ble dy (Nat.add (Nat.mul 3 dx) 2048)) with
    | false => simp only [hc1, Bool.cond_false] at hok; rw [expandStep_false] at hok; cases hok
    | true =>
      simp only [hc1, Bool.cond_true] at hok ⊢
      cases hc2 : ((shs.getD r []).all (fun pt => Nat.ble 2048 (Nat.add pt.2 dy))) with
      | false => simp only [hc2, Bool.cond_false] at hok; rw [expandStep_false] at hok; cases hok
      | true =>
        simp only [hc2, Bool.cond_true] at hok ⊢
        simp only [nat_add_eq, nat_mul_eq, nat_blt_eq, nat_ble_eq, Bool.and_eq_true, decide_eq_true_eq] at hc1
        have hl_lt : l < qs.length := by rw [hinv.1]; exact hc1.1.1
        have hr_lt : r < qs.length := by rw [hinv.1]; exact hc1.1.2
        have hinv' : NodeInv b m f (nextNode m f qs p)
            ((shs.getD l [] ++ (shs.getD r []).map (fun pt => (pt.1 + dx, pt.2 + dy - 2048))) :: shs) := by
          refine ⟨by simp [nextNode, hinv.1], ?_⟩
          intro idx hidx k hk
          cases idx with
          | zero =>
            simp only [nextNode, List.getD_cons_zero, testBit_lor_eq, testBit_shiftLeft_eq,
              nat_add_eq, nat_mul_eq, nat_sub_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hk
            rcases hk with hL | ⟨hdle, hR⟩
            · obtain ⟨k0, pt, hk0, hpt, heq⟩ := hinv.2 l hl_lt k hL
              exact ⟨k0, pt, hk0, List.mem_append_left _ hpt, heq⟩
            · obtain ⟨k0, pt, hk0, hpt, heq⟩ := hinv.2 r hr_lt _ hR
              have hpt2 : 2048 ≤ pt.2 + dy := by
                have := List.all_eq_true.mp hc2 pt hpt; simpa using this
              have hd_no_under : dy * f ≤ m * dx + 2048 * f := by
                have h1 : dy * f ≤ (3 * dx + 2048) * f := Nat.mul_le_mul_right f hc1.2
                have h2 : 3 * f * dx ≤ m * dx := Nat.mul_le_mul_right dx (le_of_lt hlt)
                linarith
              refine ⟨k0, (pt.1 + dx, pt.2 + dy - 2048), hk0,
                List.mem_append_right _ (List.mem_map.mpr ⟨pt, hpt, rfl⟩), ?_⟩
              dsimp only
              set d := (m * dx + 2048 * f) - dy * f
              have hd_eq : d + dy * f = m * dx + 2048 * f := Nat.sub_add_cancel hd_no_under
              have hk_eq : (k - d) + d = k := Nat.sub_add_cancel hdle
              have hmul : f * (pt.2 + dy - 2048) + 2048 * f = f * pt.2 + dy * f := by
                have := congrArg (f * ·) (Nat.sub_add_cancel hpt2); linarith
              linarith
          | succ idx' =>
            simp only [nextNode, List.getD_cons_succ, List.length_cons] at hidx hk ⊢
            exact hinv.2 idx' (Nat.lt_of_succ_lt_succ hidx) k hk
        exact expandNodes_foldl_inv b m f hlt rest _ _ hinv' hok

private theorem put_sound {m f a sel i x y b r j : Nat}
    (hlt : 3 * f < m) (hyx : y ≤ x) (hmod : a % 3 = (m * x) % 3)
    (hj : (put m (3 * f) a sel i x y b r).testBit j = true) :
    r.testBit j = true ∨ ∃ k, b.testBit k = true ∧ a + 3 * j + 3 * f * y = 3 * k + m * x := by
  unfold put at hj
  simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_beq_eq, nat_ble_eq] at hj
  by_cases hsel : Nat.land sel i = 0
  · simp only [hsel, decide_true, Bool.cond_true] at hj; exact Or.inl hj
  · simp only [hsel, decide_false, Bool.cond_false, testBit_lor_eq, Bool.or_eq_true] at hj
    rcases hj with hz | hr
    · right
      set v := m * x - 3 * f * y
      have hv_no_under : 3 * f * y ≤ m * x :=
        le_trans (Nat.mul_le_mul_left (3 * f) hyx) (Nat.mul_le_mul_right x (le_of_lt hlt))
      have hv_add : v + 3 * f * y = m * x := Nat.sub_add_cancel hv_no_under
      have hv_mod : v % 3 = a % 3 := by
        have h1 : (v + 3 * f * y) % 3 = v % 3 := by
          rw [show 3 * f * y = 3 * (f * y) by ring, Nat.add_mul_mod_self_left]
        rw [← h1, hv_add, hmod]
      by_cases hav : a ≤ v
      · simp only [hav, decide_true, Bool.cond_true, testBit_shiftLeft_eq,
          Bool.and_eq_true, decide_eq_true_eq] at hz
        refine ⟨j - (v - a) / 3, hz.2, ?_⟩; omega
      · simp only [hav, decide_false, Bool.cond_false, testBit_shiftRight_eq] at hz
        refine ⟨(a - v) / 3 + j, hz, ?_⟩; omega
    · exact Or.inl hr

private theorem folded_sound {nodes bases : List Nat} {lut mod3 b m f a sel j : Nat}
    (hlt : 3 * f < m) (hmod : a % 3 = (m * mod3) % 3)
    (hrec : recipeValid nodes bases lut mod3 = true)
    (hj : (folded nodes bases b m f a sel).testBit j = true) :
    ∃ k0 code, b.testBit k0 = true ∧ code ∈ unpackLut lut ∧
      a + 3 * j + 3 * f * (Nat.shiftRight code 17) = 3 * k0 + m * (Nat.land code 131071) := by
  unfold recipeValid at hrec
  cases hexp : expandNodes nodes with
  | mk okN shs =>
    rw [hexp, Bool.and_eq_true] at hrec
    have hinv0 : NodeInv b m f [b] [[(0, 8192)]] := ⟨rfl, fun idx hidx k hk => by
      cases idx with
      | zero => simp only [List.getD_cons_zero] at hk ⊢; exact ⟨k, (0, 8192), hk, List.mem_cons_self .., by ring⟩
      | succ _ => simp at hidx⟩
    have hinv : NodeInv b m f (nodes.foldl (nextNode m f) [b]) shs := by
      have h1 := expandNodes_foldl_inv b m f hlt nodes [b] [[(0, 8192)]] hinv0
      change (expandNodes nodes).1 = true → NodeInv b m f (nodes.foldl (nextNode m f) [b]) (expandNodes nodes).2 at h1
      rw [hexp] at h1; exact h1 hrec.1
    unfold folded at hj; set qs := nodes.foldl (nextNode m f) [b]
    have hfoldr : ∀ ps : List Nat,
        (∀ bp ∈ ps,
          let e := Nat.land bp 7; let y0 := field bp 9 17; let x0 := Nat.shiftRight bp 26
          (Nat.blt e shs.length && Nat.ble y0 x0 && Nat.beq (Nat.mod x0 3) mod3 &&
          (shs.getD e []).all (fun pt =>
            let xOff := Nat.add x0 (Nat.mul 3 pt.1)
            let ySum := Nat.add y0 pt.2
            Nat.ble 8192 ySum &&
            let yVal := Nat.sub ySum 8192
            Nat.blt xOff 131072 && Nat.blt yVal 131072 &&
            inLutList (unpackLut lut) (Nat.add xOff (Nat.shiftLeft yVal 17)))) = true) →
        (ps.foldr (fun p r =>
          put m (Nat.mul 3 f) a sel (Nat.shiftLeft 1 (field p 3 6))
            (Nat.shiftRight p 26) (field p 9 17) (qs.getD (Nat.land p 7) 0) r) 0).testBit j = true →
        ∃ k0 code, b.testBit k0 = true ∧ code ∈ unpackLut lut ∧
          a + 3 * j + 3 * f * (Nat.shiftRight code 17) = 3 * k0 + m * (Nat.land code 131071) := by
      intro ps hps hbit
      induction ps with
      | nil => simp at hbit
      | cons bp rest ih =>
        simp only [List.foldr_cons] at hbit
        have hbp := hps bp (List.mem_cons_self ..)
        simp only [nat_blt_eq, nat_ble_eq, nat_mod_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hbp
        set e := Nat.land bp 7; set y0 := field bp 9 17; set x0 := Nat.shiftRight bp 26
        have he_lt : e < qs.length := by rw [hinv.1]; exact hbp.1.1.1
        have hmodx : a % 3 = (m * x0) % 3 := by rw [hmod, Nat.mul_mod, ← hbp.1.2, Nat.mod_mod, ← Nat.mul_mod]
        rcases put_sound hlt hbp.1.1.2 hmodx hbit with hrest | ⟨k, hqk, hput_eq⟩
        · exact ih (fun z hz => hps z (List.mem_cons_of_mem bp hz)) hrest
        · obtain ⟨k0, pt, hk0, hpt, hnode_eq⟩ := hinv.2 e he_lt k hqk
          have hpt_ok := List.all_eq_true.mp hbp.2 pt hpt
          rcases (Bool.and_eq_true _ _).mp hpt_ok with ⟨h8192, hpt_r⟩
          rcases (Bool.and_eq_true _ _).mp hpt_r with ⟨hpt_xy, hin⟩
          rcases (Bool.and_eq_true _ _).mp hpt_xy with ⟨hxOff_lt, _⟩
          rw [decide_eq_true_eq] at h8192 hxOff_lt
          change 8192 ≤ y0 + pt.2 at h8192
          change x0 + 3 * pt.1 < 2 ^ 17 at hxOff_lt
          change inLutList (unpackLut lut) ((x0 + 3 * pt.1) + Nat.shiftLeft (y0 + pt.2 - 8192) 17) = true at hin
          obtain ⟨code, hcode_mem, hcode_eq⟩ := List.any_eq_true.mp hin
          have hceq : code = (x0 + 3 * pt.1) + (y0 + pt.2 - 8192) * 2 ^ 17 := by
            have := (nat_beq_eq _ _ ▸ hcode_eq); simp only [decide_eq_true_eq, shiftLeft_eq_mul] at this; exact this
          have hcode_x : Nat.land code 131071 = x0 + 3 * pt.1 := by
            change Nat.land code (2 ^ 17 - 1) = _
            rw [land_two_pow_sub_one, hceq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxOff_lt]
          have hcode_y : Nat.shiftRight code 17 = y0 + pt.2 - 8192 := by
            rw [shiftRight_eq_div, hceq,
              Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 17), Nat.div_eq_of_lt hxOff_lt, Nat.zero_add]
          refine ⟨k0, code, hk0, hcode_mem, ?_⟩
          rw [hcode_x, hcode_y]
          have hmul3 : 3 * k + 3 * f * pt.2 = 3 * k0 + 3 * m * pt.1 + 3 * (8192 * f) := by
            have := congrArg (3 * ·) hnode_eq; linarith
          have hmul_y : 3 * f * (y0 + pt.2 - 8192) + 3 * (8192 * f) = 3 * f * y0 + 3 * f * pt.2 := by
            have := congrArg (3 * f * ·) (Nat.sub_add_cancel h8192); linarith
          linarith
    exact hfoldr bases (List.all_eq_true.mp hrec.2) hj

private def defaultRow : Row := ⟨0, 0, 0, fun _ _ _ _ _ => 0⟩

private def RowSound (row : Row) (m f : Nat) : Prop :=
  ∀ b a marks k, a % 3 = (m * row.mod3) % 3 → (row.act b m f a marks).testBit k = true →
    ∃ k0 code, b.testBit k0 = true ∧ code ∈ unpackLut row.lut ∧
      a + 3 * k + 3 * f * (Nat.shiftRight code 17) = 3 * k0 + m * (Nat.land code 131071)

private def ModelSound (c : Choice) (isFour : Bool) : Prop :=
  c.rows.length = (if isFour then 4 else 3) ∧
  ∀ m f, Odd m → Odd f → 3 * f < m → (1 + 3 * f * (m - 3 * f)).Prime →
    (∀ i < c.rows.length, RowSound (c.rows.getD i defaultRow) m f) ∧
    ∀ (sel : Nat → Nat) (t : Nat),
      (∀ i < c.rows.length, sel i ∈ unpackLut (c.rows.getD i defaultRow).lut) →
      t + 48 * f * (c.scale + ∑ i ∈ Finset.range c.rows.length, Nat.shiftRight (sel i) 17) =
        m * (c.base + 16 * ∑ i ∈ Finset.range c.rows.length, Nat.land (sel i) 131071) →
      HasCount t

private theorem mkModelSound3 {tp : TmplSpec} {l0 l1 l2 w0 w1 w2 : Nat}
    {n0 b0 n1 b1 n2 b2 : List Nat}
    {r0 r1 r2 : Nat → Nat → Nat → Nat → Nat → Nat}
    {sz0 sz1 sz2 m0 m1 m2 : Nat}
    (hchk : checkTmpl3 tp l0 l1 l2 w0 w1 w2 = true)
    (hrec : recipeValid n0 b0 l0 m0 = true ∧ recipeValid n1 b1 l1 m1 = true ∧ recipeValid n2 b2 l2 m2 = true)
    (hbr : ∀ b m f a sel, r0 b m f a sel = folded n0 b0 b m f a sel ∧
      r1 b m f a sel = folded n1 b1 b m f a sel ∧ r2 b m f a sel = folded n2 b2 b m f a sel)
    (htp : tp.isFour = false ∧ tp.mod3s = [m0, m1, m2] ∧ tp.ss.all (fun s => Nat.blt s 3) = true := by exact ⟨rfl, rfl, rfl⟩) :
    ModelSound ⟨tp.base, tp.scale, [⟨sz0, m0, l0, r0⟩, ⟨sz1, m1, l1, r1⟩, ⟨sz2, m2, l2, r2⟩]⟩ false := by
  refine ⟨rfl, fun m f hm hf hlt hq => ⟨?_, ?_⟩⟩
  · intro i hi b a marks k hmod hk
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases hi3 with rfl | rfl | rfl
    · simp only [List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).1] at hk; exact folded_sound hlt hmod hrec.1 hk
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).2.1] at hk; exact folded_sound hlt hmod hrec.2.1 hk
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).2.2] at hk; exact folded_sound hlt hmod hrec.2.2 hk
  · intro sel t hsel ht
    have h0 : sel 0 ∈ unpackLut l0 := by simpa using hsel 0 (by simp)
    have h1 : sel 1 ∈ unpackLut l1 := by simpa using hsel 1 (by simp)
    have h2 : sel 2 ∈ unpackLut l2 := by simpa using hsel 2 (by simp)
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at ht
    exact checkTmpl3_sound htp.1 htp.2.2 hchk h0 h1 h2 hm hf hlt hq ht

private theorem mkModelSound4 {tp : TmplSpec} {l0 l1 l2 l3 w0 w1 w2 w3 : Nat}
    {n0 b0 n1 b1 n2 b2 n3 b3 : List Nat}
    {r0 r1 r2 r3 : Nat → Nat → Nat → Nat → Nat → Nat}
    {sz0 sz1 sz2 sz3 m0 m1 m2 m3 : Nat}
    (hchk : checkTmpl4 tp l0 l1 l2 l3 w0 w1 w2 w3 = true)
    (hrec : recipeValid n0 b0 l0 m0 = true ∧ recipeValid n1 b1 l1 m1 = true ∧
      recipeValid n2 b2 l2 m2 = true ∧ recipeValid n3 b3 l3 m3 = true)
    (hbr : ∀ b m f a sel, r0 b m f a sel = folded n0 b0 b m f a sel ∧ r1 b m f a sel = folded n1 b1 b m f a sel ∧
      r2 b m f a sel = folded n2 b2 b m f a sel ∧ r3 b m f a sel = folded n3 b3 b m f a sel)
    (htp : tp.isFour = true ∧ tp.mod3s = [m0, m1, m2, m3] ∧ tp.ss.all (fun s => Nat.blt s 3) = true := by exact ⟨rfl, rfl, rfl⟩) :
    ModelSound ⟨tp.base, tp.scale,
      [⟨sz0, m0, l0, r0⟩, ⟨sz1, m1, l1, r1⟩, ⟨sz2, m2, l2, r2⟩, ⟨sz3, m3, l3, r3⟩]⟩ true := by
  refine ⟨rfl, fun m f hm hf hlt hq => ⟨?_, ?_⟩⟩
  · intro i hi b a marks k hmod hk
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp at hi; omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · simp only [List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).1] at hk; exact folded_sound hlt hmod hrec.1 hk
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).2.1] at hk; exact folded_sound hlt hmod hrec.2.1 hk
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).2.2.1] at hk; exact folded_sound hlt hmod hrec.2.2.1 hk
    · simp only [List.getD_cons_succ, List.getD_cons_zero] at hmod hk ⊢; rw [(hbr b m f a marks).2.2.2] at hk; exact folded_sound hlt hmod hrec.2.2.2 hk
  · intro sel t hsel ht
    have h0 : sel 0 ∈ unpackLut l0 := by simpa using hsel 0 (by simp)
    have h1 : sel 1 ∈ unpackLut l1 := by simpa using hsel 1 (by simp)
    have h2 : sel 2 ∈ unpackLut l2 := by simpa using hsel 2 (by simp)
    have h3 : sel 3 ∈ unpackLut l3 := by simpa using hsel 3 (by simp)
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add] at ht
    exact checkTmpl4_sound htp.1 htp.2.2 hchk h0 h1 h2 h3 hm hf hlt hq ht

private theorem split6 {a b c d e f : Bool}
    (h : (a && b && c && d && e && decide (f = true)) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧ f = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem peel3 {α : Type} {P : α → Bool} {a b c : α} {xs : List α}
    (h : (a :: b :: c :: xs).all P = true) :
    (P a = true ∧ P b = true ∧ P c = true) ∧ xs.all P = true := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩

private theorem peel4 {α : Type} {P : α → Bool} {a b c d : α} {xs : List α}
    (h : (a :: b :: c :: d :: xs).all P = true) :
    (P a = true ∧ P b = true ∧ P c = true ∧ P d = true) ∧ xs.all P = true := by
  simp only [List.all_cons, Bool.and_eq_true] at h
  exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩

private abbrev m3 := @mkModelSound3
private abbrev m4 := @mkModelSound4

private theorem table_sound_0_18 (id : Nat) (hid : id < 19) :
    ModelSound (table id) (Nat.beq (Nat.land id 1) 1) := by
  have t05 := split6 tmpls_ok_0_5; have t611 := split6 tmpls_ok_6_11
  have t1217 := split6 tmpls_ok_12_17; have t1823 := split6 tmpls_ok_18_23
  have p0 := peel3 recipes02_ok; have p1 := peel4 p0.2; have p2 := peel3 p1.2; have p3 := peel4 p2.2
  have p4 := peel3 p3.2; have p5 := peel4 p4.2; have p6 := peel3 p5.2; have p7 := peel4 p6.2
  have p8 := peel3 p7.2; have p9 := peel4 p8.2; have p10 := peel3 p9.2; have p11 := peel4 p10.2
  have p12 := peel3 p11.2; have p13 := peel4 p12.2; have p14 := peel3 p13.2; have p15 := peel4 p14.2
  have p16 := peel3 p15.2; have p17 := peel4 p16.2; have p18 := peel3 p17.2
  match id, hid with
  | 0, _ => exact m3 t05.1 p0.1 bridge0
  | 1, _ => exact m4 t05.2.1 p1.1 bridge1
  | 2, _ => exact m3 t05.2.2.1 p2.1 bridge2
  | 3, _ => exact m4 t05.2.2.2.1 p3.1 bridge3
  | 4, _ => exact m3 t05.2.2.2.2.1 p4.1 bridge4
  | 5, _ => exact m4 t05.2.2.2.2.2 p5.1 bridge5
  | 6, _ => exact m3 t611.1 p6.1 bridge6
  | 7, _ => exact m4 t611.2.1 p7.1 bridge7
  | 8, _ => exact m3 t611.2.2.1 p8.1 bridge8
  | 9, _ => exact m4 t611.2.2.2.1 p9.1 bridge9
  | 10, _ => exact m3 t611.2.2.2.2.1 p10.1 bridge10
  | 11, _ => exact m4 t611.2.2.2.2.2 p11.1 bridge11
  | 12, _ => exact m3 t1217.1 p12.1 bridge12
  | 13, _ => exact m4 t1217.2.1 p13.1 bridge13
  | 14, _ => exact m3 t1217.2.2.1 p14.1 bridge14
  | 15, _ => exact m4 t1217.2.2.2.1 p15.1 bridge15
  | 16, _ => exact m3 t1217.2.2.2.2.1 p16.1 bridge16
  | 17, _ => exact m4 t1217.2.2.2.2.2 p17.1 bridge17
  | 18, _ => exact m3 t1823.1 p18.1 bridge18
  | _ + 19, h => omega

private theorem table_sound_19_41 (k : Nat) (hk : k < 23) :
    ModelSound (table (19 + k)) (Nat.beq (Nat.land (19 + k) 1) 1) := by
  have t1823 := split6 tmpls_ok_18_23; have t2429 := split6 tmpls_ok_24_29
  have t3035 := split6 tmpls_ok_30_35; have t3641 := split6 tmpls_ok_36_41
  have p19 := peel4 recipes03_ok; have p20 := peel3 p19.2; have p21 := peel4 p20.2; have p22 := peel3 p21.2
  have p23 := peel4 p22.2; have p24 := peel3 p23.2; have p25 := peel4 p24.2; have p26 := peel3 p25.2
  have p27 := peel4 p26.2; have p28 := peel3 p27.2; have p29 := peel4 p28.2; have p30 := peel3 p29.2
  have p31 := peel4 p30.2; have p32 := peel3 p31.2; have p33 := peel4 p32.2; have p34 := peel3 p33.2
  have p35 := peel4 p34.2; have p36 := peel3 p35.2; have p37 := peel4 p36.2; have p38 := peel3 p37.2
  have p39 := peel4 p38.2; have p40 := peel3 p39.2; have p41 := peel4 p40.2
  match k, hk with
  | 0, _ => exact m4 t1823.2.1 p19.1 bridge19
  | 1, _ => exact m3 t1823.2.2.1 p20.1 bridge20
  | 2, _ => exact m4 t1823.2.2.2.1 p21.1 bridge21
  | 3, _ => exact m3 t1823.2.2.2.2.1 p22.1 bridge22
  | 4, _ => exact m4 t1823.2.2.2.2.2 p23.1 bridge23
  | 5, _ => exact m3 t2429.1 p24.1 bridge24
  | 6, _ => exact m4 t2429.2.1 p25.1 bridge25
  | 7, _ => exact m3 t2429.2.2.1 p26.1 bridge26
  | 8, _ => exact m4 t2429.2.2.2.1 p27.1 bridge27
  | 9, _ => exact m3 t2429.2.2.2.2.1 p28.1 bridge28
  | 10, _ => exact m4 t2429.2.2.2.2.2 p29.1 bridge29
  | 11, _ => exact m3 t3035.1 p30.1 bridge30
  | 12, _ => exact m4 t3035.2.1 p31.1 bridge31
  | 13, _ => exact m3 t3035.2.2.1 p32.1 bridge32
  | 14, _ => exact m4 t3035.2.2.2.1 p33.1 bridge33
  | 15, _ => exact m3 t3035.2.2.2.2.1 p34.1 bridge34
  | 16, _ => exact m4 t3035.2.2.2.2.2 p35.1 bridge35
  | 17, _ => exact m3 t3641.1 p36.1 bridge36
  | 18, _ => exact m4 t3641.2.1 p37.1 bridge37
  | 19, _ => exact m3 t3641.2.2.1 p38.1 bridge38
  | 20, _ => exact m4 t3641.2.2.2.1 p39.1 bridge39
  | 21, _ => exact m3 t3641.2.2.2.2.1 p40.1 bridge40
  | 22, _ => exact m4 t3641.2.2.2.2.2 p41.1 bridge41
  | _ + 23, h => omega

private theorem table_sound (id : Nat) (hid : id < 42) :
    ModelSound (table id) (Nat.beq (Nat.land id 1) 1) := by
  by_cases h19 : id < 19
  · exact table_sound_0_18 id h19
  · have heq : 19 + (id - 19) = id := by omega
    rw [← heq]; exact table_sound_19_41 (id - 19) (by omega)

private def StateSound (model : Choice) (m f : Nat) (s : State) : Prop :=
  s.ok = true → ∀ k, s.bits.testBit k = true →
    ∃ sel : Nat → Nat,
      (∀ i, s.seen.testBit i = true →
        i < model.rows.length ∧ sel i ∈ unpackLut (model.rows.getD i defaultRow).lut) ∧
      s.anchor + 3 * k +
          3 * f * (∑ i ∈ Finset.range model.rows.length,
            if s.seen.testBit i then Nat.shiftRight (sel i) 17 else 0) =
        m * (∑ i ∈ Finset.range model.rows.length,
          if s.seen.testBit i then Nat.land (sel i) 131071 else 0)

private theorem stage_sound (model : Choice) (m f g aBits wBits : Nat) (first : Bool) (s : State)
    (hrows : ∀ i < model.rows.length, RowSound (model.rows.getD i defaultRow) m f)
    (hs : StateSound model m f s)
    (hj_lt : Nat.land s.rest 3 < model.rows.length)
    (hj_new : s.seen.testBit (Nat.land s.rest 3) = false) :
    StateSound model m f (stage model m f g aBits wBits first s) := by
  unfold stage; dsimp only; intro hok k hk
  simp only [nat_mod_eq, nat_mul_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [testBit_land_eq, Bool.and_eq_true] at hk
  set j := Nat.land s.rest 3; set row := model.rows.getD j defaultRow
  set r0 := Nat.shiftRight s.rest 2
  set lo := first || Nat.beq (Nat.land r0 1) 1
  set hi := first || Nat.beq (Nat.land (Nat.shiftRight r0 1) 1) 1
  set r1 := bif first then r0 else Nat.shiftRight r0 2
  set a := bif lo then refVal row.lut m g (Nat.land r1 127) else Nat.land r1 (mask aBits)
  set r2 := Nat.shiftRight r1 (bif lo then 7 else aBits)
  set r3 := Nat.shiftRight r2 (bif hi then 7 else wBits)
  set b0 := Nat.beq (Nat.land r3 1) 0; set b1 := Nat.beq (Nat.land (Nat.shiftRight r3 1) 1) 0
  set marks := bif b0 then mask row.size
    else bif b1 then Nat.shiftLeft 1 (Nat.land (Nat.shiftRight r3 2) 63)
    else Nat.land (Nat.shiftRight r3 2) (mask row.size)
  obtain ⟨k0, code, hk0, hcode_mem, hrow_eq⟩ := hrows j hj_lt s.bits a marks k hok.2 hk.1
  obtain ⟨sel, hsel_mem, hsel_eq⟩ := hs hok.1 k0 hk0
  refine ⟨fun i => if i = j then code else sel i, ?_, ?_⟩
  · intro i hi
    rw [testBit_lor_eq, testBit_one_shiftLeft, Bool.or_eq_true, decide_eq_true_eq] at hi
    rcases hi with hold | rfl
    · have hne : i ≠ j := fun h => by rw [h, hj_new] at hold; cases hold
      simp only [hne, ↓reduceIte]; exact hsel_mem i hold
    · simp only [↓reduceIte]; exact ⟨hj_lt, hcode_mem⟩
  · have hsum_upd : ∀ F : Nat → Nat,
        (∑ i ∈ Finset.range model.rows.length,
          if (Nat.lor s.seen (Nat.shiftLeft 1 j)).testBit i = true then F (if i = j then code else sel i) else 0) =
        (∑ i ∈ Finset.range model.rows.length, if s.seen.testBit i = true then F (sel i) else 0) + F code := by
      intro F
      have hj_mem : j ∈ Finset.range model.rows.length := Finset.mem_range.mpr hj_lt
      rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hj_mem]
      rw [show (if (Nat.lor s.seen (Nat.shiftLeft 1 j)).testBit j = true
          then F (if j = j then code else sel j) else 0) = F code by rw [testBit_lor_eq, testBit_one_shiftLeft]; simp]
      rw [show (if s.seen.testBit j = true then F (sel j) else 0) = 0 by simp [hj_new], Nat.zero_add, Nat.add_comm]
      congr 1; refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ j := (Finset.mem_erase.mp hi).1
      rw [testBit_lor_eq, testBit_one_shiftLeft]; simp [hne, Ne.symm hne]
    rw [hsum_upd (fun c => Nat.shiftRight c 17), hsum_upd (fun c => Nat.land c 131071)]
    simp only [nat_add_eq]; change ((s.anchor + a) + 3 * k) + _ = _; linarith

private theorem seen_perm3 (j0 j1 j2 : Fin 4)
    (h : Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 j0.val)) (Nat.shiftLeft 1 j1.val))
      (Nat.shiftLeft 1 j2.val) = mask 3) :
    j0.val < 3 ∧ j1.val < 3 ∧ j2.val < 3 ∧
    (0 : Nat).testBit j0.val = false ∧
    (Nat.lor 0 (Nat.shiftLeft 1 j0.val)).testBit j1.val = false ∧
    (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 j0.val)) (Nat.shiftLeft 1 j1.val)).testBit j2.val = false := by
  revert j0 j1 j2 h; decide

private theorem seen_perm4 (j0 j1 j2 j3 : Fin 4)
    (h : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 j0.val)) (Nat.shiftLeft 1 j1.val))
      (Nat.shiftLeft 1 j2.val)) (Nat.shiftLeft 1 j3.val) = mask 4) :
    j0.val < 4 ∧ j1.val < 4 ∧ j2.val < 4 ∧ j3.val < 4 ∧
    (0 : Nat).testBit j0.val = false ∧
    (Nat.lor 0 (Nat.shiftLeft 1 j0.val)).testBit j1.val = false ∧
    (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 j0.val)) (Nat.shiftLeft 1 j1.val)).testBit j2.val = false ∧
    (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 j0.val)) (Nat.shiftLeft 1 j1.val))
      (Nat.shiftLeft 1 j2.val)).testBit j3.val = false := by
  revert j0 j1 j2 j3 h; decide

private theorem piece_finish {model : Choice} {m f x distance b : Nat} {s : State}
    (hs_snd : StateSound model m f s) (hs_ok : s.ok = true)
    (hs_seen : s.seen = mask model.rows.length)
    (hpos : m * model.base + 16 * s.anchor = x + 48 * f * model.scale + 48 * distance)
    (hdle : distance ≤ b) (hbit : s.bits.testBit (b - distance) = true)
    (hmodel : ∀ (sel : Nat → Nat) (t : Nat),
      (∀ i < model.rows.length, sel i ∈ unpackLut (model.rows.getD i defaultRow).lut) →
      t + 48 * f * (model.scale + ∑ i ∈ Finset.range model.rows.length, Nat.shiftRight (sel i) 17) =
        m * (model.base + 16 * ∑ i ∈ Finset.range model.rows.length, Nat.land (sel i) 131071) →
      HasCount t) : HasCount (x + 48 * b) := by
  obtain ⟨sel, hsel_mem, hsel_eq⟩ := hs_snd hs_ok (b - distance) hbit
  have hseen_all : ∀ i < model.rows.length, s.seen.testBit i = true := fun i hi => by
    rw [hs_seen, testBit_mask_eq, decide_eq_true_eq]; exact hi
  have hsum_simp : ∀ F : Nat → Nat,
      (∑ i ∈ Finset.range model.rows.length, if s.seen.testBit i = true then F (sel i) else 0) =
        ∑ i ∈ Finset.range model.rows.length, F (sel i) := fun F =>
    Finset.sum_congr rfl fun i hi => by simp [hseen_all i (Finset.mem_range.mp hi)]
  rw [hsum_simp (fun c => Nat.shiftRight c 17), hsum_simp (fun c => Nat.land c 131071)] at hsel_eq
  refine hmodel sel (x + 48 * b) (fun i hi => (hsel_mem i (hseen_all i hi)).2) ?_
  have hbd : distance + (b - distance) = b := Nat.add_sub_of_le hdle
  have h16 := congrArg (16 * ·) hsel_eq
  linarith

private theorem piece_bit_hasCount {x p b : Nat} (hb : (piece x p).testBit b = true) :
    HasCount (x + 48 * b) := by
  unfold piece at hb; dsimp only at hb
  set id := Nat.land p 63; set m := field p 6 11; set f := field p 17 11
  cases hcond : (Nat.blt id 42 && validMF m f) with
  | false => simp only [hcond, Bool.cond_false, Nat.zero_testBit, Bool.false_eq_true] at hb
  | true =>
    simp only [hcond, Bool.cond_true] at hb
    rw [Bool.and_eq_true, nat_blt_eq, decide_eq_true_eq] at hcond
    obtain ⟨hm, hf, hlt, hq⟩ := validMF_sound hcond.2
    have hms := table_sound id hcond.1
    set model := table id; set fourth := Nat.land id 1; set g := Nat.mul 3 f
    set aBits := bif Nat.beq fourth 0 then 22 else 24
    set wBits := bif Nat.beq fourth 0 then 19 else 22
    set s0 : State := ⟨Nat.shiftRight p 28, 1, 0, 0, 1, true⟩
    set s1 := stage model m f g aBits wBits true s0
    set s2 := stage model m f g aBits wBits false s1
    set s3 := stage model m f g aBits wBits false s2
    set s := bif Nat.beq fourth 0 then s3 else stage model m f g aBits wBits false s3
    set pos := Nat.add (Nat.mul m model.base) (Nat.mul 16 s.anchor)
    set orig := Nat.add x (Nat.mul (Nat.mul 48 f) model.scale)
    set distance := Nat.div (Nat.sub pos orig) 48
    cases hok : (s.ok && Nat.beq s.rest 1 && Nat.beq s.seen (mask (Nat.add 3 fourth)) &&
        Nat.beq pos (Nat.add orig (Nat.mul 48 distance))) with
    | false => simp only [hok, Bool.cond_false, Nat.zero_testBit, Bool.false_eq_true] at hb
    | true =>
      simp only [hok, Bool.cond_true, testBit_shiftLeft_eq, Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [nat_add_eq, nat_mul_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hok
      have hs0_snd : StateSound model m f s0 := fun _ k hk => by
        have hk0 : k = 0 := (testBit_one_iff k).mp hk; subst hk0
        exact ⟨fun _ => 0, fun _ hi => by simp [s0] at hi, by simp [s0]⟩
      have hland3 : ∀ n : Nat, Nat.land n 3 < 4 := fun n => by
        change Nat.land n (2 ^ 2 - 1) < 4; rw [land_two_pow_sub_one]; exact Nat.mod_lt n (by decide)
      have h4cases : fourth = 0 ∨ fourth = 1 := by have : fourth = id % 2 := land_one_eq_mod2 id; omega
      rcases h4cases with hf0 | hf1
      · have hb4 : Nat.beq (Nat.land id 1) 1 = false := by change Nat.beq fourth 1 = false; rw [hf0]; rfl
        rw [hb4] at hms; obtain ⟨hrows, hmodel⟩ := hms.2 m f hm hf hlt hq
        have hlen : model.rows.length = 3 := hms.1
        have hs_eq : s = s3 := by simp [s, hf0]
        have hs3_seen : s3.seen = mask 3 := by rw [← hs_eq, hok.1.2, hf0]
        have hp := seen_perm3 ⟨Nat.land s0.rest 3, hland3 _⟩ ⟨Nat.land s1.rest 3, hland3 _⟩
          ⟨Nat.land s2.rest 3, hland3 _⟩ hs3_seen
        have hs1_snd := stage_sound model m f g aBits wBits true s0 hrows hs0_snd (by rw [hlen]; exact hp.1) hp.2.2.2.1
        have hs2_snd := stage_sound model m f g aBits wBits false s1 hrows hs1_snd (by rw [hlen]; exact hp.2.1) hp.2.2.2.2.1
        have hs3_snd := stage_sound model m f g aBits wBits false s2 hrows hs2_snd (by rw [hlen]; exact hp.2.2.1) hp.2.2.2.2.2
        exact piece_finish (by rwa [hs_eq]) hok.1.1.1 (by rw [hok.1.2, hf0, hlen]) hok.2 hb.1 hb.2 hmodel
      · have hb4 : Nat.beq (Nat.land id 1) 1 = true := by change Nat.beq fourth 1 = true; rw [hf1]; rfl
        rw [hb4] at hms; obtain ⟨hrows, hmodel⟩ := hms.2 m f hm hf hlt hq
        have hlen : model.rows.length = 4 := hms.1
        have hs_eq : s = stage model m f g aBits wBits false s3 := by simp [s, hf1]
        have hs4_seen : (stage model m f g aBits wBits false s3).seen = mask 4 := by rw [← hs_eq, hok.1.2, hf1]
        have hp := seen_perm4 ⟨Nat.land s0.rest 3, hland3 _⟩ ⟨Nat.land s1.rest 3, hland3 _⟩
          ⟨Nat.land s2.rest 3, hland3 _⟩ ⟨Nat.land s3.rest 3, hland3 _⟩ hs4_seen
        have hs1_snd := stage_sound model m f g aBits wBits true s0 hrows hs0_snd (by rw [hlen]; exact hp.1) hp.2.2.2.2.1
        have hs2_snd := stage_sound model m f g aBits wBits false s1 hrows hs1_snd (by rw [hlen]; exact hp.2.1) hp.2.2.2.2.2.1
        have hs3_snd := stage_sound model m f g aBits wBits false s2 hrows hs2_snd (by rw [hlen]; exact hp.2.2.1) hp.2.2.2.2.2.2.1
        have hs4_snd := stage_sound model m f g aBits wBits false s3 hrows hs3_snd (by rw [hlen]; exact hp.2.2.2.1) hp.2.2.2.2.2.2.2
        exact piece_finish (by rwa [hs_eq]) hok.1.1.1 (by rw [hok.1.2, hf1, hlen]) hok.2 hb.1 hb.2 hmodel

private theorem combine_bit_hasCount {x : Nat} {ps : List Nat} {b : Nat}
    (hb : (combine x ps).testBit b = true) : HasCount (x + 48 * b) := by
  unfold combine at hb
  induction ps with
  | nil => simp at hb
  | cons p rest ih =>
    simp only [List.foldr_cons, testBit_lor_eq, Bool.or_eq_true] at hb
    exact hb.elim piece_bit_hasCount ih

-- Sec 5: 77 Patch3 holes (Mid.Proof <-> Dig.W01..29)

private def checkOneHole (wid r lo h : Nat) : Bool :=
  Nat.beq (winOrigin r lo) (Mid.patchStartOfWin wid) && Nat.beq h (Mid.patchMaskOfWin wid)

private def holePairs : List (Nat × Nat × Nat × Nat × Nat) := [
  (368,7,99403746,100646292,hole_368),(369,7,100646292,101904370,hole_369),(370,7,101904370,103178174,hole_370),
  (371,7,103178174,104467901,hole_371),(372,7,104467901,105773749,hole_372),(373,7,105773749,107095920,hole_373),
  (375,7,108434619,109790051,hole_375),(1269,23,100646292,101904370,hole_1269),(1270,23,101904370,103178174,hole_1270),
  (1271,23,103178174,104467901,hole_1271),(1272,23,104467901,105773749,hole_1272),(1273,23,105773749,107095920,hole_1273),
  (1274,23,107095920,108434619,hole_1274),(1275,23,108434619,109790051,hole_1275),(2001,35,116825631,118285951,hole_2001),
  (2520,43,90000000,91125000,hole_2520),(2521,43,91125000,92264062,hole_2521),(2522,43,92264062,93417362,hole_2522),
  (2523,43,93417362,94585079,hole_2523),(2524,43,94585079,95767392,hole_2524),(541,11,91125000,92264062,hole_541),
  (542,11,92264062,93417362,hole_542),(543,11,93417362,94585079,hole_543),(544,11,94585079,95767392,hole_544),
  (545,11,95767392,96964484,hole_545),(4,1,94585079,95767392,hole_4),(5,1,95767392,96964484,hole_5),
  (6,1,96964484,98176540,hole_6),(7,1,98176540,99403746,hole_7),(1453,25,105773749,107095920,hole_1453),
  (1454,25,107095920,108434619,hole_1454),(1455,25,108434619,109790051,hole_1455),(2340,41,90000000,91125000,hole_2340),
  (1090,19,101904370,103178174,hole_1090),(1091,19,103178174,104467901,hole_1091),(1094,19,107095920,108434619,hole_1094),
  (1095,19,108434619,109790051,hole_1095),(26,1,124312066,125865966,hole_26),(2198,37,144295786,146099483,hole_2198),
  (2199,37,146099483,147925726,hole_2199),(1116,19,140754921,142514357,hole_1116),(1117,19,142514357,144295786,hole_1117),
  (1456,25,109790051,111162426,hole_1456),(1457,25,111162426,112551956,hole_1457),(1820,31,115383340,116825631,hole_1820),
  (2160,37,90000000,91125000,hole_2160),(2161,37,91125000,92264062,hole_2161),(2018,35,144295786,146099483,hole_2018),
  (2737,47,142514357,144295786,hole_2737),(1665,29,157405123,159372687,hole_1665),(1666,29,159372687,161364845,hole_1666),
  (2356,41,109790051,111162426,hole_2356),(2357,41,111162426,112551956,hole_2357),(364,7,94585079,95767392,hole_364),
  (365,7,95767392,96964484,hole_365),(366,7,96964484,98176540,hole_366),(367,7,98176540,99403746,hole_367),
  (754,13,137300945,139017206,hole_754),(2354,41,107095920,108434619,hole_2354),(2355,41,108434619,109790051,hole_2355),
  (731,13,103178174,104467901,hole_731),(732,13,104467901,105773749,hole_732),(1265,23,95767392,96964484,hole_1265),
  (1266,23,96964484,98176540,hole_1266),(1267,23,98176540,99403746,hole_1267),(180,5,90000000,91125000,hole_180),
  (181,5,91125000,92264062,hole_181),(376,7,109790051,111162426,hole_376),(1836,31,140754921,142514357,hole_1836),
  (1837,31,142514357,144295786,hole_1837),(1276,23,109790051,111162426,hole_1276),(1279,23,113958855,115383340,hole_1279),
  (208,5,127439290,129032281,hole_208),(905,17,95767392,96964484,hole_905),(906,17,96964484,98176540,hole_906),
  (2184,37,121261581,122777350,hole_2184),(2185,37,122777350,124312066,hole_2185)]

private theorem all_77_holes_match :
    holePairs.all (fun x => checkOneHole x.1 x.2.1 x.2.2.1 x.2.2.2.2) = true := by decide +kernel

private def allSlices : List Slice :=
  slices_W01 ++ slices_W02 ++ slices_W03 ++ slices_W04 ++ slices_W05 ++ slices_W06 ++ slices_W07 ++ slices_W08 ++
  slices_W09 ++ slices_W10 ++ slices_W11 ++ slices_W12 ++ slices_W13 ++ slices_W14 ++ slices_W15 ++ slices_W16 ++
  slices_W17 ++ slices_W18 ++ slices_W19 ++ slices_W20 ++ slices_W21 ++ slices_W22 ++ slices_W23 ++ slices_W24 ++
  slices_W25 ++ slices_W26 ++ slices_W27 ++ slices_W28 ++ slices_W29

private theorem checkSlices_append {xs ys : List Slice}
    (hx : checkSlices xs = true) (hy : checkSlices ys = true) : checkSlices (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons s tl ih =>
    simp only [List.cons_append, checkSlices, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

private theorem collectHoles_append (xs ys : List Slice) :
    collectHoles (xs ++ ys) = collectHoles xs ++ collectHoles ys := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [collectHoles, ih, List.append_assoc]

private abbrev ca := @checkSlices_append

private theorem allSlices_ok : checkSlices allSlices = true := by
  have h := ok_W01; have h := ca h ok_W02; have h := ca h ok_W03; have h := ca h ok_W04
  have h := ca h ok_W05; have h := ca h ok_W06; have h := ca h ok_W07; have h := ca h ok_W08
  have h := ca h ok_W09; have h := ca h ok_W10; have h := ca h ok_W11; have h := ca h ok_W12
  have h := ca h ok_W13; have h := ca h ok_W14; have h := ca h ok_W15; have h := ca h ok_W16
  have h := ca h ok_W17; have h := ca h ok_W18; have h := ca h ok_W19; have h := ca h ok_W20
  have h := ca h ok_W21; have h := ca h ok_W22; have h := ca h ok_W23; have h := ca h ok_W24
  have h := ca h ok_W25; have h := ca h ok_W26; have h := ca h ok_W27; have h := ca h ok_W28
  exact ca h ok_W29

private theorem allSlices_bounds : allSlices.map sliceBound = allExpectedBounds := by
  unfold allSlices allExpectedBounds
  simp only [List.map_append, bounds_W01_eq, bounds_W02_eq, bounds_W03_eq, bounds_W04_eq, bounds_W05_eq,
    bounds_W06_eq, bounds_W07_eq, bounds_W08_eq, bounds_W09_eq, bounds_W10_eq, bounds_W11_eq, bounds_W12_eq,
    bounds_W13_eq, bounds_W14_eq, bounds_W15_eq, bounds_W16_eq, bounds_W17_eq, bounds_W18_eq, bounds_W19_eq,
    bounds_W20_eq, bounds_W21_eq, bounds_W22_eq, bounds_W23_eq, bounds_W24_eq, bounds_W25_eq, bounds_W26_eq,
    bounds_W27_eq, bounds_W28_eq, bounds_W29_eq]

private theorem allSlices_holes : collectHoles allSlices = holePairs.map Prod.snd := by
  unfold allSlices
  simp only [collectHoles_append, holes_W01_eq, holes_W02_eq, holes_W03_eq, holes_W04_eq, holes_W05_eq,
    holes_W06_eq, holes_W07_eq, holes_W08_eq, holes_W09_eq, holes_W10_eq, holes_W11_eq, holes_W12_eq,
    holes_W13_eq, holes_W14_eq, holes_W15_eq, holes_W16_eq, holes_W17_eq, holes_W18_eq, holes_W19_eq,
    holes_W20_eq, holes_W21_eq, holes_W22_eq, holes_W23_eq, holes_W24_eq, holes_W25_eq, holes_W26_eq,
    holes_W27_eq, holes_W28_eq, holes_W29_eq]
  rfl

private theorem hole_bit_hasCount {r lo hi h b : Nat}
    (hm : (r, lo, hi, h) ∈ collectHoles allSlices) (hb : h.testBit b = true) :
    HasCount (winOrigin r lo + 48 * b) := by
  rw [allSlices_holes, List.mem_map] at hm
  obtain ⟨⟨wid, r', lo', hi', h'⟩, hmem, heq⟩ := hm
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩
  have hchk := List.all_eq_true.mp all_77_holes_match (wid, r', lo', hi', h') hmem
  unfold checkOneHole at hchk; simp only [nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rw [hchk.1]; rw [hchk.2] at hb; exact Mid.patch3_bit_hasCount wid b hb

-- Sec 6: Tiling & dig_covered

private theorem winOrigin_spec {r lo t : Nat} (hr : r < 48) (ht_mod : t % 48 = r) (hlo : lo ≤ t) :
    winOrigin r lo ≤ t ∧ t = winOrigin r lo + 48 * ((t - winOrigin r lo) / 48) := by
  unfold winOrigin; simp only [nat_add_eq, nat_sub_eq, nat_mod_eq]; omega

private theorem checkWin_sound {r lo : Nat} {w : Win} (hr : r < 48) (hchk : checkWin r lo w = true)
    (hholes : ∀ h, w.holes = some h → ∀ b, h.testBit b = true → HasCount (winOrigin r lo + 48 * b))
    {t : Nat} (ht_mod : t % 48 = r) (hlo : lo ≤ t) (hhi : t < w.hi) : HasCount t := by
  unfold checkWin at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_div_eq, nat_blt_eq, nat_beq_eq, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hx_le, ht_eq⟩ := winOrigin_spec hr ht_mod hlo
  set x := winOrigin r lo; set b := (t - x) / 48; set nBits := (w.hi - x + 47) / 48
  have hmask_bit : (mask nBits).testBit b = true := by rw [testBit_mask_eq, decide_eq_true_eq]; omega
  rw [ht_eq]
  cases hwh : w.holes with
  | none => rw [hwh] at hchk; rw [← hchk.2] at hmask_bit; exact combine_bit_hasCount hmask_bit
  | some h =>
    rw [hwh] at hchk; rw [← hchk.2, testBit_lor_eq, Bool.or_eq_true] at hmask_bit
    exact hmask_bit.elim combine_bit_hasCount (hholes h hwh b)

private theorem checkWinList_sound (r hi : Nat) (hr : r < 48) :
    ∀ (cur : Nat) (ws : List Win), checkWinList r hi cur ws = true →
      (∀ lo' hi' h, (r, lo', hi', h) ∈ collectWinHoles r cur ws →
        ∀ b, h.testBit b = true → HasCount (winOrigin r lo' + 48 * b)) →
      ∀ t, t % 48 = r → cur ≤ t → t < hi → HasCount t
  | cur, [], hchk, _, t, _, hlo, hhi => by
    simp only [checkWinList, nat_beq_eq, decide_eq_true_eq] at hchk; omega
  | cur, w :: ws, hchk, hholes, t, ht_mod, hlo, hhi => by
    unfold checkWinList at hchk; rw [Bool.and_eq_true] at hchk
    by_cases htw : t < w.hi
    · refine checkWin_sound hr hchk.1 (fun h hwh b hb => ?_) ht_mod hlo htw
      exact hholes cur w.hi h (by unfold collectWinHoles; rw [hwh]; exact List.mem_cons_self ..) b hb
    · refine checkWinList_sound r hi hr w.hi ws hchk.2 (fun lo' hi' h hm b hb => ?_) t ht_mod (not_lt.mp htw) hhi
      exact hholes lo' hi' h (by unfold collectWinHoles; cases w.holes with
        | none => exact hm | some _ => exact List.mem_cons_of_mem _ hm) b hb

private theorem checkSlices_sound :
    ∀ ss : List Slice, checkSlices ss = true →
      (∀ r lo hi h, (r, lo, hi, h) ∈ collectHoles ss →
        ∀ b, h.testBit b = true → HasCount (winOrigin r lo + 48 * b)) →
      ∀ s ∈ ss, s.r < 48 → ∀ t, t % 48 = s.r → s.lo ≤ t → t < s.hi → HasCount t
  | [], _, _, _, hs, _, _, _, _, _ => by cases hs
  | s0 :: rest, hchk, hholes, s, hs, hr, t, ht_mod, hlo, hhi => by
    unfold checkSlices at hchk; rw [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hs with rfl | hmem
    · exact checkWinList_sound s.r s.hi hr s.lo s.wins hchk.1
        (fun lo' hi' h hm b hb => hholes s.r lo' hi' h (List.mem_append_left _ hm) b hb) t ht_mod hlo hhi
    · exact checkSlices_sound rest hchk.2
        (fun r lo hi h hm b hb => hholes r lo hi h (List.mem_append_right _ hm) b hb) s hmem hr t ht_mod hlo hhi

private theorem findNext_sound :
    ∀ (all : List (Nat × Nat × Nat)) (r cur : Nat), cur < findNext all r cur → (r, cur, findNext all r cur) ∈ all
  | [], _, _, h => by simp [findNext] at h
  | (r0, lo, hi) :: rest, r, cur, h => by
    unfold findNext at h ⊢
    cases hc : (Nat.beq r0 r && Nat.beq lo cur && Nat.blt lo hi) with
    | true =>
      simp only [Bool.cond_true]
      simp only [nat_beq_eq, nat_blt_eq, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨⟨rfl, rfl⟩, _⟩; exact List.mem_cons_self ..
    | false =>
      simp only [hc, Bool.cond_false] at h ⊢
      exact List.mem_cons_of_mem _ (findNext_sound rest r cur h)

private theorem advanceFrom_sound (all : List (Nat × Nat × Nat)) (r : Nat) :
    ∀ k cur, advanceFrom all r k cur = true →
      ∀ t, cur ≤ t → t < 5100000000 → ∃ lo hi, (r, lo, hi) ∈ all ∧ lo ≤ t ∧ t < hi
  | 0, cur, h, t, hlo, hhi => by simp only [advanceFrom, nat_beq_eq, decide_eq_true_eq] at h; omega
  | k + 1, cur, h, t, hlo, hhi => by
    unfold advanceFrom at h; simp only [nat_beq_eq, nat_blt_eq] at h
    by_cases heq : cur = 5100000000
    · omega
    · simp only [heq, decide_false, Bool.cond_false] at h
      set nxt := findNext all r cur
      by_cases hlt : cur < nxt
      · simp only [hlt, decide_true, Bool.cond_true] at h
        have hmem : (r, cur, nxt) ∈ all := findNext_sound all r cur hlt
        by_cases htn : t < nxt
        · exact ⟨cur, nxt, hmem, hlo, htn⟩
        · exact advanceFrom_sound all r k nxt h t (not_lt.mp htn) hhi
      · simp [hlt] at h

private theorem mod48_mem_validResidues {t : Nat} (hcop : Nat.Coprime t 6) : t % 48 ∈ validResidues := by
  have h2 : ¬ 2 ∣ t := fun h => by have hd := Nat.dvd_gcd h ⟨3, rfl⟩; rw [hcop.gcd_eq_one] at hd; omega
  have h3 : ¬ 3 ∣ t := fun h => by have hd := Nat.dvd_gcd h ⟨2, rfl⟩; rw [hcop.gcd_eq_one] at hd; omega
  have hm2 : t % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have hm3 : t % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have hmem : ∀ x : Fin 48, x.val % 2 ≠ 0 → x.val % 3 ≠ 0 → x.val ∈ validResidues := by decide
  exact hmem ⟨t % 48, Nat.mod_lt t (by decide)⟩ (show (t % 48) % 2 ≠ 0 by omega) (show (t % 48) % 3 ≠ 0 by omega)

theorem dig_covered :
    ∀ t : ℕ, Nat.Coprime t 6 → 90000000 ≤ t → t < 5100000000 → OddSpectrum.HasCount t := by
  intro t hcop hlo hhi
  have hadv : advanceFrom (allExpectedBounds.filter (fun x => Nat.beq x.1 (t % 48))) (t % 48) 64 90000000 = true :=
    List.all_eq_true.mp tiling_ok (t % 48) (mod48_mem_validResidues hcop)
  obtain ⟨lo, hi, hmem_filt, hlo_t, hhi_t⟩ := advanceFrom_sound _ (t % 48) 64 90000000 hadv t hlo hhi
  have hmem_exp : (t % 48, lo, hi) ∈ allExpectedBounds := (List.mem_filter.mp hmem_filt).1
  rw [← allSlices_bounds, List.mem_map] at hmem_exp
  obtain ⟨s, hs_mem, hs_eq⟩ := hmem_exp
  unfold sliceBound at hs_eq; simp only [Prod.mk.injEq] at hs_eq
  rcases hs_eq with ⟨hsr, hslo, hshi⟩
  exact checkSlices_sound allSlices allSlices_ok (fun _ _ _ _ hm _ hb => hole_bit_hasCount hm hb)
    s hs_mem (by rw [hsr]; exact Nat.mod_lt t (by decide)) t hsr.symm (by omega) (by omega)

end OddSpectrum.Dig
