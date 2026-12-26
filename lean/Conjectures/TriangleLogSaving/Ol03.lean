import Mathlib
import Conjectures.TriangleLogSaving.Oh01
import Conjectures.TriangleLogSaving.Oi03.Data

/- SPDX-License-Identifier: Apache-2.0
Reuses the GF(2) stripe decoder and bijection framework of Conjectures.TriangleLogSaving.Oh01
and the decoded JG13 row masks of Conjectures.TriangleLogSaving.Oi03.Data. -/

namespace OL03Proof

open Finset

abbrev D : Finset ℕ := JR11Code.D
def I : Finset ℕ := Finset.range 175
def S : Finset ℕ := {30,37,47,103,121,173}
def T : Finset ℕ := {21,22,44,96,102,122}
def keepT : Finset ℕ := I \ T
def anchors : Finset ℕ := {0,1,4,5}

-- Exact Brian Kernighan popcount helper (O(popcount) GMP ops in kernel)
def peel (u : ℕ) : ℕ := u &&& (u - 1)

def peelCount : ℕ → ℕ → Option ℕ
  | 0, u => if u == 0 then some 0 else none
  | fuel + 1, u =>
      if u == 0 then some 0
      else (peelCount fuel (peel u)).map (· + 1)

def bitSet171 (u : ℕ) : Finset ℕ := D.filter fun x => u.testBit x = true

lemma peel_spec {u : ℕ} (hu : u ≠ 0) :
    ∃ b : ℕ, u.testBit b = true ∧ (peel u).testBit b = false ∧
      ∀ i, i ≠ b → (peel u).testBit i = u.testBit i := by
  have hex : ∃ i, u.testBit i = true := by
    by_contra h
    push Not at h
    apply hu
    apply Nat.eq_of_testBit_eq
    intro i
    simp [Bool.eq_false_iff.mpr (h i)]
  classical
  let b := Nat.find hex
  have hb : u.testBit b = true := Nat.find_spec hex
  have hlt : ∀ j < b, u.testBit j = false := fun j hj =>
    Bool.eq_false_iff.mpr (Nat.find_min hex hj)
  have hdvd : 2 ^ b ∣ u := by
    rw [Nat.dvd_iff_mod_eq_zero]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < b <;> simp [hj, hlt]
  obtain ⟨q, hq⟩ := hdvd
  have hq_odd : q % 2 = 1 := by
    have h1 := hb
    rw [hq, mul_comm, Nat.testBit_mul_two_pow] at h1
    simp only [le_refl, tsub_self, decide_true, Bool.true_and, Nat.testBit_zero] at h1
    simpa [Nat.mod_two_ne_zero] using h1
  have hq_pos : 0 < q := by omega
  have hu1 : u - 1 = (q - 1) * 2 ^ b + (2 ^ b - 1) := by
    have h2 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by omega)
    have hq1 : q = (q - 1) + 1 := by omega
    have : 2 ^ b * q = (q - 1) * 2 ^ b + 2 ^ b := by
      conv_lhs => rw [hq1]
      ring
    omega
  have hpeel_eq : peel u = (q - 1) * 2 ^ b := by
    unfold peel
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, hu1, hq, mul_comm (2 ^ b) q]
    by_cases hi : i < b
    · have h1 : (q * 2 ^ b).testBit i = false := by
        rw [Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
      have h2 : ((q - 1) * 2 ^ b).testBit i = false := by
        rw [Nat.testBit_mul_two_pow]; simp [Nat.not_le.mpr hi]
      simp [h1, h2]
    · have hle : b ≤ i := Nat.le_of_not_lt hi
      have hadd : ((q - 1) * 2 ^ b + (2 ^ b - 1)).testBit i = ((q - 1) * 2 ^ b).testBit i := by
        have hlt2 : 2 ^ b - 1 < 2 ^ b := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by omega)
        have hdiv : ((q - 1) * 2 ^ b + (2 ^ b - 1)) / 2 ^ b = q - 1 := by
          rw [add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero (by positivity)),
              Nat.div_eq_of_lt hlt2, zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hi_eq : i = b + (i - b) := by omega
        rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv,
            Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (by positivity))]
      rw [hadd, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
      simp only [hle, decide_true, Bool.true_and]
      cases hsub : i - b with
      | zero =>
          have hq0 : q.testBit 0 = true := by simp [Nat.testBit_zero, hq_odd]
          have hqm : (q - 1).testBit 0 = false := by simp [Nat.testBit_zero]; omega
          simp [hq0, hqm]
      | succ k =>
          have hdiv : q / 2 = (q - 1) / 2 := by omega
          have hbit : q.testBit (k + 1) = (q - 1).testBit (k + 1) := by
            rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
          rw [hbit, Bool.and_self]
  refine ⟨b, hb, ?_, ?_⟩
  · rw [hpeel_eq, Nat.testBit_mul_two_pow]
    simp only [le_refl, tsub_self, decide_true, Bool.true_and, Nat.testBit_zero]
    simp [show (q - 1) % 2 = 0 by omega]
  · intro i hib
    rw [hpeel_eq, hq, mul_comm (2 ^ b) q, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
    by_cases hle : b ≤ i
    · simp only [hle, decide_true, Bool.true_and]
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show i - b ≠ 0 by omega)
      rw [hk, Nat.testBit_succ, Nat.testBit_succ, show (q - 1) / 2 = q / 2 by omega]
    · simp [hle]

lemma peel_lt_two_pow {u n : ℕ} (hu : u < 2 ^ n) : peel u < 2 ^ n :=
  Nat.lt_of_le_of_lt Nat.and_le_left hu

lemma card_bitSet171_peel {u : ℕ} (hu : u ≠ 0) (hub : u < 2 ^ 171) :
    (bitSet171 u).card = (bitSet171 (peel u)).card + 1 := by
  obtain ⟨b, hb, hbp, hoth⟩ := peel_spec hu
  have hb171 : b < 171 := by
    by_contra hge
    have hlt : u < 2 ^ b := lt_of_lt_of_le hub (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge))
    rw [Nat.testBit_eq_false_of_lt hlt] at hb
    cases hb
  have heq : bitSet171 u = insert b (bitSet171 (peel u)) := by
    ext i
    simp only [bitSet171, Finset.mem_filter, Finset.mem_insert]
    by_cases hi : i = b
    · subst hi; simp [D, JR11Code.D, Finset.mem_range.mpr hb171, hb]
    · simp [hi, hoth i hi]
  rw [heq, Finset.card_insert_of_notMem (by simp [bitSet171, hbp])]

lemma card_bitSet171_of_peelCount : ∀ fuel u k : ℕ, u < 2 ^ 171 →
    peelCount fuel u = some k → (bitSet171 u).card = k
  | 0, u, k, _, h => by
      unfold peelCount at h
      by_cases hu : u = 0
      · subst hu; simp at h; subst h; simp [bitSet171]
      · simp [beq_false_of_ne hu] at h
  | fuel + 1, u, k, hub, h => by
      unfold peelCount at h
      by_cases hu : u = 0
      · subst hu; simp at h; subst h; simp [bitSet171]
      · simp only [beq_false_of_ne hu, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
        obtain ⟨k', hk', rfl⟩ := h
        rw [card_bitSet171_peel hu hub, card_bitSet171_of_peelCount fuel (peel u) k' (peel_lt_two_pow hub) hk']

lemma bitSet171_and (a b : ℕ) : bitSet171 (a &&& b) = bitSet171 a ∩ bitSet171 b := by
  ext i; simp only [bitSet171, Finset.mem_filter, Finset.mem_inter, Nat.testBit_and, Bool.and_eq_true]; tauto

-- 1. GF(2) characterization for T = {21, 22, 44, 96, 102, 122}
def incTable : List (List ℕ) := [
  [1,11,21,121,147,170], [2,10,19,128,140,160], [3,10,22,95,131,143], [2,10,18,129,142,158], [1,11,21,123,149,174], [3,9,19,131,136,160], [1,12,20,124,151,167], [3,9,21,134,135,174],
  [1,12,24,89,122,150], [2,11,21,125,148,172], [0,9,18,120,135,156], [1,10,19,122,143,164], [2,11,21,127,146,173], [0,12,21,119,151,174], [1,10,19,124,141,163], [0,11,19,118,147,163],
  [1,9,20,123,138,166], [1,12,24,75,121,152], [3,10,19,132,144,162], [3,11,18,133,146,156], [3,12,19,133,152,163], [2,11,18,126,147,157], [3,11,18,134,148,159], [0,11,19,116,148,162],
  [3,12,21,131,154,171], [0,10,22,83,120,141], [3,17,20,107,134,167], [3,12,21,130,153,172], [5,12,19,61,151,160], [3,10,20,133,140,165], [1,9,19,121,139,162], [3,14,21,81,133,170],
  [2,12,23,59,128,152], [0,16,18,115,118,158], [0,10,18,116,143,155], [1,10,18,123,144,157], [0,16,18,105,117,159], [0,12,20,117,153,168], [2,9,25,93,126,136], [2,12,24,91,125,154],
  [3,10,22,55,134,142], [2,15,19,113,126,164], [2,9,21,128,139,171], [2,12,19,129,153,162], [0,10,19,119,142,161], [0,11,25,87,117,145], [2,12,19,47,127,150], [0,12,20,116,150,166],
  [0,9,22,57,116,136], [3,11,23,43,130,147], [1,11,20,122,145,165], [0,11,25,53,119,146], [2,10,20,127,144,167], [0,10,22,79,117,140], [2,12,24,85,126,151], [0,9,22,37,119,138],
  [2,9,25,77,125,135], [0,11,19,120,149,164], [3,9,19,130,138,164], [3,9,22,99,132,137], [0,9,25,97,118,139], [2,9,25,35,129,137], [3,17,20,69,132,166], [1,15,18,111,121,155],
  [8,10,20,94,142,166], [3,9,22,45,133,139], [0,16,20,67,120,167], [7,11,18,114,145,155], [2,16,20,65,126,165], [0,10,22,41,118,144], [3,10,20,51,130,141], [0,17,21,73,116,171],
  [8,9,20,106,137,168], [1,14,21,39,122,172], [6,11,19,112,145,160], [2,15,18,63,127,159], [6,12,18,88,151,155], [2,9,25,33,127,138], [0,16,18,86,119,157], [2,15,19,84,125,161],
  [5,12,21,109,152,173], [1,12,24,31,123,153], [2,11,24,49,128,149], [0,17,21,78,120,173], [0,17,21,82,117,170], [3,13,18,80,130,155], [3,14,21,71,132,173], [8,9,20,68,135,165],
  [8,9,20,98,139,169], [7,9,18,104,137,157], [8,10,21,54,140,173], [3,17,20,103,131,168], [5,12,21,101,150,170], [2,16,20,76,128,168], [7,9,18,92,139,159], [1,15,19,74,123,160],
  [2,11,24,29,129,145], [6,12,18,90,153,156], [7,11,20,52,147,167], [6,12,18,46,152,157], [0,17,20,36,118,169], [7,9,18,96,138,158], [7,11,20,64,148,169], [1,9,23,27,124,137],
  [8,10,21,72,141,174], [4,9,19,60,135,163], [2,16,20,34,125,166], [7,11,20,66,146,168], [0,17,20,40,119,165], [6,12,18,110,154,159], [1,13,18,38,124,156], [4,10,21,108,143,170],
  [8,9,20,102,136,167], [5,12,19,58,154,164], [0,9,21,44,137,172], [2,16,20,32,129,169], [8,9,21,56,138,170], [8,10,21,50,144,171], [6,11,19,48,146,161], [4,9,21,100,136,173],
  [3,13,18,42,132,158], [8,17,19,106,107], [8,17,24,68,69], [2,15,18,28,128,156], [8,11,22,94,95], [6,11,18,62,149,158], [1,11,21,30,124,171], [2,17,22,82,83],
  [4,10,21,70,142,172], [6,9,24,88,89], [0,15,24,74,75], [7,16,19,104,105], [7,16,21,114,115], [1,13,18,26,122,159], [4,5,22,60,61], [1,17,22,78,79],
  [8,12,22,98,99], [7,12,25,96,97], [2,13,14,80,81], [5,17,23,58,59], [8,15,22,54,55], [1,16,25,76,77], [6,15,21,112,113], [7,10,25,92,93],
  [7,16,23,64,65], [3,16,25,86,87], [3,15,24,84,85], [7,15,25,52,53], [6,17,22,36,37], [8,16,22,56,57], [6,15,20,110,111], [8,13,23,42,43],
  [4,5,20,108,109], [6,16,25,34,35], [7,17,22,40,41], [8,17,25,72,73], [7,16,24,66,67], [6,15,23,62,63], [8,17,18,102,103], [4,14,25,70,71],
  [4,5,18,100,101], [4,15,24,28,29], [6,10,24,90,91], [7,13,14,38,39], [6,13,19,46,47], [0,13,22,44,45], [5,16,25,32,33], [4,13,23,26,27],
  [8,14,20,50,51], [5,11,24,30,31], [6,14,24,48,49]
]
def codesT : List ℕ := [
  0x58e8ed0c3e90b6577b3434c07e0bea212dc7c0da880, 0x771db587459c6edaf1c3ef725cee3885b1ef7286408, 0x7f2171604f44c689eb980afe06e62e4e80af0f7ecc0, 0x27c02d4e058430d663a6202a70aa5c2defa54f40008,
  0xb9654763b42081f0e8b909ce3a9f747e0a297eb888, 0x28aaa1f7071680047f52442ce9827d83b26382d4e88, 0x34114448a6001a7002b00d344694021c968d4cc0, 0x58bff5160e92ee1fff13acd0ff4e5b0961c75912080,
  0x3cbe51a08124057d5a60c80ab6e3a0c4ec60d94e88, 0x244bed9d7cbe7093f5647fa3db4febe83f4dea9b940, 0x3973d7e0402584ee787881ce16e3c2766459c8a2c8, 0x741dd004715d4ed990099f724ed5a00962ac22fd40c,
  0x309c06660d86001908a2f0c5a65140f63ccec23800, 0x7daa80160a5686c41e9a04e2ed00530d628600f2640, 0x6c636d1e73cef4d3cd3e3b62d3cf98616d686f66a48, 0x7fe02d0d0ac4b6964bbc60e2742a6a2dbd40c0ec800,
  0x248bda100196719d94002c32bbc4607003604bd60c8, 0x5bfdbd8db690fe6ef9f5fc507c6fe9a5ff57d182008, 0x24854ce5784c50c78248dbae624dc7a3b288b574640, 0x5c98e904d01848306de41c080044eb9d0710b68c8,
  0x271eb5f335d6289a77cbf43e99abbd87d1a35dbce88, 0x0, 0x0, 0x740aa1e10dd626c0714864ee9c824f8253e543f3c40,
  0x2c36751633c6e8db4d1bb832d38ff848a3a0d830c80, 0x7f2380160606c6c0bc920862cd64510de0810142608, 0x7e6bed7a3196f6d3dd363c6e9fef9d624da44a83488, 0x745d98fb0d545ec8bc6fccfe0dc476aa9c659e69600,
  0x30a80903192a04016c0340099a1a1ccc3e04b17cc8, 0x5b6a8cfd33d2f6121eec7c4cddadc4ee3da2c4200c0, 0x741450e13c410ed92049d0fe0611e7cad0050a662c4, 0x2495540479cc28df8209b39272c9c208a36a727f4c0,
  0x7cf7421e770ecf15ae379b62e7c5d1596ea9b6890c8, 0xbf5b9ef7788f84cf9f7fb1e78e79da73f2b7ec9880, 0x3d4028b4c48091462efc38020205294dc4d3637a08, 0x587f39990f52de48ed7dccd085c40aa91e651477008,
  0x7442299984c636f0646c6062950249a11f97c4f7080, 0x2fbcd40076dca89f3a99b7323a29c944c1097da1c48, 0x7d20210003048684499000620482280d00e08584e88, 0x34d6391e740e1a8c65279332c503b8686ec9b302200,
  0x8e069edf24890744b7c530c6203cde33c5eaa3dec0, 0xba261764a4a80054d9a038ce1227f4fa2ce22ade48, 0x9a9e18176d8f045fbd87f003a47c9cc514f683aa00, 0x3c22d6c794a101641ac138ce0abef4f2eea26afe88,
  0x0, 0x27426d1a34c6309365ae3022930bb92c4f41c028ec0, 0x498d0e39d0705293ae3c8058cdda20ed224cbe048, 0x7cbcd4e573dc8edf1a59f77e6e89a486336a342e200,
  0xbaaa0f5779aa4447cd0770cf9a3a48e732be700080, 0xbfcf9e97318d84d5bf5df5c2aa7ade79c2a3882a88, 0x58a88806425894441a1a07406c007121e2cc2727ac0, 0x1eb5f10c52085a7549c49c8d0a6ecb10c11869088,
  0x8a980604e58c044b8580f8c28444603c24f27b0e80, 0x50d5d8ed4c085e0db065cbdc6e44262afe49bf0c008, 0x7c2148043e84f681a81078e25645a321a10142544c8, 0xa80123c520040360a14808901f30052878f2c240,
  0x2c68948b3b14819a1a7654b20889d3801ea48f86c40, 0xb28a9813290b0505bd07400182389fc5302c9c4200, 0x209510e54d0c483ca241cbbc60c446cb32a9394eec0, 0x27c8ad7e715c109655ae172e69ab9d6f2c7829ebc00,
  0x2c5db98f07145888d967cc3248c659a87c6319546c0, 0xf614c0e3f40d093a8be188242edd36c2ea20c6b0c0, 0x58fdf8ef469afe0df877ef5c7e4654ea7fcb7fde0c0, 0x5316351705020e5a6583c05045aa1805b0a79415840,
  0x5639ff348238086167f01cd103fcabfd035d01c80, 0x868b7083650814a7b3c1410090b8850cc410c36088, 0x5317351605826e5a6783a850d5ee18052325d4c4c48, 0x3146f0639401903418b908042ebdb34e2221e30080,
  0x77c3257a7d4e4696e5ae13eea5efde0e0eeba6b9c80, 0x3c308fbf00a507484e65b0ca161f5ef1cdaa29fe80, 0x610ceb0010d0128076480c004c55a31ec60893e88, 0x18bfb5954e9aea1eff51eb90fd4e6b88738df15ca40,
  0x7742047a0d46069234ae00ee85a8160e8ca38e3b6c0, 0x50575cfbb5c27e6ba46ff85c9fcd94aaddb3536fe48, 0x2fe9cc0b72dcf0979ab67f223a6d906c1d8a62a2040, 0x24d7791c750e188de7259332e3c3e8282eadbaa4c40,
  0x8e256f97a0a810f0e76539ca309a6939e0cab45cc0, 0x2457b97a38065888d72798be8947af6bcc029357e08, 0x7ca9a500cb9ce6a6db102f623cce6a01c3fee585e00, 0x5049ad0a30907612d3263c401c4fbb218d464681a00,
  0x5aff989b7fdafe0cbc7ffdd0bde592a95fed7825448, 0x341704f309064a928443c8ae85cc778bd0ac18cf480, 0x39d8002ccd86834b28bae8038641204815ff531e48, 0x27414cef350450d3a0e6582e42edd5effea72bcd280,
  0x27deb97b7c5e188c75afd7b6a923fe665ecdb3f1680, 0x53c8cc6e40d8761710ae2f4c7e2c302eaf88e46d208, 0x7f340e873ac4bf820adbf0e65429f3b57140d6afac0, 0x35c79ef38d0380941eff49c52239ee57d04d37bc08,
  0x779f95f3791e4ede95c3dfffadedde86922cb85fcc0, 0x7fe14c6c72ccb6978abc336e7669a4662f08e2205c0, 0xbbfd5764f1ac85fbdb38f9cebec3e07a2efb698080, 0x245ddc0a3c5418cbb02f94b20a49932846c39af6208,
  0x500aa1930dd22640774e64c09d825ac1116547f3c88, 0x7401e9e5014456d1d348486e4ec66ce2f66683298c8, 0x7fea84ff479ea6d63ef6676efdb8158effef6d4ce88, 0x83cb1e13ed0a8587b59f49c18038f8bd385422540c,
  0x0, 0x2495b566484c48ded30b8bbe684f1e0be28ab473e88, 0x77c2447e740e06d726a6036ee729d50eac0dadd0680, 0x770061020cc42681638a20e21622fb0d81074c67008,
  0x8961cf7768a300e2c43f31cf109f5ab738ffb9e840, 0xf3fa5933292e8d2dfd2fc02996fb8cc93c65bd5800, 0x0, 0x7cb71472c6ceeefeae1b2b7eb54c140a031969628c0,
  0x770000023dc42680208a10e214a1b34d01e7c477a08, 0xb68b7ed3690a14a7bf4741c582bccdffe47c605288, 0x53955c6241085e5f80838b5c36ec752600ec3e104c0, 0xbff9c1cfb5ad82e9cbd9f90e9ede2642c7af2b0288,
  0xa171027108c005c3121b1022c799000228a105000, 0x4832170788a6084c5003b9eb147ae43814ae986888, 0x39530874c08485ee2c3cb90606653c470493e46408, 0x5b68ed6d3790b65379b4744c5ea3ed2e3d63cbc2e40,
  0x3c8cd0a7d98305733a637807aa9db2ccfefef50848, 0x7c2ba11733d6e6c0df1a7c62ddc7d84153664768c88, 0xb2340163242c0018e9a1800c3e5f04ca0c480a2a40, 0x77176f103c465f83e58998e2876fcb35c2639266a08,
  0x245cb90e0c9438c87127a4b258021b68ed83d90ee88, 0x3d7581a75ca784da6afbb10b3e5b0644f2d75fec00, 0x7f3754120fc6eedbae9ba8f297ec5205c1a353fdac8, 0x5ba8c0044a588645189807c06e20630da04eaefecc0,
  0xb2040830ec0a0412ada6080122013cc110548b8248, 0x27498c08319470d292a43c2218ed816c0fa0c705608, 0x0, 0x39f9470711a485e94819f1ca9ede507006c3051640,
  0xa801639d22040160a3480d981f300e1e6c124a88, 0x7104340800096100111042038940a28123ddc40, 0x39fe51048926857d581ae80bb6e6b04010e5d05608, 0x270bb1913cde6088f7c87db29967aa8c13856370a40,
  0x7456487a010e1e810627816e8780552acc60b251e40, 0x2f3dc4643adce8939899bdae5a6d8747e1c27473e00, 0x7449cc2c395456d3902c1ce64ecda363eca2893a640, 0x27943142400c08dc4383833a20221c05c248aa1c648,
  0x278040c7758c20c522c2732a72a1d58df12b6d1f4c0, 0x7cebcc3a4e5ed6d7bc3e0fe6af4c12234e8ba97e400, 0x395144640c8681e828bab18706c1545e108f1f6808, 0x1ed49539f2285b1449f491db89a28031e0542d1c0,
  0x53d7101e7c2a4e5ca4a79bd1e565934dac0b3a8bd48, 0x530be11600724601d78a0c41cf661945a0c484a3d80, 0x8b714957eaae81eac51fb91f14da38073cdf91e148, 0x582261f303a2a6014f52604d97821ccad122cc8d388,
  0x8e125627fc8e046e93a3b8c30cfdf4389e96f2fc48, 0x771edc1e01561e8b168f8472cfa81025a4201f25a80, 0x27c884647d1c00c630a017ae68a9864f2a6fad10888, 0xbff90937f5ac81cbcfbdf90a9e5f384982d3bf3080,
  0x2feae5167f1e80c77fb217a2ebabfb4c28ef2d00ec8, 0x535d9ceb04d17e0ab0efec5c1c7c35a69dc345e0a8c, 0x58aba5f74f9be606ff526fccfdde5e82f1edf29764c, 0x505cbdeb39111e0a5367d4dc0c9bffaa1ca481db08c,
  0x249431e7484d08dc434bc3be60121f8bf2cca0bcacc, 0x58a065e17fc9a6476b5873cc369b8ec211e97f60084, 0x27c34c9b644e5097a6ee4b22a36d70a45e8ba4b5448, 0x49ed6e14105013f3261c0c4a4e9d23ee458205c40,
  0x5bbcf5e352188e5f59d3d75c2e2abd86508e3b14ac0, 0x7f28c0831e5486813ada54e20e20f3cdd28504bb208, 0x7443691e14065691e7261862c746d861ac818246608, 0x5059b50a31104e0ad3271c500ccff9498ce40bd9200,
  0x5318d8620d501e19328b04dc0ea0772680e783a0008, 0x7c7ab57a37d6aeca7f3f347e9d8bdd4a4d214629808, 0x50c640fb74ca2655266ef34cb701d4c29fcfffe3ec8, 0x5059940e04104e0ab0270c504c4c31492c458d83080,
  0x24d75818484e78cd842d8bb2b34463288c4ef02f2c0, 0x27430cfb090670d284e648ae91ec77ae5ca44f086c8, 0x2c612d080fc4d0d2e93c28a200ce0a20cd238323000, 0x3c24c187dca101726ac3380a3a9a36c0f6b20bfe00,
  0x7f2980833a14e6c09ad25ce21c65b3cdd280c549688, 0x77434c9b05c67693a6ee686297ec10ed9f234827400, 0x7f606d0c034496934bbc006246aa286d2ca00cfe4c8, 0x5349ad6a3d505612f3ae1ccc0cefff2e0c238038408,
  0x0, 0x2f7e98f936d6b8883efdf43e9921a5a7dd07dbeec48, 0x35f88993112584096e5dc0089e5a1e41ce29197ac0, 0x771eb57431560e9a5789947ecdab8c46e2a09b39848,
  0x2fa8e187425c808559da47226a22188cb24eaee2c40, 0x749cb5024d5c0ede730b87f22c8a7a49006bbc654c0, 0x0
]
def patBitsT : List ℕ := [
  0x0, 0x248ae1f7791e0085574257aeeb83bfc3b22aae1360a, 0x2f7548eb3744d881a8ffd82e02e5b4e71e639878a91, 0xbffa91c4e5ad804ffbd8f80e9660b24ac49366bc9b,
  0x583f94123a12ce1a9e139cd08d4df349c2c61f4a6d0, 0x7cb575e5430cce9fc951cb7e66ce4c8a70ecb1590da, 0x774adcf90d56169b36ec44fe8fa847aedca58732c41, 0x53c03d0e7448161e61ae1350642bf86d6e8f2921a4b,
  0x5343217e09826640c5a628ccd5e61f4eafe2d5d5860, 0x77c9c089709c66c592e47f623e65a08d1dc87bc6e6a, 0x7c3669953ec6bec16d59f0e2d703aba9b1814dad2f1, 0x58bc886247d8be443a1ba74c3c80146a03abe3be4fb,
  0xb7cb56c3390a85a5bb5b41c58abec076d24ca9feb0, 0x2ff6549b4a8ea8df0cf7e3b2b32853c4df0e648c8ba, 0x2409fd8704d470dbf34a6c325a4e58e0734752e7421, 0x831c707dca705ea4083b9cb1cde723c16dfcf422b
]

def cT (i : ℕ) : ℕ := codesT.getD i 0
def patT (k : ℕ) : Finset ℕ := bitSet171 (patBitsT.getD k 0)

def chainT (y : ℕ) : ℕ :=
  (incTable.getD y []).foldr (fun i acc => cT i ^^^ acc) 0

private lemma rowCode_lt : (List.range 175).all (fun i => Orchard.rowCode i < 2 ^ 171) = true := by decide +kernel
private lemma patBitsT_lt : (List.range 16).all (fun k => patBitsT.getD k 0 < 2 ^ 171) = true := by decide +kernel
private lemma absentT : [21,22,44,96,102,122].all (fun i => cT i == 0) = true := by decide +kernel

private lemma incTable_basic :
    (List.range 171).all (fun y =>
      let l := incTable.getD y []
      l.Nodup && l.all (fun i => i < 175)) = true := by
  decide +kernel

private lemma incTable_len : incTable.length = 171 := by decide +kernel

private lemma incTable_bits :
    (List.range 175).all (fun i =>
      let rc := Orchard.rowCode i
      incTable.zipIdx.all fun p => rc.testBit p.2 == p.1.contains i) = true := by
  decide +kernel

private lemma chainOK_T :
    (List.range 171).all (fun y =>
      if [0,1,4,5].contains y then true else chainT y == (1 <<< y)) = true := by
  decide +kernel

def isEvenPop (u : ℕ) : Bool :=
  match peelCount 32 u with
  | some k => k % 2 == 0
  | none => false

private lemma patlawT_chk :
    (List.range 175).all (fun i =>
      if [21,22,44,96,102,122].contains i then true
      else
        let ri := Orchard.rowCode i
        (List.range 16).all fun k => isEvenPop (ri &&& patBitsT.getD k 0)) = true := by
  decide +kernel

private lemma lostoffT_chk :
    [21,22,44,96,102,122].all (fun i =>
      !isEvenPop (Orchard.rowCode i &&& patBitsT.getD 2 0)) = true := by
  decide +kernel

private lemma anchorpatT_chk :
    (List.range 16).all (fun m =>
      (List.range 16).any fun k =>
        let pk := patBitsT.getD k 0
        (pk.testBit 0 == m.testBit 0) && (pk.testBit 1 == m.testBit 1) &&
        (pk.testBit 4 == m.testBit 2) && (pk.testBit 5 == m.testBit 3)) = true := by
  decide +kernel

def patCard (k : ℕ) : ℕ := (peelCount 100 (patBitsT.getD k 0)).getD 999
def patInterCard (k1 k2 : ℕ) : ℕ := (peelCount 100 (patBitsT.getD k1 0 &&& patBitsT.getD k2 0)).getD 999

private lemma patCards_exact :
    (List.range 16).all (fun k =>
      (peelCount 100 (patBitsT.getD k 0)).isSome &&
      (peelCount 100 (patBitsT.getD k 0 &&& patBitsT.getD 1 0)).isSome) = true := by
  decide +kernel

def stripeCardList : List ℕ := [84, 86, 80, 80]
def stripeInter0List : List ℕ := [84, 41, 37, 39]

private lemma firstT_chk :
    (List.range 16).all (fun k =>
      if patCard k == 84 then k == 1 else true) = true := by
  decide +kernel

private lemma pairT_chk :
    (List.range 4).all (fun j =>
      let sj := stripeCardList.getD j 0
      let sij := stripeInter0List.getD j 0
      (List.range 16).all fun k =>
        if patCard k == sj && patInterCard k 1 == sij then k == 2 ^ j else true) = true := by
  decide +kernel

private lemma stripe_cards_ok :
    (List.range 4).all (fun j =>
      ((List.range 171).countP fun x => (OHOne.code x).testBit j) == stripeCardList.getD j 0 &&
      ((List.range 171).countP fun x => (OHOne.code x).testBit j && (OHOne.code x).testBit 0) == stripeInter0List.getD j 0) = true := by
  decide +kernel

-- Connect OHOne.row to Orchard.cells (Orchard.rowCode i)
lemma ohone_row_eq_bitSet (i : ℕ) (hi : i ∈ I) :
    OHOne.row i = bitSet171 (Orchard.rowCode i) := by
  have h1 : OHOne.row i = Orchard.r i := by ext x; rfl
  rw [h1, Orchard.actual i hi]
  ext x
  simp [Orchard.cells, bitSet171, Orchard.D, D, JR11Code.D]

lemma rowCode_bound {i : ℕ} (hi : i ∈ I) : Orchard.rowCode i < 2 ^ 171 := by
  have h := List.all_eq_true.mp rowCode_lt i (List.mem_range.mpr (Finset.mem_range.mp hi))
  exact of_decide_eq_true h

lemma patBitsT_bound {k : ℕ} (hk : k ∈ Finset.range 16) : patBitsT.getD k 0 < 2 ^ 171 := by
  have h := List.all_eq_true.mp patBitsT_lt k (List.mem_range.mpr (Finset.mem_range.mp hk))
  exact of_decide_eq_true h

lemma patT_card_eq {k : ℕ} (hk : k ∈ Finset.range 16) : (patT k).card = patCard k := by
  have h := List.all_eq_true.mp patCards_exact k (List.mem_range.mpr (Finset.mem_range.mp hk))
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨m, hm⟩ := h.1
  unfold patT patCard
  rw [hm]
  exact card_bitSet171_of_peelCount 100 _ m (patBitsT_bound hk) hm

lemma patT_inter_card_eq {k : ℕ} (hk : k ∈ Finset.range 16) : (patT k ∩ patT 1).card = patInterCard k 1 := by
  have h := List.all_eq_true.mp patCards_exact k (List.mem_range.mpr (Finset.mem_range.mp hk))
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨m, hm⟩ := h.2
  unfold patT patInterCard
  rw [← bitSet171_and, hm]
  exact card_bitSet171_of_peelCount 100 _ m (Nat.lt_of_le_of_lt Nat.and_le_left (patBitsT_bound hk)) hm

lemma stripe_card_eq {j : ℕ} (hj : j ∈ Finset.range 4) :
    (OHOne.stripe j).card = stripeCardList.getD j 0 := by
  have h1 : (OHOne.stripe j).card = (D.filter fun x => (OHOne.code x).testBit j = true).card := by
    unfold OHOne.stripe
    exact Finset.card_image_of_injOn (JR11Code.distinct.mono (Finset.filter_subset _ _))
  rw [h1]
  have h2 := List.all_eq_true.mp stripe_cards_ok j (List.mem_range.mpr (Finset.mem_range.mp hj))
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rw [← h2.1, List.countP_eq_length_filter]
  have hnd : ((List.range 171).filter fun x => (OHOne.code x).testBit j).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply congrArg Finset.card; ext x; simp only [D, JR11Code.D, Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_range, Bool.and_eq_true]

lemma stripe_inter0_card_eq {j : ℕ} (hj : j ∈ Finset.range 4) :
    (OHOne.stripe j ∩ OHOne.stripe 0).card = stripeInter0List.getD j 0 := by
  have h1 : OHOne.stripe j ∩ OHOne.stripe 0 =
      (D.filter fun x => (OHOne.code x).testBit j = true ∧ (OHOne.code x).testBit 0 = true).image JR11Code.q := by
    ext p
    simp only [OHOne.stripe, Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x, ⟨hx, hxj⟩, rfl⟩, ⟨y, ⟨hy, hy0⟩, heq⟩⟩
      have hxy : x = y := JR11Code.distinct hx hy heq.symm
      subst hxy
      exact ⟨x, ⟨hx, hxj, hy0⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxj, hx0⟩, rfl⟩
      exact ⟨⟨x, ⟨hx, hxj⟩, rfl⟩, ⟨x, ⟨hx, hx0⟩, rfl⟩⟩
  rw [h1, Finset.card_image_of_injOn (JR11Code.distinct.mono (show D.filter _ ⊆ JR11Code.D from Finset.filter_subset _ _))]
  have h2 := List.all_eq_true.mp stripe_cards_ok j (List.mem_range.mpr (Finset.mem_range.mp hj))
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  rw [← h2.2, List.countP_eq_length_filter]
  have hnd : ((List.range 171).filter fun x => (OHOne.code x).testBit j && (OHOne.code x).testBit 0).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply congrArg Finset.card; ext x; simp only [D, JR11Code.D, Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_range, Bool.and_eq_true]

def LawT (P : Finset ℕ) : Prop := ∀ i ∈ keepT, Even (OHOne.row i ∩ P).card

lemma patlawT (k : ℕ) (hk : k ∈ Finset.range 16) : LawT (patT k) := by
  intro i hi
  obtain ⟨hiI, hiT⟩ := Finset.mem_sdiff.mp hi
  have h := List.all_eq_true.mp patlawT_chk i (List.mem_range.mpr (Finset.mem_range.mp hiI))
  have hnotT : ([21,22,44,96,102,122] : List ℕ).contains i = false := by
    apply Bool.eq_false_iff.mpr
    intro hm; apply hiT
    have hm' := List.contains_iff_mem.mp hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
    rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [hnotT] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have h2 := List.all_eq_true.mp h k (List.mem_range.mpr (Finset.mem_range.mp hk))
  unfold isEvenPop at h2
  cases hp : peelCount 32 (Orchard.rowCode i &&& patBitsT.getD k 0) with
  | none =>
      change (match peelCount 32 (Orchard.rowCode i &&& patBitsT.getD k 0) with
        | some m => m % 2 == 0 | none => false) = true at h2
      rw [hp] at h2; cases h2
  | some m =>
      change (match peelCount 32 (Orchard.rowCode i &&& patBitsT.getD k 0) with
        | some m => m % 2 == 0 | none => false) = true at h2
      rw [hp] at h2
      simp only [beq_iff_eq] at h2
      rw [ohone_row_eq_bitSet i hiI, patT, ← bitSet171_and,
          card_bitSet171_of_peelCount 32 _ m (Nat.lt_of_le_of_lt Nat.and_le_left (rowCode_bound hiI)) hp]
      exact Nat.even_iff.mpr h2

lemma lostoffT (i : ℕ) (hi : i ∈ T) : ¬ Even (OHOne.row i ∩ patT 2).card := by
  have hiL : i ∈ ([21,22,44,96,102,122] : List ℕ) := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hiI : i ∈ I := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h := List.all_eq_true.mp lostoffT_chk i hiL
  simp only [Bool.not_eq_true'] at h
  unfold isEvenPop at h
  cases hp : peelCount 32 (Orchard.rowCode i &&& patBitsT.getD 2 0) with
  | none =>
      exfalso
      have hall : [21,22,44,96,102,122].all (fun r => (peelCount 32 (Orchard.rowCode r &&& patBitsT.getD 2 0)).isSome) = true := by decide +kernel
      have hs := List.all_eq_true.mp hall i hiL
      rw [hp] at hs; cases hs
  | some m =>
      change (match peelCount 32 (Orchard.rowCode i &&& patBitsT.getD 2 0) with
        | some m => m % 2 == 0 | none => false) = false at h
      rw [hp] at h
      simp only [beq_eq_false_iff_ne] at h
      rw [ohone_row_eq_bitSet i hiI, patT, ← bitSet171_and,
          card_bitSet171_of_peelCount 32 _ m (Nat.lt_of_le_of_lt Nat.and_le_left (rowCode_bound hiI)) hp]
      rw [Nat.even_iff]; exact h

lemma anchorpatT (A : Finset ℕ) (hA : A ⊆ anchors) :
    ∃ k ∈ Finset.range 16, anchors ∩ patT k = A := by
  let m := (if 0 ∈ A then 1 else 0) + (if 1 ∈ A then 2 else 0) +
           (if 4 ∈ A then 4 else 0) + (if 5 ∈ A then 8 else 0)
  have hm : m < 16 := by dsimp [m]; split_ifs <;> omega
  have h := List.all_eq_true.mp anchorpatT_chk m (List.mem_range.mpr hm)
  rw [List.any_eq_true] at h
  obtain ⟨k, hk, hkb⟩ := h
  refine ⟨k, Finset.mem_range.mpr (List.mem_range.mp hk), ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hkb
  have hm0 : m.testBit 0 = true ↔ 0 ∈ A := by
    dsimp [m]; by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;> by_cases h4 : 4 ∈ A <;> by_cases h5 : 5 ∈ A <;>
      simp [h0, h1, h4, h5] <;> decide
  have hm1 : m.testBit 1 = true ↔ 1 ∈ A := by
    dsimp [m]; by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;> by_cases h4 : 4 ∈ A <;> by_cases h5 : 5 ∈ A <;>
      simp [h0, h1, h4, h5] <;> decide
  have hm2 : m.testBit 2 = true ↔ 4 ∈ A := by
    dsimp [m]; by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;> by_cases h4 : 4 ∈ A <;> by_cases h5 : 5 ∈ A <;>
      simp [h0, h1, h4, h5] <;> decide
  have hm3 : m.testBit 3 = true ↔ 5 ∈ A := by
    dsimp [m]; by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;> by_cases h4 : 4 ∈ A <;> by_cases h5 : 5 ∈ A <;>
      simp [h0, h1, h4, h5] <;> decide
  ext x
  simp only [Finset.mem_inter, patT, bitSet171, Finset.mem_filter]
  constructor
  · rintro ⟨hxa, _, hxb⟩
    simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hxa
    rcases hxa with rfl | rfl | rfl | rfl
    · exact hm0.mp (hkb.1.1.1 ▸ hxb)
    · exact hm1.mp (hkb.1.1.2 ▸ hxb)
    · exact hm2.mp (hkb.1.2 ▸ hxb)
    · exact hm3.mp (hkb.2 ▸ hxb)
  · intro hxA
    have hxa : x ∈ anchors := hA hxA
    refine ⟨hxa, ?_, ?_⟩
    · simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hxa
      rcases hxa with rfl | rfl | rfl | rfl <;> decide
    · simp only [anchors, Finset.mem_insert, Finset.mem_singleton] at hxa
      rcases hxa with rfl | rfl | rfl | rfl
      · exact hkb.1.1.1.trans (hm0.mpr hxA)
      · exact hkb.1.1.2.trans (hm1.mpr hxA)
      · exact hkb.1.2.trans (hm2.mpr hxA)
      · exact hkb.2.trans (hm3.mpr hxA)

abbrev K2 := ZMod 2
def dig2 (n x : ℕ) : K2 := if n.testBit x then 1 else 0

lemma dig2_xor (a b x : ℕ) : dig2 (a ^^^ b) x = dig2 a x + dig2 b x := by
  unfold dig2; rw [Nat.testBit_xor]
  cases a.testBit x <;> cases b.testBit x <;> decide

lemma dig2_foldr_xor (l : List ℕ) (hl : l.Nodup) (x : ℕ) :
    dig2 (l.foldr (fun i acc => cT i ^^^ acc) 0) x = ∑ i ∈ l.toFinset, dig2 (cT i) x := by
  induction l with
  | nil => simp [dig2]
  | cons a xs ih =>
      obtain ⟨ha, hnd⟩ := List.nodup_cons.mp hl
      rw [List.foldr_cons, dig2_xor, ih hnd, List.toFinset_cons, Finset.sum_insert (by simpa using ha)]

lemma force_zeroT (b : ℕ → K2) (hb : ∀ i ∈ keepT, ∑ y ∈ OHOne.row i, b y = 0)
    (ha : ∀ y ∈ anchors, b y = 0) {x : ℕ} (hx : x ∈ D) : b x = 0 := by
  have hchain : ∀ y ∈ D, y ∉ anchors →
      dig2 (1 <<< y) x = ∑ i ∈ I, if y ∈ OHOne.row i then dig2 (cT i) x else 0 := by
    intro y hy hya
    have hyL : y < 171 := Finset.mem_range.mp hy
    have hck := List.all_eq_true.mp chainOK_T y (List.mem_range.mpr hyL)
    have hna : ([0,1,4,5] : List ℕ).contains y = false := by
      apply Bool.eq_false_iff.mpr
      intro hm; apply hya
      have hm' := List.contains_iff_mem.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl | rfl | rfl <;> decide
    rw [hna] at hck
    simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hck
    rw [← hck]
    have hincB := List.all_eq_true.mp incTable_basic y (List.mem_range.mpr hyL)
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hincB
    have hincBit : ∀ i < 175, (Orchard.rowCode i).testBit y = (incTable.getD y []).contains i := fun i hi => by
      have h1 := List.all_eq_true.mp incTable_bits i (List.mem_range.mpr hi)
      have hyLen : y < incTable.length := by rw [incTable_len]; exact hyL
      have hmem : (incTable[y], y) ∈ incTable.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [hyLen]
      have h2 := beq_iff_eq.mp (List.all_eq_true.mp h1 (incTable[y], y) hmem)
      rwa [List.getD_eq_getElem _ _ hyLen]
    rw [chainT, dig2_foldr_xor _ hincB.1 x]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [List.mem_toFinset, Finset.mem_filter]
    constructor
    · intro hi
      have hi175 : i < 175 := hincB.2 i hi
      have hiI : i ∈ I := Finset.mem_range.mpr hi175
      refine ⟨hiI, ?_⟩
      rw [ohone_row_eq_bitSet i hiI, bitSet171, Finset.mem_filter]
      refine ⟨hy, ?_⟩
      rw [hincBit i hi175]; exact List.contains_iff_mem.mpr hi
    · rintro ⟨hiI, hyr⟩
      rw [ohone_row_eq_bitSet i hiI, bitSet171, Finset.mem_filter] at hyr
      have heq := hincBit i (Finset.mem_range.mp hiI)
      rw [hyr.2] at heq
      exact List.contains_iff_mem.mp heq.symm
  have h1 : b x = ∑ y ∈ D, (if y = x then (1 : K2) else 0) * b y := by
    simp [ite_mul, hx]
  have h2 : ∑ y ∈ D, (if y = x then (1 : K2) else 0) * b y =
      ∑ y ∈ D, ∑ i ∈ I, if y ∈ OHOne.row i then dig2 (cT i) x * b y else 0 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hya : y ∈ anchors
    · simp [ha y hya]
    · have hh := hchain y hy hya
      have hunit : dig2 (1 <<< y) x = if y = x then (1 : K2) else 0 := by
        unfold dig2
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases h : y = x <;> simp [h]
      rw [← hunit, hh, Finset.sum_mul]
      simp only [ite_mul, zero_mul]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have he : D.filter (fun y => y ∈ OHOne.row i) = OHOne.row i := by
    ext y; simp only [Finset.mem_filter, and_iff_right_iff_imp]
    intro hyr; rw [ohone_row_eq_bitSet i hi] at hyr; exact (Finset.mem_filter.mp hyr).1
  rw [he]
  by_cases hiT : i ∈ T
  · have hiL : i ∈ ([21,22,44,96,102,122] : List ℕ) := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hiT
      rcases hiT with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h0 : cT i = 0 := beq_iff_eq.mp (List.all_eq_true.mp absentT i hiL)
    simp [h0, dig2]
  · rw [hb i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩), mul_zero]

lemma rigidT {P : Finset ℕ} (hp : P ⊆ D) (h : LawT P) :
    ∃ k ∈ Finset.range 16, P = patT k := by
  obtain ⟨k, hk, he⟩ := anchorpatT (anchors ∩ P) inter_subset_left
  refine ⟨k, hk, ?_⟩
  let b (x : ℕ) : K2 := (if x ∈ P then 1 else 0) - (if x ∈ patT k then 1 else 0)
  have ha (x : ℕ) (hx : x ∈ anchors) : b x = 0 := by
    have e : x ∈ anchors ∩ patT k ↔ x ∈ anchors ∩ P := by rw [he]
    simp only [Finset.mem_inter, hx, true_and] at e
    simp [b, e]
  have hsumLaw : ∀ Q : Finset ℕ, LawT Q → ∀ i ∈ keepT, (∑ x ∈ OHOne.row i, if x ∈ Q then (1 : K2) else 0) = 0 := by
    intro Q hQ i hi
    have e : (OHOne.row i).filter (· ∈ Q) = OHOne.row i ∩ Q := by ext; simp
    rw [Finset.sum_boole, e, ZMod.natCast_eq_zero_iff]
    exact even_iff_two_dvd.mp (hQ i hi)
  have hb (i : ℕ) (hi : i ∈ keepT) : (∑ x ∈ OHOne.row i, b x) = 0 := by
    simp only [b, Finset.sum_sub_distrib, hsumLaw P h i hi, hsumLaw (patT k) (patlawT k hk) i hi, sub_zero]
  ext x
  by_cases hx : x ∈ D
  · have eqn := sub_eq_zero.mp (force_zeroT b hb ha hx)
    by_cases h1 : x ∈ P <;> by_cases h2 : x ∈ patT k <;> simp [h1, h2] at eqn ⊢
  · exact iff_of_false (fun h1 => hx (hp h1)) (fun h2 => hx (Finset.mem_filter.mp h2).1)

def RightRowsT (g : ℕ → ℕ) : Prop := ∀ i ∈ I, OHOne.Realized ((OHOne.row i).image g) ↔ i ∉ T
def AlignedT (g : ℕ → ℕ) : Prop := ∀ j ∈ Finset.range 4, OHOne.pb g j = patT (2 ^ j)

lemma necessaryT {g : ℕ → ℕ} (hg : OHOne.Bij g) (hr : RightRowsT g) : AlignedT g := by
  have pbLawT (j : ℕ) : LawT (OHOne.pb g j) := by
    intro i hi
    obtain ⟨hiI, hiT⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨s, hs, h⟩ := (hr i hiI).mpr hiT
    rw [OHOne.pbCard hg (show OHOne.row i ⊆ D from Finset.filter_subset _ _) j,
        even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    exact OHOne.nullCut (Finset.mem_powerset.mp hs) h j
  have pbSub (j : ℕ) : OHOne.pb g j ⊆ D := Finset.filter_subset _ _
  have eqn (j : ℕ) : (OHOne.pb g j).card = (OHOne.stripe j).card := by
    rw [← OHOne.pbImg hg j, Finset.card_image_of_injOn (hg.injOn.mono (pbSub j))]
  have zero : OHOne.pb g 0 = patT 1 := by
    obtain ⟨k, hk, he⟩ := rigidT (P := OHOne.pb g 0) (pbSub 0) (pbLawT 0)
    have hc : patCard k = 84 := by
      rw [← patT_card_eq hk, ← he, eqn 0, stripe_card_eq (by decide)]
      rfl
    have hk1 : k = 1 := by
      have h := List.all_eq_true.mp firstT_chk k (List.mem_range.mpr (Finset.mem_range.mp hk))
      simp [hc] at h; exact h
    rw [he, hk1]
  intro j hj
  obtain ⟨k, hk, he⟩ := rigidT (P := OHOne.pb g j) (pbSub j) (pbLawT j)
  have hc1 : patCard k = stripeCardList.getD j 0 := by
    rw [← patT_card_eq hk, ← he, eqn j, stripe_card_eq hj]
  have hc2 : patInterCard k 1 = stripeInter0List.getD j 0 := by
    rw [← patT_inter_card_eq hk]
    have h := OHOne.pbCard hg (pbSub j) 0
    rw [OHOne.pbImg hg, Finset.inter_comm (OHOne.stripe 0), zero, he] at h
    rw [h, stripe_inter0_card_eq hj]
  have hkj : k = 2 ^ j := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp pairT_chk j (List.mem_range.mpr (Finset.mem_range.mp hj)))
      k (List.mem_range.mpr (Finset.mem_range.mp hk))
    simp [hc1, hc2] at h; exact h
  rw [he, hkj]

lemma sufficientT {g : ℕ → ℕ} (hg : OHOne.Bij g) (ha : AlignedT g) : RightRowsT g := by
  intro i hi
  have e (j : ℕ) (hj : j ∈ Finset.range 4) :
      (OHOne.row i ∩ patT (2 ^ j)).card = (OHOne.stripe j ∩ (OHOne.row i).image g).card := by
    rw [← ha j hj, OHOne.pbCard hg (show OHOne.row i ⊆ D from Finset.filter_subset _ _) j]
  constructor
  · rintro ⟨s, hs, h⟩ hiT
    apply lostoffT i hiT
    have he1 := e 1 (by decide)
    rw [show (2 : ℕ) ^ 1 = 2 by decide] at he1
    rw [he1, even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff]
    exact OHOne.nullCut (Finset.mem_powerset.mp hs) h 1
  · intro hiT
    apply OHOne.decodeAll (m := Finset.range 166) (fun _ h => h) (Finset.card_range 166)
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact hg.mapsTo (Finset.mem_filter.mp hx).1
    · intro j hj
      rw [← e j hj]
      have hp : 2 ^ j ∈ Finset.range 16 := by
        have := Finset.mem_range.mp hj
        interval_cases j <;> decide
      exact patlawT _ hp i (Finset.mem_sdiff.mpr ⟨hi, hiT⟩)

def caT (x : ℕ) : Fin 16 := OHOne.col (fun j => patT (2 ^ j)) x

lemma colEqT (x y : ℕ) : caT x = OHOne.cb y ↔
    ∀ j ∈ Finset.range 4, x ∈ patT (2 ^ j) ↔ y ∈ OHOne.stripe j := by
  simp only [caT, OHOne.cb, OHOne.col, OHOne.pack_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ j hj
    have hj' := Finset.mem_range.mp hj
    interval_cases j
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

lemma equivT {g : ℕ → ℕ} (hg : OHOne.Bij g) :
    RightRowsT g ↔ ∀ x ∈ D, caT x = OHOne.cb (g x) := by
  constructor
  · intro h x hx
    apply (colEqT _ _).mpr
    intro j hj
    rw [← necessaryT hg h j hj, OHOne.pb, Finset.mem_filter, and_iff_right hx]
  · intro h
    apply sufficientT hg
    intro j hj
    ext x
    by_cases hx : x ∈ D
    · rw [OHOne.pb, Finset.mem_filter, and_iff_right hx]
      exact ((colEqT _ _).mp (h x hx) j hj).symm
    · exact iff_of_false (fun h' => hx (Finset.mem_filter.mp h').1) (fun h' => hx (Finset.mem_filter.mp h').1)

-- 2. Strict monotonicity of JR11Code.q and concrete Fin 16 color tables
private lemma q_step : (List.range 170).all (fun x => JR11Code.q x < JR11Code.q (x + 1)) = true := by
  decide +kernel

lemma q_strictMono {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hxy : x < y) :
    JR11Code.q x < JR11Code.q y := by
  have hy' : y < 171 := Finset.mem_range.mp hy
  induction y with
  | zero => omega
  | succ k ih =>
      have hstep : JR11Code.q k < JR11Code.q (k + 1) :=
        of_decide_eq_true (List.all_eq_true.mp q_step k (List.mem_range.mpr (by omega)))
      by_cases hxk : x = k
      · subst hxk; exact hstep
      · exact lt_trans (ih (Finset.mem_range.mpr (by omega)) (by omega) (by omega)) hstep

lemma rank_q {y : ℕ} (hy : y ∈ D) :
    (PhaseRows.rowset.filter fun p => p < JR11Code.q y).card = y := by
  have h1 : PhaseRows.rowset.filter (fun p => p < JR11Code.q y) =
      (Finset.range y).image JR11Code.q := by
    ext p
    rw [← JR11Code.imageQ]
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
      refine ⟨x, ?_, rfl⟩
      by_contra hge
      have hle : y ≤ x := Nat.le_of_not_lt hge
      rcases eq_or_lt_of_le hle with rfl | hgt
      · exact lt_irrefl _ hlt
      · exact lt_asymm hlt (q_strictMono hy hx hgt)
    · rintro ⟨x, hxy, rfl⟩
      have hx : x ∈ D := Finset.mem_range.mpr (by have := Finset.mem_range.mp hy; omega)
      exact ⟨⟨x, hx, rfl⟩, q_strictMono hx hy hxy⟩
  rw [h1, Finset.card_image_of_injOn (JR11Code.distinct.mono fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; have := Finset.mem_range.mp hy; omega)),
      Finset.card_range]

-- Concrete tables of caS, caT, cb (values in 0..15) for fast kernel arithmetic
def caSL : List ℕ := [
  2, 3, 2, 3, 4, 10, 12, 6, 0, 5, 7, 8, 11, 7, 10, 6, 11, 0, 12, 8,
  14, 5, 15, 7, 12, 3, 8, 11, 2, 13, 4, 3, 2, 9, 14, 14, 10, 15, 10, 10,
  1, 11, 6, 15, 5, 9, 10, 12, 0, 0, 13, 1, 13, 15, 9, 9, 13, 5, 4, 7,
  7, 11, 14, 4, 2, 8, 14, 9, 13, 3, 12, 5, 8, 3, 11, 13, 0, 1, 9, 9,
  4, 1, 12, 15, 3, 3, 5, 14, 7, 10, 1, 4, 6, 13, 10, 0, 6, 10, 1, 8,
  11, 7, 13, 6, 5, 2, 11, 14, 3, 4, 3, 4, 6, 2, 8, 1, 0, 12, 12, 6,
  0, 8, 14, 6, 2, 13, 3, 3, 5, 0, 0, 10, 9, 6, 2, 15, 7, 7, 3, 2,
  1, 13, 11, 10, 13, 9, 9, 1, 11, 0, 4, 0, 4, 11, 3, 5, 14, 13, 6, 5,
  6, 6, 10, 3, 8, 8, 1, 6, 12, 1, 12
]
def caTL : List ℕ := [
  2, 1, 0, 1, 6, 8, 12, 6, 0, 7, 5, 10, 9, 5, 8, 6, 11, 2, 14, 8,
  12, 5, 13, 7, 14, 1, 8, 11, 2, 15, 4, 1, 0, 11, 14, 12, 8, 15, 10, 10,
  3, 9, 4, 13, 7, 11, 10, 12, 0, 2, 15, 3, 13, 13, 11, 9, 15, 7, 4, 7,
  7, 9, 14, 4, 0, 10, 14, 11, 13, 3, 12, 5, 8, 1, 9, 13, 0, 3, 11, 11,
  4, 3, 12, 13, 1, 1, 5, 14, 7, 8, 3, 6, 6, 15, 10, 2, 6, 10, 3, 10,
  9, 5, 13, 6, 5, 2, 9, 14, 3, 4, 1, 4, 4, 0, 8, 3, 0, 12, 12, 6,
  2, 8, 14, 6, 0, 13, 3, 1, 5, 0, 2, 8, 11, 6, 2, 13, 7, 7, 1, 0,
  3, 15, 9, 10, 13, 11, 11, 3, 9, 0, 4, 2, 4, 9, 3, 5, 14, 13, 6, 5,
  6, 6, 10, 1, 10, 10, 3, 6, 12, 3, 12
]
def cbL : List ℕ := [
  2, 1, 2, 3, 4, 8, 14, 4, 0, 5, 5, 10, 9, 5, 10, 4, 9, 0, 12, 8,
  14, 7, 13, 5, 14, 3, 10, 11, 0, 13, 4, 1, 2, 9, 12, 12, 8, 13, 8, 10,
  1, 11, 4, 15, 5, 11, 10, 12, 0, 2, 13, 1, 13, 13, 11, 11, 15, 7, 6, 7,
  5, 11, 12, 6, 0, 8, 14, 9, 15, 3, 14, 7, 8, 1, 9, 15, 2, 3, 9, 9,
  6, 3, 12, 15, 1, 1, 7, 12, 7, 8, 1, 6, 6, 15, 8, 0, 4, 10, 3, 10,
  9, 5, 13, 6, 5, 2, 11, 12, 3, 6, 3, 4, 6, 0, 8, 3, 2, 14, 12, 4,
  2, 10, 12, 6, 0, 13, 1, 3, 7, 2, 0, 10, 11, 6, 2, 13, 5, 5, 1, 0,
  1, 13, 11, 10, 13, 11, 11, 3, 9, 0, 4, 0, 6, 9, 3, 7, 14, 13, 4, 7,
  6, 6, 8, 3, 10, 10, 3, 6, 14, 3, 14
]

def colS (x : ℕ) : Fin 16 := ⟨caSL.getD x 0 % 16, Nat.mod_lt _ (by omega)⟩
def colT (x : ℕ) : Fin 16 := ⟨caTL.getD x 0 % 16, Nat.mod_lt _ (by omega)⟩
def colR (x : ℕ) : Fin 16 := ⟨cbL.getD x 0 % 16, Nat.mod_lt _ (by omega)⟩

private lemma caSL_ok :
    (List.range 171).all (fun x =>
      let v := caSL.getD x 0
      v < 16 &&
      ((OHOne.patBits.getD 1 0).testBit x == v.testBit 0) &&
      ((OHOne.patBits.getD 2 0).testBit x == v.testBit 1) &&
      ((OHOne.patBits.getD 4 0).testBit x == v.testBit 2) &&
      ((OHOne.patBits.getD 8 0).testBit x == v.testBit 3)) = true := by
  decide +kernel

private lemma caTL_ok :
    (List.range 171).all (fun x =>
      let v := caTL.getD x 0
      v < 16 &&
      ((patBitsT.getD 1 0).testBit x == v.testBit 0) &&
      ((patBitsT.getD 2 0).testBit x == v.testBit 1) &&
      ((patBitsT.getD 4 0).testBit x == v.testBit 2) &&
      ((patBitsT.getD 8 0).testBit x == v.testBit 3)) = true := by
  decide +kernel

private lemma cbL_ok :
    (List.range 171).all (fun x =>
      let v := cbL.getD x 0
      v < 16 &&
      ((OHOne.code x).testBit 0 == v.testBit 0) &&
      ((OHOne.code x).testBit 1 == v.testBit 1) &&
      ((OHOne.code x).testBit 2 == v.testBit 2) &&
      ((OHOne.code x).testBit 3 == v.testBit 3)) = true := by
  decide +kernel

private lemma pack_from_bits : ∀ v < 16,
    OHOne.pack (v.testBit 0) (v.testBit 1) (v.testBit 2) (v.testBit 3) = ⟨v % 16, Nat.mod_lt _ (by omega)⟩ := by
  decide +kernel

lemma ca_eq_colS {x : ℕ} (hx : x ∈ D) : OHOne.ca x = colS x := by
  have h := List.all_eq_true.mp caSL_ok x (List.mem_range.mpr (Finset.mem_range.mp hx))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hp : ∀ k, decide (x ∈ OHOne.pattern k) = (OHOne.patBits.getD k 0).testBit x := fun k => by
    have hmem : x ∈ OHOne.pattern k ↔ (OHOne.patBits.getD k 0).testBit x = true := by
      simp [OHOne.pattern, hx]
    by_cases hb : (OHOne.patBits.getD k 0).testBit x = true
    · rw [decide_eq_true (hmem.mpr hb), hb]
    · have hbf : (OHOne.patBits.getD k 0).testBit x = false := Bool.eq_false_iff.mpr hb
      rw [decide_eq_false (mt hmem.mp hb), hbf]
  change OHOne.pack (decide (x ∈ OHOne.pattern 1)) (decide (x ∈ OHOne.pattern 2))
    (decide (x ∈ OHOne.pattern 4)) (decide (x ∈ OHOne.pattern 8)) = colS x
  rw [hp 1, hp 2, hp 4, hp 8, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
  exact pack_from_bits _ h.1.1.1.1

lemma caT_eq_colT {x : ℕ} (hx : x ∈ D) : caT x = colT x := by
  have h := List.all_eq_true.mp caTL_ok x (List.mem_range.mpr (Finset.mem_range.mp hx))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hp : ∀ k, decide (x ∈ patT k) = (patBitsT.getD k 0).testBit x := fun k => by
    have hmem : x ∈ patT k ↔ (patBitsT.getD k 0).testBit x = true := by
      simp [patT, bitSet171, hx]
    by_cases hb : (patBitsT.getD k 0).testBit x = true
    · rw [decide_eq_true (hmem.mpr hb), hb]
    · have hbf : (patBitsT.getD k 0).testBit x = false := Bool.eq_false_iff.mpr hb
      rw [decide_eq_false (mt hmem.mp hb), hbf]
  change OHOne.pack (decide (x ∈ patT 1)) (decide (x ∈ patT 2))
    (decide (x ∈ patT 4)) (decide (x ∈ patT 8)) = colT x
  rw [hp 1, hp 2, hp 4, hp 8, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
  exact pack_from_bits _ h.1.1.1.1

lemma cb_q_eq_colR {x : ℕ} (hx : x ∈ D) : OHOne.cb (JR11Code.q x) = colR x := by
  have h := List.all_eq_true.mp cbL_ok x (List.mem_range.mpr (Finset.mem_range.mp hx))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hs : ∀ j, decide (JR11Code.q x ∈ OHOne.stripe j) = (OHOne.code x).testBit j := fun j => by
    have hmem : JR11Code.q x ∈ OHOne.stripe j ↔ (OHOne.code x).testBit j = true := by
      unfold OHOne.stripe
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨y, ⟨hy, hyb⟩, heq⟩
        have hxy : y = x := JR11Code.distinct hy hx heq
        subst hxy; exact hyb
      · intro hb; exact ⟨x, ⟨hx, hb⟩, rfl⟩
    by_cases hb : (OHOne.code x).testBit j = true
    · simp [hmem.mpr hb, hb]
    · have hbf : (OHOne.code x).testBit j = false := Bool.eq_false_iff.mpr hb
      have hnm : JR11Code.q x ∉ OHOne.stripe j := fun hm => hb (hmem.mp hm)
      simp [hnm, hbf]
  change OHOne.pack (decide (JR11Code.q x ∈ OHOne.stripe 0)) (decide (JR11Code.q x ∈ OHOne.stripe 1))
    (decide (JR11Code.q x ∈ OHOne.stripe 2)) (decide (JR11Code.q x ∈ OHOne.stripe 3)) = colR x
  rw [hs 0, hs 1, hs 2, hs 3, h.1.1.1.2, h.1.1.2, h.1.2, h.2]
  exact pack_from_bits _ h.1.1.1.1

-- 3. Part 1: Fiber lower bounds on permutations pf, pg : ℕ → ℕ on D
def fibA (k : Fin 16) : Finset ℕ := D.filter fun x => colS x = k
def fibB (k : Fin 16) : Finset ℕ := D.filter fun x => colT x = k
def fibR (k : Fin 16) : Finset ℕ := D.filter fun x => colR x = k

def triplesL : List (ℕ × ℕ × ℕ) := caSL.zip (caTL.zip cbL)

private lemma lens_171 : caSL.length = 171 ∧ caTL.length = 171 ∧ cbL.length = 171 := by decide +kernel

lemma countP_triples_eq (p : ℕ × ℕ × ℕ → Bool) :
    triplesL.countP p = (List.range 171).countP fun x => p (caSL.getD x 0, caTL.getD x 0, cbL.getD x 0) := by
  have h1 := lens_171.1
  have h2 := lens_171.2.1
  have h3 := lens_171.2.2
  have hlen : triplesL.length = 171 := by simp [triplesL, h1, h2, h3]
  have hget : ∀ (x : ℕ) (hx : x < 171),
      triplesL[x]'(by omega) = (caSL.getD x 0, caTL.getD x 0, cbL.getD x 0) := fun x hx => by
    simp only [triplesL, List.getElem_zip, List.getD_eq_getElem _ _ (by omega : x < caSL.length),
      List.getD_eq_getElem _ _ (by omega : x < caTL.length),
      List.getD_eq_getElem _ _ (by omega : x < cbL.length)]
  have hmap : triplesL = (List.range 171).map fun x => (caSL.getD x 0, caTL.getD x 0, cbL.getD x 0) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      rw [List.getElem_map, List.getElem_range]
      exact hget i (by omega)
  rw [hmap, List.countP_map]
  rfl

def cntR (k : ℕ) : ℕ := triplesL.countP fun t => t.2.2 == k
def cntAB (k : ℕ) : ℕ := triplesL.countP fun t => t.1 == k && t.2.1 == k
def cntAR (k : ℕ) : ℕ := triplesL.countP fun t => t.1 == k && t.2.2 == k
def cntBR (k : ℕ) : ℕ := triplesL.countP fun t => t.2.1 == k && t.2.2 == k
def cntABR (k : ℕ) : ℕ := triplesL.countP fun t => t.1 == k && t.2.1 == k && t.2.2 == k

lemma card_filter_eq_countP_D (p : ℕ → Bool) :
    (D.filter fun x => p x = true).card = (List.range 171).countP p := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range 171).filter p).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply congrArg Finset.card; ext x; simp only [D, JR11Code.D, Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_range, Bool.and_eq_true]

private lemma caSL_lt16 : (List.range 171).all (fun x => caSL.getD x 0 < 16) = true := by decide +kernel
private lemma caTL_lt16 : (List.range 171).all (fun x => caTL.getD x 0 < 16) = true := by decide +kernel
private lemma cbL_lt16 : (List.range 171).all (fun x => cbL.getD x 0 < 16) = true := by decide +kernel

lemma colS_eq_iff {x : ℕ} (hx : x ∈ D) (k : Fin 16) : colS x = k ↔ caSL.getD x 0 = k.val := by
  have hlt : caSL.getD x 0 < 16 := of_decide_eq_true (List.all_eq_true.mp caSL_lt16 x (List.mem_range.mpr (Finset.mem_range.mp hx)))
  unfold colS; rw [Fin.ext_iff]; dsimp only; rw [Nat.mod_eq_of_lt hlt]

lemma colT_eq_iff {x : ℕ} (hx : x ∈ D) (k : Fin 16) : colT x = k ↔ caTL.getD x 0 = k.val := by
  have hlt : caTL.getD x 0 < 16 := of_decide_eq_true (List.all_eq_true.mp caTL_lt16 x (List.mem_range.mpr (Finset.mem_range.mp hx)))
  unfold colT; rw [Fin.ext_iff]; dsimp only; rw [Nat.mod_eq_of_lt hlt]

lemma colR_eq_iff {x : ℕ} (hx : x ∈ D) (k : Fin 16) : colR x = k ↔ cbL.getD x 0 = k.val := by
  have hlt : cbL.getD x 0 < 16 := of_decide_eq_true (List.all_eq_true.mp cbL_lt16 x (List.mem_range.mpr (Finset.mem_range.mp hx)))
  unfold colR; rw [Fin.ext_iff]; dsimp only; rw [Nat.mod_eq_of_lt hlt]

lemma fibR_card_eq (k : Fin 16) : (fibR k).card = cntR k.val := by
  unfold cntR; rw [countP_triples_eq, ← card_filter_eq_countP_D]; apply congrArg Finset.card; ext x
  simp only [fibR, Finset.mem_filter, beq_iff_eq]
  exact and_congr_right fun hx => colR_eq_iff hx k

lemma fibAB_card_eq (k : Fin 16) : (fibA k ∩ fibB k).card = cntAB k.val := by
  unfold cntAB; rw [countP_triples_eq, ← card_filter_eq_countP_D]; apply congrArg Finset.card; ext x
  simp only [fibA, fibB, Finset.mem_inter, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, (colS_eq_iff hx k).mp h1, (colT_eq_iff hx k).mp h2⟩,
         fun ⟨hx, h1, h2⟩ => ⟨⟨hx, (colS_eq_iff hx k).mpr h1⟩, ⟨hx, (colT_eq_iff hx k).mpr h2⟩⟩⟩

lemma fibAR_card_eq (k : Fin 16) : (fibA k ∩ fibR k).card = cntAR k.val := by
  unfold cntAR; rw [countP_triples_eq, ← card_filter_eq_countP_D]; apply congrArg Finset.card; ext x
  simp only [fibA, fibR, Finset.mem_inter, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, (colS_eq_iff hx k).mp h1, (colR_eq_iff hx k).mp h2⟩,
         fun ⟨hx, h1, h2⟩ => ⟨⟨hx, (colS_eq_iff hx k).mpr h1⟩, ⟨hx, (colR_eq_iff hx k).mpr h2⟩⟩⟩

lemma fibBR_card_eq (k : Fin 16) : (fibB k ∩ fibR k).card = cntBR k.val := by
  unfold cntBR; rw [countP_triples_eq, ← card_filter_eq_countP_D]; apply congrArg Finset.card; ext x
  simp only [fibB, fibR, Finset.mem_inter, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨hx, h1⟩, ⟨_, h2⟩⟩ => ⟨hx, (colT_eq_iff hx k).mp h1, (colR_eq_iff hx k).mp h2⟩,
         fun ⟨hx, h1, h2⟩ => ⟨⟨hx, (colT_eq_iff hx k).mpr h1⟩, ⟨hx, (colR_eq_iff hx k).mpr h2⟩⟩⟩

lemma fibABR_card_eq (k : Fin 16) : (fibA k ∩ fibB k ∩ fibR k).card = cntABR k.val := by
  unfold cntABR; rw [countP_triples_eq, ← card_filter_eq_countP_D]; apply congrArg Finset.card; ext x
  simp only [fibA, fibB, fibR, Finset.mem_inter, Finset.mem_filter, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨hx, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩ => ⟨hx, ⟨(colS_eq_iff hx k).mp h1, (colT_eq_iff hx k).mp h2⟩, (colR_eq_iff hx k).mp h3⟩,
         fun ⟨hx, ⟨h1, h2⟩, h3⟩ => ⟨⟨⟨hx, (colS_eq_iff hx k).mpr h1⟩, ⟨hx, (colT_eq_iff hx k).mpr h2⟩⟩, ⟨hx, (colR_eq_iff hx k).mpr h3⟩⟩⟩

private lemma sum_AB_list : ((List.range 16).map cntAB).sum = 85 := by decide +kernel
private lemma sum_AR_list : ((List.range 16).map cntAR).sum = 77 := by decide +kernel
private lemma sum_BR_list : ((List.range 16).map cntBR).sum = 89 := by decide +kernel
private lemma sum_min_list :
    ((List.range 16).map fun k => min (cntR k + 2 * cntABR k) (cntAR k + cntBR k + cntAB k)).sum = 244 := by
  decide +kernel

lemma sum_fin16_eq_list (f : ℕ → ℕ) : (∑ k : Fin 16, f k.val) = ((List.range 16).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range]
  rw [← List.sum_toFinset _ List.nodup_range]
  simp [List.toFinset_range]

private lemma sum_AB_eq : (∑ k : Fin 16, (fibA k ∩ fibB k).card) = 85 := by
  simp_rw [fibAB_card_eq]; rw [sum_fin16_eq_list, sum_AB_list]
private lemma sum_AR_eq : (∑ k : Fin 16, (fibA k ∩ fibR k).card) = 77 := by
  simp_rw [fibAR_card_eq]; rw [sum_fin16_eq_list, sum_AR_list]
private lemma sum_BR_eq : (∑ k : Fin 16, (fibB k ∩ fibR k).card) = 89 := by
  simp_rw [fibBR_card_eq]; rw [sum_fin16_eq_list, sum_BR_list]
private lemma sum_min_eq :
    (∑ k : Fin 16, min ((fibR k).card + 2 * (fibA k ∩ fibB k ∩ fibR k).card)
      ((fibA k ∩ fibR k).card + (fibB k ∩ fibR k).card + (fibA k ∩ fibB k).card)) = 244 := by
  simp_rw [fibR_card_eq, fibABR_card_eq, fibAR_card_eq, fibBR_card_eq, fibAB_card_eq]
  rw [sum_fin16_eq_list (f := fun k => min (cntR k + 2 * cntABR k) (cntAR k + cntBR k + cntAB k)), sum_min_list]

lemma card_filter_eq_sum_fib {P : ℕ → Prop} [DecidablePred P] (c : ℕ → Fin 16) :
    (D.filter P).card = ∑ k : Fin 16, ((D.filter fun x => c x = k).filter P).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp
  · intro k1 _ k2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact hne (h1.1.2.symm.trans h2.1.2)

lemma lower_bounds_perm {pf pg : ℕ → ℕ}
    (hpf : Set.BijOn pf (↑D : Set ℕ) (↑D : Set ℕ))
    (hpg : Set.BijOn pg (↑D : Set ℕ) (↑D : Set ℕ))
    (hcf : ∀ x ∈ D, colS x = colR (pf x))
    (hcg : ∀ x ∈ D, colT x = colR (pg x)) :
    86 ≤ (D.filter fun x => pf x ≠ pg x).card ∧
    94 ≤ (D.filter fun x => pf x ≠ x).card ∧
    82 ≤ (D.filter fun x => pg x ≠ x).card ∧
    269 ≤ (D.filter fun x => pf x ≠ pg x).card +
          (D.filter fun x => pf x ≠ x).card +
          (D.filter fun x => pg x ≠ x).card := by
  set F := D.filter fun x => pf x = x
  set G := D.filter fun x => pg x = x
  set E := D.filter fun x => pf x = pg x
  have hDcard : D.card = 171 := Finset.card_range 171
  have hF_comp : (D.filter fun x => pf x ≠ x).card + F.card = 171 := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := fun x => pf x = x)
    rw [hDcard] at h; exact (add_comm _ _).trans h
  have hG_comp : (D.filter fun x => pg x ≠ x).card + G.card = 171 := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := fun x => pg x = x)
    rw [hDcard] at h; exact (add_comm _ _).trans h
  have hE_comp : (D.filter fun x => pf x ≠ pg x).card + E.card = 171 := by
    have h := Finset.card_filter_add_card_filter_not (s := D) (p := fun x => pf x = pg x)
    rw [hDcard] at h; exact (add_comm _ _).trans h
  have hFk_sub : ∀ k : Fin 16, (fibA k).filter (fun x => pf x = x) ⊆ fibA k ∩ fibR k := by
    intro k x hx
    simp only [Finset.mem_filter, fibA, fibR, Finset.mem_inter] at hx ⊢
    refine ⟨⟨hx.1.1, hx.1.2⟩, hx.1.1, ?_⟩
    rw [← hx.2, ← hcf x hx.1.1, hx.1.2]
  have hGk_sub : ∀ k : Fin 16, (fibB k).filter (fun x => pg x = x) ⊆ fibB k ∩ fibR k := by
    intro k x hx
    simp only [Finset.mem_filter, fibB, fibR, Finset.mem_inter] at hx ⊢
    refine ⟨⟨hx.1.1, hx.1.2⟩, hx.1.1, ?_⟩
    rw [← hx.2, ← hcg x hx.1.1, hx.1.2]
  have hEk_sub : ∀ k : Fin 16, (fibA k).filter (fun x => pf x = pg x) ⊆ fibA k ∩ fibB k := by
    intro k x hx
    simp only [Finset.mem_filter, fibA, fibB, Finset.mem_inter] at hx ⊢
    refine ⟨⟨hx.1.1, hx.1.2⟩, hx.1.1, ?_⟩
    rw [hcg x hx.1.1, ← hx.2, ← hcf x hx.1.1, hx.1.2]
  have hF_le : F.card ≤ 77 := by
    rw [card_filter_eq_sum_fib colS, ← sum_AR_eq]
    exact Finset.sum_le_sum fun k _ => Finset.card_le_card (hFk_sub k)
  have hG_le : G.card ≤ 89 := by
    rw [card_filter_eq_sum_fib colT, ← sum_BR_eq]
    exact Finset.sum_le_sum fun k _ => Finset.card_le_card (hGk_sub k)
  have hE_le : E.card ≤ 85 := by
    rw [card_filter_eq_sum_fib colS, ← sum_AB_eq]
    exact Finset.sum_le_sum fun k _ => Finset.card_le_card (hEk_sub k)
  have hSum_le : F.card + G.card + E.card ≤ 244 := by
    rw [card_filter_eq_sum_fib colS, card_filter_eq_sum_fib colT, card_filter_eq_sum_fib colS]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← sum_min_eq]
    refine Finset.sum_le_sum fun k _ => ?_
    set Fk := (fibA k).filter fun x => pf x = x
    set Gk := (fibB k).filter fun x => pg x = x
    set Ek := (fibA k).filter fun x => pf x = pg x
    change Fk.card + Gk.card + Ek.card ≤ _
    apply le_min
    · -- Bound 1: Fk.card + Gk.card + Ek.card ≤ (fibR k).card + 2 * (fibA k ∩ fibB k ∩ fibR k).card
      have hFG_sub : Fk ∩ Gk ⊆ fibA k ∩ fibB k ∩ fibR k := by
        intro x hx
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
        have h1' := hFk_sub k h1
        have h2' := hGk_sub k h2
        simp only [Finset.mem_inter] at h1' h2' ⊢
        exact ⟨⟨h1'.1, h2'.1⟩, h1'.2⟩
      have hFG_in_Ek : Fk ∩ Gk ⊆ Ek := by
        intro x hx
        simp only [Fk, Gk, Ek, Finset.mem_inter, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1.1, hx.1.2.trans hx.2.2.symm⟩
      set S1 := Fk ∪ Gk
      set S2 := (Ek \ (Fk ∩ Gk)).image pf
      have hS1_sub : S1 ⊆ fibR k := by
        intro x hx
        rcases Finset.mem_union.mp hx with h | h
        · exact (Finset.mem_inter.mp (hFk_sub k h)).2
        · exact (Finset.mem_inter.mp (hGk_sub k h)).2
      have hS2_sub : S2 ⊆ fibR k := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hxA : x ∈ fibA k := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
        have hxD : x ∈ D := (Finset.mem_filter.mp hxA).1
        refine Finset.mem_filter.mpr ⟨hpf.mapsTo hxD, ?_⟩
        rw [← hcf x hxD]; exact (Finset.mem_filter.mp hxA).2
      have hdisj : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy2
        obtain ⟨hxE, hxnFG⟩ := Finset.mem_sdiff.mp hx
        have hxA : x ∈ fibA k := (Finset.mem_filter.mp hxE).1
        have hxD : x ∈ D := (Finset.mem_filter.mp hxA).1
        have hxEq : pf x = pg x := (Finset.mem_filter.mp hxE).2
        have hxB : x ∈ fibB k := (Finset.mem_inter.mp (hEk_sub k hxE)).2
        rcases Finset.mem_union.mp hy1 with hyF | hyG
        · have hyD : pf x ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hyF).1).1
          have hyFix : pf (pf x) = pf x := (Finset.mem_filter.mp hyF).2
          have hxe : pf x = x := hpf.injOn hyD hxD hyFix
          apply hxnFG
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxA, hxe⟩,
            Finset.mem_filter.mpr ⟨hxB, hxEq.symm.trans hxe⟩⟩
        · have hyD : pf x ∈ D := (Finset.mem_filter.mp (Finset.mem_filter.mp hyG).1).1
          have hyFix : pg (pf x) = pf x := (Finset.mem_filter.mp hyG).2
          have hxe : pf x = x := hpg.injOn hyD hxD (hyFix.trans hxEq)
          apply hxnFG
          exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hxA, hxe⟩,
            Finset.mem_filter.mpr ⟨hxB, hxEq.symm.trans hxe⟩⟩
      have hcard_u : S1.card + S2.card ≤ (fibR k).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
      have hS2_card : S2.card = (Ek \ (Fk ∩ Gk)).card :=
        Finset.card_image_of_injOn (hpf.injOn.mono fun x hx =>
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).1)
      have hS1_card : Fk.card + Gk.card = S1.card + (Fk ∩ Gk).card :=
        (Finset.card_union_add_card_inter Fk Gk).symm
      have hEk_card : (Ek \ (Fk ∩ Gk)).card + (Fk ∩ Gk).card = Ek.card :=
        Finset.card_sdiff_add_card_eq_card hFG_in_Ek
      have hFG_card : (Fk ∩ Gk).card ≤ (fibA k ∩ fibB k ∩ fibR k).card := Finset.card_le_card hFG_sub
      omega
    · -- Bound 2: trivial sum
      have h1 : Fk.card ≤ (fibA k ∩ fibR k).card := Finset.card_le_card (hFk_sub k)
      have h2 : Gk.card ≤ (fibB k ∩ fibR k).card := Finset.card_le_card (hGk_sub k)
      have h3 : Ek.card ≤ (fibA k ∩ fibB k).card := Finset.card_le_card (hEk_sub k)
      omega
  omega

-- 4. Part 2 & Part 3 explicit witnesses (as permutations of 0..170 composed with JR11Code.q)
def w2F : List (List ℕ) := [
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 13, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 23, 72, 98, 54, 135, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 60, 117, 88, 164, 90, 42, 92, 53, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 124, 87, 118, 109, 113, 94, 170, 123, 120, 125, 169, 127, 101, 139, 130, 131, 100, 133, 134, 93, 86, 128, 166, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 136, 156, 157, 152, 137, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 13, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 23, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 60, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 124, 87, 118, 109, 113, 94, 170, 123, 120, 125, 169, 127, 101, 139, 130, 131, 100, 133, 134, 93, 86, 128, 166, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 136, 156, 157, 152, 137, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 13, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 23, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 60, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 124, 87, 118, 109, 113, 94, 170, 123, 120, 125, 169, 127, 101, 139, 130, 131, 100, 133, 134, 93, 86, 128, 166, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 136, 156, 157, 152, 137, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 23, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 60, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 101, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 124, 87, 118, 109, 113, 94, 170, 123, 120, 125, 169, 127, 136, 139, 130, 131, 100, 133, 134, 93, 86, 128, 166, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 137, 156, 157, 152, 13, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 23, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 60, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 136, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 124, 87, 118, 109, 113, 94, 170, 123, 120, 125, 169, 127, 137, 139, 130, 131, 100, 133, 134, 93, 86, 128, 166, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 13, 156, 157, 152, 101, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 23, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 60, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 136, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 124, 87, 118, 109, 113, 94, 170, 123, 120, 125, 166, 127, 137, 139, 130, 131, 100, 133, 134, 93, 86, 128, 169, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 13, 156, 157, 152, 101, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 23, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 60, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 136, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 139, 87, 118, 109, 113, 94, 170, 123, 120, 125, 166, 127, 137, 124, 130, 131, 100, 133, 134, 93, 86, 128, 169, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 13, 156, 157, 152, 101, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122],
  [0, 77, 2, 3, 4, 11, 34, 58, 8, 9, 57, 5, 45, 155, 14, 63, 55, 17, 18, 19, 20, 23, 56, 21, 35, 25, 38, 27, 76, 29, 30, 81, 32, 33, 6, 24, 99, 68, 26, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 64, 50, 51, 52, 75, 74, 16, 22, 10, 7, 59, 71, 61, 70, 15, 49, 65, 66, 67, 37, 69, 62, 60, 72, 98, 54, 53, 28, 1, 78, 79, 96, 31, 82, 83, 115, 147, 136, 117, 88, 164, 90, 42, 92, 135, 121, 95, 80, 97, 73, 36, 132, 159, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 116, 114, 84, 113, 87, 118, 109, 124, 94, 170, 123, 120, 125, 166, 127, 137, 139, 130, 131, 100, 133, 134, 93, 86, 128, 169, 129, 140, 141, 142, 143, 144, 148, 153, 85, 145, 149, 150, 151, 158, 146, 154, 13, 156, 157, 152, 101, 160, 161, 165, 163, 89, 162, 126, 167, 107, 138, 122]
]
def w2G : List (List ℕ) := [
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 9, 65, 63, 55, 2, 20, 19, 18, 13, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 23, 72, 73, 74, 135, 28, 77, 106, 142, 96, 81, 82, 50, 84, 85, 60, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 44, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 124, 87, 118, 109, 120, 94, 170, 123, 130, 125, 169, 126, 101, 139, 116, 162, 132, 133, 134, 141, 86, 128, 138, 151, 127, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 136, 156, 157, 152, 137, 160, 161, 165, 140, 164, 131, 166, 167, 107, 163, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 9, 65, 63, 55, 2, 20, 19, 18, 13, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 23, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 60, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 44, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 124, 87, 118, 109, 120, 94, 170, 123, 130, 125, 169, 126, 101, 139, 116, 162, 132, 133, 134, 135, 86, 128, 138, 151, 127, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 136, 156, 157, 152, 137, 160, 161, 165, 140, 164, 131, 166, 167, 107, 163, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 9, 65, 63, 55, 2, 20, 19, 18, 13, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 23, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 60, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 44, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 124, 87, 118, 109, 120, 94, 170, 123, 130, 125, 169, 126, 101, 139, 116, 162, 132, 133, 134, 135, 86, 128, 138, 151, 127, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 136, 156, 157, 152, 137, 160, 161, 131, 140, 164, 165, 166, 167, 107, 163, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 13, 65, 63, 55, 2, 20, 19, 18, 23, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 60, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 101, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 9, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 124, 87, 118, 109, 120, 94, 170, 123, 130, 125, 169, 126, 136, 139, 116, 162, 132, 133, 134, 135, 86, 128, 138, 151, 127, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 137, 156, 157, 152, 44, 160, 161, 131, 140, 164, 165, 166, 167, 107, 163, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 13, 65, 63, 55, 2, 20, 19, 18, 23, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 60, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 136, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 101, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 124, 87, 118, 109, 120, 94, 170, 123, 130, 125, 169, 126, 137, 139, 116, 162, 132, 133, 134, 135, 86, 128, 138, 151, 127, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 9, 156, 157, 152, 44, 160, 161, 131, 140, 164, 165, 166, 167, 107, 163, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 13, 65, 63, 55, 2, 20, 19, 18, 23, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 60, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 136, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 101, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 124, 87, 118, 109, 120, 94, 170, 123, 130, 125, 127, 126, 137, 139, 116, 162, 132, 133, 134, 135, 86, 128, 138, 151, 163, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 9, 156, 157, 152, 44, 160, 161, 131, 140, 164, 165, 166, 167, 107, 169, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 13, 65, 63, 55, 2, 20, 19, 18, 23, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 60, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 136, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 101, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 139, 87, 118, 109, 120, 94, 170, 123, 124, 125, 127, 126, 137, 130, 116, 162, 132, 133, 134, 135, 86, 128, 138, 151, 163, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 9, 156, 157, 152, 44, 160, 161, 131, 140, 164, 165, 166, 167, 107, 169, 122],
  [0, 1, 17, 40, 112, 5, 34, 58, 8, 155, 10, 11, 12, 13, 65, 63, 55, 2, 20, 19, 18, 23, 22, 21, 24, 51, 38, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 68, 26, 39, 3, 33, 42, 29, 159, 45, 46, 47, 48, 49, 75, 25, 52, 53, 54, 16, 56, 57, 7, 59, 71, 67, 70, 15, 64, 14, 66, 61, 37, 69, 62, 60, 72, 73, 74, 50, 28, 77, 106, 142, 96, 81, 82, 141, 84, 85, 136, 117, 88, 89, 110, 91, 92, 93, 121, 32, 80, 97, 98, 99, 100, 101, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 113, 114, 115, 130, 87, 118, 109, 120, 94, 170, 123, 124, 125, 127, 126, 137, 151, 116, 162, 132, 133, 134, 135, 86, 128, 138, 139, 163, 83, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 9, 156, 157, 152, 44, 160, 161, 131, 140, 164, 165, 166, 167, 107, 169, 122]
]
def fp3L : List ℕ := [0, 81, 2, 3, 4, 99, 34, 58, 8, 9, 21, 38, 45, 71, 14, 63, 55, 17, 18, 19, 20, 10, 68, 86, 35, 25, 94, 27, 76, 29, 30, 98, 32, 33, 6, 24, 164, 75, 11, 39, 40, 41, 91, 43, 44, 12, 46, 47, 48, 124, 50, 51, 52, 56, 74, 16, 53, 101, 7, 59, 128, 61, 70, 15, 116, 65, 66, 67, 22, 69, 62, 13, 72, 115, 54, 37, 28, 126, 78, 79, 96, 1, 82, 83, 147, 166, 23, 117, 88, 165, 90, 42, 92, 135, 26, 95, 80, 97, 31, 5, 132, 57, 102, 103, 104, 105, 106, 168, 108, 119, 110, 111, 112, 129, 114, 73, 64, 87, 118, 109, 139, 162, 170, 123, 49, 125, 77, 127, 60, 113, 130, 131, 100, 133, 134, 93, 155, 159, 169, 120, 140, 141, 142, 143, 144, 148, 153, 84, 145, 149, 150, 151, 158, 146, 154, 136, 156, 157, 152, 137, 160, 161, 121, 163, 36, 89, 85, 167, 107, 138, 122]
def gp3L : List ℕ := [0, 1, 17, 40, 112, 5, 34, 58, 8, 21, 9, 131, 12, 44, 65, 63, 55, 2, 20, 19, 18, 10, 141, 86, 24, 51, 94, 27, 76, 43, 30, 31, 95, 41, 6, 35, 36, 75, 11, 39, 3, 33, 42, 29, 71, 45, 46, 47, 48, 49, 83, 25, 52, 53, 54, 16, 56, 57, 7, 59, 128, 67, 70, 15, 130, 14, 66, 61, 22, 69, 62, 13, 72, 73, 74, 37, 28, 163, 106, 142, 96, 81, 82, 50, 84, 85, 23, 117, 88, 89, 110, 91, 92, 93, 26, 32, 80, 97, 98, 99, 100, 101, 102, 103, 104, 105, 78, 168, 108, 119, 90, 111, 4, 151, 114, 115, 64, 87, 118, 109, 120, 162, 170, 123, 124, 125, 77, 140, 60, 113, 116, 38, 132, 133, 134, 135, 155, 159, 138, 139, 127, 68, 79, 143, 144, 145, 146, 147, 148, 149, 150, 129, 158, 153, 154, 136, 156, 157, 152, 137, 160, 161, 121, 126, 164, 165, 166, 167, 107, 169, 122]
def u3L : List ℕ := [0, 81, 17, 40, 112, 99, 6, 7, 8, 10, 9, 131, 45, 44, 65, 15, 16, 2, 20, 19, 18, 21, 141, 23, 35, 51, 26, 27, 28, 43, 30, 98, 95, 41, 34, 24, 164, 37, 38, 39, 3, 33, 91, 29, 13, 12, 46, 47, 48, 124, 83, 25, 52, 56, 74, 55, 53, 101, 58, 59, 60, 67, 62, 63, 130, 14, 66, 61, 68, 69, 70, 71, 72, 115, 54, 75, 76, 163, 106, 142, 80, 1, 82, 50, 147, 166, 86, 87, 88, 165, 110, 42, 92, 135, 94, 32, 96, 97, 31, 5, 132, 57, 102, 103, 104, 105, 78, 107, 108, 109, 90, 111, 4, 151, 114, 73, 116, 117, 118, 119, 139, 121, 122, 123, 49, 125, 126, 140, 128, 129, 64, 11, 100, 133, 134, 93, 136, 137, 169, 120, 127, 22, 79, 143, 144, 148, 153, 84, 145, 149, 150, 113, 152, 146, 154, 155, 156, 157, 158, 159, 160, 161, 162, 77, 36, 89, 85, 167, 168, 138, 170]

def bitmaskL : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< x) ||| bitmaskL xs

lemma mem_of_testBit_bitmaskL : ∀ (l : List ℕ) (y : ℕ), (bitmaskL l).testBit y = true → y ∈ l
  | [], y, h => by simp [bitmaskL] at h
  | x :: xs, y, h => by
      simp only [bitmaskL, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hx | hxs
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow] at hx
        have hxy : x = y := of_decide_eq_true hx
        subst hxy; exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_of_testBit_bitmaskL xs y hxs)

def isPerm171 (l : List ℕ) : Bool :=
  l.length == 171 && bitmaskL l == (1 <<< 171) - 1

def cb2 : List (List ℕ) := [[2, 1, 2, 3, 4, 8, 14, 4, 0, 5, 5, 10, 9, 5, 10, 4], [9, 0, 12, 8, 14, 7, 13, 5, 14, 3, 10, 11, 0, 13, 4, 1], [2, 9, 12, 12, 8, 13, 8, 10, 1, 11, 4, 15, 5, 11, 10, 12], [0, 2, 13, 1, 13, 13, 11, 11, 15, 7, 6, 7, 5, 11, 12, 6], [0, 8, 14, 9, 15, 3, 14, 7, 8, 1, 9, 15, 2, 3, 9, 9], [6, 3, 12, 15, 1, 1, 7, 12, 7, 8, 1, 6, 6, 15, 8, 0], [4, 10, 3, 10, 9, 5, 13, 6, 5, 2, 11, 12, 3, 6, 3, 4], [6, 0, 8, 3, 2, 14, 12, 4, 2, 10, 12, 6, 0, 13, 1, 3], [7, 2, 0, 10, 11, 6, 2, 13, 5, 5, 1, 0, 1, 13, 11, 10], [13, 11, 11, 3, 9, 0, 4, 0, 6, 9, 3, 7, 14, 13, 4, 7], [6, 6, 8, 3, 10, 10, 3, 6, 14, 3, 14]]
def getCb2 (x : ℕ) : ℕ := (cb2.getD (x / 16) []).getD (x % 16) 0

private lemma getCb2_eq : (List.range 171).all (fun x => getCb2 x == cbL.getD x 0) = true := by
  decide +kernel

def checkLists (fl gl : List ℕ) (d mf mg : ℕ) : Bool :=
  isPerm171 fl && isPerm171 gl &&
  ((fl.zip gl).zip (caSL.zip caTL)).all (fun p =>
    getCb2 p.1.1 == p.2.1 && getCb2 p.1.2 == p.2.2) &&
  ((fl.zip gl).countP fun p => p.1 != p.2) == d &&
  (fl.zipIdx.countP fun p => p.1 != p.2) == mf &&
  (gl.zipIdx.countP fun p => p.1 != p.2) == mg

def checkWitness (fl gl : List ℕ) (d mf mg : ℕ) : Bool :=
  checkLists fl gl d mf mg

def checkSwapsW (fl gl ul : List ℕ) : Bool :=
  (List.range 171).all fun x =>
    let ux := ul.getD x 0
    ux < 171 && ul.getD ux 0 == x && gl.getD x 0 == fl.getD ux 0

private lemma w2_all_ok :
    (List.range 8).all (fun k =>
      checkWitness (w2F.getD k []) (w2G.getD k []) (86 + k) 94 (175 - (86 + k))) = true := by
  decide +kernel

private lemma w3_ok :
    (checkWitness fp3L gp3L 86 94 89 && checkSwapsW fp3L gp3L u3L) = true := by
  decide +kernel

lemma bij_of_isPerm171 {l : List ℕ} (hl : isPerm171 l = true) :
    Set.BijOn (fun x => l.getD x 0) (↑D : Set ℕ) (↑D : Set ℕ) := by
  unfold isPerm171 at hl
  simp only [Bool.and_eq_true, beq_iff_eq] at hl
  obtain ⟨hlen, hbm⟩ := hl
  have hsub : D ⊆ D.image (fun x => l.getD x 0) := by
    intro y hy
    have hy171 : y < 171 := Finset.mem_range.mp hy
    have htb : (bitmaskL l).testBit y = true := by
      rw [hbm, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hy171
    have hyl : y ∈ l := mem_of_testBit_bitmaskL l y htb
    obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hyl
    refine Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by omega), ?_⟩
    exact List.getD_eq_getElem _ _ hx
  have hcard_eq : (D.image (fun x => l.getD x 0)).card = D.card :=
    le_antisymm Finset.card_image_le (Finset.card_le_card hsub)
  have himg : D.image (fun x => l.getD x 0) = D :=
    (Finset.eq_of_subset_of_card_le hsub hcard_eq.le).symm
  have hinj : Set.InjOn (fun x => l.getD x 0) (↑D : Set ℕ) :=
    Finset.injOn_of_card_image_eq hcard_eq
  refine ⟨?_, hinj, ?_⟩
  · intro x hx
    rw [← himg]; exact Finset.mem_image_of_mem _ hx
  · intro y hy
    have hy' : y ∈ D.image (fun x => l.getD x 0) := by rw [himg]; exact hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
    exact ⟨x, hx, hxy⟩

lemma countP_range_eq_card_filter (p : ℕ → Bool) :
    (List.range 171).countP p = (D.filter fun x => p x = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((List.range 171).filter p).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  apply congrArg Finset.card; ext x; simp only [D, JR11Code.D, Finset.mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_range, Bool.and_eq_true]

lemma witness_to_fg {fl gl : List ℕ} {d mf mg : ℕ} (hc : checkWitness fl gl d mf mg = true) :
    let f := fun x => JR11Code.q (fl.getD x 0)
    let g := fun x => JR11Code.q (gl.getD x 0)
    OHOne.Bij f ∧ OHOne.Bij g ∧ OHOne.RightRows f ∧ RightRowsT g ∧
    (D.filter fun i => f i ≠ g i).card = d ∧
    (D.filter fun i => (PhaseRows.rowset.filter fun q => q < f i).card ≠ i).card = mf ∧
    (D.filter fun i => (PhaseRows.rowset.filter fun q => q < g i).card ≠ i).card = mg := by
  unfold checkWitness checkLists at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hpf, hpg⟩, hcolRaw⟩, hdRaw⟩, hmfRaw⟩, hmgRaw⟩ := hc
  have hbf := bij_of_isPerm171 hpf
  have hbg := bij_of_isPerm171 hpg
  have hfl_len : fl.length = 171 := by
    unfold isPerm171 at hpf; simp only [Bool.and_eq_true, beq_iff_eq] at hpf; exact hpf.1
  have hgl_len : gl.length = 171 := by
    unfold isPerm171 at hpg; simp only [Bool.and_eq_true, beq_iff_eq] at hpg; exact hpg.1
  have hcaS_len := lens_171.1
  have hcaT_len := lens_171.2.1
  have hcol : ∀ x < 171, cbL.getD (fl.getD x 0) 0 = caSL.getD x 0 ∧ cbL.getD (gl.getD x 0) 0 = caTL.getD x 0 := by
    intro x hx
    have hzip_len : ((fl.zip gl).zip (caSL.zip caTL)).length = 171 := by simp [hfl_len, hgl_len, hcaS_len, hcaT_len]
    have hmem : ((fl.getD x 0, gl.getD x 0), (caSL.getD x 0, caTL.getD x 0)) ∈ (fl.zip gl).zip (caSL.zip caTL) := by
      have hidx : x < ((fl.zip gl).zip (caSL.zip caTL)).length := by omega
      have heq : ((fl.zip gl).zip (caSL.zip caTL))[x]'hidx = ((fl.getD x 0, gl.getD x 0), (caSL.getD x 0, caTL.getD x 0)) := by
        simp only [List.getElem_zip, List.getD_eq_getElem _ _ (by omega : x < fl.length),
          List.getD_eq_getElem _ _ (by omega : x < gl.length),
          List.getD_eq_getElem _ _ (by omega : x < caSL.length),
          List.getD_eq_getElem _ _ (by omega : x < caTL.length)]
      rw [← heq]; exact List.getElem_mem hidx
    have h1 := hcolRaw _ hmem
    have hfx : fl.getD x 0 < 171 := Finset.mem_range.mp (hbf.mapsTo (Finset.mem_range.mpr hx))
    have hgx : gl.getD x 0 < 171 := Finset.mem_range.mp (hbg.mapsTo (Finset.mem_range.mpr hx))
    have hcb1 : getCb2 (fl.getD x 0) = cbL.getD (fl.getD x 0) 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp getCb2_eq (fl.getD x 0) (List.mem_range.mpr hfx))
    have hcb2 : getCb2 (gl.getD x 0) = cbL.getD (gl.getD x 0) 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp getCb2_eq (gl.getD x 0) (List.mem_range.mpr hgx))
    rw [hcb1, hcb2] at h1
    exact h1
  have hd : ((List.range 171).countP fun x => fl.getD x 0 != gl.getD x 0) = d := by
    rw [← hdRaw]
    have hmap : fl.zip gl = (List.range 171).map fun x => (fl.getD x 0, gl.getD x 0) := by
      apply List.ext_getElem; · simp [hfl_len, hgl_len]
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi2
        rw [List.getElem_zip, List.getElem_map, List.getElem_range,
            List.getD_eq_getElem _ _ (by omega : i < fl.length),
            List.getD_eq_getElem _ _ (by omega : i < gl.length)]
    rw [hmap, List.countP_map]; rfl
  have hmf : ((List.range 171).countP fun x => fl.getD x 0 != x) = mf := by
    rw [← hmfRaw]
    have hmap : fl.zipIdx = (List.range 171).map fun x => (fl.getD x 0, x) := by
      apply List.ext_getElem; · simp [hfl_len]
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi2
        rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range,
            List.getD_eq_getElem _ _ (by omega : i < fl.length), zero_add]
    rw [hmap, List.countP_map]; rfl
  have hmg : ((List.range 171).countP fun x => gl.getD x 0 != x) = mg := by
    rw [← hmgRaw]
    have hmap : gl.zipIdx = (List.range 171).map fun x => (gl.getD x 0, x) := by
      apply List.ext_getElem; · simp [hgl_len]
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi2
        rw [List.getElem_zipIdx, List.getElem_map, List.getElem_range,
            List.getD_eq_getElem _ _ (by omega : i < gl.length), zero_add]
    rw [hmap, List.countP_map]; rfl
  have hbq : Set.BijOn JR11Code.q (↑D : Set ℕ) (↑PhaseRows.rowset : Set ℕ) := by
    refine ⟨fun x hx => (JR11Code.points x hx).2, JR11Code.distinct, ?_⟩
    intro p hp
    rw [← JR11Code.imageQ] at hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨x, hx, rfl⟩
  have hBijF : OHOne.Bij (fun x => JR11Code.q (fl.getD x 0)) := hbq.comp hbf
  have hBijG : OHOne.Bij (fun x => JR11Code.q (gl.getD x 0)) := hbq.comp hbg
  have hRF : OHOne.RightRows (fun x => JR11Code.q (fl.getD x 0)) := by
    rw [OHOne.equiv hBijF]
    intro x hx
    rw [ca_eq_colS hx, cb_q_eq_colR (hbf.mapsTo hx)]
    have hc1 := (hcol x (Finset.mem_range.mp hx)).1
    exact Fin.ext (by unfold colS colR; dsimp only; rw [hc1])
  have hRG : RightRowsT (fun x => JR11Code.q (gl.getD x 0)) := by
    rw [equivT hBijG]
    intro x hx
    rw [caT_eq_colT hx, cb_q_eq_colR (hbg.mapsTo hx)]
    have hc2 := (hcol x (Finset.mem_range.mp hx)).2
    exact Fin.ext (by unfold colT colR; dsimp only; rw [hc2])
  refine ⟨hBijF, hBijG, hRF, hRG, ?_, ?_, ?_⟩
  · rw [← hd, countP_range_eq_card_filter]
    apply congrArg Finset.card; ext x
    simp only [Finset.mem_filter, bne_iff_ne, ne_eq]
    refine and_congr_right fun hx => ?_
    have hfx : fl.getD x 0 ∈ D := hbf.mapsTo hx
    have hgx : gl.getD x 0 ∈ D := hbg.mapsTo hx
    exact ⟨fun hne heq => hne (congrArg JR11Code.q heq),
           fun hne heq => hne (JR11Code.distinct hfx hgx heq)⟩
  · rw [← hmf, countP_range_eq_card_filter]
    apply congrArg Finset.card; ext x
    simp only [Finset.mem_filter, bne_iff_ne, ne_eq]
    refine and_congr_right fun hx => ?_
    rw [rank_q (hbf.mapsTo hx)]
  · rw [← hmg, countP_range_eq_card_filter]
    apply congrArg Finset.card; ext x
    simp only [Finset.mem_filter, bne_iff_ne, ne_eq]
    refine and_congr_right fun hx => ?_
    rw [rank_q (hbg.mapsTo hx)]

-- Pull back any Bij f : D → rowset to a permutation pf : D → D via JR11Code.q
lemma pullback_bij {f : ℕ → ℕ} (hf : OHOne.Bij f) :
    ∃ pf : ℕ → ℕ, Set.BijOn pf (↑D : Set ℕ) (↑D : Set ℕ) ∧ ∀ x ∈ D, f x = JR11Code.q (pf x) := by
  classical
  have hex : ∀ x ∈ D, ∃ y ∈ D, JR11Code.q y = f x := fun x hx => by
    have hmem : f x ∈ D.image JR11Code.q := by rw [JR11Code.imageQ]; exact hf.mapsTo hx
    obtain ⟨y, hy, hyf⟩ := Finset.mem_image.mp hmem
    exact ⟨y, hy, hyf⟩
  let pf : ℕ → ℕ := fun x => if hx : x ∈ D then Classical.choose (hex x hx) else 0
  have hpf_mem : ∀ x ∈ D, pf x ∈ D := fun x hx => by
    simp only [pf, dif_pos hx]; exact (Classical.choose_spec (hex x hx)).1
  have hpf_eq : ∀ x ∈ D, f x = JR11Code.q (pf x) := fun x hx => by
    simp only [pf, dif_pos hx]; exact (Classical.choose_spec (hex x hx)).2.symm
  have hpf_inj : Set.InjOn pf (↑D : Set ℕ) := fun x hx y hy heq =>
    hf.injOn hx hy (by rw [hpf_eq x hx, hpf_eq y hy, heq])
  have hpf_surj : Set.SurjOn pf (↑D : Set ℕ) (↑D : Set ℕ) := fun y hy => by
    have hqy : JR11Code.q y ∈ PhaseRows.rowset := (JR11Code.points y hy).2
    obtain ⟨x, hx, hfx⟩ := hf.surjOn hqy
    refine ⟨x, hx, ?_⟩
    exact JR11Code.distinct (hpf_mem x hx) hy (by rw [← hpf_eq x hx, hfx])
  exact ⟨pf, ⟨hpf_mem, hpf_inj, hpf_surj⟩, hpf_eq⟩

def pairP (f g : ℕ → ℕ) : Prop := OHOne.Bij f ∧ OHOne.Bij g ∧ OHOne.RightRows f ∧ RightRowsT g
def distP (f g : ℕ → ℕ) : ℕ := (D.filter fun i => f i ≠ g i).card
def movP (f : ℕ → ℕ) : ℕ := (D.filter fun i => (PhaseRows.rowset.filter fun q => q < f i).card ≠ i).card
def swapsP (f g : ℕ → ℕ) : Prop := ∃ u : ℕ → ℕ, ∀ i ∈ D, u i ∈ D ∧ u (u i) = i ∧ g i = f (u i)

lemma exists_pair_of_check {fl gl : List ℕ} {d mf mg : ℕ} (hc : checkWitness fl gl d mf mg = true) :
    ∃ f g, pairP f g ∧ distP f g = d ∧ movP f = mf ∧ movP g = mg := by
  obtain ⟨hbf, hbg, hrf, hrg, hdist, hmf, hmg⟩ := witness_to_fg hc
  exact ⟨_, _, ⟨hbf, hbg, hrf, hrg⟩, hdist, hmf, hmg⟩

lemma exists_swap_of_check {fl gl ul : List ℕ} {d mf mg : ℕ}
    (hc : checkWitness fl gl d mf mg = true) (hs : checkSwapsW fl gl ul = true) :
    ∃ f g, pairP f g ∧ distP f g = d ∧ swapsP f g ∧ movP f + movP g = mf + mg := by
  obtain ⟨hbf, hbg, hrf, hrg, hdist, hmf, hmg⟩ := witness_to_fg hc
  refine ⟨_, _, ⟨hbf, hbg, hrf, hrg⟩, hdist, ?_, ?_⟩
  · refine ⟨fun x => ul.getD x 0, fun i hi => ?_⟩
    have h := List.all_eq_true.mp hs i (List.mem_range.mpr (Finset.mem_range.mp hi))
    have h12 := (Bool.and_eq_true _ _).mp h
    have h1 := (Bool.and_eq_true _ _).mp h12.1
    exact ⟨Finset.mem_range.mpr (of_decide_eq_true h1.1), beq_iff_eq.mp h1.2,
      congrArg JR11Code.q (beq_iff_eq.mp h12.2)⟩
  · show movP _ + movP _ = mf + mg
    rw [movP, movP, hmf, hmg]

lemma w2_at (k : ℕ) (hk : k < 8) :
    checkWitness (w2F.getD k []) (w2G.getD k []) (86 + k) 94 (175 - (86 + k)) = true :=
  List.all_eq_true.mp w2_all_ok k (List.mem_range.mpr hk)

lemma core1 : ∀ f g, pairP f g → 86 ≤ distP f g ∧ 94 ≤ movP f ∧ 82 ≤ movP g ∧
    269 ≤ distP f g + movP f + movP g := by
  intro f g ⟨hbf, hbg, hrf, hrg⟩
  obtain ⟨pf, hpf, hfeq⟩ := pullback_bij hbf
  obtain ⟨pg, hpg, hgeq⟩ := pullback_bij hbg
  have hcf : ∀ x ∈ D, colS x = colR (pf x) := fun x hx => by
    have h1 := (OHOne.equiv hbf).mp hrf x hx
    rw [ca_eq_colS hx, hfeq x hx, cb_q_eq_colR (hpf.mapsTo hx)] at h1
    exact h1
  have hcg : ∀ x ∈ D, colT x = colR (pg x) := fun x hx => by
    have h1 := (equivT hbg).mp hrg x hx
    rw [caT_eq_colT hx, hgeq x hx, cb_q_eq_colR (hpg.mapsTo hx)] at h1
    exact h1
  have hdist : distP f g = (D.filter fun x => pf x ≠ pg x).card := by
    unfold distP; apply congrArg Finset.card; ext x; simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    rw [hfeq x hx, hgeq x hx]
    exact ⟨fun hne heq => hne (congrArg JR11Code.q heq),
           fun hne heq => hne (JR11Code.distinct (hpf.mapsTo hx) (hpg.mapsTo hx) heq)⟩
  have hmovf : movP f = (D.filter fun x => pf x ≠ x).card := by
    unfold movP; apply congrArg Finset.card; ext x; simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    rw [hfeq x hx, rank_q (hpf.mapsTo hx)]
  have hmovg : movP g = (D.filter fun x => pg x ≠ x).card := by
    unfold movP; apply congrArg Finset.card; ext x; simp only [Finset.mem_filter]
    refine and_congr_right fun hx => ?_
    rw [hgeq x hx, rank_q (hpg.mapsTo hx)]
  rw [hdist, hmovf, hmovg]
  exact lower_bounds_perm hpf hpg hcf hcg

lemma core2 : ∀ d : ℕ, 86 ≤ d → d ≤ 93 →
    ∃ f g, pairP f g ∧ distP f g = d ∧ movP f = 94 ∧ movP g + d = 175 := by
  intro d hd1 hd2
  have hk : d - 86 < 8 := by omega
  obtain ⟨f, g, hp, hd, hmf, hmg⟩ := exists_pair_of_check (w2_at (d - 86) hk)
  exact ⟨f, g, hp, by omega, hmf, by omega⟩

lemma core3 : ∃ f g, pairP f g ∧ distP f g = 86 ∧ swapsP f g ∧ movP f + movP g = 183 := by
  have hw := (Bool.and_eq_true _ _).mp w3_ok
  exact exists_swap_of_check hw.1 hw.2

theorem core :
    let pair := fun f g : ℕ → ℕ => OHOne.Bij f ∧ OHOne.Bij g ∧ OHOne.RightRows f ∧ RightRowsT g
    let dist := fun f g : ℕ → ℕ => (D.filter fun i => f i ≠ g i).card
    let mov := fun f : ℕ → ℕ => (D.filter fun i => (PhaseRows.rowset.filter fun q => q < f i).card ≠ i).card
    let swaps := fun f g : ℕ → ℕ => ∃ u : ℕ → ℕ, ∀ i ∈ D, u i ∈ D ∧ u (u i) = i ∧ g i = f (u i)
    (∀ f g, pair f g → 86 ≤ dist f g ∧ 94 ≤ mov f ∧ 82 ≤ mov g ∧
      269 ≤ dist f g + mov f + mov g) ∧
    (∀ d : ℕ, 86 ≤ d → d ≤ 93 → ∃ f g, pair f g ∧ dist f g = d ∧ mov f = 94 ∧ mov g + d = 175) ∧
    (∃ f g, pair f g ∧ dist f g = 86 ∧ swaps f g ∧ mov f + mov g = 183) :=
  ⟨core1, core2, core3⟩

lemma T_sub : T ⊆ I := by decide

end OL03Proof

theorem Conjectures.TriangleLogSaving.Ol03 : (open scoped Classical in
letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
let D := Finset.range 171
let I := Finset.range 175
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let tape : ℕ := 54746599855679912651685733722632347140997728338096719167556336130017400502713738083430194004153302011736869809812167123308899679099156269244821314666230228390551431421841225306793323903662497776984016751803423100555890997335082998491634892505063619706175210282831115530262657260705985009593820381796018164826189080098071626425489520872934157787841503564563923208638359270366780245143259556960083176045911592715155061550648598325559588608668434627839261128003343434098670435082476151360102981651971295550092193129713765507707285132690332604500169730867043813036712781266731231404832691405334023362013404529550884039496944925306195249404766792102028923909356571525648162102403917010718452789102240316090116828551875455184701730811277267523596034390510909931419477343593129695346623901329780818568726130391755063762203810575324981445854121821963960029579939834525249631021696310559340493895359014561925576420510854678229314939101711213100662489352685126733419498172372718611829603586878256994689660078461862826517368399174798798732032780987338324689801187552993684467595480476681310969073392220019030861329202627852679900909828290776719866443252922858237862423601746867899152126905434432988593975623349134618998591530431696930429533542102224375595287123062943554604203104455125998087185181278268104243779950552824459338944633791678968988667379744200092952040485586381328928027145540840531600177662486649117311334148790841354592187263811987294401046034679068738151703211304737767438438494964666213434294590423651959972889251570713864715219161058130438828066668303268788825558358683028360800570844712305921538484822704402527138027090421814842030489388477717132521464902159689190306192441587002062898508028035952212067185316969412418592086090751572318967976647147591670589926441258887821322217754325257184988159100295740887148841821145939396622261207898231176384162351330606772619496253830947392958058049128982352424698846081397268525193871869287255602539554091750580491802272923370730280565422645471496197656728367368941663471370150223146547593031423076748759746890141947501279865988407300275477934017884302230864398005159073456203993146288244910522367414057238203323999844451770546712571843963536192765651955176866368887046157167679556040302005137607146596639656513947577112269653648573066443003824251791226498692775491202071150326892357971015073909150961746486307065926421650654605197695914244236187739731973962227282015360030105209750207647123792940396852468084381191170
let r := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let bij := fun f : ℕ → ℕ => Set.BijOn f (↑D : Set ℕ) (↑Q : Set ℕ)
let hit := fun (f : ℕ → ℕ) i V => cut V = (r i).image f ∨ cut V = Q \ ((r i).image f)
let firstCols := Finset.range 166
let miss := fun f => I.filter fun i => ¬ ∃ V ∈ firstCols.powerset, hit f i V
let S : Finset ℕ := {30,37,47,103,121,173}
let T : Finset ℕ := {21,22,44,96,102,122}
let pair := fun f g => bij f ∧ bij g ∧ miss f = S ∧ miss g = T
let dist := fun f g : ℕ → ℕ => (D.filter fun i => f i ≠ g i).card
let mov := fun f : ℕ → ℕ => (D.filter fun i => (Q.filter fun q => q < f i).card ≠ i).card
let swaps := fun f g : ℕ → ℕ => ∃ u : ℕ → ℕ, ∀ i ∈ D, u i ∈ D ∧ u (u i) = i ∧ g i = f (u i)
(∀ f g, pair f g → 86 ≤ dist f g ∧ 94 ≤ mov f ∧ 82 ≤ mov g ∧
  269 ≤ dist f g + mov f + mov g) ∧
(∀ d : ℕ, 86 ≤ d → d ≤ 93 → ∃ f g, pair f g ∧ dist f g = d ∧ mov f = 94 ∧ mov g + d = 175) ∧
(∃ f g, pair f g ∧ dist f g = 86 ∧ swaps f g ∧ mov f + mov g = 183)) := by
  intro D I rows nonres bit Q cut tape r bij hit firstCols miss S T pair dist mov swaps
  classical
  have dn : (fun i j : ℕ => Classical.propDecidable (i = j)) = instDecidableEqNat := Subsingleton.elim _ _
  have eqQ : Q = PhaseRows.rowset := by
    ext y; simp only [Q, rows, PhaseRows.rowset, Finset.mem_filter] <;> rfl
  have eqr : r = OHOne.row := by
    funext i; ext x; simp only [r, OHOne.row, Finset.mem_filter] <;> rfl
  have eqb : bit = PhaseRows.bit := by
    funext p j
    by_cases h : ∃ x : ℕ, x < p ∧ (x*x) % p = (Nat.nth Nat.Prime j) % p
    · simp only [bit, nonres, PhaseRows.bit, h, not_true_eq_false, ite_false, ite_true]
    · simp only [bit, nonres, PhaseRows.bit, h, not_false_eq_true, ite_false, ite_true]
  have eqc : cut = JR11Code.cut := by
    funext V; ext p; simp only [cut, JR11Code.cut, Finset.mem_filter, eqQ, eqb] <;> rfl
  have eqhit : hit = (fun f i V =>
      JR11Code.cut V = (OHOne.row i).image f ∨
        JR11Code.cut V = PhaseRows.rowset \ (OHOne.row i).image f) := by
    unfold hit; rw [eqQ, eqc, eqr, dn]
  have eqBij : bij = OHOne.Bij := by unfold bij; rw [eqQ] <;> rfl
  have eqMissS (f : ℕ → ℕ) : miss f = S ↔ OHOne.RightRows f := by
    have hh (i : ℕ) : i ∈ miss f ↔ i ∈ OHOne.I ∧ ¬ OHOne.Realized ((OHOne.row i).image f) := by
      simp only [miss, Finset.mem_filter, eqhit, OHOne.Realized] <;> rfl
    have hSL : S = OHOne.lost := by ext x; simp [S, OHOne.lost]
    constructor
    · intro hm i hi
      have h := hh i; rw [hm, hSL, and_iff_right hi] at h
      exact ⟨fun h1 h2 => h.mp h2 h1, fun h1 => Classical.byContradiction fun h2 => h1 (h.mpr h2)⟩
    · intro hr
      rw [hSL]; ext i; rw [hh]
      by_cases hi : i ∈ OHOne.I
      · rw [and_iff_right hi, hr i hi, not_not]
      · exact iff_of_false (fun h => hi h.1) (fun h => hi (OHOne.lostSub h))
  have eqMissT (g : ℕ → ℕ) : miss g = T ↔ OL03Proof.RightRowsT g := by
    have hh (i : ℕ) : i ∈ miss g ↔ i ∈ OL03Proof.I ∧ ¬ OHOne.Realized ((OHOne.row i).image g) := by
      simp only [miss, Finset.mem_filter, eqhit, OHOne.Realized] <;> rfl
    have hTT : T = OL03Proof.T := by ext x; simp [T, OL03Proof.T]
    constructor
    · intro hm i hi
      have h := hh i; rw [hm, hTT, and_iff_right hi] at h
      exact ⟨fun h1 h2 => h.mp h2 h1, fun h1 => Classical.byContradiction fun h2 => h1 (h.mpr h2)⟩
    · intro hr
      rw [hTT]; ext i; rw [hh]
      by_cases hi : i ∈ OL03Proof.I
      · rw [and_iff_right hi, hr i hi, not_not]
      · exact iff_of_false (fun h => hi h.1) (fun h => hi (OL03Proof.T_sub h))
  have eqPair : pair = (fun f g => OHOne.Bij f ∧ OHOne.Bij g ∧ OHOne.RightRows f ∧ OL03Proof.RightRowsT g) := by
    funext f g; apply propext
    simp only [pair, eqBij, eqMissS, eqMissT]
  have eqDist : dist = (fun f g : ℕ → ℕ => (OL03Proof.D.filter fun i => f i ≠ g i).card) := by
    funext f g; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, OL03Proof.D, JR11Code.D, D]
  have eqMov : mov = (fun f : ℕ → ℕ => (OL03Proof.D.filter fun i => (PhaseRows.rowset.filter fun q => q < f i).card ≠ i).card) := by
    funext f; apply congrArg Finset.card; ext i
    simp only [Finset.mem_filter, OL03Proof.D, JR11Code.D, D, eqQ]
    refine and_congr_right fun _ => ?_
    have hcard_eq : (@Finset.filter ℕ (fun q => q < f i) (fun q => Classical.propDecidable (q < f i)) PhaseRows.rowset).card =
        (PhaseRows.rowset.filter fun q => q < f i).card := by
      apply congrArg Finset.card; ext q; simp only [Finset.mem_filter]
    rw [hcard_eq]
  have eqSwaps : swaps = (fun f g : ℕ → ℕ => ∃ u : ℕ → ℕ, ∀ i ∈ OL03Proof.D, u i ∈ OL03Proof.D ∧ u (u i) = i ∧ g i = f (u i)) := rfl
  rw [eqPair, eqDist, eqMov, eqSwaps]
  exact OL03Proof.core
