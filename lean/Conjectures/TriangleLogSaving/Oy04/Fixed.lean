import Conjectures.TriangleLogSaving.Oy04.Left0
import Conjectures.TriangleLogSaving.Oy04.Left44
import Conjectures.TriangleLogSaving.Oy04.Left88
import Conjectures.TriangleLogSaving.Oy04.Left132
import Conjectures.TriangleLogSaving.Oy04.Core
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Finset

/- The same packed left inverse, with its specific coefficients retained. -/
def o4U (x : ℕ) : ℕ → ℤ :=
  if x < 44 then ouCoeff ouVV0 (x-0)
  else if x < 88 then ouCoeff ouVV44 (x-44)
  else if x < 132 then ouCoeff ouVV88 (x-88)
  else ouCoeff ouVV132 (x-132)

private theorem o4Acc_sum (f : ℕ → ℤ) (n : ℕ) :
    ouAcc f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [ouAcc]
  | succ n ih => rw [ouAcc,ih,sum_range_succ]

private theorem o4Dot_pack (f : ℕ → ℕ → ℤ) (x m : ℕ) :
    ouDot (fun i => ouPack (fun k => f k i) m) x =
      ouPack (fun k => ouDot (f k) x) m := by
  induction m generalizing f with
  | zero => simp [ouDot_sum,ouPack]
  | succ m ih =>
    conv_rhs => rw [ouPack]
    change _ = ouDot (f 0) x + 1099511627776 * ouPack (fun k => ouDot ((fun t => f (t+1)) k) x) m
    rw [← ih (fun t => f (t+1)), ouDot_sum, ouDot_sum, ouDot_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [ouPack]
    by_cases h : (ouRM i).testBit x = true
    · simp only [h, ite_true]
      ring
    · simp [h]

private theorem o4Pack_inj (f g : ℕ → ℤ) (m : ℕ)
    (h : ouPack f m = ouPack g m)
    (hsmall : ∀ k < m, -1099511627776 < f k - g k ∧ f k - g k < 1099511627776) :
    ∀ k < m, f k = g k := by
  induction m generalizing f g with
  | zero => simp
  | succ m ih =>
    rw [ouPack, ouPack] at h
    have h0 := hsmall 0 (Nat.succ_pos _)
    have h1 : f 0 = g 0 := by omega
    intro k hk
    cases k with
    | zero => exact h1
    | succ k =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1)) (by omega)
        (fun j hj => hsmall (j+1) (Nat.succ_lt_succ hj)) k (Nat.lt_of_succ_lt_succ hk)

private theorem o4Dot_small (f : ℕ → ℤ) (hf : ∀ i < 184, (f i).natAbs ≤ 67108864)
    (b k x : ℕ) :
    -1099511627776 < ouDot f x - ouGoal b k x ∧
      ouDot f x - ouGoal b k x < 1099511627776 := by
  let g (i : ℕ) := if (ouRM i).testBit x then -f i else f i
  have hlo : ∑ _i ∈ range 184, (-67108864:ℤ) ≤ ∑ i ∈ range 184, g i := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  have hhi : ∑ i ∈ range 184, g i ≤ ∑ _i ∈ range 184, (67108864:ℤ) := by
    refine sum_le_sum fun i hi => ?_
    have := hf i (mem_range.mp hi)
    dsimp [g]
    split <;> omega
  rw [sum_const, card_range, nsmul_eq_mul] at hlo hhi
  change (-1099511627776:ℤ) < ouAcc g 184 - ouGoal b k x ∧ ouAcc g 184 - ouGoal b k x < _
  rw [o4Acc_sum]
  unfold ouGoal
  split <;> omega

private theorem o4Inv_sound {V : ℕ → ℕ} {b m bias : ℕ} (h : ouInvTest V b m bias = true)
    (x : ℕ) (hx : b ≤ x) (hm : x < b+m) :
    (∀ i < 184, 171 ≤ i → ouCoeff V (x-b) i = 0) ∧
    ∀ y < 171, ouDot (ouCoeff V (x-b)) y = if y = x then 13547760 else 0 := by
  unfold ouInvTest at h
  obtain ⟨hi,hj⟩ := Bool.and_eq_true _ _ |>.mp h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hi hj
  refine ⟨?_,fun y hy => ?_⟩
  · intro i hil hh
    have ht := ((hi i hil).2 (x-b) (by omega)).2
    simpa only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq, not_lt_of_ge hh, false_or] using ht
  have h1 : ouDot (fun i => ouPack (fun k => ouCoeff V k i) m) y =
      ouPack (fun k => ouGoal b k y) m := by
    rw [← hj y hy,ouDot_sum,ouDot_sum]
    refine sum_congr rfl fun i hi' => ?_
    rw [(hi i (mem_range.mp hi')).1]
  rw [o4Dot_pack (ouCoeff V)] at h1
  have h2 := o4Pack_inj _ _ _ h1 (fun k hk =>
    o4Dot_small _ (fun i il => ((hi i il).2 k hk).1) b k y) (x-b) (by omega)
  simpa only [ouGoal, Nat.add_sub_of_le hx] using h2

private theorem o4U_inv (x : ℕ) (hx : x < 171) :
    (∀ i < 184, 171 ≤ i → o4U x i = 0) ∧
    ∀ y < 171, ouDot (o4U x) y = if y = x then 13547760 else 0 := by
  by_cases h0 : x < 44
  · simp only [o4U,ite_eq_left h0]
    exact o4Inv_sound ouIV0 x (by omega) (by omega)
  by_cases h1 : x < 88
  · simp only [o4U,ite_eq_right h0,ite_eq_left h1]
    exact o4Inv_sound ouIV44 x (by omega) (by omega)
  by_cases h2 : x < 132
  · simp only [o4U,ite_eq_right h0,ite_eq_right h1,ite_eq_left h2]
    exact o4Inv_sound ouIV88 x (by omega) (by omega)
  simp only [o4U,ite_eq_right h0,ite_eq_right h1,ite_eq_right h2]
  exact o4Inv_sound ouIV132 x (by omega) (by omega)

theorem o4Coord (x : ℕ) (hx : x ∈ range 171) (d : ℕ → ℝ) :
    (∑ i ∈ range 181, (o4U x i : ℝ) * ouLin (ouRow i) d) = 13547760 * d x := by
  obtain ⟨hz,hf⟩ := o4U_inv x (mem_range.mp hx)
  have hsub : range 181 ⊆ range 184 := range_mono (by decide)
  rw [sum_subset hsub,ouDot_real]
  · rw [sum_eq_single_of_mem x hx]
    · rw [hf x (mem_range.mp hx),ite_eq_left rfl]
      norm_num
    · intro y hy hyx
      rw [hf y (mem_range.mp hy),ite_eq_right hyx,Int.cast_zero,zero_mul]
  · intro i hi hn
    rw [hz i (mem_range.mp hi) (by simp only [mem_range] at hn; omega),Int.cast_zero,zero_mul]

theorem o4Full (d : ℕ → ℝ) (hd : ∀ i < 171, ouLin (ouRow i) d = 0) :
    ∀ x ∈ range 171, d x = 0 :=
  ouDot_full (fun x hx => ⟨o4U x, o4U_inv x hx⟩) d hd

/- Three integer projections of the ten checks on the first 181 rows.
   The three extra entries only serve to index the enlarged triangle list. -/
def ovX (i : ℕ) : ℤ :=
  (((0x80005a70000a6e0000524ceb8f08000029000007a000019400002880000290000062000006400002880000509e7f061fb7774469e6287b9de90d824722c60c6437c70f08024ea158179023451e84629bc0749e571017c6a1acd3142e4244872bdf30dc99351664b7244ef2a066b8688cc9a1c18aefe03519ec0589e660cfc0341665ea01de344c4632c7843d62b1296726202fc3c590e8c0e4ddfc27cd9b847de880788bcc132b2e8212220840263406f65560fb6ff421458704441a60b1a59c140f948225e45015ed10043d922083046011c18182474930675bf9114d5ca24327a451d2ad08a233c162c1e02147bc05151570550e7213e9fa422aea184db06509e46b4121825c3ca1dd03a4ffc06f7faf13942341b25ad03d2e52081a14e11e95382d78ed026623b4942ada079c044299b0102f89ec46410840f4e7b01f385502c2134090dd800c474a424e725841c88b04c00ac0aa02cc283c4d027492b46fe61b0dc94d01ea787f422502482e2c00d47c2819d07e839febc091ea6812fa67a1a54b8853b5d707dbdb80c3cefa24c1be819251b09d76d00afcd102c8d2784608510aea568164b8c42659fc850e50f0b5a0200f94779173e07026d9784be81680e92510267fa983a16360c12bf20ccf9d029e7fc83fa68205cd9ba9482ba02ef62582f95e5e778544934404a2775d304f1f19e8fa7cb10971581550998356a4108fd7c80affa4c1e78bb048a6f10c00da80da7823ae89e20e32f9818c05103662c9b68707b4cbd99c1af2cdb37358a36187fc4da5db918222f22e8c4046699099d6b3fd1cb32ecb32bde86329fd0be7cf8f738be82eb12fbd536130b55a5017ff2d438d71c05f811f3b7fec71 >>> (27*i)) % 2^27 : ℕ) : ℤ) - 67108864

def ovY (i : ℕ) : ℤ :=
  (((0x80006750000c760001b449b0ab480000f1000002a00001e400003c8000033000004200000440000648000064b6df499fc99a144f6cb27cb6714e21b5aa94895539d54b4801baf94211ac2273d6e449f4d07776c11011d4f1c19e4e32b1b34760e760e5730218cb8ca43b35f86d0a5b8d973951a833e837d37106276cc8dbd02718cc6f8266a73854a615872e0a015f0d5c2823d2c62cae90eba67d25da34a45e6e607a68d9126062e20d9986401ca70738c008fc93f720f425443313c8a53c35130baf621c6b3c2071cc052e2d98a2434815512122b576e46d850390fa0692325dde4d5e01c879a6d14a116820f5cd04cfd0145fcad592ef7bb2202f924a444bc96b50711921c5357965c3bbbfd0739fc712af1a71c5c41c3de2bd88138fa916efea2a1ab1c2cc9ad18f202389b5033273440c33a771d6b0c630f7adc41f6a3fc3118e708ca6200d3577b23ad5c241566845900810bf8219262d39c2d76e1173ec980e56f9c1efda59419bc25822a100df5d1e1b5c5ee3b7f0d08d6fce123bce31bbf8a64ec86147e4e4a0d2db4323914ee22dbd4496191c0c3d9cc2969dda44863cca2fc0e14b8a9324c37d64cabcb4a838180faf59d596e8542d231adaee10e0eedbcc24dfbf23b90a88b0e0f58d9bb5c276dfd63fbce1865a34d33620b82b389c233b06ba79a3f4b27303f25985e44b5752a8bbddc107150217fc732380fb0c8be1d60c3fbb91eda8c4467d34cb00a3e0e3da17aae7684da63af98903c734ca16826545a9c8e3329a3619fb5682566125fb0d3c6485819a30aee92f964f2c65d106fb5b8662cb260e64625f7c8beddb6d76a8e92f04e2d57e88d0b803b997ff61a36a15465fa0d34b9ff12d >>> (27*i)) % 2^27 : ℕ) : ℤ) - 67108864

def ovZ (i : ℕ) : ℤ :=
  (((0x800026700006e6000038c9b0ab48000029000003e000019400003c800003d000001200000840000288000014b6df3f9fc998d44f6c8a7cb66c4e21b50a94894139d54b4801baf94211ac2273d6e449f4d07776bf9011d4c1c19e4832b1b28760e748e572e918cb89843b35f86d0a4f0d973951a833e837d37106276cc8dbd02718cc6f8266a74054a616872e0a215f0d602823d3462cae90eba67d25da34a45e6e607a68d9126062e20d9986401ca70738c008fc93f720f425443313c8a53c35130baf621c6b3c2071cc052e2d98a2434815512122b576e46d84fc10fa05a2325dc04d5e01c879a6d14a116820f5cd04cfd0145fcad592ef7bb2202f924a444bc96b50711921c5357965c3bbbfd0739fc712af1a71c5c41c3de2bd88138fa916efea2a1ab1c2cc9ad68f202389b5033273440c33a77226b0c630f7adc41f6a3fc3118e708ca6200d3577b23ad5c241566845900810bf8219262d39c2d76e1673ec980e56f9c1efda5bc19bc2a822a100df5d1e1b5c5ee3b7f0d08d6fce123bce31bbf8a64ec86147e4e4a0d2db4323914ee22dbd4496191c0c3d9cc2969dda44863cca2fc0e14b8a9324c37d64cabcb4a838180faf59e996e8542d231b2aee10e0eedbcc24dfbf23b90a88b0e0f58d9bb5c276dfd63fbce1865a34dd3620b82b389c233b06bf79a3f5527303f25985e44b5752f8bbddc107150217fc732380fb0c8be1d60c3fbb91eda8c4467d34cb00a3e0e3da18eae76955a63b1a8903cb54ca16f26545ce48e334aa361a55568277a125fc153c64a6819a34cee9301a4f2c73d106fd6b8662fd260e6ca25f7d93eddb9876a8ed4f04e3817e88e13803bba7ff61e56a154e9fa0d6839ff14e >>> (27*i)) % 2^27 : ℕ) : ℤ) - 67108864

private def ovProjectionCheck : Bool :=
  ((List.range 184).all fun i => ovX i != 0) &&
  ((List.range 181).all fun i =>
    (ovX i == 4*ovK 0 i + 2*ovK 1 i + 3*ovK 2 i + 6*ovK 3 i + 4*ovK 4 i +
               4*ovK 5 i + 5*ovK 6 i + 6*ovK 7 i + 1*ovK 8 i + 4*ovK 9 i) &&
    (ovY i == 5*ovK 0 i + 5*ovK 1 i + 2*ovK 2 i + 4*ovK 3 i + 5*ovK 4 i +
               6*ovK 5 i + 6*ovK 6 i + 2*ovK 7 i + 6*ovK 8 i + 3*ovK 9 i) &&
    (ovZ i == 1*ovK 0 i + 2*ovK 1 i + 4*ovK 2 i + 1*ovK 3 i + 6*ovK 4 i +
               6*ovK 5 i + 5*ovK 6 i + 3*ovK 7 i + 1*ovK 8 i + 3*ovK 9 i))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 10000000 in
private theorem ovProjectionChecked : ovProjectionCheck = true := by decide +kernel

private theorem ovProjectionFacts :
    (∀ i < 184, ovX i ≠ 0) ∧
    (∀ i < 181,
      ovX i = 4*ovK 0 i + 2*ovK 1 i + 3*ovK 2 i + 6*ovK 3 i + 4*ovK 4 i +
              4*ovK 5 i + 5*ovK 6 i + 6*ovK 7 i + 1*ovK 8 i + 4*ovK 9 i ∧
      ovY i = 5*ovK 0 i + 5*ovK 1 i + 2*ovK 2 i + 4*ovK 3 i + 5*ovK 4 i +
              6*ovK 5 i + 6*ovK 6 i + 2*ovK 7 i + 6*ovK 8 i + 3*ovK 9 i ∧
      ovZ i = 1*ovK 0 i + 2*ovK 1 i + 4*ovK 2 i + 1*ovK 3 i + 6*ovK 4 i +
              6*ovK 5 i + 5*ovK 6 i + 3*ovK 7 i + 1*ovK 8 i + 3*ovK 9 i) := by
  have h := ovProjectionChecked
  simp only [ovProjectionCheck,Bool.and_eq_true,List.all_eq_true,
    List.mem_range,beq_iff_eq,bne_iff_ne] at h
  exact ⟨h.1,fun i hi => ⟨(h.2 i hi).1.1,(h.2 i hi).1.2,(h.2 i hi).2⟩⟩

theorem ovXne (i : ℕ) (hi : i < 184) : ovX i ≠ 0 :=
  ovProjectionFacts.1 i hi

private theorem ovProjSum
    (hk : ∀ r < 10, ∀ d : ℕ → ℝ, ∑ i ∈ range 181, (ovK r i : ℝ) * ouLin (ouRow i) d = 0)
    (d : ℕ → ℝ) (F : ℕ → ℤ) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℤ)
    (he : ∀ i < 181, F i = c0*ovK 0 i + c1*ovK 1 i + c2*ovK 2 i + c3*ovK 3 i + c4*ovK 4 i +
                            c5*ovK 5 i + c6*ovK 6 i + c7*ovK 7 i + c8*ovK 8 i + c9*ovK 9 i) :
    ∑ i ∈ range 181, (F i : ℝ) * ouLin (ouRow i) d = 0 := by
  calc
    _ = ∑ i ∈ range 181, (
      (c0 : ℝ) * ((ovK 0 i : ℝ) * ouLin (ouRow i) d) +
      (c1 : ℝ) * ((ovK 1 i : ℝ) * ouLin (ouRow i) d) +
      (c2 : ℝ) * ((ovK 2 i : ℝ) * ouLin (ouRow i) d) +
      (c3 : ℝ) * ((ovK 3 i : ℝ) * ouLin (ouRow i) d) +
      (c4 : ℝ) * ((ovK 4 i : ℝ) * ouLin (ouRow i) d) +
      (c5 : ℝ) * ((ovK 5 i : ℝ) * ouLin (ouRow i) d) +
      (c6 : ℝ) * ((ovK 6 i : ℝ) * ouLin (ouRow i) d) +
      (c7 : ℝ) * ((ovK 7 i : ℝ) * ouLin (ouRow i) d) +
      (c8 : ℝ) * ((ovK 8 i : ℝ) * ouLin (ouRow i) d) +
      (c9 : ℝ) * ((ovK 9 i : ℝ) * ouLin (ouRow i) d)) := by
        refine sum_congr rfl fun i hi => ?_
        rw [he i (mem_range.mp hi)]
        simp only [Int.cast_add,Int.cast_mul,add_mul,mul_assoc]
    _ = 0 := by
        simp only [sum_add_distrib,← mul_sum,
          hk 0 (by decide) d,hk 1 (by decide) d,hk 2 (by decide) d,hk 3 (by decide) d,hk 4 (by decide) d,
          hk 5 (by decide) d,hk 6 (by decide) d,hk 7 (by decide) d,hk 8 (by decide) d,hk 9 (by decide) d,mul_zero,add_zero]

theorem ovSum
    (hk : ∀ r < 10, ∀ d : ℕ → ℝ, ∑ i ∈ range 181, (ovK r i : ℝ) * ouLin (ouRow i) d = 0)
    (d : ℕ → ℝ) :
    (∑ i ∈ range 181, (ovX i : ℝ) * ouLin (ouRow i) d = 0) ∧
    (∑ i ∈ range 181, (ovY i : ℝ) * ouLin (ouRow i) d = 0) ∧
    (∑ i ∈ range 181, (ovZ i : ℝ) * ouLin (ouRow i) d = 0) := by
  refine ⟨?_,?_,?_⟩
  · exact ovProjSum hk d ovX 4 2 3 6 4 4 5 6 1 4
      (fun i hi => (ovProjectionFacts.2 i hi).1)
  · exact ovProjSum hk d ovY 5 5 2 4 5 6 6 2 6 3
      (fun i hi => (ovProjectionFacts.2 i hi).2.1)
  · exact ovProjSum hk d ovZ 1 2 4 1 6 6 5 3 1 3
      (fun i hi => (ovProjectionFacts.2 i hi).2.2)

theorem ovSingle
    (hfull : ∀ w : ℕ → ℝ, (∀ i < 171, ouLin (ouRow i) w = 0) → ∀ x ∈ range 171, w x = 0)
    (hk : ∀ r < 10, ∀ d : ℕ → ℝ, ∑ i ∈ range 181, (ovK r i : ℝ) * ouLin (ouRow i) d = 0)
    (i : ℕ) (hi : i < 181) (d : ℕ → ℝ)
    (hd : ∀ j < 181, j ≠ i → ouLin (ouRow j) d = 0) :
    ∀ x ∈ range 171, d x = 0 := by
  have h := (ovSum hk d).1
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)] at h
  · have hn : (ovX i : ℝ) ≠ 0 := by exact_mod_cast ovXne i (by omega)
    have hz := (mul_eq_zero.mp h).resolve_left hn
    apply hfull d
    intro j hj
    by_cases he : j = i
    · exact he.symm ▸ hz
    · exact hd j (by omega) he
  · intro j hj hji
    rw [hd j (mem_range.mp hj) hji,mul_zero]

theorem o4PairTerms {i j : ℕ} (hi : i < 181) (hj : j < 181) (hij : i ≠ j)
    (d : ℕ → ℝ) (hd : ∀ l < 181, l ≠ i → l ≠ j → ouLin (ouRow l) d = 0)
    (F : ℕ → ℤ) :
    (∑ l ∈ range 181, (F l : ℝ) * ouLin (ouRow l) d) =
      (F i : ℝ) * ouLin (ouRow i) d + (F j : ℝ) * ouLin (ouRow j) d := by
  have hsub : ({i,j} : Finset ℕ) ⊆ range 181 := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    exact mem_range.mpr (by omega)
  rw [← sum_subset hsub]
  · rw [sum_insert (by simp [hij]),sum_singleton]
  · intro l hl h
    simp only [mem_insert,mem_singleton,not_or] at h
    rw [hd l (mem_range.mp hl) h.1 h.2,mul_zero]

private def y4Minor (i j : ℕ) : ℤ :=
  ovX i * (ovY j + 3 * ovZ j) - ovX j * (ovY i + 3 * ovZ i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 15000000 in
private theorem y4MinorTest :
    ((List.range 181).all fun i => y4Bad i ||
      (List.range 181).all fun j => i == j || y4Minor i j != 0) = true := by
  decide +kernel

theorem y4Frag (i : ℕ) (hi : i < 181)
    (h : ∃ U ∈ ovM, U ≠ ouRow i ∧ ¬ (∀ d : ℕ → ℝ,
      (∀ C ∈ (ovM.erase (ouRow i)).erase U, ouLin C d = 0) →
        ∀ x ∈ range 171, d x = 0)) : y4Bad i = true := by
  obtain ⟨U,hU,hne,hfail⟩ := h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hU
  have hj' := mem_range.mp hj
  have hij : i ≠ j := fun he => hne (congrArg ouRow he.symm)
  by_contra hn
  have hdet : y4Minor i j ≠ 0 := by
    have ht := List.all_eq_true.mp y4MinorTest i (List.mem_range.mpr hi)
    have ht' := List.all_eq_true.mp ((Bool.or_eq_true _ _).mp ht |>.resolve_left hn)
      j (List.mem_range.mpr hj')
    simpa only [Bool.or_eq_true,beq_iff_eq,bne_iff_ne,hij,false_or] using ht'
  apply hfail
  intro d hd
  have hpair (k : ℕ) (hk : k < 181) (hki : k ≠ i) (hkj : k ≠ j) :
      ouLin (ouRow k) d = 0 := by
    have h₁ : ouRow k ≠ ouRow i := fun e => hki (ouInj k i (by omega) (by omega) e)
    have h₂ : ouRow k ≠ ouRow j := fun e => hkj (ouInj k j (by omega) (by omega) e)
    exact hd _ (mem_erase.mpr ⟨h₂,mem_erase.mpr ⟨h₁,mem_image_of_mem _ (mem_range.mpr hk)⟩⟩)
  obtain ⟨hx,hy,hz⟩ := ovSum ovK_real d
  rw [o4PairTerms hi hj' hij d hpair] at hx hy hz
  have hz' : (y4Minor i j : ℝ) * ouLin (ouRow i) d = 0 := by
    unfold y4Minor
    push_cast
    linear_combination ((ovY j : ℝ) + 3 * (ovZ j : ℝ)) * hx -
      (ovX j : ℝ) * hy - 3 * (ovX j : ℝ) * hz
  have hz₀ := (mul_eq_zero.mp hz').resolve_left (by exact_mod_cast hdet)
  apply ovSingle o4Full ovK_real j hj' d
  intro k hk hkj
  by_cases hk' : k = i
  · exact hk'.symm ▸ hz₀
  exact hpair k hk hk' hkj
