import Conjectures.Kourovka.OddClassSpectrum.Block5D
import Conjectures.Kourovka.OddClassSpectrum.Join.Rect01
import Conjectures.Kourovka.OddClassSpectrum.Join.Rect02

namespace OddSpectrum.Join

open Finset
open Block5D (K Vec3 Vec5 g5 g5_neg eta kappa u0 pDigit bDigit tailSum tailPhase Compatible5 det3 form3 minorCol signK blockA4 blockJ4 blockA5 blockJ5 isRay3 isRay3_ne_zero isRay3_not_neg ne_zero_iff_ray3 card_vec3 zCount_neg compatible5_of_minor_det hasCount_block4 hasCount_block5)
open Nat (testBit_or testBit_and testBit_shiftLeft testBit_shiftRight testBit_two_pow_sub_one testBit_one_eq_true_iff_self_eq_zero testBit_lt_two_pow zero_testBit and_comm and_one_is_mod mod_two_eq_zero_or_one mod_eq_of_lt mod_lt div_add_mod shiftLeft_eq shiftRight_eq_div_pow eq_of_testBit_eq)
open Bool (or_eq_true not_eq_true')

-- Section 1: Bitwise, Geometric Repetition, Packed Lanes

@[local simp] private lemma nAdd (a b : ℕ) : Nat.add a b = a + b := rfl
@[local simp] private lemma nSub (a b : ℕ) : Nat.sub a b = a - b := rfl
@[local simp] private lemma nMul (a b : ℕ) : Nat.mul a b = a * b := rfl
@[local simp] private lemma nDiv (a b : ℕ) : Nat.div a b = a / b := rfl
@[local simp] private lemma nMod (a b : ℕ) : Nat.mod a b = a % b := rfl
@[local simp] private lemma nAnd (a b : ℕ) : Nat.land a b = a &&& b := rfl
@[local simp] private lemma nOr (a b : ℕ) : Nat.lor a b = a ||| b := rfl
@[local simp] private lemma nShl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
@[local simp] private lemma nShr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma bE {a b : ℕ} : Nat.ble a b = true ↔ a <= b := Iff.of_eq Nat.ble_eq
private lemma qE {a b : ℕ} : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma aT {a b : Bool} : (a && b) = true ↔ a = true /\ b = true := Iff.of_eq (Bool.and_eq_true a b)
private lemma cT {α : Type*} (a b : α) : (bif true then a else b) = a := rfl
private lemma cF {α : Type*} (a b : α) : (bif false then a else b) = b := rfl
private lemma beqF {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b :=
 ⟨fun h e => by rw [e] at h; exact Bool.noConfusion (h.symm.trans (qE.mpr rfl)),
  fun h => by cases hb : Nat.beq a b; rfl; exact absurd (qE.mp hb) h⟩
private lemma bleF {a b : ℕ} (h : ¬ a <= b) : Nat.ble a b = false := by cases hb : Nat.ble a b; rfl; exact absurd (bE.mp hb) h
private lemma recSum (n : ℕ) (f : ℕ -> ℕ) : Nat.rec (motive := fun _ => ℕ) 0 (fun j r => r + f j) n = ∑ j ∈ range n, f j := by
 induction n with | zero => rfl | succ n ih => rw [sum_range_succ, ← ih]
private lemma recAddSum (n a : ℕ) (f : ℕ -> ℕ) : Nat.rec (motive := fun _ => ℕ) a (fun j r => r + f j) n = a + ∑ j ∈ range n, f j := by
 induction n with | zero => simp | succ n ih => change Nat.rec (motive := fun _ => ℕ) a (fun j r => r + f j) n + f n = _; rw [ih, sum_range_succ, Nat.add_assoc]
lemma recAnd (n : ℕ) (p : ℕ -> Bool) : Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && p k) n = true ↔ ∀ k < n, p k = true := by
 induction n with | zero => simp | succ n ih =>
  change (Nat.rec (motive := fun _ => Bool) true (fun k acc => acc && p k) n && p n) = true ↔ _; rw [aT, ih]
  exact ⟨fun ⟨h1, h2⟩ k hk => (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (h1 k) (fun e => e ▸ h2), fun h => ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)⟩⟩
lemma recOrBit (n : ℕ) (f : ℕ -> ℕ) (k : ℕ) : (Nat.rec (motive := fun _ => ℕ) 0 (fun j r => r ||| f j) n).testBit k = true ↔ ∃ j < n, (f j).testBit k = true := by
 induction n with | zero => simp | succ n ih =>
  change ((Nat.rec (motive := fun _ => ℕ) 0 (fun j r => r ||| f j) n) ||| f n).testBit k = true ↔ _; rw [testBit_or, or_eq_true, ih]
  exact ⟨fun h => h.elim (fun ⟨j, hj, hb⟩ => ⟨j, Nat.lt_succ_of_lt hj, hb⟩) (fun hb => ⟨n, Nat.lt_succ_self n, hb⟩),
   fun ⟨j, hj, hb⟩ => (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun hlt => Or.inl ⟨j, hlt, hb⟩) (fun e => Or.inr (e ▸ hb))⟩
lemma foldOrBit {α : Type*} (xs : List α) (f : α -> ℕ) (k : ℕ) : (xs.foldr (fun x acc => f x ||| acc) 0).testBit k = true ↔ ∃ x ∈ xs, (f x).testBit k = true := by
 induction xs with | nil => simp | cons x xs ih =>
  simp only [List.foldr_cons, testBit_or, or_eq_true, ih, List.mem_cons]
  exact ⟨fun h => h.elim (fun hx => ⟨x, Or.inl rfl, hx⟩) (fun ⟨y, hy, hb⟩ => ⟨y, Or.inr hy, hb⟩), fun ⟨y, hy, hb⟩ => hy.elim (fun e => Or.inl (e ▸ hb)) (fun hy' => Or.inr ⟨y, hy', hb⟩)⟩
private lemma lowMask_eq (n : ℕ) : lowMask n = 2 ^ n - 1 := by simp [lowMask, shiftLeft_eq]
lemma tbLowMask (n k : ℕ) : (lowMask n).testBit k = decide (k < n) := by rw [lowMask_eq, testBit_two_pow_sub_one]
lemma lowMask_lt (n : ℕ) : lowMask n < 2 ^ n := by rw [lowMask_eq]; exact Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
lemma tbLowSub {n m k : ℕ} (hm : m < 2 ^ n) (hk : k < n) : (lowMask n - m).testBit k = !m.testBit k := by
 induction n generalizing m k with | zero => omega | succ n ih =>
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ, mul_comm]
  have hl : lowMask (n + 1) = 2 * lowMask n + 1 := by rw [lowMask_eq, lowMask_eq, hp]; have : 1 <= 2 ^ n := Nat.one_le_two_pow; omega
  have hle : m <= lowMask (n + 1) := by rw [lowMask_eq]; omega
  cases k with
  | zero => simp only [Nat.testBit_zero]; rcases mod_two_eq_zero_or_one m with h | h <;> simp [show (lowMask (n + 1) - m) % 2 = 1 - m % 2 by omega, h]
  | succ k => rw [Nat.testBit_succ, Nat.testBit_succ, show (lowMask (n + 1) - m) / 2 = lowMask n - m / 2 by omega]; exact ih (by omega) (Nat.lt_of_succ_lt_succ hk)
lemma encloses_iff {bits mask : ℕ} : encloses bits mask = true ↔ ∀ k, mask.testBit k = true -> bits.testBit k = true := by
 unfold encloses; simp only [nAnd, qE, Nat.eq_iff_testBit_eq]
 exact ⟨fun h k hk => by have h1 := h k; rw [testBit_and, hk, Bool.and_true] at h1; exact h1, fun h k => by rw [testBit_and]; cases hb : mask.testBit k; simp; simp [h k hb]⟩
private lemma tbAddPow {a b S k : ℕ} (ha : a < 2 ^ S) : (a + b * 2 ^ S).testBit k = if k < S then a.testBit k else b.testBit (k - S) := by
 rw [Nat.testBit, Nat.testBit, Nat.testBit, shiftRight_eq_div_pow, shiftRight_eq_div_pow, shiftRight_eq_div_pow]
 by_cases hk : k < S
 · rw [ite_eq_left hk]
   have hsp : 2 ^ S = 2 ^ (S - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
   have hdv : (a + b * 2 ^ S) / 2 ^ k = a / 2 ^ k + b * 2 ^ (S - k) := by rw [hsp, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
   obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.sub_pos_of_lt hk))
   have hev : b * 2 ^ (S - k) = 2 * (b * 2 ^ d) := by rw [hd, Nat.add_comm, pow_succ]; ring
   rw [hdv, hev, and_comm 1, and_comm 1, and_one_is_mod, and_one_is_mod, Nat.add_mul_mod_self_left]
 · rw [ite_eq_right hk]; have hsp : 2 ^ k = 2 ^ S * 2 ^ (k - S) := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hk)]
   rw [hsp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos S), Nat.div_eq_of_lt ha, Nat.zero_add]
private def geomRec (S : ℕ) : ℕ -> ℕ | 0 => 0 | W + 1 => geomRec S W * 2 ^ S + 1
lemma tbMulGeom {S pat : ℕ} (hS : 1 <= S) (hpat : pat < 2 ^ S) (W q r : ℕ) (hr : r < S) :
 (pat * (lowMask (S * W) / lowMask S)).testBit (S * q + r) = (decide (q < W) && pat.testBit r) := by
 have hmul : ∀ n, geomRec S n * lowMask S = lowMask (S * n) := fun n => by
  induction n with | zero => simp [geomRec, lowMask_eq] | succ n ih =>
   simp only [geomRec, lowMask_eq] at ih ⊢
   have h1 : 1 <= 2 ^ (S * n) := Nat.one_le_two_pow; have h2 : 1 <= 2 ^ S := Nat.one_le_two_pow
   have hp : 2 ^ (S * (n + 1)) = 2 ^ (S * n) * 2 ^ S := by rw [Nat.mul_succ, pow_add]
   calc (geomRec S n * 2 ^ S + 1) * (2 ^ S - 1) = (geomRec S n * (2 ^ S - 1)) * 2 ^ S + (2 ^ S - 1) := by ring
    _ = (2 ^ (S * n) - 1) * 2 ^ S + (2 ^ S - 1) := by rw [ih]
    _ = 2 ^ (S * n) * 2 ^ S - 1 := by zify [h1, h2, show 1 <= 2 ^ (S * n) * 2 ^ S from Nat.one_le_two_pow.trans (by rw [← hp])]; ring
    _ = 2 ^ (S * (n + 1)) - 1 := by rw [hp]
 have hpos : 0 < lowMask S := by rw [lowMask_eq]; have : 2 <= 2 ^ S := (by decide : 2 = 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) hS); omega
 rw [← hmul W, Nat.mul_div_cancel _ hpos]
 induction W generalizing q with | zero => simp [geomRec] | succ W ih =>
  rw [show pat * geomRec S (W + 1) = pat + (pat * geomRec S W) * 2 ^ S by simp only [geomRec]; ring, tbAddPow hpat]
  cases q with | zero => simp [hr] | succ q => rw [ite_eq_right (by nlinarith : ¬ (S * (q + 1) + r < S)), show S * (q + 1) + r - S = S * q + r by rw [Nat.mul_succ]; omega, ih q]; simp
lemma tbRectGen {S x yOff w h i j : ℕ} (hS : 1 <= S) (hb : h <= S) (hi : i < w) (hj : j < h) :
 ((lowMask h * (lowMask (S * w) / lowMask S)) <<< (S * x + (yOff + 355))).testBit (S * (x + i) + (yOff + 355 + j)) = true := by
 rw [testBit_shiftLeft, decide_eq_true (by rw [Nat.mul_add]; omega : S * x + (yOff + 355) <= S * (x + i) + (yOff + 355 + j)), Bool.true_and,
  show S * (x + i) + (yOff + 355 + j) - (S * x + (yOff + 355)) = S * i + j by rw [Nat.mul_add]; omega,
  tbMulGeom hS (lt_of_lt_of_le (lowMask_lt h) (Nat.pow_le_pow_right (by decide) hb)) w i j (lt_of_lt_of_le hj hb)]; simp [hi, tbLowMask, hj]
def pL (W n : ℕ) (f : ℕ -> ℕ) : ℕ := ∑ k ∈ range n, f k * 2 ^ (W * k)
lemma pL_lt (W n : ℕ) (f : ℕ -> ℕ) (hf : ∀ k < n, f k < 2 ^ W) : pL W n f < 2 ^ (W * n) := by
 induction n with | zero => simp [pL] | succ n ih =>
  unfold pL; rw [sum_range_succ]; have h1 : pL W n f < 2 ^ (W * n) := ih fun k hk => hf k (Nat.lt_succ_of_lt hk)
  have h2 : f n + 1 <= 2 ^ W := hf n (Nat.lt_succ_self n); have hp : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by rw [Nat.mul_succ, pow_add, mul_comm]
  change pL W n f + f n * 2 ^ (W * n) < _; calc pL W n f + f n * 2 ^ (W * n) < (f n + 1) * 2 ^ (W * n) := by linarith
   _ <= 2 ^ W * 2 ^ (W * n) := Nat.mul_le_mul_right _ h2
   _ = 2 ^ (W * (n + 1)) := hp.symm
lemma pL_lane (W n k : ℕ) (f : ℕ -> ℕ) (hf : ∀ j < n, f j < 2 ^ W) (hk : k < n) : ((pL W n f) >>> (W * k)) &&& (2 ^ W - 1) = f k := by
 rw [shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
 have hsp : pL W n f = pL W k f + (f k + (∑ j ∈ range (n - (k + 1)), f (k + 1 + j) * 2 ^ (W * j)) * 2 ^ W) * 2 ^ (W * k) := by
  unfold pL; rw [← sum_range_add_sum_Ico _ (hk : k + 1 <= n), sum_range_succ]
  have ht : ∑ j ∈ Ico (k + 1) n, f j * 2 ^ (W * j) = (∑ j ∈ range (n - (k + 1)), f (k + 1 + j) * 2 ^ (W * j)) * 2 ^ W * 2 ^ (W * k) := by
   rw [sum_Ico_eq_sum_range, sum_mul, sum_mul]; refine sum_congr rfl fun j _ => ?_; rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, pow_add, pow_add]; ring
  rw [ht]; ring
 rw [hsp, Nat.add_mul_div_right _ _ (Nat.two_pow_pos (W * k)), Nat.div_eq_of_lt (pL_lt W k f fun j hj => hf j (lt_trans hj hk)), Nat.zero_add, Nat.add_mul_mod_self_right, mod_eq_of_lt (hf k hk)]
private lemma pL_add (W n : ℕ) (f g : ℕ -> ℕ) : pL W n (fun k => f k + g k) = pL W n f + pL W n g := by unfold pL; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => Nat.add_mul _ _ _
private lemma pL_mul (W n c : ℕ) (f : ℕ -> ℕ) : pL W n (fun k => c * f k) = c * pL W n f := by unfold pL; rw [mul_sum]; exact sum_congr rfl fun _ _ => Nat.mul_assoc _ _ _
private lemma pL_single (W n idx val : ℕ) (hidx : idx < n) : pL W n (fun k => if k = idx then val else 0) = val <<< (W * idx) := by
 unfold pL; rw [sum_eq_single idx]; simp [shiftLeft_eq]; intro _ _ hne; simp [hne]; intro h; exact absurd (mem_range.mpr hidx) h
private lemma pL_sum {ι : Type*} (W n : ℕ) (s : Finset ι) (F : ι -> ℕ -> ℕ) : pL W n (fun k => ∑ i ∈ s, F i k) = ∑ i ∈ s, pL W n (F i) := by unfold pL; simp_rw [sum_mul]; exact sum_comm
private lemma foldr_pack5 {α : Type*} (xs : List α) (f : α -> ℕ) :
 xs.foldr (fun x acc => Nat.add (f x) (Nat.shiftLeft acc 5)) 0 = pL 5 xs.length (fun j => if h : j < xs.length then f xs[j] else 0) := by
 induction xs with | nil => simp [pL] | cons x xs ih =>
  simp only [List.foldr_cons, List.length_cons, nAdd, nShl] at ih ⊢; rw [ih]; unfold pL; rw [sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, mul_one, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]; rw [Nat.add_comm, shiftLeft_eq]; congr 1; rw [sum_mul]
  refine sum_congr rfl fun j hj => ?_; have hjlt : j < xs.length := mem_range.mp hj
  simp only [Nat.succ_lt_succ_iff, hjlt, ↓reduceDIte, List.getElem_cons_succ]; rw [Nat.mul_add 5 j 1, Nat.mul_one, pow_add]; ring

-- Section 2: Prime Wheels Soundness

private lemma wheelOk_sound {G B : ℕ} (h : wheelOk G B = true) : ∀ n, 2 <= n -> n <= B -> 2 <= Nat.gcd n (G % n) := by
 have hch : ∀ s c, wheelChunk G s c = true -> ∀ k < c, 2 <= Nat.gcd (s + k) (G % (s + k)) := fun s c h k hk => by
  unfold wheelChunk at h; simp only [nAdd, nMod] at h; exact bE.mp ((recAnd c _).mp h k hk)
 unfold wheelOk at h; simp only [nSub, nDiv, nMod, nAdd, nMul, aT] at h
 have hc := (recAnd ((B - 1) / 160) (fun c => wheelChunk G (2 + 160 * c) 160)).mp h.1
 intro n h2 hB; let d := n - 2; have hdm : 160 * (d / 160) + d % 160 = d := div_add_mod d 160
 have hq : d / 160 <= (B - 1) / 160 := Nat.div_le_div_right (by omega); have hn : 2 + 160 * (d / 160) + d % 160 = n := by omega
 rcases Nat.lt_or_eq_of_le hq with hlt | heq
 · have := hch _ _ (hc (d / 160) hlt) (d % 160) (mod_lt d (by decide)); rwa [hn] at this
 · have hrm : d % 160 < (B - 1) % 160 := by have := div_add_mod (B - 1) 160; omega
   have := hch _ _ h.2 (d % 160) hrm; rwa [← heq, hn] at this

theorem coefficient_sound {m f : ℕ} (h : coefficient m f = true) :
    3 * f < m ∧ Nat.Coprime m f ∧ (1 + 3 * f * (m - 3 * f)).Prime := by
 unfold coefficient at h; simp only [nAdd, nMul, nSub, nMod, aT] at h; rcases h with ⟨⟨⟨⟨hm, hcop⟩, hq50⟩, hqhi⟩, hgcd⟩
 have hm' : 3 * f < m := by have := bE.mp hm; omega
 have hq50' := bE.mp hq50; have hqhi' := bE.mp hqhi; have hgcd' := qE.mp hgcd
 have hw := wheels_ok; rw [aT] at hw; refine ⟨hm', qE.mp hcop, ?_⟩
 by_cases hle : 1 + 3 * f * (m - 3 * f) <= 2415
 · simp only [bE.mpr hle, cT] at hgcd'; exact OddSpectrum.prime_of_gcd_ge_two (B := 49) (by omega) (by omega) (wheelOk_sound hw.1) hgcd'
 · simp only [bleF hle, cF] at hgcd'; exact OddSpectrum.prime_of_gcd_ge_two (B := 2415) (by omega) (by omega) (wheelOk_sound (of_decide_eq_true hw.2)) hgcd'

-- Section 3: F_3^5 / F_3^3 Bridge, 5-Bit Ray Packing, Scoring

def dec5 (v : ℕ) : Block5D.Vec5 := ![(v0 v : K), (v1 v : K), (v2 v : K), (v3 v : K), (v4 v : K)]
def dec3 (y : ℕ) : Block5D.Vec3 := ![((y / 9 : ℕ) : K), (((y / 3) % 3 : ℕ) : K), ((y % 3 : ℕ) : K)]
def mkLam (l0 l1 l2 : ℕ) : Block5D.Vec3 →ₗ[Block5D.K] Block5D.Vec5 where
 toFun y := y 0 • dec5 l0 + y 1 • dec5 l1 + y 2 • dec5 l2
 map_add' x y := by ext i; simp [add_mul]; ring
 map_smul' c x := by ext i; simp [mul_assoc, mul_add]
private abbrev L (t : TplSpec) := mkLam t.l0 t.l1 t.l2
private abbrev R (c : Choices) := runAt (frequencies c) (origin c)
private def c5 (v : ℕ) : ℕ -> ℕ | 0 => v0 v | 1 => v1 v | 2 => v2 v | 3 => v3 v | _ => v4 v
private lemma c5_lt {v : ℕ} (hv : v < 243) (k : ℕ) : c5 v k < 3 := by rcases k with _ | _ | _ | _ | _ <;> simp only [c5, v0, v1, v2, v3, v4, nDiv, nMod] <;> omega
private lemma dec5_app (v : ℕ) (i : Fin 5) : dec5 v i = (c5 v i.val : K) := by fin_cases i <;> rfl
lemma dec5_zero : dec5 0 = 0 := by ext i; fin_cases i <;> rfl
private lemma mkVec_lt (a b c d e : ℕ) : mkVec a b c d e < 243 := by unfold mkVec; simp only [nAdd, nMul, nMod]; omega
private lemma zmMod (a : ℕ) : ((a % 3 : ℕ) : K) = (a : K) := by
 have h : (a : K) = ((3 * (a / 3) + a % 3 : ℕ) : K) := by rw [div_add_mod]
 rw [h, Nat.cast_add, Nat.cast_mul, show ((3 : ℕ) : K) = 0 by decide, zero_mul, zero_add]
private lemma zmEq {a b : ℕ} (ha : a < 3) (hb : b < 3) : ((a : K) = (b : K)) ↔ a = b :=
 ⟨fun h => by have h1 := congrArg ZMod.val h; rwa [ZMod.val_natCast, ZMod.val_natCast, mod_eq_of_lt ha, mod_eq_of_lt hb] at h1, fun h => h ▸ rfl⟩
private lemma zmZero {a : ℕ} (ha : a < 3) : ((a : K) = 0) ↔ a = 0 := zmEq ha (by decide)
private lemma dec5_mkVec (a b c d e : ℕ) : dec5 (mkVec a b c d e) = ![(a : K), (b : K), (c : K), (d : K), (e : K)] := by
 have h0 : v0 (mkVec a b c d e) = a % 3 := by unfold v0 mkVec; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h1 : v1 (mkVec a b c d e) = b % 3 := by unfold v1 mkVec; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h2 : v2 (mkVec a b c d e) = c % 3 := by unfold v2 mkVec; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h3 : v3 (mkVec a b c d e) = d % 3 := by unfold v3 mkVec; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h4 : v4 (mkVec a b c d e) = e % 3 := by unfold v4 mkVec; simp only [nAdd, nMul, nMod]; omega
 ext i; fin_cases i <;> simp [dec5, h0, h1, h2, h3, h4]
lemma vecAdd_lt (x y : ℕ) : vecAdd x y < 243 := mkVec_lt _ _ _ _ _
lemma vecNeg_lt (x : ℕ) : vecNeg x < 243 := mkVec_lt _ _ _ _ _
private lemma rad5_lt (y : ℕ) : radical5 y < 243 := mkVec_lt _ _ _ _ _
lemma dec5_add (x y : ℕ) : dec5 (vecAdd x y) = dec5 x + dec5 y := by unfold vecAdd; simp only [nAdd]; rw [dec5_mkVec]; ext i; fin_cases i <;> simp [dec5]
lemma dec5_neg (x : ℕ) : dec5 (vecNeg x) = -dec5 x := by
 unfold vecNeg; simp only [nMul]; rw [dec5_mkVec]; ext i; have h2 : ∀ a : K, (2 : K) * a = -a := by decide
 fin_cases i <;> simp [dec5, h2]
private lemma dec5_inj {x y : ℕ} (hx : x < 243) (hy : y < 243) (h : dec5 x = dec5 y) : x = y := by
 have hc : ∀ k < 5, c5 x k = c5 y k := fun k hk => by have hi := congrFun h ⟨k, hk⟩; rw [dec5_app, dec5_app] at hi; exact (zmEq (c5_lt hx k) (c5_lt hy k)).mp hi
 have h0 := hc 0 (by decide); have h1 := hc 1 (by decide); have h2 := hc 2 (by decide); have h3 := hc 3 (by decide); have h4 := hc 4 (by decide)
 unfold c5 v0 v1 v2 v3 v4 at h0 h1 h2 h3 h4; simp only [nDiv, nMod] at h0 h1 h2 h3 h4; omega
private lemma dec5_dot (x y : ℕ) : (vecDot x y : K) = dec5 x ⬝ᵥ dec5 y := by
 unfold vecDot; simp only [nAdd, nMul, nMod]; rw [zmMod]
 simp only [dotProduct, Fin.sum_univ_five, dec5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_add, Nat.cast_mul]; ring
private lemma vecDot_zero (x y : ℕ) : vecDot x y = 0 ↔ dec5 x ⬝ᵥ dec5 y = 0 := by have hlt : vecDot x y < 3 := mod_lt _ (by decide); rw [← dec5_dot, zmZero hlt]
private lemma dec5_evalLin (l0 l1 l2 y : ℕ) : dec5 (evalLin l0 l1 l2 y) = mkLam l0 l1 l2 (dec3 y) := by
 have hsc : ∀ s x, dec5 (vecScale s x) = (s : K) • dec5 x := fun s x => by unfold vecScale; simp only [nMul]; rw [dec5_mkVec]; ext i; fin_cases i <;> simp [dec5]
 unfold evalLin; simp only [nDiv, nMod]; rw [dec5_add, dec5_add, hsc, hsc, hsc]
 simp only [mkLam, LinearMap.coe_mk, AddHom.coe_mk, dec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
private lemma dec3_dot3 (e y : ℕ) : (dot3 e y : K) = dec3 y ⬝ᵥ dec3 e := by
 unfold dot3; simp only [nAdd, nMul, nDiv, nMod]; rw [zmMod]
 simp only [dotProduct, Fin.sum_univ_three, dec3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Nat.cast_add, Nat.cast_mul]; ring
private lemma dec5_rad5 (y : ℕ) : dec5 (radical5 y) = g5 (dec3 y) := by
 unfold radical5; simp only [nAdd, nMul, nDiv, nMod]; rw [dec5_mkVec]
 have hs : ∀ a b : K, a * a + (2 : K) * (b * b) = a ^ 2 - b ^ 2 := by decide
 ext i; fin_cases i <;> simp [g5, dec3, hs]
def ray3N (j : Fin 13) : ℕ := rays13.get ⟨j.val, j.isLt⟩
def ray3V (j : Fin 13) : Vec3 := dec3 (ray3N j)
private lemma ray3V_inj : Function.Injective ray3V := by decide
private lemma isRay3_mem (y : Vec3) : isRay3 y ↔ ∃ j : Fin 13, ray3V j = y := by revert y; decide
private lemma sum_isRay3 (f : Vec3 -> ℕ) : (∑ y : Vec3, if isRay3 y then f y else 0) = ∑ j : Fin 13, f (ray3V j) := by
 have hf : (univ.filter isRay3) = univ.image ray3V := by ext y; simp [isRay3_mem]
 rw [← sum_filter, hf, sum_image (fun _ _ _ _ h => ray3V_inj h)]
private lemma sum_vec3 (f : Vec3 -> ℕ) : (∑ y : Vec3, f y) = f 0 + ∑ j : Fin 13, (f (ray3V j) + f (-ray3V j)) := by
 rw [← add_sum_erase _ _ (mem_univ (0 : Vec3))]; refine congrArg (f 0 + ·) ?_
 have h1 : ∑ y ∈ univ.erase (0 : Vec3), f y = ∑ y : Vec3, if y ≠ 0 then f y else 0 := by
  rw [← add_sum_erase _ _ (mem_univ (0 : Vec3))]; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  exact sum_congr rfl fun y hy => (ite_eq_left (mem_erase.mp hy).1).symm
 rw [h1]
 have hpt (y : Vec3) : (if y ≠ 0 then f y else 0) = (if isRay3 y then f y else 0) + (if isRay3 (-y) then f y else 0) := by
  by_cases h1 : isRay3 y
  · rw [ite_eq_left (isRay3_ne_zero h1), ite_eq_left h1, ite_eq_right (isRay3_not_neg h1), add_zero]
  · by_cases h2 : isRay3 (-y)
    · rw [ite_eq_left ((ne_zero_iff_ray3 y).mpr (Or.inr h2)), ite_eq_right h1, ite_eq_left h2, zero_add]
    · have hz : y = 0 := by by_contra hne; rcases (ne_zero_iff_ray3 y).mp hne with h | h; exact h1 h; exact h2 h
      rw [ite_eq_right (not_not.mpr hz), ite_eq_right h1, ite_eq_right h2, add_zero]
 simp_rw [hpt, sum_add_distrib]
 have hn : (∑ y : Vec3, if isRay3 (-y) then f y else 0) = ∑ y : Vec3, if isRay3 y then f (-y) else 0 := Fintype.sum_equiv (Equiv.neg Vec3) _ _ fun y => by simp
 rw [hn, sum_isRay3, sum_isRay3, ← sum_add_distrib]
private lemma trit_lt3 (x k : ℕ) : trit x k < 3 := mod_lt _ (by decide)
private lemma trit_foldr13 (f : ℕ -> ℕ) (hf : ∀ y, f y < 3) (j : Fin 13) : trit (rays13.foldr (fun y acc => Nat.add (f y) (Nat.shiftLeft acc 5)) 0) j.val = f (ray3N j) := by
 rw [foldr_pack5]; unfold trit; simp only [nMul, nShr, nAnd, nMod]
 rw [show (31 : ℕ) = 2 ^ 5 - 1 by decide, pL_lane 5 rays13.length j.val _ (fun r hr => by rw [dite_eq_left hr]; exact lt_trans (hf _) (by decide)) j.isLt]
 simp only [show j.val < rays13.length from j.isLt, ↓reduceDIte]; exact mod_eq_of_lt (hf _)
private lemma trit_chart {x : ℕ} (hx : x < 243) (j : Fin 13) : trit (chart x) j.val = vecDot x (radical5 (ray3N j)) := by
 have hP := P_spec; unfold chart; simp only [nAdd, nMul]; rw [hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2]
 have hrc : ∀ k, rayRadCoord k = pL 5 13 (fun t => if h : t < 13 then c5 (radical5 (ray3N ⟨t, h⟩)) k else 0) := fun k => by
  unfold rayRadCoord; rw [foldr_pack5]; refine sum_congr rfl fun t ht => ?_; have ht13 : t < 13 := mem_range.mp ht; simp only [show rays13.length = 13 from rfl, ht13, ↓reduceDIte]; rfl
 simp_rw [hrc, ← pL_mul, ← pL_add]; unfold trit; simp only [nMul, nShr, nAnd, nMod]
 have hlt : ∀ t < 13, v0 x * (if h : t < 13 then c5 (radical5 (ray3N ⟨t, h⟩)) 0 else 0) + (v1 x * (if h : t < 13 then c5 (radical5 (ray3N ⟨t, h⟩)) 1 else 0) +
   (v2 x * (if h : t < 13 then c5 (radical5 (ray3N ⟨t, h⟩)) 2 else 0) + (v3 x * (if h : t < 13 then c5 (radical5 (ray3N ⟨t, h⟩)) 3 else 0) +
    v4 x * (if h : t < 13 then c5 (radical5 (ray3N ⟨t, h⟩)) 4 else 0)))) < 2 ^ 5 := fun t ht => by
  simp only [ht, ↓reduceDIte]
  have := c5_lt hx 0; have := c5_lt hx 1; have := c5_lt hx 2; have := c5_lt hx 3; have := c5_lt hx 4
  have := c5_lt (rad5_lt (ray3N ⟨t, ht⟩)) 0; have := c5_lt (rad5_lt (ray3N ⟨t, ht⟩)) 1; have := c5_lt (rad5_lt (ray3N ⟨t, ht⟩)) 2
  have := c5_lt (rad5_lt (ray3N ⟨t, ht⟩)) 3; have := c5_lt (rad5_lt (ray3N ⟨t, ht⟩)) 4; unfold c5 at *; nlinarith
 rw [show (31 : ℕ) = 2 ^ 5 - 1 by decide, pL_lane 5 13 j.val _ hlt j.isLt]; simp only [j.isLt, ↓reduceDIte, c5, vecDot, nAdd, nMul, nMod]
private lemma trit_chart_K {x : ℕ} (hx : x < 243) (j : Fin 13) : (trit (chart x) j.val : K) = dec5 x ⬝ᵥ g5 (ray3V j) := by rw [trit_chart hx j, dec5_dot, dec5_rad5]; rfl
private lemma count13_ray3 (p : ℕ -> Bool) (q : Vec3 -> Prop) [∀ y, Decidable (isRay3 y ∧ q y)] (hiff : ∀ j : Fin 13, p j.val = true ↔ q (ray3V j)) :
 Nat.rec (motive := fun _ => ℕ) 0 (fun j r => bif p j then Nat.add r 1 else r) 13 = ∑ y : Vec3, if isRay3 y ∧ q y then 1 else 0 := by
 have hsum : ∀ n, Nat.rec (motive := fun _ => ℕ) 0 (fun j r => bif p j then Nat.add r 1 else r) n = ∑ j ∈ range n, if p j = true then 1 else 0 := fun n => by
  induction n with | zero => rfl | succ n ih =>
   change (bif p n then Nat.add (Nat.rec (motive := fun _ => ℕ) 0 (fun j r => bif p j then Nat.add r 1 else r) n) 1 else _) = _; rw [ih, sum_range_succ]; cases p n <;> simp
 rw [hsum 13, ← Fin.sum_univ_eq_sum_range,
  show (∑ y : Vec3, if isRay3 y ∧ q y then (1 : ℕ) else 0) = ∑ y : Vec3, if isRay3 y then (if isRay3 y ∧ q y then 1 else 0) else 0 from
   sum_congr rfl fun y _ => by by_cases hy : isRay3 y; rw [ite_eq_left hy]; rw [ite_eq_right hy, ite_eq_right (fun h => hy h.1)], sum_isRay3]
 refine sum_congr rfl fun j _ => ?_; have hj : isRay3 (ray3V j) := (isRay3_mem _).mpr ⟨j, rfl⟩
 by_cases hp : p j.val = true
 · rw [ite_eq_left hp, ite_eq_left ⟨hj, (hiff j).mp hp⟩]
 · rw [ite_eq_right hp, ite_eq_right (fun h => hp ((hiff j).mpr h.2))]

theorem zCount_eq_block5D {v : ℕ} (hv : v < 243) : zCount v = Block5D.zCount (dec5 v) := by
 unfold zCount Block5D.zCount; dsimp only
 exact count13_ray3 (fun j => Nat.beq (trit (chart v) j) 0) (fun y => dec5 v ⬝ᵥ g5 y = 0) fun j => by rw [qE, trit_chart hv j, vecDot_zero, dec5_rad5]; rfl

lemma checkTpl_ok {t : TplSpec} (h : checkTplSpec t = true) :
 t.h4 < 243 /\ t.s4 < 3 /\ t.h5 < 243 /\ t.s5 < 3 /\
 (∀ j : Fin 13, (trit t.hProj j.val : K) = mkLam t.l0 t.l1 t.l2 (ray3V j) ⬝ᵥ g5 (ray3V j)) /\
 (∀ j : Fin 13, (trit t.eProj j.val : K) = ray3V j ⬝ᵥ dec3 t.evec) /\ t.k0 = kappa (mkLam t.l0 t.l1 t.l2) /\ t.u0 = u0 (mkLam t.l0 t.l1 t.l2) (dec3 t.evec) := by
 unfold checkTplSpec at h; simp only [aT] at h; rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hh4, hs4⟩, hh5⟩, hs5⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hhp⟩, hep⟩, hk0⟩, hu0⟩
 have hH : ∀ j : Fin 13, (trit t.hProj j.val : K) = L t (ray3V j) ⬝ᵥ g5 (ray3V j) := fun j => by
  rw [qE.mp hhp, trit_foldr13 (fun y => vecDot (evalLin t.l0 t.l1 t.l2 y) (radical5 y)) (fun _ => mod_lt _ (by decide)) j, dec5_dot, dec5_evalLin, dec5_rad5]; rfl
 have hE : ∀ j : Fin 13, (trit t.eProj j.val : K) = ray3V j ⬝ᵥ dec3 t.evec := fun j => by
  rw [qE.mp hep, trit_foldr13 (fun y => dot3 t.evec y) (fun _ => mod_lt _ (by decide)) j, dec3_dot3]; rfl
 have hk0_eq : t.k0 = kappa (L t) := by
  rw [qE.mp hk0, ← qE.mp hhp]; unfold kappa Block5D.Q
  exact count13_ray3 (fun j => Nat.beq (trit t.hProj j) 0) (fun y => L t y ⬝ᵥ g5 y = 0) fun j => by rw [qE, ← hH j, zmZero (trit_lt3 _ _)]
 have hu0_eq : t.u0 = u0 (L t) (dec3 t.evec) := by
  rw [qE.mp hu0, ← qE.mp hhp, ← qE.mp hep]; unfold u0
  exact count13_ray3 (fun j => Nat.beq (trit t.hProj j) 0 && !(Nat.beq (trit t.eProj j) 0)) (fun y => L t y ⬝ᵥ g5 y = 0 ∧ y ⬝ᵥ dec3 t.evec ≠ 0) fun j => by
   rw [aT, not_eq_true', qE, beqF, ← hH j, ← hE j, zmZero (trit_lt3 _ _), ne_eq, ne_eq, zmZero (trit_lt3 _ _)]
 exact ⟨by have := bE.mp hh4; omega, by have := bE.mp hs4; omega, by have := bE.mp hh5; omega, by have := bE.mp hs5; omega, hH, hE, hk0_eq, hu0_eq⟩

private def tailC (h s k : ℕ) : ℕ := if k < 5 then negMod3 (c5 h k) else s % 3
lemma packTail_zero : packTail 0 0 = 0 := by decide
private lemma indexOf_lt (u : ℕ) : indexOf u < 243 := by
 unfold indexOf; simp only [nAdd, nMul]; have := trit_lt3 u 0; have := trit_lt3 u 1; have := trit_lt3 u 2; have := trit_lt3 u 3; have := trit_lt3 u 4; omega
private lemma dec5_indexOf (u : ℕ) : dec5 (indexOf u) = ![(trit u 0 : K), (trit u 1 : K), (trit u 2 : K), (trit u 3 : K), (trit u 4 : K)] := by
 have := trit_lt3 u 0; have := trit_lt3 u 1; have := trit_lt3 u 2; have := trit_lt3 u 3; have := trit_lt3 u 4
 have h0 : v0 (indexOf u) = trit u 0 := by unfold v0 indexOf; simp only [nAdd, nMul, nDiv]; omega
 have h1 : v1 (indexOf u) = trit u 1 := by unfold v1 indexOf; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h2 : v2 (indexOf u) = trit u 2 := by unfold v2 indexOf; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h3 : v3 (indexOf u) = trit u 3 := by unfold v3 indexOf; simp only [nAdd, nMul, nDiv, nMod]; omega
 have h4 : v4 (indexOf u) = trit u 4 := by unfold v4 indexOf; simp only [nAdd, nMul, nMod]; omega
 ext i; fin_cases i <;> simp [dec5, h0, h1, h2, h3, h4]
private lemma mark_eq (t : ℕ) : mark t = 4096 + (if ((t : K) ≠ 0) then 1 else 0) := by
 unfold mark; simp only [nMod]; have hiff : t % 3 = 0 ↔ (t : K) = 0 := by rw [← zmMod t, zmZero (mod_lt t (by decide))]
 cases hb : Nat.beq (t % 3) 0; simp [mt hiff.mpr (beqF.mp hb)]; simp [hiff.mp (qE.mp hb)]
private lemma mark_le (t : ℕ) : mark t <= 4097 := by rw [mark_eq]; split_ifs <;> omega
private def fTerm (cfg : Choices) (i col k : ℕ) : ℕ :=
 let u := packedLane cfg i; let g := trit (chart (indexOf u)) col; let h := trit cfg.h col; let e := trit cfg.e col; let phi := trit u 5
 (if k = 3 * col + (g + 3 - h) % 3 then mark (phi + e) else 0) + (if k = 3 * col + (g + h) % 3 then mark (phi + 3 - e) else 0)
private lemma w24_freq {cfg : Choices} (hs : cfg.signs <= 16) (j : Fin 13) (r : ℕ) (hr : r < 3) :
 word24 (frequencies cfg) (3 * j.val + r) = ∑ i ∈ range cfg.signs, fTerm cfg i j.val (3 * j.val + r) := by
 have hcell : ∀ x ph col, col < 13 -> cell x ph col = pL 24 39 (fun k => if k = 3 * col + x % 3 then mark ph else 0) := fun _ _ col hcol => by rw [pL_single 24 39 _ _ (by omega)]; rfl
 have hfreq : frequencies cfg = pL 24 39 (fun k => ∑ i ∈ range cfg.signs, ∑ col ∈ range 13, fTerm cfg i col k) := by
  unfold frequencies; dsimp only; simp only [nAdd]; rw [recSum, pL_sum]; refine sum_congr rfl fun i _ => ?_
  rw [recSum, pL_sum]; refine sum_congr rfl fun col hcol => ?_; unfold entries fTerm; dsimp only; simp only [nAdd, nSub]
  rw [hcell _ _ col (mem_range.mp hcol), hcell _ _ col (mem_range.mp hcol), ← pL_add]
 have hbd : ∀ k < 39, (∑ i ∈ range cfg.signs, ∑ col ∈ range 13, fTerm cfg i col k) < 2 ^ 24 := fun k _ => by
  have h2 : (∑ i ∈ range cfg.signs, ∑ col ∈ range 13, fTerm cfg i col k) <= ∑ _i ∈ range cfg.signs, ∑ _col ∈ range 13, (4097 + 4097) :=
   sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.add_le_add (by split_ifs; exact mark_le _; omega) (by split_ifs; exact mark_le _; omega)
  simp only [sum_const, card_range, smul_eq_mul] at h2; exact lt_of_le_of_lt (h2.trans (Nat.mul_le_mul_right _ hs)) (by decide)
 unfold word24; simp only [nMul, nShr, nAnd]
 rw [hfreq, show (16777215 : ℕ) = 2 ^ 24 - 1 by decide, pL_lane 24 39 (3 * j.val + r) _ hbd (by have := j.isLt; omega)]
 refine sum_congr rfl fun i _ => ?_; rw [sum_eq_single j.val]
 · intro col _ hne; unfold fTerm
   have h1 := mod_lt (trit (chart (indexOf (packedLane cfg i))) col + 3 - trit cfg.h col) (by decide : 0 < 3)
   have h2 := mod_lt (trit (chart (indexOf (packedLane cfg i))) col + trit cfg.h col) (by decide : 0 < 3)
   simp [show 3 * j.val + r ≠ 3 * col + (trit (chart (indexOf (packedLane cfg i))) col + 3 - trit cfg.h col) % 3 by omega,
    show 3 * j.val + r ≠ 3 * col + (trit (chart (indexOf (packedLane cfg i))) col + trit cfg.h col) % 3 by omega]
 · intro h; exact absurd (mem_range.mpr j.isLt) h
private lemma w24_orig {cfg : Choices} (hs : cfg.signs <= 16) {v : ℕ} (hv : v < 243) :
 word24 (origin cfg) v = ∑ i ∈ range cfg.signs, if v = indexOf (packedLane cfg i) then 81 * mark (trit (packedLane cfg i) 5) else 0 := by
 have ho : origin cfg = pL 24 243 (fun k => ∑ i ∈ range cfg.signs, if k = indexOf (packedLane cfg i) then 81 * mark (trit (packedLane cfg i) 5) else 0) := by
  unfold origin; dsimp only; simp only [nAdd, nMul, nShl]; rw [recSum, pL_sum]; exact sum_congr rfl fun _ _ => (pL_single 24 243 _ _ (indexOf_lt _)).symm
 have hbd : ∀ k < 243, (∑ i ∈ range cfg.signs, if k = indexOf (packedLane cfg i) then 81 * mark (trit (packedLane cfg i) 5) else 0) < 2 ^ 24 := fun k _ => by
  have h1 : (∑ i ∈ range cfg.signs, if k = indexOf (packedLane cfg i) then 81 * mark (trit (packedLane cfg i) 5) else 0) <= ∑ _i ∈ range cfg.signs, (81 * 4097) :=
   sum_le_sum fun _ _ => by split_ifs; exact Nat.mul_le_mul_left 81 (mark_le _); omega
  simp only [sum_const, card_range, smul_eq_mul] at h1; exact lt_of_le_of_lt (h1.trans (Nat.mul_le_mul_right _ hs)) (by decide)
 unfold word24; simp only [nMul, nShr, nAnd]; rw [ho, show (16777215 : ℕ) = 2 ^ 24 - 1 by decide, pL_lane 24 243 v _ hbd hv]
private lemma mark_ite {P1 P2 Q1 Q2 : Prop} [Decidable P1] [Decidable P2] [Decidable Q1] [Decidable Q2] (hP : P1 ↔ P2) (hQ : Q1 ↔ Q2) :
 (if P1 then 4096 + (if Q1 then 1 else 0) else 0) = 4096 * (if P2 then 1 else 0) + (if Q2 then (if P2 then 1 else 0) else 0) := by
 by_cases h1 : P1 <;> by_cases h2 : Q1
 · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hP.mp h1), ite_eq_left (hQ.mp h2)]
 · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (hP.mp h1), ite_eq_right (mt hQ.mpr h2)]
 · rw [ite_eq_right h1, ite_eq_right (mt hP.mpr h1)]; simp only [mul_zero, ite_self, add_zero]
 · rw [ite_eq_right h1, ite_eq_right (mt hP.mpr h1)]; simp only [mul_zero, ite_self, add_zero]
lemma runAt_eq_pb {n : ℕ} (t : TplSpec) (ht : checkTplSpec t = true)
 (H : Fin n -> Vec5) (sigma : Fin n -> K) (dig : Fin n) (cfg : Choices) (hs : cfg.signs <= 16)
 (hcfgH : cfg.h = t.hProj) (hcfgE : cfg.e = t.eProj) (eSign : Fin cfg.signs ≃ ({k : Fin n // dig < k} -> Bool))
 (hLane : ∀ i : Fin cfg.signs, dec5 (indexOf (packedLane cfg i.val)) = -tailSum H dig (eSign i) /\ (trit (packedLane cfg i.val) 5 : K) = tailPhase sigma dig (eSign i))
 {v : ℕ} (hv : v < 243) : runAt (frequencies cfg) (origin cfg) v = 4096 * pDigit (mkLam t.l0 t.l1 t.l2) H (dec5 v) dig + bDigit (mkLam t.l0 t.l1 t.l2) H (dec5 v) sigma (dec3 t.evec) dig := by
 have hsp := checkTpl_ok ht; have htritH := hsp.2.2.2.2.1; have htritE := hsp.2.2.2.2.2.1
 change Nat.rec (motive := fun _ => ℕ) (word24 (origin cfg) v) (fun j r => r + word24 (frequencies cfg) (3 * j + trit (chart v) j)) 13 = _
 rw [recAddSum, w24_orig hs hv, ← Fin.sum_univ_eq_sum_range (fun j => word24 (frequencies cfg) (3 * j + trit (chart v) j)) 13,
  sum_congr rfl fun j _ => w24_freq hs j (trit (chart v) j.val) (trit_lt3 _ _), sum_comm, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
 let lam := L t; let ev := dec3 t.evec
 have hterm (i : Fin cfg.signs) :
   (if v = indexOf (packedLane cfg i.val) then 81 * mark (trit (packedLane cfg i.val) 5) else 0) + ∑ j : Fin 13, fTerm cfg i.val j.val (3 * j.val + trit (chart v) j.val) =
   4096 * (∑ y : Vec3, eta lam (dec5 v + tailSum H dig (eSign i)) y) +
   (∑ y : Vec3, if tailPhase sigma dig (eSign i) + y ⬝ᵥ ev ≠ 0 then eta lam (dec5 v + tailSum H dig (eSign i)) y else 0) := by
  set u := packedLane cfg i.val; set T := tailSum H dig (eSign i); set ph := tailPhase sigma dig (eSign i)
  have hidx : dec5 (indexOf u) = -T := (hLane i).1; have hphi : (trit u 5 : K) = ph := (hLane i).2
  rw [sum_vec3, sum_vec3, mul_add, mul_sum]
  have h0 : (if v = indexOf u then 81 * mark (trit u 5) else 0) = 4096 * eta lam (dec5 v + T) 0 + (if ph + (0 : Vec3) ⬝ᵥ ev ≠ 0 then eta lam (dec5 v + T) 0 else 0) := by
   have hiff : v = indexOf u ↔ dec5 v + T = 0 := ⟨fun e => by rw [e, hidx, neg_add_cancel], fun s => dec5_inj hv (indexOf_lt u) (by rw [hidx]; exact eq_neg_of_add_eq_zero_left s)⟩
   unfold eta; rw [ite_eq_left rfl, zero_dotProduct, add_zero, mark_eq, hphi]
   by_cases hv0 : v = indexOf u
   · rw [ite_eq_left hv0, ite_eq_left (hiff.mp hv0)]
     by_cases hp : ph ≠ 0; · rw [ite_eq_left hp, ite_eq_left hp]
     · rw [ite_eq_right hp, ite_eq_right hp]
   · rw [ite_eq_right hv0, ite_eq_right (mt hiff.mpr hv0), mul_zero, ite_self, add_zero]
  rw [h0]
  have hray (j : Fin 13) : fTerm cfg i.val j.val (3 * j.val + trit (chart v) j.val) =
    (4096 * eta lam (dec5 v + T) (ray3V j) + (if ph + ray3V j ⬝ᵥ ev ≠ 0 then eta lam (dec5 v + T) (ray3V j) else 0)) +
    (4096 * eta lam (dec5 v + T) (-ray3V j) + (if ph + (-ray3V j) ⬝ᵥ ev ≠ 0 then eta lam (dec5 v + T) (-ray3V j) else 0)) := by
   set g := trit (chart (indexOf u)) j.val; set h := trit cfg.h j.val; set e := trit cfg.e j.val; set phi := trit u 5
   change (if 3 * j.val + trit (chart v) j.val = 3 * j.val + (g + 3 - h) % 3 then mark (phi + e) else 0) +
    (if 3 * j.val + trit (chart v) j.val = 3 * j.val + (g + h) % 3 then mark (phi + 3 - e) else 0) = _
   have hgK : (g : K) = -(T ⬝ᵥ g5 (ray3V j)) := by change (trit (chart (indexOf u)) j.val : K) = _; rw [trit_chart_K (indexOf_lt u) j, hidx, neg_dotProduct]
   have hhK : (h : K) = lam (ray3V j) ⬝ᵥ g5 (ray3V j) := by change (trit cfg.h j.val : K) = _; rw [hcfgH]; exact htritH j
   have heK : (e : K) = ray3V j ⬝ᵥ ev := by change (trit cfg.e j.val : K) = _; rw [hcfgE]; exact htritE j
   have hvK : (trit (chart v) j.val : K) = dec5 v ⬝ᵥ g5 (ray3V j) := trit_chart_K hv j
   have hleh : h <= g + 3 := by have := trit_lt3 cfg.h j.val; omega
   have hlee : e <= phi + 3 := by have := trit_lt3 cfg.e j.val; omega
   have hpos : trit (chart v) j.val = (g + 3 - h) % 3 ↔ (lam (ray3V j) + (dec5 v + T)) ⬝ᵥ g5 (ray3V j) = 0 := by
    rw [← zmEq (trit_lt3 _ _) (mod_lt _ (by decide)), zmMod, Nat.cast_sub hleh, Nat.cast_add, show ((3 : ℕ) : K) = 0 by decide, add_zero, hgK, hhK, hvK, add_dotProduct, add_dotProduct]
    exact ⟨fun s => by linear_combination s, fun s => by linear_combination s⟩
   have hneg : trit (chart v) j.val = (g + h) % 3 ↔ (lam (-ray3V j) + (dec5 v + T)) ⬝ᵥ g5 (-ray3V j) = 0 := by
    rw [← zmEq (trit_lt3 _ _) (mod_lt _ (by decide)), zmMod, Nat.cast_add, hgK, hhK, hvK, map_neg, g5_neg, add_dotProduct, neg_dotProduct, add_dotProduct]
    exact ⟨fun s => by linear_combination s, fun s => by linear_combination s⟩
   have hp1 : ((phi + e : ℕ) : K) = ph + ray3V j ⬝ᵥ ev := by rw [Nat.cast_add, hphi, heK]
   have hp2 : ((phi + 3 - e : ℕ) : K) = ph + (-ray3V j) ⬝ᵥ ev := by rw [Nat.cast_sub hlee, Nat.cast_add, show ((3 : ℕ) : K) = 0 by decide, add_zero, hphi, heK, neg_dotProduct]; ring
   have hne1 : ray3V j ≠ 0 := isRay3_ne_zero ((isRay3_mem _).mpr ⟨j, rfl⟩)
   unfold eta; rw [ite_eq_right hne1, ite_eq_right (neg_ne_zero.mpr hne1), mark_eq, mark_eq]
   exact congrArg₂ (· + ·) (mark_ite (Nat.add_left_cancel_iff.trans hpos) (by rw [hp1])) (mark_ite (Nat.add_left_cancel_iff.trans hneg) (by rw [hp2]))
  simp_rw [hray, mul_add, sum_add_distrib]; ring
 simp_rw [hterm, sum_add_distrib, ← mul_sum]; unfold pDigit bDigit
 exact congrArg₂ (· + ·) (congrArg (4096 * ·) (Fintype.sum_equiv eSign _ _ fun _ => rfl)) (Fintype.sum_equiv eSign _ _ fun _ => rfl)
lemma packedLane_ok (hP eP sInit h0 s0 h1 s1 h2 s2 h3 s3 sg i : ℕ) (hinit : sInit < 3) :
 let cfg : Choices := { h := hP, e := eP, init := sInit, a := packTail h0 s0, b := packTail h1 s1, c := packTail h2 s2, d := packTail h3 s3, signs := sg }
 dec5 (indexOf (packedLane cfg i)) = -((signAt i 0 : K) • dec5 h0 + (signAt i 1 : K) • dec5 h1 + (signAt i 2 : K) • dec5 h2 + (signAt i 3 : K) • dec5 h3) /\
 (trit (packedLane cfg i) 5 : K) = (sInit : K) + (signAt i 0 : K) * (s0 : K) + (signAt i 1 : K) * (s1 : K) + (signAt i 2 : K) * (s2 : K) + (signAt i 3 : K) * (s3 : K) := by
 intro cfg
 have hpt : ∀ h s, packTail h s = pL 5 6 (tailC h s) := fun h s => by
  unfold packTail pL; simp only [sum_range_succ, sum_range_zero, zero_add, nAdd, nShl, nMod, shiftLeft_eq]; dsimp only [tailC, c5]; norm_num; ring
 have hnm : ∀ a, (negMod3 a : K) = -(a : K) := fun a => by unfold negMod3; simp only [nMul, nMod]; rw [zmMod, Nat.cast_mul]; exact (by decide : ∀ x : K, ((2 : ℕ) : K) * x = -x) _
 have hpl : packedLane cfg i = pL 5 6 (fun k => (if k = 5 then sInit else 0) +
   (tailC h0 s0 k * signAt i 0 + (tailC h1 s1 k * signAt i 1 + (tailC h2 s2 k * signAt i 2 + tailC h3 s3 k * signAt i 3)))) := by
  unfold packedLane; dsimp only [cfg]; simp only [nAdd, nMul, nShl]; rw [hpt, hpt, hpt, hpt]
  have hm : ∀ (f : ℕ -> ℕ) c, pL 5 6 f * c = pL 5 6 (fun k => f k * c) := fun f c => by rw [Nat.mul_comm, ← pL_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [(pL_single 5 6 5 sInit (by decide)).symm, hm, hm, hm, hm, ← pL_add, ← pL_add, ← pL_add, ← pL_add]
 have hs : ∀ r, signAt i r <= 2 := fun r => by unfold signAt; simp only [nAdd, nAnd, nShr, and_one_is_mod]; omega
 have ht : ∀ h s k, tailC h s k < 3 := fun h s k => by unfold tailC negMod3; split_ifs <;> exact mod_lt _ (by decide)
 have hlt : ∀ k < 6, (if k = 5 then sInit else 0) + (tailC h0 s0 k * signAt i 0 + (tailC h1 s1 k * signAt i 1 + (tailC h2 s2 k * signAt i 2 + tailC h3 s3 k * signAt i 3))) < 2 ^ 5 := by
  intro k _; have := hs 0; have := hs 1; have := hs 2; have := hs 3; have := ht h0 s0 k; have := ht h1 s1 k; have := ht h2 s2 k; have := ht h3 s3 k; split_ifs <;> nlinarith
 have htr (k : ℕ) (hk : k < 6) : (trit (packedLane cfg i) k : K) = ((if k = 5 then sInit else 0) : K) +
   (tailC h0 s0 k : K) * (signAt i 0 : K) + (tailC h1 s1 k : K) * (signAt i 1 : K) + (tailC h2 s2 k : K) * (signAt i 2 : K) + (tailC h3 s3 k : K) * (signAt i 3 : K) := by
  unfold trit; simp only [nMul, nShr, nAnd, nMod]; rw [hpl, show (31 : ℕ) = 2 ^ 5 - 1 by decide, pL_lane 5 6 k _ hlt hk, zmMod]; push_cast; ring
 refine ⟨?_, ?_⟩
 · ext r; rw [dec5_indexOf]; have hrt := htr r.val (by omega)
   simp only [show r.val ≠ 5 by omega, ↓reduceIte, zero_add, tailC, r.isLt, hnm] at hrt
   have hrt' : (trit (packedLane cfg i) r.val : K) = -((signAt i 0 : K) * dec5 h0 r + (signAt i 1 : K) * dec5 h1 r + (signAt i 2 : K) * dec5 h2 r + (signAt i 3 : K) * dec5 h3 r) := by
    simp only [dec5_app]; rw [hrt]; ring
   fin_cases r <;> simpa using hrt'
 · rw [htr 5 (by decide)]; simp only [↓reduceIte, tailC, show ¬ (5 < 5) by decide, zmMod]; ring

-- Section 4: Compatibility Soundness (isCompat -> Compatible5)

private lemma coord2_lor (a b i : ℕ) : coord2 (a ||| b) i = coord2 a i ||| coord2 b i := by
 apply eq_of_testBit_eq; intro k; unfold coord2; simp only [nMul, nShr, nAnd, testBit_and, testBit_shiftRight, testBit_or]
 cases a.testBit (2 * i + k) <;> cases b.testBit (2 * i + k) <;> cases (3 : ℕ).testBit k <;> rfl
private lemma coord2_place2 {x : ℕ} (hx : x < 4) (s t : ℕ) : coord2 (place2 s x) t = if t = s then x else 0 := by
 apply eq_of_testBit_eq; intro k; unfold coord2 place2; simp only [nMul, nShr, nShl, nAnd, testBit_and, testBit_shiftRight, testBit_shiftLeft]
 rw [show (3 : ℕ).testBit k = decide (k < 2) by rw [show (3 : ℕ) = 2 ^ 2 - 1 by decide, testBit_two_pow_sub_one]]
 by_cases hk : k < 2
 · rw [decide_eq_true hk, Bool.and_true]; by_cases hts : t = s
   · subst hts; simp [show 2 * t <= 2 * t + k by omega, show 2 * t + k - 2 * t = k by omega]
   · rw [ite_eq_right hts, zero_testBit]; by_cases hle : 2 * s <= 2 * t + k
     · simp [hle, testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 <= 2 * t + k - 2 * s)))]
     · simp [hle]
 · rw [decide_eq_false hk, Bool.and_false]; split_ifs
   · exact (testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 <= k)))).symm
   · exact (zero_testBit k).symm
private lemma coord2_vec2 {v : ℕ} (hv : v < 243) (i : Fin 5) : coord2 (vec2 v) i.val = c5 v i.val := by
 have h : vec2 v = pL 2 5 (c5 v) := by unfold vec2 pL; simp only [sum_range_succ, sum_range_zero, zero_add, c5, nAdd, nShl, shiftLeft_eq]; ring
 unfold coord2; simp only [nMul, nShr, nAnd]; rw [h, show (3 : ℕ) = 2 ^ 2 - 1 by decide]
 exact pL_lane 2 5 i.val (c5 v) (fun k _ => lt_trans (c5_lt hv k) (by decide)) i.isLt
private def dec2_5 (a : ℕ) : Vec5 := fun i => (coord2 a i.val : K)
private def dec2_3 (a : ℕ) : Vec3 := fun i => (coord2 a i.val : K)
private lemma dec2_5_vec2 {v : ℕ} (hv : v < 243) : dec2_5 (vec2 v) = dec5 v := by ext i; unfold dec2_5; rw [coord2_vec2 hv i, dec5_app]
private lemma fieldSub_K {x y : ℕ} (hy : y <= 6) : (fieldSub x y : K) = (x : K) - (y : K) := by
 unfold fieldSub; simp only [nAdd, nSub, nMod]; rw [zmMod, Nat.cast_sub (by omega : y <= 6 + x), Nat.cast_add, show ((6 : ℕ) : K) = 0 by decide, zero_add]
private lemma det2_K {a b : ℕ} (ha : ∀ t < 5, coord2 a t < 3) (hb : ∀ t < 5, coord2 b t < 3) (i j : Fin 5) :
 (det2 a b i.val j.val : K) = Block5D.det2 (dec2_5 a) (dec2_5 b) i j := by
 unfold det2 Block5D.det2 dec2_5; simp only [nMul]; rw [fieldSub_K (by have := hb i.val i.isLt; have := ha j.val j.isLt; nlinarith), Nat.cast_mul, Nat.cast_mul]
private lemma det2_lt3 (a b i j : ℕ) : det2 a b i j < 3 := mod_lt _ (by decide)
private lemma column_lt3 {a b : ℕ} (i j k : Fin 5) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) {q : ℕ} (hq : q < 3) (t : ℕ) : coord2 (column a b i.val j.val q k.val) t < 3 := by
 unfold column; simp only [nOr]; rw [coord2_lor, coord2_lor, coord2_place2 (lt_trans hq (by decide)), coord2_place2 (lt_trans (det2_lt3 a b j.val k.val) (by decide)), coord2_place2 (lt_trans (det2_lt3 a b k.val i.val) (by decide))]
 have h1 := Fin.val_ne_of_ne hij; have h2 := Fin.val_ne_of_ne hki; have h3 := Fin.val_ne_of_ne hkj
 by_cases htk : t = k.val; subst htk; simp [h2, h3, hq]
 · by_cases hti : t = i.val; subst hti; simp [htk, h1, det2_lt3]
   · by_cases htj : t = j.val; subst htj; simp [htk, hti, det2_lt3]
     · simp [htk, hti, htj]
private lemma dec2_5_col {a b : ℕ} (ha : ∀ t < 5, coord2 a t < 3) (hb : ∀ t < 5, coord2 b t < 3) (i j k : Fin 5) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
 dec2_5 (column a b i.val j.val (det2 a b i.val j.val) k.val) = minorCol (dec2_5 a) (dec2_5 b) i j k := by
 ext t; unfold dec2_5 column minorCol; simp only [nOr]
 rw [coord2_lor, coord2_lor, coord2_place2 (lt_trans (det2_lt3 a b i.val j.val) (by decide)), coord2_place2 (lt_trans (det2_lt3 a b j.val k.val) (by decide)), coord2_place2 (lt_trans (det2_lt3 a b k.val i.val) (by decide))]
 have h1 := Fin.val_ne_of_ne hij; have h2 := Fin.val_ne_of_ne hki; have h3 := Fin.val_ne_of_ne hkj
 by_cases htk : t = k; · subst htk; simp [h2, h3, det2_K ha hb]; rfl
 · by_cases hti : t = i; · subst hti; simp [htk, Fin.val_ne_of_ne htk, h1, det2_K ha hb]; rfl
   · by_cases htj : t = j; · subst htj; simp [htk, hti, Fin.val_ne_of_ne htk, Fin.val_ne_of_ne hti, det2_K ha hb]; rfl
     · simp [htk, hti, htj, Fin.val_ne_of_ne htk, Fin.val_ne_of_ne hti, Fin.val_ne_of_ne htj]
private lemma res_lane (a b t : ℕ) (ht : t < 3) :
 coord2 (restricted a b) t = match t with | 0 => fieldSub (det2 a b 0 1) (det2 a b 2 4) | 1 => fieldSub (det2 a b 1 3 + det2 a b 1 4) (det2 a b 0 2) | _ => fieldSub (det2 a b 1 2) (det2 a b 0 3) := by
 let f : ℕ -> ℕ := fun | 0 => fieldSub (det2 a b 0 1) (det2 a b 2 4) | 1 => fieldSub (det2 a b 1 3 + det2 a b 1 4) (det2 a b 0 2) | _ => fieldSub (det2 a b 1 2) (det2 a b 0 3)
 have hpk : restricted a b = pL 2 3 f := by unfold restricted pL place2; simp only [sum_range_succ, sum_range_zero, zero_add, nAdd, nMul, nShl, shiftLeft_eq, f]; ring
 unfold coord2; simp only [nMul, nShr, nAnd]; rw [hpk]
 have h := pL_lane 2 3 t f (fun k _ => by rcases k with _ | _ | _ <;> exact lt_trans (mod_lt _ (by decide)) (by decide)) ht
 rw [show (2 ^ 2 - 1 : ℕ) = 3 by decide] at h; rcases t with _ | _ | _ <;> exact h
private lemma res_lt3 (a b t : ℕ) (ht : t < 3) : coord2 (restricted a b) t < 3 := by rw [res_lane a b t ht]; rcases t with _ | _ | _ <;> exact mod_lt _ (by decide)
private lemma dec2_3_res {a b : ℕ} (ha : ∀ t < 5, coord2 a t < 3) (hb : ∀ t < 5, coord2 b t < 3) : dec2_3 (restricted a b) = form3 (dec2_5 a) (dec2_5 b) := by
 have hle : ∀ i j, det2 a b i j <= 6 := fun _ _ => Nat.le_of_lt (lt_trans (mod_lt _ (by decide)) (by decide))
 ext t; unfold dec2_3; rw [res_lane a b t.val t.isLt]; fin_cases t
 · change (fieldSub (det2 a b 0 1) (det2 a b 2 4) : K) = _; rw [fieldSub_K (hle 2 4), show (det2 a b 0 1 : K) = _ from det2_K ha hb 0 1, show (det2 a b 2 4 : K) = _ from det2_K ha hb 2 4]; simp [form3, Block5D.det2]; ring
 · change (fieldSub (det2 a b 1 3 + det2 a b 1 4) (det2 a b 0 2) : K) = _; rw [fieldSub_K (hle 0 2), Nat.cast_add, show (det2 a b 1 3 : K) = _ from det2_K ha hb 1 3, show (det2 a b 1 4 : K) = _ from det2_K ha hb 1 4, show (det2 a b 0 2 : K) = _ from det2_K ha hb 0 2]; simp [form3, Block5D.det2]; ring
 · change (fieldSub (det2 a b 1 2) (det2 a b 0 3) : K) = _; rw [fieldSub_K (hle 0 3), show (det2 a b 1 2 : K) = _ from det2_K ha hb 1 2, show (det2 a b 0 3 : K) = _ from det2_K ha hb 0 3]; simp [form3, Block5D.det2]; ring
private lemma det3_K {a b c : ℕ} (hb : ∀ t < 3, coord2 b t < 3) (hc : ∀ t < 3, coord2 c t < 3) : (determinant a b c : K) = det3 (dec2_3 a) (dec2_3 b) (dec2_3 c) := by
 unfold determinant det3 dec2_3; simp only [nAdd, nMul, nMod, Fin.val_zero, Fin.val_one, Fin.val_two]; rw [zmMod]; push_cast
 have hd (i j : Fin 3) : (det2 b c i.val j.val : K) = (coord2 b i.val : K) * (coord2 c j.val : K) - (coord2 c i.val : K) * (coord2 b j.val : K) := by
  unfold det2; simp only [nMul]; rw [fieldSub_K (by have := hc i.val i.isLt; have := hb j.val j.isLt; nlinarith), Nat.cast_mul, Nat.cast_mul]
 have h12 := hd 1 2; have h20 := hd 2 0; have h01 := hd 0 1; simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h12 h20 h01; rw [h12, h20, h01]; ring
private lemma pivots10_ok (idx : Fin 10) :
 let p := pivots10 >>> (15 * idx.val); let i := digit3 p 0; let j := digit3 p 3; let k0 := digit3 p 6; let k1 := digit3 p 9; let k2 := digit3 p 12
 i < 5 /\ j < 5 /\ k0 < 5 /\ k1 < 5 /\ k2 < 5 /\ i ≠ j /\ k0 ≠ i /\ k0 ≠ j /\ k1 ≠ i /\ k1 ≠ j /\ k2 ≠ i /\ k2 ≠ j := by revert idx; decide

theorem isCompat_sound {a b : ℕ} (ha : a < 243) (hb : b < 243) (h : isCompat a b = true) :
    Block5D.Compatible5 (dec5 a) (dec5 b) := by
 unfold isCompat isCompat2 at h; set idx := findPivot (vec2 a) (vec2 b)
 by_cases hidx : idx <= 9
 · simp only [bE.mpr hidx, cT] at h; unfold checkWithPivot at h
   rcases pivots10_ok ⟨idx, by omega⟩ with ⟨hi, hj, hk0, hk1, hk2, hij, hk0i, hk0j, hk1i, hk1j, hk2i, hk2j⟩
   set p := pivots10 >>> (15 * idx); set i : Fin 5 := ⟨digit3 p 0, hi⟩; set j : Fin 5 := ⟨digit3 p 3, hj⟩
   set k0 : Fin 5 := ⟨digit3 p 6, hk0⟩; set k1 : Fin 5 := ⟨digit3 p 9, hk1⟩; set k2 : Fin 5 := ⟨digit3 p 12, hk2⟩
   set q := det2 (vec2 a) (vec2 b) i.val j.val
   set c0 := column (vec2 a) (vec2 b) i.val j.val q k0.val; set c1 := column (vec2 a) (vec2 b) i.val j.val q k1.val; set c2 := column (vec2 a) (vec2 b) i.val j.val q k2.val
   change (bif Nat.beq q 0 then false else !(Nat.beq (determinant (restricted c0 c1) (restricted c0 c2) (restricted c1 c2)) 0)) = true at h
   have hqb : Nat.beq q 0 = false := by cases hc : Nat.beq q 0; rfl; simp [hc] at h
   have hqne := beqF.mp hqb; simp only [hqb, cF, not_eq_true'] at h; have hdne := beqF.mp h
   have ha3 : ∀ t < 5, coord2 (vec2 a) t < 3 := fun t ht => by rw [coord2_vec2 ha ⟨t, ht⟩]; exact c5_lt ha t
   have hb3 : ∀ t < 5, coord2 (vec2 b) t < 3 := fun t ht => by rw [coord2_vec2 hb ⟨t, ht⟩]; exact c5_lt hb t
   have hij' : i ≠ j := Fin.ne_of_val_ne hij
   have hk0' : k0 ≠ i /\ k0 ≠ j := ⟨Fin.ne_of_val_ne hk0i, Fin.ne_of_val_ne hk0j⟩
   have hk1' : k1 ≠ i /\ k1 ≠ j := ⟨Fin.ne_of_val_ne hk1i, Fin.ne_of_val_ne hk1j⟩
   have hk2' : k2 ≠ i /\ k2 ≠ j := ⟨Fin.ne_of_val_ne hk2i, Fin.ne_of_val_ne hk2j⟩
   have hqK : Block5D.det2 (dec5 a) (dec5 b) i j ≠ 0 := by rw [← dec2_5_vec2 ha, ← dec2_5_vec2 hb, ← det2_K ha3 hb3 i j]; exact fun hz => hqne ((zmZero (mod_lt _ (by decide))).mp hz)
   have hc3 (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) : ∀ t < 5, coord2 (column (vec2 a) (vec2 b) i.val j.val q k.val) t < 3 := fun t _ => column_lt3 i j k hij' hki hkj (mod_lt _ (by decide)) t
   refine compatible5_of_minor_det hij' hk0' hk1' hk2' hqK ?_
   rw [← dec2_5_vec2 ha, ← dec2_5_vec2 hb, ← dec2_5_col ha3 hb3 i j k0 hij' hk0'.1 hk0'.2, ← dec2_5_col ha3 hb3 i j k1 hij' hk1'.1 hk1'.2, ← dec2_5_col ha3 hb3 i j k2 hij' hk2'.1 hk2'.2,
    ← dec2_3_res (hc3 k0 hk0'.1 hk0'.2) (hc3 k1 hk1'.1 hk1'.2), ← dec2_3_res (hc3 k0 hk0'.1 hk0'.2) (hc3 k2 hk2'.1 hk2'.2),
    ← dec2_3_res (hc3 k1 hk1'.1 hk1'.2) (hc3 k2 hk2'.1 hk2'.2), ← det3_K (res_lt3 _ _) (res_lt3 _ _)]
   exact fun hz => hdne ((zmZero (mod_lt _ (by decide))).mp hz)
 · simp [bleF hidx] at h

private lemma tbCompatRow (a r : ℕ) (hr : r < 121) : (compatRow a).testBit r = true ↔ isCompat a (rays121[r]'(by rw [show rays121.length = 121 from rfl]; exact hr)) = true := by
 have haux : ∀ (a2 : ℕ) (bs : List ℕ) (r : ℕ), (compatRowAux a2 bs).testBit r = true ↔ ∃ hr : r < bs.length, isCompat2 a2 bs[r] = true := fun a2 bs => by
  induction bs with | nil => intro r; simp [compatRowAux] | cons b2 bs ih =>
   intro r; unfold compatRowAux; dsimp only; simp only [nAdd, nShl]
   rw [show (bif isCompat2 a2 b2 then 1 else 0) + (compatRowAux a2 bs <<< 1) = (if isCompat2 a2 b2 = true then 1 else 0) + compatRowAux a2 bs * 2 ^ 1 by rw [shiftLeft_eq, pow_one]; cases isCompat2 a2 b2 <;> simp,
    tbAddPow (by split_ifs <;> decide : (if isCompat2 a2 b2 = true then 1 else 0) < 2 ^ 1)]
   cases r with
   | zero => simp only [↓reduceIte, List.length_cons, Nat.zero_lt_succ, List.getElem_cons_zero, exists_const]; cases isCompat2 a2 b2 <;> simp
   | succ r => simp only [show ¬ (r + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel, ih, List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
 unfold compatRow; rw [haux]; simp only [rays121Vec2, List.length_map, show rays121.length = 121 from rfl, hr, List.getElem_map]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨trivial, h⟩⟩
private lemma findRow_ok {a r : ℕ} (xs rs : List ℕ) (hok : checkCompatRowsAux xs rs = true) (hbit : (findRow a xs rs).testBit r = true) : findRow a xs rs = compatRow a := by
 induction xs generalizing rs with | nil => simp [findRow] at hbit | cons x xs ih =>
  cases rs with | nil => simp [checkCompatRowsAux] at hok | cons row rs =>
   simp only [checkCompatRowsAux, aT] at hok; unfold findRow at hbit ⊢; cases hxa : Nat.beq x a
   · simp only [hxa, cF] at hbit ⊢; exact ih rs hok.2 hbit
   · simp only [hxa, cT] at hbit ⊢; have hxe := qE.mp hxa; subst hxe; exact (qE.mp hok.1).symm
private lemma rays121_all_lt : rays121.all (fun d => Nat.ble d 242) = true := by decide
lemma rays121_lt (r : ℕ) (hr : r < 121) : rays121[r]'(by rw [show rays121.length = 121 from rfl]; exact hr) < 243 := by
 have hlt : r < rays121.length := by rw [show rays121.length = 121 from rfl]; exact hr
 have := bE.mp (List.all_eq_true.mp rays121_all_lt rays121[r] (List.getElem_mem hlt)); omega
private lemma colsMatch_ok {cols w : ℕ} {As : List ℕ} {i0 : ℕ} (h : colsMatchRowsAux cols w As i0 = true)
 {i r : ℕ} (hi : i < As.length) (hr : r < 121) : (colAt cols w r).testBit (i0 + i) = (findRow As[i] AUnion compatRows).testBit r := by
 induction As generalizing i0 i with | nil => simp at hi | cons a As ih =>
  unfold colsMatchRowsAux at h; rw [aT] at h; cases i with
  | zero =>
   simp only [Nat.add_zero, List.getElem_cons_zero]; have h1 := h.1; generalize findRow a AUnion compatRows = row at h1 ⊢
   have heq := qE.mp ((recAnd 121 (fun r' => Nat.beq (Nat.land (Nat.shiftRight (colAt cols w r') i0) 1) (Nat.land (Nat.shiftRight row r') 1))).mp h1 r hr)
   simp only [nShr, nAnd] at heq
   have htb (x k : ℕ) : ((x >>> k) &&& 1) = if x.testBit k then 1 else 0 := by rw [Nat.testBit, and_comm 1, and_one_is_mod]; rcases mod_two_eq_zero_or_one (x >>> k) with h0 | h0 <;> simp [h0]
   rw [htb, htb] at heq; cases h1' : (colAt cols w r).testBit i0 <;> cases h2 : row.testBit r <;> simp_all
  | succ i => simp only [List.getElem_cons_succ]; have := ih h.2 (Nat.lt_of_succ_lt_succ hi); rwa [show i0 + 1 + i = i0 + (i + 1) by omega] at this
lemma allD4_ok {xs : List ℕ} (h : allD4 xs = true) {d : ℕ} (hd : d ∈ xs) : d < 243 /\ dec5 d ≠ 0 /\ Block5D.zCount (dec5 d) = 4 := by
 have h1 := List.all_eq_true.mp h d hd; rw [aT] at h1
 have hlt : d < 243 := by unfold isRay5 at h1; rw [aT] at h1; have := bE.mp h1.1.1; omega
 have hne : dec5 d ≠ 0 := fun hz => by have hd0 : d = 0 := dec5_inj hlt (by decide) (hz.trans dec5_zero.symm); subst hd0; exact Bool.noConfusion h1.1
 exact ⟨hlt, hne, by rw [← zCount_eq_block5D hlt]; exact qE.mp h1.2⟩
lemma colAt_compat {cols w : ℕ} {As : List ℕ} (hm : colsMatchRowsAux cols w As 0 = true) (ha : allD4 As = true)
 {i r : ℕ} (hi : i < As.length) (hr : r < 121) (hb : (colAt cols w r).testBit i = true) :
 Compatible5 (dec5 As[i]) (dec5 (rays121[r]'(by rw [show rays121.length = 121 from rfl]; exact hr))) := by
 have heq := colsMatch_ok hm hi hr; simp only [Nat.zero_add, hb] at heq
 have hcb : (compatRow As[i]).testBit r = true := by rw [← findRow_ok AUnion compatRows compatRows_ok heq.symm]; exact heq.symm
 exact isCompat_sound (allD4_ok ha (List.getElem_mem hi)).1 (rays121_lt r hr) ((tbCompatRow As[i] r hr).mp hcb)
lemma compat5_negL {d1 d2 : Vec5} (h : Compatible5 d1 d2) : Compatible5 (-d1) d2 := by
 have h2 : (-d1) = (2 : K) • d1 := by ext i; exact (by decide : ∀ x : K, -x = (2 : K) * x) _
 rw [h2, ← one_smul K d2]; exact h.smul (by decide) one_ne_zero
lemma compat5_negR {d1 d2 : Vec5} (h : Compatible5 d1 d2) : Compatible5 d1 (-d2) := (compat5_negL h.symm).symm
lemma tbSymMask {xs : List ℕ} {d : ℕ} (h : (symMask xs).testBit d = true) : ∃ (i : ℕ) (hi : i < xs.length), d = xs[i] \/ d = vecNeg xs[i] := by
 unfold symMask at h; simp only [nOr, nShl] at h
 obtain ⟨x, hx, hb⟩ := (foldOrBit xs (fun a => (1 <<< a) ||| (1 <<< vecNeg a)) d).mp h; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
 rw [testBit_or, or_eq_true, testBit_shiftLeft, testBit_shiftLeft] at hb
 rcases hb with h1 | h2
 · rw [aT, decide_eq_true_eq, testBit_one_eq_true_iff_self_eq_zero] at h1; exact ⟨i, hi, Or.inl (by omega)⟩
 · rw [aT, decide_eq_true_eq, testBit_one_eq_true_iff_self_eq_zero] at h2; exact ⟨i, hi, Or.inr (by omega)⟩


end OddSpectrum.Join
