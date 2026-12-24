import Conjectures.Kourovka.OddClassSpectrum.Join.ProofBase
import Conjectures.Kourovka.OddClassSpectrum.Join.Chain01
import Conjectures.Kourovka.OddClassSpectrum.Join.Chain02
import Conjectures.Kourovka.OddClassSpectrum.Join.Chain03
import Conjectures.Kourovka.OddClassSpectrum.Join.Chain04
import Conjectures.Kourovka.OddClassSpectrum.Join.Chain05

namespace OddSpectrum.Join

open Finset
open Block5D (K Vec3 Vec5 g5 g5_neg eta kappa u0 pDigit bDigit tailSum tailPhase Compatible5 det3 form3 minorCol signK blockA4 blockJ4 blockA5 blockJ5 isRay3 isRay3_ne_zero isRay3_not_neg ne_zero_iff_ray3 card_vec3 zCount_neg compatible5_of_minor_det hasCount_block4 hasCount_block5)
open Nat (testBit_or testBit_and testBit_shiftLeft testBit_shiftRight testBit_two_pow_sub_one testBit_one_eq_true_iff_self_eq_zero testBit_lt_two_pow zero_testBit and_comm and_one_is_mod mod_two_eq_zero_or_one mod_eq_of_lt mod_lt div_add_mod shiftLeft_eq shiftRight_eq_div_pow eq_of_testBit_eq)
open Bool (or_eq_true not_eq_true')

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
private abbrev L (t : TplSpec) := mkLam t.l0 t.l1 t.l2
private abbrev R (c : Choices) := runAt (frequencies c) (origin c)

-- Section 5: 2759-Stride Engine, High Digits, Bank Exports, Shapes

private lemma signAt_signK (i r : ℕ) : (signAt i r : K) = signK (!i.testBit r) := by
 unfold signAt signK; simp only [nAdd, nAnd, nShr]; rw [Nat.testBit, and_comm 1, and_one_is_mod]; rcases mod_two_eq_zero_or_one (i >>> r) with h | h <;> simp [h]
private def finPow2Equiv (m : ℕ) : Fin (2 ^ m) ≃ (Fin m -> Bool) where
 toFun i r := !i.val.testBit r.val
 invFun f := ⟨pL 1 m (fun r => if h : r < m then (if f ⟨r, h⟩ then 0 else 1) else 0), (pL_lt 1 m _ (fun r _ => by split_ifs <;> decide)).trans_eq (by rw [Nat.one_mul])⟩
 left_inv i := by
  apply Fin.ext; apply eq_of_testBit_eq; intro k
  let g := fun r => if r < m then (if !i.val.testBit r then 0 else 1) else 0
  have hlt : pL 1 m g < 2 ^ m := (pL_lt 1 m g (fun r _ => by dsimp only [g]; split_ifs <;> decide)).trans_eq (by rw [Nat.one_mul])
  change (pL 1 m g).testBit k = i.val.testBit k
  by_cases hk : k < m
  · have hl := pL_lane 1 m k g (fun r _ => by dsimp only [g]; split_ifs <;> decide) hk
    simp only [Nat.one_mul, show (2 ^ 1 - 1 : ℕ) = 1 by decide, g, hk, ↓reduceIte] at hl; rw [Nat.testBit, and_comm 1, hl]; cases i.val.testBit k <;> rfl
  · rw [testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))),
     testBit_lt_two_pow (lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk)))]
 right_inv f := by
  funext r; let g := fun k => if h : k < m then (if f ⟨k, h⟩ then 0 else 1) else 0
  have hl := pL_lane 1 m r.val g (fun k _ => by dsimp only [g]; split_ifs <;> decide) r.isLt
  simp only [Nat.one_mul, show (2 ^ 1 - 1 : ℕ) = 1 by decide, g, r.isLt, ↓reduceDIte] at hl; change (!(pL 1 m g).testBit r.val) = f r; rw [Nat.testBit, and_comm 1, hl]; cases f r <;> rfl
private def tailIdxEquiv (n : ℕ) (dig : Fin n) : Fin (n - 1 - dig.val) ≃ {k : Fin n // dig < k} where
 toFun j := ⟨⟨dig.val + 1 + j.val, by have := j.isLt; omega⟩, show dig.val < dig.val + 1 + j.val by omega⟩
 invFun k := ⟨k.val.val - dig.val - 1, by have := k.val.isLt; have : dig.val < k.val.val := k.property; omega⟩
 left_inv j := Fin.ext (by dsimp only; omega)
 right_inv k := Subtype.ext (Fin.ext (by dsimp only; have : dig.val < k.val.val := k.property; omega))
private def tailSignEquiv (n : ℕ) (dig : Fin n) : Fin (2 ^ (n - 1 - dig.val)) ≃ ({k : Fin n // dig < k} -> Bool) :=
 (finPow2Equiv (n - 1 - dig.val)).trans (Equiv.arrowCongr (tailIdxEquiv n dig) (Equiv.refl Bool))
private def tailH {n : ℕ} (H : Fin n -> Vec5) (dig : Fin n) (r : ℕ) : Vec5 := if h : dig.val + 1 + r < n then H ⟨dig.val + 1 + r, h⟩ else 0
private def tailS {n : ℕ} (sigma : Fin n -> K) (dig : Fin n) (r : ℕ) : K := if h : dig.val + 1 + r < n then sigma ⟨dig.val + 1 + r, h⟩ else 0
private lemma sum_gt_fin {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n <= 5) (dig : Fin n) (f : {k : Fin n // dig < k} -> M) :
 (∑ k : Fin n, if h : dig < k then f ⟨k, h⟩ else 0) = ∑ r ∈ range 4, if h : dig.val + 1 + r < n then f ⟨⟨dig.val + 1 + r, h⟩, show dig.val < dig.val + 1 + r by omega⟩ else 0 := by
 let g : ℕ -> M := fun k => if hk : k < n then (if h : dig < ⟨k, hk⟩ then f ⟨⟨k, hk⟩, h⟩ else 0) else 0
 have h1 : (∑ k : Fin n, if h : dig < k then f ⟨k, h⟩ else 0) = ∑ k : Fin n, g k.val := sum_congr rfl fun k _ => by simp only [g, k.isLt, ↓reduceDIte]
 rw [h1, Fin.sum_univ_eq_sum_range, ← sum_range_add_sum_Ico _ (show dig.val + 1 <= n by omega)]
 have hlo : ∑ k ∈ range (dig.val + 1), g k = 0 := sum_eq_zero fun k hk => by
  have hk' := mem_range.mp hk; dsimp only [g]; split_ifs with h1 h2; exact absurd (show dig.val < k from h2) (by omega); rfl; rfl
 rw [hlo, zero_add, sum_Ico_eq_sum_range, ← sum_range_add_sum_Ico _ (show n - (dig.val + 1) <= 4 by omega)]
 have hhi : ∑ r ∈ Ico (n - (dig.val + 1)) 4, (if h : dig.val + 1 + r < n then f ⟨⟨dig.val + 1 + r, h⟩, show dig.val < dig.val + 1 + r by omega⟩ else 0) = 0 :=
  sum_eq_zero fun r hr => dite_eq_right (by have := (mem_Ico.mp hr).1; omega)
 rw [hhi, add_zero]; refine sum_congr rfl fun r hr => ?_
 have hlt : dig.val + 1 + r < n := by have := mem_range.mp hr; omega
 have hgt : dig < ⟨dig.val + 1 + r, hlt⟩ := show dig.val < dig.val + 1 + r by omega
 dsimp only [g]; rw [dite_eq_left hlt, dite_eq_left hgt, dite_eq_left hlt]
private lemma runAt_mk {n : ℕ} (hn : n <= 5) (t : TplSpec) (ht : checkTplSpec t = true)
 (H : Fin n -> Vec5) (sigma : Fin n -> K) (dig : Fin n) (cfg : Choices) (sInit h0 s0 h1 s1 h2 s2 h3 s3 : ℕ)
 (hcfg : cfg = { h := t.hProj, e := t.eProj, init := sInit, a := packTail h0 s0, b := packTail h1 s1, c := packTail h2 s2, d := packTail h3 s3, signs := 2 ^ (n - 1 - dig.val) })
 (hinit : sInit < 3) (hsig : (sInit : K) = sigma dig)
 (hH0 : dec5 h0 = tailH H dig 0) (hH1 : dec5 h1 = tailH H dig 1) (hH2 : dec5 h2 = tailH H dig 2) (hH3 : dec5 h3 = tailH H dig 3)
 (hS0 : (s0 : K) = tailS sigma dig 0) (hS1 : (s1 : K) = tailS sigma dig 1) (hS2 : (s2 : K) = tailS sigma dig 2) (hS3 : (s3 : K) = tailS sigma dig 3)
 {v : ℕ} (hv : v < 243) : R cfg v = 4096 * pDigit (L t) H (dec5 v) dig + bDigit (L t) H (dec5 v) sigma (dec3 t.evec) dig := by
 let cfg0 : Choices := { h := t.hProj, e := t.eProj, init := sInit, a := packTail h0 s0, b := packTail h1 s1, c := packTail h2 s2, d := packTail h3 s3, signs := 2 ^ (n - 1 - dig.val) }
 rw [hcfg]; change R cfg0 v = _
 refine runAt_eq_pb t ht H sigma dig cfg0 ((Nat.pow_le_pow_right (by decide) (by omega : n - 1 - dig.val <= 4)).trans (by decide)) rfl rfl (tailSignEquiv n dig) (fun i => ?_) hv
 have hp := packedLane_ok t.hProj t.eProj sInit h0 s0 h1 s1 h2 s2 h3 s3 (2 ^ (n - 1 - dig.val)) i.val hinit
 have hsg (r : ℕ) (h : dig.val + 1 + r < n) : signK (tailSignEquiv n dig i ⟨⟨dig.val + 1 + r, h⟩, show dig.val < dig.val + 1 + r by omega⟩) = (signAt i.val r : K) :=
  (signAt_signK i.val (dig.val + 1 + r - dig.val - 1)).symm.trans (by rw [show dig.val + 1 + r - dig.val - 1 = r by omega])
 refine ⟨?_, ?_⟩
 · rw [hp.1, hH0, hH1, hH2, hH3]; congr 1; unfold tailSum
   rw [sum_gt_fin hn dig (fun x => signK (tailSignEquiv n dig i x) • H x.1)]; simp only [sum_range_succ, sum_range_zero, zero_add]; unfold tailH
   have ht1 (r : ℕ) : (if h : dig.val + 1 + r < n then signK (tailSignEquiv n dig i ⟨⟨dig.val + 1 + r, h⟩, show dig.val < dig.val + 1 + r by omega⟩) • H ⟨dig.val + 1 + r, h⟩ else 0) =
     (signAt i.val r : K) • (if h : dig.val + 1 + r < n then H ⟨dig.val + 1 + r, h⟩ else 0) := by split_ifs with h; rw [hsg r h]; simp
   rw [ht1 0, ht1 1, ht1 2, ht1 3]
 · rw [hp.2, hsig, hS0, hS1, hS2, hS3]; unfold tailPhase
   rw [sum_gt_fin hn dig (fun x => signK (tailSignEquiv n dig i x) * sigma x.1)]; simp only [sum_range_succ, sum_range_zero, zero_add]; unfold tailS
   have ht2 (r : ℕ) : (if h : dig.val + 1 + r < n then signK (tailSignEquiv n dig i ⟨⟨dig.val + 1 + r, h⟩, show dig.val < dig.val + 1 + r by omega⟩) * sigma ⟨dig.val + 1 + r, h⟩ else 0) =
     (signAt i.val r : K) * (if h : dig.val + 1 + r < n then sigma ⟨dig.val + 1 + r, h⟩ else 0) := by split_ifs with h; rw [hsg r h]; simp
   rw [ht2 0, ht2 1, ht2 2, ht2 3]; ring
private lemma bDigit_lt {n : ℕ} (hn : n <= 5) (lam : Vec3 →ₗ[K] Vec5) (H : Fin n -> Vec5) (cj : Vec5) (sigma : Fin n -> K) (e : Vec3) (dig : Fin n) : bDigit lam H cj sigma e dig < 4096 := by
 have hle : bDigit lam H cj sigma e dig <= pDigit lam H cj dig := sum_le_sum fun _ _ => sum_le_sum fun _ _ => by split_ifs <;> omega
 have h107 : ∀ v, (∑ y : Vec3, eta lam v y) <= 107 := fun v => by
  have h1 : (∑ y : Vec3, eta lam v y) <= ∑ y : Vec3, if y = 0 then (81 : ℕ) else 1 := sum_le_sum fun _ _ => by unfold eta; split_ifs <;> omega
  have h2 : (∑ y : Vec3, if y = 0 then (81 : ℕ) else 1) = 107 := by
   rw [← add_sum_erase _ _ (mem_univ (0 : Vec3)), ite_eq_left rfl, sum_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1, sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ, card_vec3]
  omega
 have hp := sum_le_sum fun eps (_ : eps ∈ univ) => h107 (cj + tailSum H dig eps)
 rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_bool, ← Fintype.card_congr (tailIdxEquiv n dig), Fintype.card_fin] at hp
 have hdig := dig.isLt; have hpow : 2 ^ (n - 1 - dig.val) <= 16 := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n - 1 - dig.val <= 4)).trans (by decide)
 change pDigit lam H cj dig <= _ at hp; nlinarith
private lemma runAt_split {code p b : ℕ} (hc : code = 4096 * p + b) (hb : b < 4096) : code >>> 12 = p /\ code &&& 4095 = b := by
 rw [shiftRight_eq_div_pow, show (4095 : ℕ) = 2 ^ 12 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, hc, show (2 ^ 12 : ℕ) = 4096 by decide]; exact ⟨by omega, by omega⟩
private lemma high_eq {code p b p' b' : ℕ} (h1 : code = 4096 * p + b) (h2 : code = 4096 * p' + b') (hb : b < 4096) (hb' : b' < 4096) : p = p' /\ b = b' := ⟨by omega, by omega⟩
private lemma recOr2 (acc : ℕ) (c1 c2 : ℕ -> Bool) (s : ℕ -> ℕ) (n k : ℕ)
 (h : (Nat.rec (motive := fun _ => ℕ) acc (fun j r => bif c1 j then (bif c2 j then r ||| s j else r) else r) n).testBit k = true) :
 acc.testBit k = true \/ ∃ j < n, c1 j = true /\ c2 j = true /\ (s j).testBit k = true := by
 induction n with | zero => exact Or.inl h | succ m ih =>
  dsimp only at h; cases h1 : c1 m; · simp only [h1, cF] at h; exact (ih h).elim Or.inl (fun ⟨j, hj, x⟩ => Or.inr ⟨j, Nat.lt_succ_of_lt hj, x⟩)
  · simp only [h1, cT] at h; cases h2 : c2 m; · simp only [h2, cF] at h; exact (ih h).elim Or.inl (fun ⟨j, hj, x⟩ => Or.inr ⟨j, Nat.lt_succ_of_lt hj, x⟩)
    · simp only [h2, cT, testBit_or, or_eq_true] at h
      rcases h with hp | hn; exact (ih hp).elim Or.inl (fun ⟨j, hj, x⟩ => Or.inr ⟨j, Nat.lt_succ_of_lt hj, x⟩); exact Or.inr ⟨m, Nat.lt_succ_self m, h1, h2, hn⟩
private lemma placeC1_ok {cfg : Choices} {rem start acc pts n k : ℕ} (hk : (placeC1 cfg rem start acc pts n).testBit k = true) :
 acc.testBit k = true \/ ∃ v < 243, let code := R cfg v; let p := code >>> 12; let x := p / 3; let y := code &&& 4095; let mv := 2757 * x + (y + 65)
 p % 3 = rem /\ 2 * x <= y + 65 /\ y <= 2 * x + 65 /\ start <= mv /\ k = mv - start := by
 unfold placeC1 at hk; cases hn : Nat.beq n 0
 · simp only [hn, cF, nAdd, nSub, nMul, nDiv, nMod, nAnd, nOr, nShl, nShr] at hk
   rcases recOr2 acc _ _ _ n k hk with h0 | ⟨j, _, hv, hc, hb⟩; exact Or.inl h0
   rw [testBit_shiftLeft, aT, decide_eq_true_eq, testBit_one_eq_true_iff_self_eq_zero] at hb; simp only [aT] at hc
   refine Or.inr ⟨(pts >>> (8 * j)) &&& 255, by have := bE.mp hv; omega, qE.mp hc.1.1.1, bE.mp hc.1.1.2, bE.mp hc.1.2, bE.mp hc.2, ?_⟩
   dsimp only [R]; omega
 · simp only [hn, cT] at hk; exact Or.inl hk
private lemma placeD_ok {b factor cap dMask hVec rem start : ℕ} {cfg : Choices} {pts n k : ℕ} (hk : (placeD b factor cap dMask hVec rem start cfg pts n).testBit k = true) :
 ∃ d : ℕ, dMask.testBit d = true /\ let code := R cfg (vecAdd hVec d); let p := code >>> 12; let x := p / 3; let y := code &&& 4095; let mv := factor * (2757 * x + (y + cap))
 p % 3 = rem /\ 2 * x <= y + cap /\ y <= 2 * x + cap /\ start <= mv /\ mv - start <= k /\ b.testBit (k - (mv - start)) = true := by
 unfold placeD at hk; cases hn : Nat.beq n 0
 · simp only [hn, cF, nAdd, nSub, nMul, nDiv, nMod, nAnd, nOr, nShl, nShr] at hk
   rcases recOr2 0 _ _ _ n k hk with h0 | ⟨j, _, hd, hc, hb⟩; simp at h0
   rw [testBit_shiftLeft, aT, decide_eq_true_eq] at hb; simp only [aT] at hc
   exact ⟨(pts >>> (8 * j)) &&& 255, by rw [Nat.testBit, and_comm 1, qE.mp hd]; rfl, qE.mp hc.1.1.1, bE.mp hc.1.1.2, bE.mp hc.1.2, bE.mp hc.2, hb.1, hb.2⟩
 · simp [hn] at hk
private lemma combineLow_ok {t : TplSpec} {maskA maskB : ℕ} {cs : List LowCluster} {pos : ℕ} (hbit : (combineLow t maskA maskB cs).testBit pos = true) :
 ∃ (h2 s2 h3 s3 s1 c1 d2 d3 : ℕ), h2 < 243 /\ s2 < 3 /\ h3 < 243 /\ s3 < 3 /\ s1 < 3 /\ c1 < 243 /\ maskA.testBit d2 = true /\ maskB.testBit d3 = true /\
  let c1v := R (lowChoices1 t h2 s2 h3 s3 s1) c1; let c2v := R (lowChoices2 t h3 s3 s2) (vecAdd h2 d2); let c3v := R (lowChoices3 t s3) (vecAdd h3 d3)
  let p1 := c1v >>> 12; let b1 := c1v &&& 4095; let p2 := c2v >>> 12; let b2 := c2v &&& 4095; let p3 := c3v >>> 12; let b3 := c3v &&& 4095
  p1 % 3 = t.r1 /\ p2 % 3 = t.r2 /\ p3 % 3 = t.r3 /\
  pos = 2759 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3)) + ((b1 + 9 * b2 + 81 * b3 + 1379) - 2 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3))) /\
  2 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3)) <= b1 + 9 * b2 + 81 * b3 + 1379 /\ b1 + 9 * b2 + 81 * b3 <= 2 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3)) + 1379 := by
 unfold combineLow at hbit; obtain ⟨c, _, hc⟩ := (foldOrBit cs (clusterBits t maskA maskB) pos).mp hbit; unfold clusterBits at hc
 cases hch : (Nat.ble c.h3 242 && Nat.ble c.s3 2)
 · simp only [hch, cF, zero_testBit] at hc; exact Bool.noConfusion hc
 · simp only [hch, cT, nShl, testBit_shiftLeft, aT, decide_eq_true_eq] at hc; rw [aT] at hch
   obtain ⟨d3, hd3m, hr3, ha3l, ha3u, hst3, hle3, ha⟩ := placeD_ok hc.2
   obtain ⟨p, _, hp⟩ := (foldOrBit c.pairs (pairBits t maskA c.h3 c.s3 c.init c.outerBase) _).mp ha; unfold pairBits at hp
   cases hph : (Nat.ble p.h2 242 && Nat.ble p.s2 2 && Nat.ble c.init (Nat.add (Nat.add p.base1 p.base2) c.outerBase))
   · simp only [hph, cF, zero_testBit] at hp; exact Bool.noConfusion hp
   · simp only [hph, cT, nShl, testBit_shiftLeft, aT, decide_eq_true_eq] at hp; simp only [nAdd, nSub] at hp; simp only [aT, nAdd] at hph
     obtain ⟨d2, hd2m, hr2, ha2l, ha2u, hst2, hle2, ha2⟩ := placeD_ok hp.2
     set c3v := R (lowChoices3 t c.s3) (vecAdd c.h3 d3); set c2v := R (lowChoices2 t c.h3 c.s3 p.s2) (vecAdd p.h2 d2)
     set k1 := pos - c.init - (81 * (2757 * ((c3v >>> 12) / 3) + ((c3v &&& 4095) + 9)) - c.outerBase) -
       (p.base1 + p.base2 + c.outerBase - c.init) - (9 * (2757 * ((c2v >>> 12) / 3) + ((c2v &&& 4095) + 65)) - p.base2)
     have h1 : ∃ s1 < 3, ∃ c1 < 243, let c1v := R (lowChoices1 t p.h2 p.s2 c.h3 c.s3 s1) c1; let p1 := c1v >>> 12; let x1 := p1 / 3; let y1 := c1v &&& 4095; let mv1 := 2757 * x1 + (y1 + 65)
       p1 % 3 = t.r1 /\ 2 * x1 <= y1 + 65 /\ y1 <= 2 * x1 + 65 /\ p.base1 <= mv1 /\ k1 = mv1 - p.base1 := by
      rcases placeC1_ok ha2 with ha1 | ⟨v, hv, hr⟩
      · rcases placeC1_ok ha1 with ha0 | ⟨v, hv, hr⟩
        · rcases placeC1_ok ha0 with h0 | ⟨v, hv, hr⟩; simp at h0; exact ⟨0, by decide, v, hv, hr⟩
        · exact ⟨1, by decide, v, hv, hr⟩
      · exact ⟨2, by decide, v, hv, hr⟩
     obtain ⟨s1, hs1, c1, hc1, hr1, ha1l, ha1u, hst1, hpeq⟩ := h1
     dsimp only [k1, c3v, c2v, R] at *
     have := bE.mp hch.1; have := bE.mp hch.2; have := bE.mp hph.1.1; have := bE.mp hph.1.2; have := bE.mp hph.2
     refine ⟨p.h2, p.s2, c.h3, c.s3, s1, c1, d2, d3, by omega, by omega, by omega, by omega, hs1, hc1, hd2m, hd3m, hr1, hr2, hr3, ?_, ?_, ?_⟩ <;> omega
private lemma mem_buildHigh {hVec cols width : ℕ} {cfg : Choices} {row : ℕ × ℕ × ℕ × ℕ} (hm : row ∈ buildHighRows hVec cols width cfg) :
 ∃ (r : ℕ) (hr : r < 121), let d := rays121[r]'(by rw [show rays121.length = 121 from rfl]; exact hr)
  row = (R cfg (vecAdd hVec d), R cfg (vecAdd hVec (vecNeg d)), zCount d, colAt cols width r) := by
 unfold buildHighRows at hm
 have hgo : ∀ (ds : List ℕ) (r0 : ℕ), row ∈ buildHighRows.go hVec cols width (frequencies cfg) (origin cfg) ds r0 ->
   ∃ (k : ℕ) (hk : k < ds.length), row = (R cfg (vecAdd hVec ds[k]), R cfg (vecAdd hVec (vecNeg ds[k])), zCount ds[k], colAt cols width (r0 + k)) := fun ds => by
  induction ds with | nil => intro r0 hm; simp [buildHighRows.go] at hm | cons d ds ih =>
   intro r0 hm; unfold buildHighRows.go at hm; rcases List.mem_cons.mp hm with rfl | ht
   · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
   · obtain ⟨k, hk, e⟩ := ih (r0 + 1) ht; exact ⟨k + 1, Nat.succ_lt_succ hk, by simp only [List.getElem_cons_succ]; rwa [show r0 + (k + 1) = r0 + 1 + k by omega]⟩
 obtain ⟨r, hr, e⟩ := hgo rays121 0 hm; exact ⟨r, by rwa [show rays121.length = 121 from rfl] at hr, by simpa using e⟩
private lemma foldr_or_if {α : Type*} (rs : List α) (p : α -> Bool) (f : α -> ℕ) (i : ℕ) (h : (rs.foldr (fun r acc => bif p r then f r ||| acc else acc) 0).testBit i = true) :
 ∃ r ∈ rs, p r = true /\ (f r).testBit i = true := by
 induction rs with | nil => simp at h | cons r rs ih =>
  simp only [List.foldr_cons] at h; cases hc : p r
  · simp only [hc, cF] at h; obtain ⟨x, hm, h1⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hm, h1⟩
  · simp only [hc, cT, testBit_or, or_eq_true] at h; rcases h with ht | hr; exact ⟨r, List.mem_cons_self, hc, ht⟩; obtain ⟨x, hm, h1⟩ := ih hr; exact ⟨x, List.mem_cons_of_mem _ hm, h1⟩
private lemma foldr_cons_if {α β : Type*} (rs : List α) (p : α -> Bool) (f : α -> β) {m : β} (h : m ∈ rs.foldr (fun r acc => bif p r then f r :: acc else acc) []) :
 ∃ r ∈ rs, p r = true /\ f r = m := by
 induction rs with | nil => simp at h | cons r rs ih =>
  simp only [List.foldr_cons] at h; cases hc : p r
  · simp only [hc, cF] at h; obtain ⟨x, hm, h1⟩ := ih h; exact ⟨x, List.mem_cons_of_mem _ hm, h1⟩
  · simp only [hc, cT, List.mem_cons] at h; rcases h with rfl | hr; exact ⟨r, List.mem_cons_self, hc, rfl⟩; obtain ⟨x, hm, h1⟩ := ih hr; exact ⟨x, List.mem_cons_of_mem _ hm, h1⟩
private lemma high4_triple_ok {rows : List (ℕ × ℕ × ℕ × ℕ)} {width p b z i : ℕ} (h : checkHigh4Triple rows (lowMask width) (p, b, z) = true) (hi : i < width) :
 b <= p /\ p <= 4095 /\ ∃ row ∈ rows, row.2.2.1 = z /\ (row.1 = 4096 * p + b \/ row.2.1 = 4096 * p + b) /\ row.2.2.2.testBit i = true := by
 unfold checkHigh4Triple at h; simp only [nAdd, nMul, aT] at h; rcases h with ⟨⟨hbp, hp⟩, hu⟩; refine ⟨bE.mp hbp, bE.mp hp, ?_⟩
 let pred : ℕ × ℕ × ℕ × ℕ -> Bool := fun row => Nat.beq row.2.2.1 z && (Nat.beq row.1 (4096 * p + b) || Nat.beq row.2.1 (4096 * p + b))
 have hbit : (rows.foldr (fun row acc => bif pred row then row.2.2.2 ||| acc else acc) 0).testBit i = true := by
  change (rows.foldr (fun row acc => bif pred row then Nat.lor row.2.2.2 acc else acc) 0).testBit i = true; rw [qE.mp hu, tbLowMask]; exact decide_eq_true hi
 obtain ⟨row, hm, hc, hb⟩ := foldr_or_if rows pred (fun r => r.2.2.2) i hbit; simp only [pred, aT, or_eq_true, qE] at hc; exact ⟨row, hm, hc.1, hc.2, hb⟩
private lemma high5_triple_ok {rows : List (ℕ × ℕ × ℕ × ℕ)} {width p b z i j : ℕ} (h : checkHigh5Triple rows width (lowMask width) (p, b, z) = true) (hi : i < width) (hj : j < width) :
 b <= p /\ p <= 4095 /\ ∃ row ∈ rows, row.2.2.1 = z /\ (row.1 = 4096 * p + b \/ row.2.1 = 4096 * p + b) /\ row.2.2.2.testBit i = true /\ row.2.2.2.testBit j = true := by
 unfold checkHigh5Triple at h; simp only [nAdd, nMul, aT] at h; rcases h with ⟨⟨hbp, hp⟩, hsq⟩; refine ⟨bE.mp hbp, bE.mp hp, ?_⟩
 let pred : ℕ × ℕ × ℕ × ℕ -> Bool := fun row => Nat.beq row.2.2.1 z && (Nat.beq row.1 (4096 * p + b) || Nat.beq row.2.1 (4096 * p + b))
 have hsqi := qE.mp ((recAnd width _).mp hsq i hi)
 have hbit : ((rows.foldr (fun row acc => bif pred row then row.2.2.2 :: acc else acc) []).foldr (fun m r => bif Nat.beq ((m >>> i) &&& 1) 1 then m ||| r else r) 0).testBit j = true := by
  change ((rows.foldr (fun row acc => bif pred row then row.2.2.2 :: acc else acc) []).foldr (fun m r => bif Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1 then Nat.lor m r else r) 0).testBit j = true
  rw [hsqi, tbLowMask]; exact decide_eq_true hj
 obtain ⟨m, hm, hmi, hmj⟩ := foldr_or_if _ (fun m => Nat.beq ((m >>> i) &&& 1) 1) id j hbit
 obtain ⟨row, hrm, hc, rfl⟩ := foldr_cons_if rows pred (fun r => r.2.2.2) hm; simp only [pred, aT, or_eq_true, qE] at hc
 exact ⟨row, hrm, hc.1, hc.2, by rw [Nat.testBit, and_comm 1, qE.mp hmi]; rfl, hmj⟩

-- Public realization predicates (exported for Join and Bank/Proof.lean)
def Realized4 (t : TplSpec) (a b X : ℕ) (K0 : ℤ) : Prop :=
 ∃ (c d : Fin 4 → Block5D.Vec5) (sigma : Fin 4 → Block5D.K),
  d 0 = 0 ∧ Block5D.Compatible5 (d 1) (d 3) ∧ d 2 ≠ 0 ∧ Block5D.zCount (d 1) = 4 ∧ Block5D.zCount (d 2) = 4 ∧
  Block5D.blockA4 (mkLam t.l0 t.l1 t.l2) c d = a + 48 * X ∧ (Block5D.blockJ4 (mkLam t.l0 t.l1 t.l2) c d sigma (dec3 t.evec) : ℤ) = (b : ℤ) + 2 * (X : ℤ) + K0

def Realized5 (t : TplSpec) (a b z4 z5 X : ℕ) (K0 : ℤ) : Prop :=
 ∃ (c d : Fin 5 → Block5D.Vec5) (sigma : Fin 5 → Block5D.K),
  d 0 = 0 ∧ Block5D.Compatible5 (d 1) (d 3) ∧ Block5D.Compatible5 (d 1) (d 4) ∧ Block5D.Compatible5 (d 2) (d 4) ∧
  Block5D.zCount (d 1) = 4 ∧ Block5D.zCount (d 2) = 4 ∧ Block5D.zCount (d 3) = z4 ∧ Block5D.zCount (d 4) = z5 ∧
  Block5D.blockA5 (mkLam t.l0 t.l1 t.l2) c d = a + 48 * X ∧ (Block5D.blockJ5 (mkLam t.l0 t.l1 t.l2) c d sigma (dec3 t.evec) : ℤ) = (b : ℤ) + 2 * (X : ℤ) + K0

private lemma high4_extract {t : TplSpec} {cols : ℕ} {As : List ℕ} {h4s : List (ℕ × ℕ × ℕ)}
 (hallA : allD4 As = true) (hmatch : colsMatchRowsAux cols As.length As 0 = true) (hh4 : checkHigh4 t cols As.length h4s = true)
 {p4 b4 z4 : ℕ} (htr4 : (p4, b4, z4) ∈ h4s) {i2 d2 : ℕ} (hi2 : i2 < As.length) (hd2 : d2 = As[i2] \/ d2 = vecNeg As[i2]) :
 b4 < 4096 /\ ∃ d4 < 243, Compatible5 (dec5 d2) (dec5 d4) /\ Block5D.zCount (dec5 d4) = z4 /\ R (highChoices4 t) (vecAdd t.h4 d4) = 4096 * p4 + b4 := by
 obtain ⟨hbp4, hp4, row4, hrm, hz4, hcd4, hci2⟩ := high4_triple_ok (List.all_eq_true.mp hh4 (p4, b4, z4) htr4) hi2
 obtain ⟨r4, hr4, heq⟩ := mem_buildHigh hrm; rw [heq] at hz4 hcd4 hci2; dsimp only at hz4 hcd4 hci2
 set d4r := rays121[r4]'(by rw [show rays121.length = 121 from rfl]; exact hr4)
 have hcb := colAt_compat hmatch hallA hi2 hr4 hci2
 have hc2 : Compatible5 (dec5 d2) (dec5 d4r) := hd2.elim (fun e => e ▸ hcb) (fun e => by rw [e, dec5_neg]; exact compat5_negL hcb)
 have hzr : Block5D.zCount (dec5 d4r) = z4 := by rw [← zCount_eq_block5D (rays121_lt r4 hr4)]; exact hz4
 refine ⟨Nat.lt_succ_of_le (hbp4.trans hp4), ?_⟩
 rcases hcd4 with hsp | hsm
 · exact ⟨d4r, rays121_lt r4 hr4, hc2, hzr, hsp⟩
 · exact ⟨vecNeg d4r, vecNeg_lt _, by rw [dec5_neg]; exact compat5_negR hc2, by rw [dec5_neg, zCount_neg]; exact hzr, hsm⟩
private lemma low_extract {t : TplSpec} {maskA maskB : ℕ} {As Bs : List ℕ} {cs : List LowCluster} {lrs : List (ℕ × ℕ × ℕ × ℕ)}
 (hmA : maskA = symMask As) (hmB : maskB = symMask Bs) (hallA : allD4 As = true) (hallB : allD4 Bs = true)
 (hlow : encloses (combineLow t maskA maskB cs) (rectsMask lrs) = true) (hbnd : rectBoundsOk lrs = true)
 {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lrs) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
 ∃ (h2 s2 h3 s3 s1 c1 d2 d3 i2 i3 : ℕ) (hi2 : i2 < As.length) (hi3 : i3 < Bs.length),
  s2 < 3 /\ s3 < 3 /\ s1 < 3 /\ c1 < 243 /\ (d2 = As[i2] \/ d2 = vecNeg As[i2]) /\ (d3 = Bs[i3] \/ d3 = vecNeg Bs[i3]) /\
  dec5 d3 ≠ 0 /\ Block5D.zCount (dec5 d2) = 4 /\ Block5D.zCount (dec5 d3) = 4 /\
  let c1v := R (lowChoices1 t h2 s2 h3 s3 s1) c1; let c2v := R (lowChoices2 t h3 s3 s2) (vecAdd h2 d2); let c3v := R (lowChoices3 t s3) (vecAdd h3 d3)
  let p1 := c1v >>> 12; let b1 := c1v &&& 4095; let p2 := c2v >>> 12; let b2 := c2v &&& 4095; let p3 := c3v >>> 12; let b3 := c3v &&& 4095
  p1 % 3 = t.r1 /\ p2 % 3 = t.r2 /\ p3 % 3 = t.r3 /\ lr.2.1 + 355 + j < 2759 /\
  2759 * (lr.1 + i) + (lr.2.1 + 355 + j) = 2759 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3)) + ((b1 + 9 * b2 + 81 * b3 + 1379) - 2 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3))) /\
  2 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3)) <= b1 + 9 * b2 + 81 * b3 + 1379 /\ b1 + 9 * b2 + 81 * b3 <= 2 * (p1 / 3 + 9 * (p2 / 3) + 81 * (p3 / 3)) + 1379 := by
 have hb := List.all_eq_true.mp hbnd lr hlr; simp only [aT, nAdd] at hb; have hsum : lr.2.1 + 355 + lr.2.2.2 <= 2759 := bE.mp hb.2
 have hbr : (rectsMask lrs).testBit (2759 * (lr.1 + i) + (lr.2.1 + 355 + j)) = true := by
  unfold rectsMask; simp only [nOr]; rw [foldOrBit]; exact ⟨lr, hlr, tbRectGen (by decide : 1 <= 2759) (by omega) hi hj⟩
 obtain ⟨h2, s2, h3, s3, s1, c1, d2, d3, _, hs2, _, hs3, hs1, hc1, hd2m, hd3m, hr1, hr2, hr3, hpos, hlo, hhi⟩ := combineLow_ok (encloses_iff.mp hlow _ hbr)
 rw [hmA] at hd2m; rw [hmB] at hd3m; obtain ⟨i2, hi2, hd2⟩ := tbSymMask hd2m; obtain ⟨i3, hi3, hd3⟩ := tbSymMask hd3m
 have hd3ne : dec5 d3 ≠ 0 := by have hne := (allD4_ok hallB (List.getElem_mem hi3)).2.1; rcases hd3 with rfl | rfl; exact hne; rw [dec5_neg]; exact neg_ne_zero.mpr hne
 have hz2 : Block5D.zCount (dec5 d2) = 4 := by have hz := (allD4_ok hallA (List.getElem_mem hi2)).2.2; rcases hd2 with rfl | rfl; exact hz; rw [dec5_neg, zCount_neg]; exact hz
 have hz3 : Block5D.zCount (dec5 d3) = 4 := by have hz := (allD4_ok hallB (List.getElem_mem hi3)).2.2; rcases hd3 with rfl | rfl; exact hz; rw [dec5_neg, zCount_neg]; exact hz
 exact ⟨h2, s2, h3, s3, s1, c1, d2, d3, i2, i3, hi2, hi3, hs2, hs3, hs1, hc1, hd2, hd3, hd3ne, hz2, hz3, hr1, hr2, hr3, by omega, hpos, hlo, hhi⟩
private lemma decode_2759 {p0 p1 p2 b0 b1 b2 r1 r2 r3 x yOff j : ℕ}
 (hr1 : p0 % 3 = r1) (hr2 : p1 % 3 = r2) (hr3 : p2 % 3 = r3) (hy : yOff + 355 + j < 2759)
 (hpos : 2759 * x + (yOff + 355 + j) = 2759 * (p0 / 3 + 9 * (p1 / 3) + 81 * (p2 / 3)) + ((b0 + 9 * b1 + 81 * b2 + 1379) - 2 * (p0 / 3 + 9 * (p1 / 3) + 81 * (p2 / 3))))
 (hlo : 2 * (p0 / 3 + 9 * (p1 / 3) + 81 * (p2 / 3)) <= b0 + 9 * b1 + 81 * b2 + 1379)
 (hhi : b0 + 9 * b1 + 81 * b2 <= 2 * (p0 / 3 + 9 * (p1 / 3) + 81 * (p2 / 3)) + 1379) :
 p0 + 9 * p1 + 81 * p2 = 3 * x + (r1 + 9 * r2 + 81 * r3) /\ ((b0 + 9 * b1 + 81 * b2 : ℕ) : ℤ) = 2 * (x : ℤ) + (((yOff + j : ℕ) : ℤ) - 1024) := ⟨by omega, by omega⟩
private lemma hSub (h d : ℕ) : dec5 h = dec5 (vecAdd h d) - dec5 d := by rw [dec5_add, add_sub_cancel_right]
private lemma realize4_ok {t : TplSpec} {maskA maskB cols : ℕ} {As Bs : List ℕ} {cs : List LowCluster} {lrs : List (ℕ × ℕ × ℕ × ℕ)} {h4s : List (ℕ × ℕ × ℕ)}
 (ht : checkTplSpec t = true) (h4f : t.is5 = false) (hmA : maskA = symMask As) (hmB : maskB = symMask Bs)
 (hallA : allD4 As = true) (hallB : allD4 Bs = true) (hmatch : colsMatchRowsAux cols As.length As 0 = true)
 (hlow : encloses (combineLow t maskA maskB cs) (rectsMask lrs) = true) (hbnd : rectBoundsOk lrs = true)
 (hh4 : checkHigh4 t cols As.length h4s = true) {tr4 : ℕ × ℕ × ℕ} (htr4 : tr4 ∈ h4s)
 {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lrs) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
 Realized4 t (anchor4 t tr4).1 (anchor4 t tr4).2 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 rcases tr4 with ⟨p4, b4, z4⟩
 obtain ⟨h2, s2, h3, s3, s1, c1, d2, d3, i2, i3, hi2, _, hs2, hs3, hs1, hc1, hd2, _, hd3ne, hz2, hz3, hr1, hr2, hr3, hyb, hpos, hlo, hhi⟩ := low_extract hmA hmB hallA hallB hlow hbnd hlr hi hj
 obtain ⟨hb4lt, d4, _, hcomp24, hz4, hrun4⟩ := high4_extract hallA hmatch hh4 htr4 hi2 hd2
 have hsp := checkTpl_ok ht; let c : Fin 4 -> Vec5 := ![dec5 c1, dec5 (vecAdd h2 d2), dec5 (vecAdd h3 d3), dec5 (vecAdd t.h4 d4)]
 let d : Fin 4 -> Vec5 := ![0, dec5 d2, dec5 d3, dec5 d4]; let sigma : Fin 4 -> K := ![(s1 : K), (s2 : K), (s3 : K), (t.s4 : K)]; let H : Fin 4 -> Vec5 := fun k => c k - d k
 have hc0 := runAt_mk (by decide) t ht H sigma 0 (lowChoices1 t h2 s2 h3 s3 s1) s1 h2 s2 h3 s3 t.h4 t.s4 0 0 (by simp only [lowChoices1, h4f, cF, packTail_zero]; rfl) hs1 rfl (hSub h2 d2) (hSub h3 d3) (hSub t.h4 d4) dec5_zero rfl rfl rfl Nat.cast_zero hc1
 have hc1' := runAt_mk (by decide) t ht H sigma 1 (lowChoices2 t h3 s3 s2) s2 h3 s3 t.h4 t.s4 0 0 0 0 (by simp only [lowChoices2, h4f, cF, packTail_zero]; rfl) hs2 rfl (hSub h3 d3) (hSub t.h4 d4) dec5_zero dec5_zero rfl rfl Nat.cast_zero Nat.cast_zero (vecAdd_lt h2 d2)
 have hc2 := runAt_mk (by decide) t ht H sigma 2 (lowChoices3 t s3) s3 t.h4 t.s4 0 0 0 0 0 0 (by simp only [lowChoices3, h4f, cF, packTail_zero]; rfl) hs3 rfl (hSub t.h4 d4) dec5_zero dec5_zero dec5_zero rfl Nat.cast_zero Nat.cast_zero Nat.cast_zero (vecAdd_lt h3 d3)
 have hc3 := runAt_mk (by decide) t ht H sigma 3 (highChoices4 t) t.s4 0 0 0 0 0 0 0 0 (by simp only [highChoices4, h4f, cF, packTail_zero]; rfl) hsp.2.1 rfl dec5_zero dec5_zero dec5_zero dec5_zero Nat.cast_zero Nat.cast_zero Nat.cast_zero Nat.cast_zero (vecAdd_lt t.h4 d4)
 have hs0 := runAt_split hc0 (bDigit_lt (by decide) _ _ _ _ _ _); have hs1' := runAt_split hc1' (bDigit_lt (by decide) _ _ _ _ _ _); have hs2' := runAt_split hc2 (bDigit_lt (by decide) _ _ _ _ _ _)
 have h3eq := high_eq hc3 hrun4 (bDigit_lt (by decide) _ _ _ _ _ _) hb4lt
 rw [hs0.1] at hr1; rw [hs1'.1] at hr2; rw [hs2'.1] at hr3; rw [hs0.1, hs0.2, hs1'.1, hs1'.2, hs2'.1, hs2'.2] at hpos hlo hhi
 obtain ⟨hP, hB⟩ := decode_2759 hr1 hr2 hr3 hyb hpos hlo hhi
 refine ⟨c, d, sigma, rfl, hcomp24, hd3ne, hz2, hz3, ?_, ?_⟩
 · unfold blockA4 anchor4; simp only [nAdd, nMul]
   rw [show d 2 = dec5 d3 from rfl, ite_eq_right hd3ne, add_zero]
   change 5224883 + 16 * (6561 * kappa (L t) + (pDigit (L t) H (dec5 c1) 0 + 9 * pDigit (L t) H (dec5 (vecAdd h2 d2)) 1 + 81 * pDigit (L t) H (dec5 (vecAdd h3 d3)) 2 + 729 * pDigit (L t) H (dec5 (vecAdd t.h4 d4)) 3) + (206 * Block5D.zCount (dec5 d2) + 242 * Block5D.zCount (dec5 d3) + 206 * Block5D.zCount (dec5 d4))) = _
   rw [← hsp.2.2.2.2.2.2.1, hz2, hz3, hz4, h3eq.1, hP]; ring
 · unfold blockJ4 anchor4; simp only [nAdd, nMul]
   change (6561 * u0 (L t) (dec3 t.evec) + (bDigit (L t) H (dec5 c1) sigma (dec3 t.evec) 0 + 9 * bDigit (L t) H (dec5 (vecAdd h2 d2)) sigma (dec3 t.evec) 1 + 81 * bDigit (L t) H (dec5 (vecAdd h3 d3)) sigma (dec3 t.evec) 2 + 729 * bDigit (L t) H (dec5 (vecAdd t.h4 d4)) sigma (dec3 t.evec) 3) : ℤ) = _
   rw [← hsp.2.2.2.2.2.2.2, h3eq.2]; push_cast at hB ⊢; linarith
private lemma realize5_ok {t : TplSpec} {maskA cols : ℕ} {As : List ℕ} {cs : List LowCluster} {lrs : List (ℕ × ℕ × ℕ × ℕ)} {h4s h5s : List (ℕ × ℕ × ℕ)}
 (ht : checkTplSpec t = true) (h5t : t.is5 = true) (hmA : maskA = symMask As) (hallA : allD4 As = true)
 (hmatch : colsMatchRowsAux cols As.length As 0 = true) (hlow : encloses (combineLow t maskA maskA cs) (rectsMask lrs) = true)
 (hbnd : rectBoundsOk lrs = true) (hh4 : checkHigh4 t cols As.length h4s = true) (hh5 : checkHigh5 t cols As.length h5s = true)
 {tr4 tr5 : ℕ × ℕ × ℕ} (htr4 : tr4 ∈ h4s) (htr5 : tr5 ∈ h5s) {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lrs) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
 let anc := anchor5 t tr4 tr5; Realized5 t anc.1 anc.2.1 anc.2.2.1 anc.2.2.2 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 rcases tr4 with ⟨p4, b4, z4⟩; rcases tr5 with ⟨p5, b5, z5⟩
 obtain ⟨h2, s2, h3, s3, s1, c1, d2, d3, i2, i3, hi2, hi3, hs2, hs3, hs1, hc1, hd2, hd3, _, hz2, hz3, hr1, hr2, hr3, hyb, hpos, hlo, hhi⟩ := low_extract hmA hmA hallA hallA hlow hbnd hlr hi hj
 obtain ⟨hb4lt, d4, _, hcomp24, hz4, hrun4⟩ := high4_extract hallA hmatch hh4 htr4 hi2 hd2
 obtain ⟨hbp5, hp5, row5, hrm5, hz5, hcd5, hc5i2, hc5i3⟩ := high5_triple_ok (List.all_eq_true.mp hh5 (p5, b5, z5) htr5) hi2 hi3
 obtain ⟨r5, hr5, heq5⟩ := mem_buildHigh hrm5; rw [heq5] at hz5 hcd5 hc5i2 hc5i3; dsimp only at hz5 hcd5 hc5i2 hc5i3
 set d5r := rays121[r5]'(by rw [show rays121.length = 121 from rfl]; exact hr5)
 have hd5_ex : ∃ d5 < 243, Compatible5 (dec5 d2) (dec5 d5) /\ Compatible5 (dec5 d3) (dec5 d5) /\ Block5D.zCount (dec5 d5) = z5 /\ R (highChoices5 t) (vecAdd t.h5 d5) = 4096 * p5 + b5 := by
  have hb2 := colAt_compat hmatch hallA hi2 hr5 hc5i2; have hb3 := colAt_compat hmatch hallA hi3 hr5 hc5i3
  have hc2 : Compatible5 (dec5 d2) (dec5 d5r) := hd2.elim (fun e => e ▸ hb2) (fun e => by rw [e, dec5_neg]; exact compat5_negL hb2)
  have hc3 : Compatible5 (dec5 d3) (dec5 d5r) := hd3.elim (fun e => e ▸ hb3) (fun e => by rw [e, dec5_neg]; exact compat5_negL hb3)
  have hzr : Block5D.zCount (dec5 d5r) = z5 := by rw [← zCount_eq_block5D (rays121_lt r5 hr5)]; exact hz5
  rcases hcd5 with hsp | hsm
  · exact ⟨d5r, rays121_lt r5 hr5, hc2, hc3, hzr, hsp⟩
  · exact ⟨vecNeg d5r, vecNeg_lt _, by rw [dec5_neg]; exact compat5_negR hc2, by rw [dec5_neg]; exact compat5_negR hc3, by rw [dec5_neg, zCount_neg]; exact hzr, hsm⟩
 obtain ⟨d5, _, hcomp25, hcomp35, hz5', hrun5⟩ := hd5_ex; have hsp := checkTpl_ok ht
 let c : Fin 5 -> Vec5 := ![dec5 c1, dec5 (vecAdd h2 d2), dec5 (vecAdd h3 d3), dec5 (vecAdd t.h4 d4), dec5 (vecAdd t.h5 d5)]
 let d : Fin 5 -> Vec5 := ![0, dec5 d2, dec5 d3, dec5 d4, dec5 d5]; let sigma : Fin 5 -> K := ![(s1 : K), (s2 : K), (s3 : K), (t.s4 : K), (t.s5 : K)]; let H : Fin 5 -> Vec5 := fun k => c k - d k
 have hc0 := runAt_mk (by decide) t ht H sigma 0 (lowChoices1 t h2 s2 h3 s3 s1) s1 h2 s2 h3 s3 t.h4 t.s4 t.h5 t.s5 (by simp only [lowChoices1, h5t, cT]; rfl) hs1 rfl (hSub h2 d2) (hSub h3 d3) (hSub t.h4 d4) (hSub t.h5 d5) rfl rfl rfl rfl hc1
 have hc1' := runAt_mk (by decide) t ht H sigma 1 (lowChoices2 t h3 s3 s2) s2 h3 s3 t.h4 t.s4 t.h5 t.s5 0 0 (by simp only [lowChoices2, h5t, cT, packTail_zero]; rfl) hs2 rfl (hSub h3 d3) (hSub t.h4 d4) (hSub t.h5 d5) dec5_zero rfl rfl rfl Nat.cast_zero (vecAdd_lt h2 d2)
 have hc2 := runAt_mk (by decide) t ht H sigma 2 (lowChoices3 t s3) s3 t.h4 t.s4 t.h5 t.s5 0 0 0 0 (by simp only [lowChoices3, h5t, cT, packTail_zero]; rfl) hs3 rfl (hSub t.h4 d4) (hSub t.h5 d5) dec5_zero dec5_zero rfl rfl Nat.cast_zero Nat.cast_zero (vecAdd_lt h3 d3)
 have hc3 := runAt_mk (by decide) t ht H sigma 3 (highChoices4 t) t.s4 t.h5 t.s5 0 0 0 0 0 0 (by simp only [highChoices4, h5t, cT, packTail_zero]; rfl) hsp.2.1 rfl (hSub t.h5 d5) dec5_zero dec5_zero dec5_zero rfl Nat.cast_zero Nat.cast_zero Nat.cast_zero (vecAdd_lt t.h4 d4)
 have hc4 := runAt_mk (by decide) t ht H sigma 4 (highChoices5 t) t.s5 0 0 0 0 0 0 0 0 (by simp only [highChoices5, packTail_zero]; rfl) hsp.2.2.2.1 rfl dec5_zero dec5_zero dec5_zero dec5_zero Nat.cast_zero Nat.cast_zero Nat.cast_zero Nat.cast_zero (vecAdd_lt t.h5 d5)
 have hs0 := runAt_split hc0 (bDigit_lt (by decide) _ _ _ _ _ _); have hs1' := runAt_split hc1' (bDigit_lt (by decide) _ _ _ _ _ _); have hs2' := runAt_split hc2 (bDigit_lt (by decide) _ _ _ _ _ _)
 have h3eq := high_eq hc3 hrun4 (bDigit_lt (by decide) _ _ _ _ _ _) hb4lt; have h4eq := high_eq hc4 hrun5 (bDigit_lt (by decide) _ _ _ _ _ _) (Nat.lt_succ_of_le (hbp5.trans hp5))
 rw [hs0.1] at hr1; rw [hs1'.1] at hr2; rw [hs2'.1] at hr3; rw [hs0.1, hs0.2, hs1'.1, hs1'.2, hs2'.1, hs2'.2] at hpos hlo hhi
 obtain ⟨hP, hB⟩ := decode_2759 hr1 hr2 hr3 hyb hpos hlo hhi
 refine ⟨c, d, sigma, rfl, hcomp24, hcomp25, hcomp35, hz2, hz3, hz4, hz5', ?_, ?_⟩
 · unfold blockA5 anchor5; simp only [nAdd, nMul]
   change 47312913 + 16 * (59049 * kappa (L t) + (pDigit (L t) H (dec5 c1) 0 + 9 * pDigit (L t) H (dec5 (vecAdd h2 d2)) 1 + 81 * pDigit (L t) H (dec5 (vecAdd h3 d3)) 2 + 729 * pDigit (L t) H (dec5 (vecAdd t.h4 d4)) 3 + 6561 * pDigit (L t) H (dec5 (vecAdd t.h5 d5)) 4) + (1870 * Block5D.zCount (dec5 d2) + 2266 * Block5D.zCount (dec5 d3) + 2266 * Block5D.zCount (dec5 d4) + 1870 * Block5D.zCount (dec5 d5))) = _
   rw [← hsp.2.2.2.2.2.2.1, hz2, hz3, hz4, hz5', h3eq.1, h4eq.1, hP]; ring
 · unfold blockJ5 anchor5; simp only [nAdd, nMul]
   change (59049 * u0 (L t) (dec3 t.evec) + (bDigit (L t) H (dec5 c1) sigma (dec3 t.evec) 0 + 9 * bDigit (L t) H (dec5 (vecAdd h2 d2)) sigma (dec3 t.evec) 1 + 81 * bDigit (L t) H (dec5 (vecAdd h3 d3)) sigma (dec3 t.evec) 2 + 729 * bDigit (L t) H (dec5 (vecAdd t.h4 d4)) sigma (dec3 t.evec) 3 + 6561 * bDigit (L t) H (dec5 (vecAdd t.h5 d5)) sigma (dec3 t.evec) 4) : ℤ) = _
   rw [← hsp.2.2.2.2.2.2.2, h3eq.2, h4eq.2]; push_cast at hB ⊢; linarith
private lemma tpls_ok_p : checkTplSpec tpl0 = true /\ checkTplSpec tpl1 = true /\ checkTplSpec tpl2 = true /\ checkTplSpec tpl3 = true := by
 have h := tpls_ok; simp only [aT] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, of_decide_eq_true h.2⟩
private lemma A_ok_p : allD4 A0 = true /\ allD4 A1 = true /\ allD4 A3 = true /\ allD4 D4 = true /\ maskA0 = symMask A0 /\ maskA1 = symMask A1 /\ maskA3 = symMask A3 /\ maskD4 = symMask D4 := by
 have h := A_sets_ok; simp only [aT] at h; exact ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, qE.mp h.1.1.1.2, qE.mp h.1.1.2, qE.mp h.1.2, qE.mp (of_decide_eq_true h.2)⟩
private lemma cols_ok_p : colsMatchRowsAux compatCols0 37 A0 0 = true /\ colsMatchRowsAux compatCols1 38 A1 0 = true /\ colsMatchRowsAux compatCols3 38 A3 0 = true := by
 have h := compatCols_ok; simp only [aT] at h; exact ⟨h.1.1, h.1.2, of_decide_eq_true h.2⟩
private lemma bnds_ok_p : rectBoundsOk lowRects0 = true /\ rectBoundsOk lowRects1 = true /\ rectBoundsOk lowRects2 = true /\ rectBoundsOk lowRects3 = true := by
 have h := lowRects_bounds_ok; simp only [aT] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, of_decide_eq_true h.2⟩
private lemma high_ok_p : checkHigh4 tpl0 compatCols0 37 high4_0 = true /\ checkHigh4 tpl1 compatCols1 38 high4_1 = true /\ checkHigh5 tpl1 compatCols1 38 high5_1 = true /\
 checkHigh4 tpl2 compatCols1 38 high4_2 = true /\ checkHigh5 tpl2 compatCols1 38 high5_2 = true /\ checkHigh4 tpl3 compatCols3 38 high4_3 = true /\ checkHigh5 tpl3 compatCols3 38 high5_3 = true := by
 have h := high_ok; simp only [aT] at h; exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, of_decide_eq_true h.2⟩
private lemma mem_mkAnc5 {t : TplSpec} {h4s h5s : List (ℕ × ℕ × ℕ)} {anc : ℕ × ℕ × ℕ × ℕ} (h : anc ∈ mkAnchors5 t h4s h5s) : ∃ tr4 ∈ h4s, ∃ tr5 ∈ h5s, anchor5 t tr4 tr5 = anc := by
 unfold mkAnchors5 at h; induction h4s with | nil => simp at h | cons tr4 h4s ih =>
  simp only [List.foldr_cons] at h
  have hin : ∀ (xs : List (ℕ × ℕ × ℕ)) (acc : List (ℕ × ℕ × ℕ × ℕ)), anc ∈ xs.foldr (fun h5 r => anchor5 t tr4 h5 :: r) acc -> (∃ tr5 ∈ xs, anchor5 t tr4 tr5 = anc) \/ anc ∈ acc := by
   intro xs acc; induction xs with | nil => exact Or.inr | cons tr5 xs ih5 =>
    intro hm; simp only [List.foldr_cons, List.mem_cons] at hm
    rcases hm with rfl | hr; exact Or.inl ⟨tr5, List.mem_cons_self, rfl⟩; exact (ih5 hr).elim (fun ⟨t5, m5, e⟩ => Or.inl ⟨t5, List.mem_cons_of_mem _ m5, e⟩) Or.inr
  rcases hin h5s _ h with ⟨tr5, h5m, e⟩ | hr; exact ⟨tr4, List.mem_cons_self, tr5, h5m, e⟩
  obtain ⟨t4, m4, t5, m5, e⟩ := ih hr; exact ⟨t4, List.mem_cons_of_mem _ m4, t5, m5, e⟩

-- Exported Bank-facing 5-digit theorems
theorem tpl1_kappa : Block5D.kappa (mkLam tpl1.l0 tpl1.l1 tpl1.l2) = 9 := (checkTpl_ok tpls_ok_p.2.1).2.2.2.2.2.2.1.symm
theorem tpl1_u0 : Block5D.u0 (mkLam tpl1.l0 tpl1.l1 tpl1.l2) (dec3 tpl1.evec) = 6 := (checkTpl_ok tpls_ok_p.2.1).2.2.2.2.2.2.2.symm
theorem tpl2_kappa : Block5D.kappa (mkLam tpl2.l0 tpl2.l1 tpl2.l2) = 8 := (checkTpl_ok tpls_ok_p.2.2.1).2.2.2.2.2.2.1.symm
theorem tpl2_u0 : Block5D.u0 (mkLam tpl2.l0 tpl2.l1 tpl2.l2) (dec3 tpl2.evec) = 5 := (checkTpl_ok tpls_ok_p.2.2.1).2.2.2.2.2.2.2.symm
theorem tpl3_kappa : Block5D.kappa (mkLam tpl3.l0 tpl3.l1 tpl3.l2) = 2 := (checkTpl_ok tpls_ok_p.2.2.2).2.2.2.2.2.2.1.symm
theorem tpl3_u0 : Block5D.u0 (mkLam tpl3.l0 tpl3.l1 tpl3.l2) (dec3 tpl3.evec) = 2 := (checkTpl_ok tpls_ok_p.2.2.2).2.2.2.2.2.2.2.symm

theorem lowRect4_realized {a b : ℕ} (hanc : (a, b) ∈ anchors0) {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lowRects0) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
    Realized4 tpl0 a b (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 obtain ⟨tr4, htr4, e⟩ := List.mem_map.mp hanc
 have h1 := realize4_ok tpls_ok_p.1 rfl A_ok_p.2.2.2.2.1 A_ok_p.2.2.2.2.2.2.2 A_ok_p.1 A_ok_p.2.2.2.1 cols_ok_p.1 low0_ok bnds_ok_p.1 high_ok_p.1 htr4 hlr hi hj; rwa [e] at h1
theorem lowRect5_realized_up4 {a b z4 z5 : ℕ} (hanc : (a, b, z4, z5) ∈ anchors1) {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lowRects1) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
    Realized5 tpl1 a b z4 z5 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 obtain ⟨tr4, htr4, tr5, htr5, e⟩ := mem_mkAnc5 hanc
 have h1 := realize5_ok tpls_ok_p.2.1 rfl A_ok_p.2.2.2.2.2.1 A_ok_p.2.1 cols_ok_p.2.1 low1_ok bnds_ok_p.2.1 high_ok_p.2.1 high_ok_p.2.2.1 htr4 htr5 hlr hi hj; rwa [e] at h1
theorem lowRect5_realized_up0 {a b z4 z5 : ℕ} (hanc : (a, b, z4, z5) ∈ anchors2) {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lowRects2) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
    Realized5 tpl2 a b z4 z5 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 obtain ⟨tr4, htr4, tr5, htr5, e⟩ := mem_mkAnc5 hanc
 have h1 := realize5_ok tpls_ok_p.2.2.1 rfl A_ok_p.2.2.2.2.2.1 A_ok_p.2.1 cols_ok_p.2.1 low2_ok bnds_ok_p.2.2.1 high_ok_p.2.2.2.1 high_ok_p.2.2.2.2.1 htr4 htr5 hlr hi hj; rwa [e] at h1
theorem lowRect5_realized_ul20 {a b z4 z5 : ℕ} (hanc : (a, b, z4, z5) ∈ anchors3) {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ lowRects3) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
    Realized5 tpl3 a b z4 z5 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 obtain ⟨tr4, htr4, tr5, htr5, e⟩ := mem_mkAnc5 hanc
 have h1 := realize5_ok tpls_ok_p.2.2.2 rfl A_ok_p.2.2.2.2.2.2.1 A_ok_p.2.2.1 cols_ok_p.2.2 low3_ok bnds_ok_p.2.2.2 high_ok_p.2.2.2.2.2.1 high_ok_p.2.2.2.2.2.2 htr4 htr5 hlr hi hj; rwa [e] at h1

private lemma tile_729 {w0 dx i : ℕ} (hdx : 1 <= dx) (hw : dx = 1 \/ 729 <= w0) (hi : i < w0 + 729 * (dx - 1)) : ∃ ix < dx, ∃ i0 < w0, i = 729 * ix + i0 := by
 rcases hw with rfl | hw; · exact ⟨0, by omega, i, by omega, by omega⟩
 · by_cases hlt : i < 729 * (dx - 1); exact ⟨i / 729, by omega, i % 729, by omega, (div_add_mod i 729).symm⟩
   exact ⟨dx - 1, by omega, i - 729 * (dx - 1), by omega, by omega⟩
theorem Realized5.shift {t : TplSpec} {a b z4 z5 X ix iy : ℕ} {K0 : ℤ} (h : Realized5 t (a + 34992 * ix) (b + 729 * (2 * ix + iy)) z4 z5 X K0) :
    Realized5 t a b z4 z5 (X + 729 * ix) (K0 + (729 * iy : ℕ)) := by
 rcases h with ⟨c, d, s, h0, h13, h14, h24, hz1, hz2, hz3, hz4, hA, hJ⟩; exact ⟨c, d, s, h0, h13, h14, h24, hz1, hz2, hz3, hz4, by rw [hA]; ring, by rw [hJ]; push_cast; ring⟩
theorem Realized4.shift {t : TplSpec} {a b X ix iy : ℕ} {K0 : ℤ} (h : Realized4 t (a + 34992 * ix) (b + 729 * (2 * ix + iy)) X K0) :
    Realized4 t a b (X + 729 * ix) (K0 + (729 * iy : ℕ)) := by
 rcases h with ⟨c, d, s, h0, h13, hd2, hz1, hz2, hA, hJ⟩; exact ⟨c, d, s, h0, h13, hd2, hz1, hz2, by rw [hA]; ring, by rw [hJ]; push_cast; ring⟩

def bankTpl (tIdx : ℕ) : TplSpec := match tIdx with | 0 => tpl1 | 1 => tpl2 | _ => tpl3
def bankLowRects (tIdx : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := match tIdx with | 0 => lowRects1 | 1 => lowRects2 | _ => lowRects3
def bankAnchors (tIdx : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := match tIdx with | 0 => anchors1 | 1 => anchors2 | _ => anchors3
private lemma lowRect5_bank {tIdx a b z4 z5 : ℕ} (ha : (a, b, z4, z5) ∈ bankAnchors tIdx) {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ bankLowRects tIdx) {i j : ℕ} (hi : i < lr.2.2.1) (hj : j < lr.2.2.2) :
 Realized5 (bankTpl tIdx) a b z4 z5 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 rcases tIdx with _ | _ | _; exact lowRect5_realized_up4 ha hlr hi hj; exact lowRect5_realized_up0 ha hlr hi hj; exact lowRect5_realized_ul20 ha hlr hi hj

theorem shiftedRect5_realized {tIdx a b z4 z5 dx dy : ℕ} {lr : ℕ × ℕ × ℕ × ℕ} (hlr : lr ∈ bankLowRects tIdx)
    (hdx : 1 ≤ dx) (hdy : 1 ≤ dy) (hwideX : dx = 1 ∨ 729 ≤ lr.2.2.1) (hwideY : dy = 1 ∨ 729 ≤ lr.2.2.2)
    (hsh : ∀ ix < dx, ∀ iy < dy, (a + 34992 * ix, b + 729 * (2 * ix + iy), z4, z5) ∈ bankAnchors tIdx)
    {i j : ℕ} (hi : i < lr.2.2.1 + 729 * (dx - 1)) (hj : j < lr.2.2.2 + 729 * (dy - 1)) :
    Realized5 (bankTpl tIdx) a b z4 z5 (lr.1 + i) (((lr.2.1 + j : ℕ) : ℤ) - 1024) := by
 obtain ⟨ix, hix, i0, hi0, rfl⟩ := tile_729 hdx hwideX hi; obtain ⟨iy, hiy, j0, hj0, rfl⟩ := tile_729 hdy hwideY hj
 have hshf := (lowRect5_bank (hsh ix hix iy hiy) hlr hi0 hj0).shift; convert hshf using 1; omega; push_cast; ring

-- Unified 264 Join shapes -> HasCount
private lemma checkShapePair {j : ℕ} (hj : j <= 263) : ∃ cert : ℕ × ℕ × ℕ × ℕ, checkShapeAt j cert = true := by
 have hlist : ∀ (start : ℕ) (cs : List (ℕ × ℕ × ℕ × ℕ)), checkShapeList start cs = true -> ∀ k (hk : k < cs.length), checkShapeAt (start + k) cs[k] = true := fun start cs => by
  induction cs generalizing start with | nil => intro _ _ hk; simp at hk | cons c cs ih =>
   intro h k hk; unfold checkShapeList at h; rw [aT] at h
   cases k with | zero => simpa using h.1 | succ k => have := ih _ h.2 k (Nat.lt_of_succ_lt_succ hk); simpa [show start + 1 + k = start + (k + 1) by omega] using this
 have h := shapes_ok; generalize shapeCerts0 = cs0 at h; generalize shapeCerts1 = cs1 at h
 simp only [aT] at h; have hl0 := qE.mp h.1.1.1; have hl1 := qE.mp h.1.1.2
 by_cases hj1 : j < 132
 · have hj0 : j < cs0.length := by rw [hl0]; exact hj1
   exact ⟨_, by simpa using hlist 0 cs0 h.1.2 j hj0⟩
 · have hj2 : j - 132 < cs1.length := by rw [hl1]; omega
   have h2 := hlist 132 cs1 (@of_decide_eq_true _ _ h.2) (j - 132) hj2
   rw [show 132 + (j - 132) = j by omega] at h2; exact ⟨_, h2⟩
private lemma list_getD_mem {rs : List (ℕ × ℕ × ℕ × ℕ)} {k : ℕ} (h : 1 <= (rs.getD k (0, 0, 0, 0)).2.2.1) : rs.getD k (0, 0, 0, 0) ∈ rs := by
 by_cases hlt : k < rs.length; rw [List.getD_eq_getElem rs _ hlt]; exact List.getElem_mem hlt
 rw [List.getD_eq_default rs _ (Nat.le_of_not_lt hlt)] at h; dsimp only at h; omega

theorem shape_hasCount {j m f i jp : ℕ} (hj : j ≤ 263)
    (hm : Odd m) (hf : Odd f) (hlt : 3 * f < m) (hq : (1 + 3 * f * (m - 3 * f)).Prime)
    (hi : i < part (shapeWord j) 69 4095) (hjp : jp < part (shapeWord j) 81 8191)
    (hsub : 48 * (f * ((part (shapeWord j) 27 1048575) + (part (shapeWord j) 58 2047) + ((part (shapeWord j) 81 8191) - 1))) ≤
      (shapeWord j &&& 134217727) * m + 48 * ((m - 2 * f) * (part (shapeWord j) 47 2047) + 1024 * f)) :
    let z := shapeWord j; let a := z &&& 134217727; let b := part z 27 1048575
    let x := part z 47 2047; let yOff := part z 58 2047; let h := part z 81 8191; let c := m - 2 * f
    let lo := (a * m + 48 * (c * x + 1024 * f)) - 48 * (f * (b + yOff + (h - 1)))
    OddSpectrum.HasCount (lo + 48 * (c * i + f * jp)) := by
 obtain ⟨⟨tid, lid, dx, dy⟩, hchk⟩ := checkShapePair hj
 unfold checkShapeAt at hchk; simp only [aT, or_eq_true, nAdd, nSub, nMul, nAnd] at hchk
 rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hw0⟩, _⟩, hx_eq⟩, hy_eq⟩, hdx1⟩, hdy1⟩, hwx⟩, hwy⟩, hw_eq⟩, hh_eq⟩, hsh⟩
 set z := shapeWord j; set a := z &&& 134217727; set b := part z 27 1048575; set x := part z 47 2047; set yOff := part z 58 2047; set w := part z 69 4095; set h := part z 81 8191
 set lr := getLowRect tid lid; have hx' := qE.mp hx_eq; have hy' := qE.mp hy_eq
 have hwx' : dx = 1 \/ 729 <= lr.2.2.1 := hwx.elim (fun e => Or.inl (qE.mp e)) (fun e => Or.inr (bE.mp e))
 have hwy' : dy = 1 \/ 729 <= lr.2.2.2 := hwy.elim (fun e => Or.inl (qE.mp e)) (fun e => Or.inr (bE.mp e))
 have hlr_mem : lr ∈ (match tid with | 0 => lowRects0 | 1 => lowRects1 | 2 => lowRects2 | _ => lowRects3) := list_getD_mem (bE.mp hw0)
 set jj := (h - 1) - jp
 obtain ⟨ix, hix, i0, hi0, hi_eq⟩ := tile_729 (bE.mp hdx1) hwx' ((qE.mp hw_eq) ▸ hi)
 obtain ⟨iy, hiy, j0, hj0, hjj_eq⟩ := tile_729 (bE.mp hdy1) hwy' ((qE.mp hh_eq) ▸ (by omega : jj < h))
 have hanc_b : hasAnchor tid (a + 34992 * ix) (b + 729 * (2 * ix + iy)) = true := by unfold checkShifts at hsh; exact (recAnd dy _).mp ((recAnd dx _).mp hsh ix hix) iy hiy
 have ht_alg : ∀ (A J : ℕ), A = a + 48 * (x + i) -> (J : ℤ) = (b : ℤ) + 2 * ((x + i : ℕ) : ℤ) + (((yOff + jj : ℕ) : ℤ) - 1024) ->
   ((a * m + 48 * ((m - 2 * f) * x + 1024 * f)) - 48 * (f * (b + yOff + (h - 1))) + 48 * ((m - 2 * f) * i + f * jp)) + 48 * f * J = m * A := by
  intro A J hA hJ; have h1h : 1 <= h := by omega
  have h2fm : 2 * f <= m := by omega
  have hjjz : (jj : ℤ) + (jp : ℤ) = (h : ℤ) - 1 := by omega
  zify [hsub, h2fm, h1h]; rw [hA, hJ]; push_cast; linear_combination 48 * (f : ℤ) * hjjz
 cases tid with
 | zero =>
  unfold hasAnchor at hanc_b; obtain ⟨⟨a', b'⟩, hm', heq'⟩ := List.any_eq_true.mp hanc_b; simp only [aT, qE] at heq'; rcases heq' with ⟨rfl, rfl⟩
  rcases (lowRect4_realized hm' hlr_mem hi0 hj0).shift with ⟨c, d, s, _, h13, _, _, _, hA, hJ⟩
  exact hasCount_block4 (L tpl0) c d s (dec3 tpl0.evec) h13 m f hm hf hlt hq (ht_alg _ _ (by rw [hA, hx', hi_eq]; ring) (by rw [hJ, hx', hy', hi_eq, hjj_eq]; push_cast; ring))
 | succ tIdx =>
  have hlrB : lr ∈ bankLowRects tIdx := by rcases tIdx with _ | _ | _ <;> exact hlr_mem
  have hancB : (bankAnchors tIdx).any (fun p => Nat.beq p.1 (a + 34992 * ix) && Nat.beq p.2.1 (b + 729 * (2 * ix + iy))) = true := by rcases tIdx with _ | _ | _ <;> exact hanc_b
  obtain ⟨⟨a', b', z4, z5⟩, hm', heq'⟩ := List.any_eq_true.mp hancB; simp only [aT, qE] at heq'; rcases heq' with ⟨rfl, rfl⟩
  rcases (lowRect5_bank hm' hlrB hi0 hj0).shift with ⟨c, d, s, _, h13, h14, h24, _, _, _, _, hA, hJ⟩
  exact hasCount_block5 (L (bankTpl tIdx)) c d s (dec3 (bankTpl tIdx).evec) h13 h14 h24 m f hm hf hlt hq (ht_alg _ _ (by rw [hA, hx', hi_eq]; ring) (by rw [hJ, hx', hy', hi_eq, hjj_eq]; push_cast; ring))

-- Section 6: Regular Windows (checkRow) and Periodic Edges (checkEdge)

def CoveredStep (lo hi : ℕ) : Prop := ∀ t : ℕ, lo ≤ t → t < hi → t % 48 = lo % 48 → OddSpectrum.HasCount t

private lemma coprime_sub2 {m f : ℕ} (hcop : Nat.Coprime m f) (hle : 2 * f <= m) : Nat.Coprime (m - 2 * f) f := by
 have h : m - 2 * f + 2 * f = m := Nat.sub_add_cancel hle; unfold Nat.Coprime at hcop ⊢; rwa [← h, Nat.gcd_add_mul_right_left] at hcop
private lemma interval_ok {p j m f stop : ℕ} (hj : j <= 263) (hm : Odd m) (hf : Odd f) (h : interval p (shapeWord j) m f = stop) (hstop : stop ≠ 0) :
 p <= stop /\ stop % 48 = p % 48 /\ CoveredStep p stop := by
 unfold interval at h; simp only [nAdd, nSub, nMul, nMod, nAnd] at h
 set z := shapeWord j; set a := z &&& 134217727; set b := part z 27 1048575; set x := part z 47 2047; set yOff := part z 58 2047; set w := part z 69 4095; set h' := part z 81 8191
 set c := m - 2 * f; set g := (c - 1) * (f - 1); set top := a * m + 48 * (c * x + 1024 * f); set sub := 48 * (f * (b + yOff + (h' - 1)))
 set lo := top - sub; set gap := 48 * g; set left := lo + gap; set span := c * (w - 1) + f * (h' - 1); set last := lo + 48 * span - gap
 cases hc : (Nat.ble 1 p && coefficient m f && Nat.ble f w && Nat.ble c h' && Nat.ble sub top && Nat.ble (2 * g) span && Nat.ble left p && Nat.ble p last && Nat.beq ((p - left) % 48) 0)
 · simp only [hc, cF] at h; exact absurd h.symm hstop
 · simp only [hc, cT] at h; simp only [aT] at hc; rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨_, hcoef⟩, hfw⟩, hch⟩, hst⟩, h2g⟩, hlp⟩, hpl⟩, hmod⟩
   obtain ⟨h3fm, hcop_mf, hq⟩ := coefficient_sound hcoef
   have hfw' := bE.mp hfw; have hch' := bE.mp hch; have hst' := bE.mp hst; have h2g' := bE.mp h2g; have hlp' := bE.mp hlp; have hpl' := bE.mp hpl; have hmod' := qE.mp hmod
   have hlast_eq : last = lo + 48 * (span - g) := by
    have : gap <= 48 * span := Nat.mul_le_mul_left 48 (by omega)
    have : lo + 48 * span - 48 * g = lo + (48 * span - 48 * g) := by omega
    rwa [← Nat.mul_sub] at this
   refine ⟨by omega, by omega, fun t hpt htlt htmod => ?_⟩
   set v := (t - lo) / 48; have htle : t <= last := by omega
   have hlo_le : lo <= t := by omega
   have hvmod : (t - lo) % 48 = 0 := by omega
   have hgv : (c - 1) * (f - 1) <= v := by change g <= v; omega
   have hvg : v + (c - 1) * (f - 1) <= c * (w - 1) + f * (h' - 1) := by change v + g <= span; omega
   have hf_pos : 0 < f := by rcases hf with ⟨k, rfl⟩; omega
   obtain ⟨i, jp, hi, hjp, hv_eq⟩ := OddSpectrum.rect_cover (by omega) hf_pos (coprime_sub2 hcop_mf (by omega)) hfw' hch' hgv hvg
   rw [show t = lo + 48 * v by omega, ← hv_eq]; exact shape_hasCount hj hm hf h3fm hq hi hjp hst'
private lemma advance_ok {p u0 stop : ℕ} (h : advance p u0 = stop) (hstop : stop ≠ 0) : p <= stop /\ stop % 48 = p % 48 /\ CoveredStep p stop := by
 unfold advance at h; simp only [nAdd, nMul, nAnd] at h; set u := u0 &&& 4294967295; set j := u &&& 511
 cases hj : Nat.ble j 263; · simp only [hj, cF] at h; exact absurd h.symm hstop
 · simp only [hj, cT] at h; exact interval_ok (bE.mp hj) ⟨part u 9 4095, by omega⟩ ⟨part u 21 2047, by omega⟩ h hstop
private lemma advance_zero (u0 : ℕ) : advance 0 u0 = 0 := by unfold advance interval; dsimp only; cases Nat.ble (Nat.land (Nat.land u0 4294967295) 511) 263 <;> rfl
private lemma cov_trans {a b c : ℕ} (h1 : CoveredStep a b) (h2 : CoveredStep b c) (hm : b % 48 = a % 48) : CoveredStep a c :=
 fun t hlo hhi htm => if hlt : t < b then h1 t hlo hlt htm else h2 t (by omega) hhi (htm.trans hm.symm)
private lemma checkRow_ok {start buf n stop : ℕ} (h : checkRow start buf n = stop) (hstop : stop ≠ 0) : start <= stop /\ stop % 48 = start % 48 /\ CoveredStep start stop := by
 unfold checkRow at h; induction n generalizing stop with
 | zero => subst h; exact ⟨le_rfl, rfl, fun _ h1 h2 _ => absurd h1 (not_le_of_gt h2)⟩
 | succ n ih =>
  change advance (Nat.rec (motive := fun _ => ℕ) start (fun i p => advance p (Nat.shiftRight buf (Nat.mul 32 i))) n) (Nat.shiftRight buf (Nat.mul 32 n)) = stop at h
  set mid := Nat.rec (motive := fun _ => ℕ) start (fun i p => advance p (Nat.shiftRight buf (Nat.mul 32 i))) n
  have hmid : mid ≠ 0 := fun hm0 => by rw [hm0, advance_zero] at h; exact hstop h.symm
  obtain ⟨h1le, h1m, h1c⟩ := ih rfl hmid; obtain ⟨h2le, h2m, h2c⟩ := advance_ok h hstop; exact ⟨le_trans h1le h2le, h2m.trans h1m, cov_trans h1c h2c h1m⟩
private lemma mod_add_mul (a b c f : ℕ) : (a % f + b * c) % f = (a + b * c) % f := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
private lemma res_spec {f step start count r : ℕ} : (residues f step start count).testBit r = true ↔ ∃ i < count, (start + i * step) % f = r := by
 have hch : ∀ s c, (residuesChunk f step s c).testBit r = true ↔ ∃ i < c, (s + i * step) % f = r := fun s c => by
  unfold residuesChunk; simp only [nOr, nShl, nMod, nAdd, nMul]; rw [recOrBit]
  refine ⟨fun ⟨i, hi, hb⟩ => ?_, fun ⟨i, hi, e⟩ => ?_⟩
  · rw [testBit_shiftLeft, aT, decide_eq_true_eq, testBit_one_eq_true_iff_self_eq_zero] at hb; exact ⟨i, hi, by omega⟩
  · exact ⟨i, hi, by rw [testBit_shiftLeft, aT, decide_eq_true_eq, testBit_one_eq_true_iff_self_eq_zero]; omega⟩
 unfold residues; simp only [nDiv, nMod, nOr, nAdd, nMul]; rw [testBit_or, or_eq_true, recOrBit, hch]
 have hdm := div_add_mod count 64
 constructor
 · rintro (⟨c, hc, hcm⟩ | ⟨j, hj, heq⟩)
   · obtain ⟨j, hj, heq⟩ := (hch _ _).mp hcm; refine ⟨64 * c + j, by omega, ?_⟩; rw [mod_add_mul] at heq; rw [← heq]; congr 1; ring
   · refine ⟨64 * (count / 64) + j, by omega, ?_⟩; rw [mod_add_mul] at heq; rw [← heq]; congr 1; ring
 · rintro ⟨i, hi, heq⟩; have hidm := div_add_mod i 64
   by_cases hq : i / 64 < count / 64
   · refine Or.inl ⟨i / 64, hq, (hch _ _).mpr ⟨i % 64, mod_lt i (by decide), ?_⟩⟩
     rw [mod_add_mul, ← heq]; congr 1; calc start + 64 * (i / 64) * step + i % 64 * step = start + (64 * (i / 64) + i % 64) * step := by ring
      _ = start + i * step := by rw [hidm]
   · refine Or.inr ⟨i % 64, by omega, ?_⟩; rw [mod_add_mul, ← heq]; congr 1; have hqeq : i / 64 = count / 64 := by omega
     calc start + 64 * (count / 64) * step + i % 64 * step = start + (64 * (i / 64) + i % 64) * step := by rw [hqeq]; ring
      _ = start + i * step := by rw [hidm]
private lemma res_lt {f step start count : ℕ} (hf : 0 < f) : residues f step start count < 2 ^ f := by
 have hbit : ∀ k, f <= k -> (residues f step start count).testBit k = false := fun k hk => by
  cases hb : (residues f step start count).testBit k; rfl; obtain ⟨i, _, e⟩ := res_spec.mp hb; have := mod_lt (start + i * step) hf; omega
 have heq : (residues f step start count) &&& lowMask f = residues f step start count := by
  apply eq_of_testBit_eq; intro k; rw [testBit_and, tbLowMask]; by_cases hk : k < f; simp [hk]; simp [hk, hbit k (Nat.le_of_not_lt hk)]
 exact lt_of_le_of_lt (heq ▸ Nat.and_le_right) (lowMask_lt f)
private lemma pat_ok {f step start cnt r : ℕ} (hf : 0 < f) (hcnt : cnt <= f) (hr : r < f) (hcop : Nat.Coprime step f)
 (hbit : (bif Nat.ble (2 * cnt) f then residues f step start cnt else lowMask f - residues f step ((start + cnt * step) % f) (f - cnt)).testBit r = true) :
 ∃ i < cnt, (start + i * step) % f = r := by
 cases hs : Nat.ble (2 * cnt) f
 · simp only [hs, cF] at hbit; rw [tbLowSub (res_lt hf) hr, not_eq_true'] at hbit
   let _ : NeZero f := ⟨hf.ne'⟩; obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime step f).mpr hcop
   let i : ℕ := ((u⁻¹ : (ZMod f)ˣ).val * ((r : ZMod f) - (start : ZMod f))).val; have hilt0 : i < f := ZMod.val_lt _
   have hi_mod : (start + i * step) % f = r := by
    have hz : ((start + i * step : ℕ) : ZMod f) = (r : ZMod f) := by
     push_cast; change (start : ZMod f) + (((u⁻¹ : (ZMod f)ˣ).val * ((r : ZMod f) - (start : ZMod f))).val : ZMod f) * (step : ZMod f) = _
     rw [ZMod.natCast_zmod_val, ← hu]; have hm : (u⁻¹ : (ZMod f)ˣ).val * (u : ZMod f) = 1 := Units.inv_mul u
     calc (start : ZMod f) + (u⁻¹ : (ZMod f)ˣ).val * ((r : ZMod f) - (start : ZMod f)) * (u : ZMod f) = (start : ZMod f) + ((u⁻¹ : (ZMod f)ˣ).val * (u : ZMod f)) * ((r : ZMod f) - (start : ZMod f)) := by ring
      _ = (r : ZMod f) := by rw [hm, one_mul]; ring
    have hv := congrArg ZMod.val hz; rwa [ZMod.val_natCast, ZMod.val_natCast, mod_eq_of_lt hr] at hv
   by_cases hilt : i < cnt; exact ⟨i, hilt, hi_mod⟩
   · exfalso; have hmem : (residues f step ((start + cnt * step) % f) (f - cnt)).testBit r = true := res_spec.mpr ⟨i - cnt, by omega, by
      rw [mod_add_mul, ← hi_mod]; congr 1; have : cnt + (i - cnt) = i := by omega
      calc start + cnt * step + (i - cnt) * step = start + (cnt + (i - cnt)) * step := by ring
       _ = start + i * step := by rw [this]⟩
     rw [hmem] at hbit; exact Bool.noConfusion hbit
 · simp only [hs, cT] at hbit; exact res_spec.mp hbit
private lemma edge_div {f c i tgt h : ℕ} [NeZero f] (hle : c * i <= tgt) (hz : (tgt : ZMod f) = (c * i : ZMod f)) (hbd : tgt < f * h) :
 ∃ q < h, c * i + f * q = tgt := by
 have hd : f ∣ tgt - c * i := (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast; exact hz.symm))
 have heq : c * i + f * ((tgt - c * i) / f) = tgt := by have := Nat.mul_div_cancel' hd; omega
 exact ⟨(tgt - c * i) / f, Nat.lt_of_mul_lt_mul_left (by omega : f * ((tgt - c * i) / f) < f * h), heq⟩
private lemma edgeOne_ok {p n u0 k : ℕ} (hk : k < n) (hbit : (edgeOne p n u0).testBit k = true) : OddSpectrum.HasCount (p + 48 * k) := by
 unfold edgeOne at hbit; simp only [nAdd, nSub, nMul, nDiv, nMod, nAnd] at hbit
 set u := u0 &&& 4294967295; set j := u &&& 511; set m := 1 + 2 * part u 9 4095; set f := 1 + 2 * part u 21 2047
 cases h1 : (Nat.ble 1 p && Nat.ble 1 n && Nat.ble j 263 && coefficient m f)
 · simp only [h1, cF, zero_testBit] at hbit; exact Bool.noConfusion hbit
 · simp only [h1, cT] at hbit; simp only [aT] at h1
   obtain ⟨h3fm, hcop_mf, hq⟩ := coefficient_sound h1.2
   have hm : Odd m := ⟨part u 9 4095, by omega⟩; have hf : Odd f := ⟨part u 21 2047, by omega⟩; have hf_pos : 0 < f := by omega
   set z := shapeWord j; set a := z &&& 134217727; set b := part z 27 1048575; set x := part z 47 2047; set yOff := part z 58 2047; set w := part z 69 4095; set h := part z 81 8191
   set c := m - 2 * f; set top := a * m + 48 * (c * x + 1024 * f); set sub := 48 * (f * (b + yOff + (h - 1)))
   set lo := top - sub; set span := c * (w - 1) + f * (h - 1); set hi := lo + 48 * span; set last := p + 48 * (n - 1)
   cases h2 : (Nat.ble f w && Nat.ble c h && Nat.ble sub top && Nat.ble lo p && Nat.ble last hi && Nat.beq ((p - lo) % 48) 0)
   · simp only [h2, cF, zero_testBit] at hbit; exact Bool.noConfusion hbit
   · simp only [h2, cT] at hbit; simp only [aT] at h2; rcases h2 with ⟨⟨⟨⟨⟨hfw, hch⟩, hst⟩, hlop⟩, hlhi⟩, hmod⟩
     have hfw' := bE.mp hfw; have hch' := bE.mp hch; have hst' := bE.mp hst; have hlop' := bE.mp hlop; have hlhi' := bE.mp hlhi; have hmod' := qE.mp hmod
     have hcop_cf := coprime_sub2 hcop_mf (by omega)
     set dL := (p - lo) / 48; set dR := (hi - last) / 48; set isLeft := Nat.ble dL dR
     cases hok : (bif isLeft then Nat.ble (last - lo + 1) (48 * (f * h)) else Nat.ble (hi - p + 1) (48 * (f * h)))
     · simp only [hok, cF, zero_testBit] at hbit; exact Bool.noConfusion hbit
     · simp only [hok, cT] at hbit
       set d := bif isLeft then dL else dR; set cnt0 := 1 + d / c; set cnt := bif Nat.ble cnt0 f then cnt0 else f
       set step := bif isLeft then c % f else (f - c % f) % f; set start := bif isLeft then (f - dL % f) % f else (hi - p) / 48 % f
       set pat := bif Nat.ble (2 * cnt) f then residues f step start cnt else lowMask f - residues f step ((start + cnt * step) % f) (f - cnt)
       have hpat_lt : pat < 2 ^ f := by dsimp only [pat]; cases Nat.ble (2 * cnt) f; exact lt_of_le_of_lt (Nat.sub_le _ _) (lowMask_lt f); exact res_lt hf_pos
       have hk_div : k / f < (n + (f - 1)) / f := by
        have h2 := Nat.div_le_div_right (c := f) (show f * (k / f + 1) <= n + (f - 1) by rw [Nat.mul_succ]; have := div_add_mod k f; omega)
        rw [Nat.mul_div_cancel_left _ hf_pos] at h2; omega
       have htb_pat : pat.testBit (k % f) = true := by rw [(div_add_mod k f).symm, tbMulGeom hf_pos hpat_lt _ (k / f) (k % f) (mod_lt k hf_pos)] at hbit; simpa [hk_div] using hbit
       have hcnt_le : cnt <= f := by dsimp only [cnt]; cases hb : Nat.ble cnt0 f; exact le_rfl; exact bE.mp hb
       have hcnt_le0 : cnt <= cnt0 := by dsimp only [cnt]; cases hb : Nat.ble cnt0 f; · by_contra! hgt; exact Bool.noConfusion (hb.symm.trans (bE.mpr (Nat.le_of_lt hgt)))
                                         · exact le_rfl
       let _ : NeZero f := ⟨hf_pos.ne'⟩
       have hcop_step : Nat.Coprime step f := by
        dsimp only [step]; cases isLeft
        · simp only [cF]; rw [← ZMod.isUnit_iff_coprime] at hcop_cf ⊢; rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (mod_lt c hf_pos)), ZMod.natCast_self, zero_sub, ZMod.natCast_mod]; exact hcop_cf.neg
        · simp only [cT]; unfold Nat.Coprime at hcop_cf ⊢; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_cf
       obtain ⟨i, hi_cnt, hi_mod⟩ := pat_ok hf_pos hcnt_le (mod_lt k hf_pos) hcop_step htb_pat
       have hi_lt_w : i < w := lt_of_lt_of_le (lt_of_lt_of_le hi_cnt hcnt_le) hfw'
       have hci_le_d : c * i <= d := (Nat.mul_le_mul_left c (by omega : i <= d / c)).trans (Nat.mul_div_le d c)
       set v := dL + k; have ht_eq : p + 48 * k = lo + 48 * v := by omega
       have hd_eq : d = if isLeft then dL else dR := by dsimp only [d]; cases isLeft <;> rfl
       have hst_eq : step = if isLeft then c % f else (f - c % f) % f := by dsimp only [step]; cases isLeft <;> rfl
       have hsr_eq : start = if isLeft then (f - dL % f) % f else (hi - p) / 48 % f := by dsimp only [start]; cases isLeft <;> rfl
       cases hL : isLeft
       · simp only [hL, cF] at hok; simp only [hL, Bool.false_eq_true, ↓reduceIte] at hd_eq hst_eq hsr_eq
         rw [hd_eq] at hci_le_d; rw [hsr_eq, hst_eq] at hi_mod
         set vp := span - v; have hhip : (hi - p) / 48 = vp + k := by omega
         have hzc := congrArg (Nat.cast (R := ZMod f)) hi_mod
         rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (mod_lt c hf_pos)), ZMod.natCast_self, zero_sub, ZMod.natCast_mod, ZMod.natCast_mod, hhip, Nat.cast_add] at hzc
         obtain ⟨q, hq_lt, hvpeq⟩ := edge_div (le_trans hci_le_d (by omega : dR <= vp)) (by linear_combination hzc) (by have := bE.mp hok; omega : vp < f * h)
         have hcomb : c * (w - 1 - i) + f * (h - 1 - q) = v := by
          have h1 : (c * i + f * q : ℤ) = (span : ℤ) - (v : ℤ) := by dsimp only [vp] at hvpeq; zify [show v <= span by omega] at hvpeq; exact hvpeq
          have h2 : (span : ℤ) = (c : ℤ) * ((w : ℤ) - 1) + (f : ℤ) * ((h : ℤ) - 1) := by dsimp only [span]; zify [show 1 <= w by omega, show 1 <= h by omega]
          zify [show 1 <= w by omega, show 1 <= h by omega, show i <= w - 1 by omega, show q <= h - 1 by omega]; linarith
         rw [ht_eq, ← hcomb]
         exact shape_hasCount (bE.mp h1.1.2) hm hf h3fm hq (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (by omega) Nat.one_pos)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (by omega) Nat.one_pos)) hst'
       · simp only [hL, cT] at hok; simp only [hL, ↓reduceIte] at hd_eq hst_eq hsr_eq
         rw [hd_eq] at hci_le_d; rw [hsr_eq, hst_eq] at hi_mod
         have hzc := congrArg (Nat.cast (R := ZMod f)) hi_mod
         rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt (mod_lt dL hf_pos)), ZMod.natCast_self, zero_sub, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod] at hzc
         obtain ⟨jp, hjp_lt, hveq⟩ := edge_div (tgt := v) (h := h) (le_trans hci_le_d (Nat.le_add_right dL k)) (by dsimp only [v]; push_cast; linear_combination -hzc) (by have := bE.mp hok; omega)
         rw [ht_eq, ← hveq]; exact shape_hasCount (bE.mp h1.1.2) hm hf h3fm hq hi_lt_w hjp_lt hst'
private lemma checkEdge_ok {p n words cnt stop : ℕ} (h : checkEdge p n words cnt = stop) (hstop : stop ≠ 0) :
 p <= stop /\ stop % 48 = p % 48 /\ CoveredStep p stop := by
 unfold checkEdge at h; simp only [nAdd, nMul, nAnd, nOr, nShr] at h
 set z := Nat.rec (motive := fun _ => ℕ) 0 (fun i r => r ||| edgeOne p n (words >>> (32 * i))) cnt
 cases hc : (Nat.ble 1 p && Nat.ble 1 n && Nat.beq (z &&& lowMask n) (lowMask n))
 · simp only [hc, cF] at h; exact absurd h.symm hstop
 · simp only [hc, cT] at h; simp only [aT] at hc; have hcov := qE.mp hc.2
   refine ⟨by omega, by omega, fun t hpt htlt htmod => ?_⟩
   set k := (t - p) / 48; have hk : k < n := by omega
   have hzk : z.testBit k = true := by have h1 := congrArg (fun x => x.testBit k) hcov; rwa [testBit_and, tbLowMask, decide_eq_true hk, Bool.and_true] at h1
   obtain ⟨i, _, hi⟩ := (recOrBit cnt (fun i => edgeOne p n (words >>> (32 * i))) k).mp hzk
   rw [show t = p + 48 * k by omega]; exact edgeOne_ok hk hi

-- Section 7: 16 Residue Chains & Final Theorem join_covered

private def CC (a b : ℕ) : Prop := CoveredStep a b /\ b % 48 = a % 48
private lemma z0 (a : ℕ) : CC a a := ⟨fun _ h1 h2 _ => absurd h1 (not_le_of_gt h2), rfl⟩
private lemma CC.r {a b c buf n : ℕ} (h : CC a b) (hr : checkRow b buf n = c) (hc : c ≠ 0 := by omega) : CC a c := let hs := checkRow_ok hr hc; ⟨cov_trans h.1 hs.2.2 h.2, hs.2.1.trans h.2⟩
private lemma CC.e {a b c k words cnt : ℕ} (h : CC a b) (he : checkEdge b k words cnt = c) (hc : c ≠ 0 := by omega) : CC a c := let hs := checkEdge_ok he hc; ⟨cov_trans h.1 hs.2.2 h.2, hs.2.1.trans h.2⟩
private lemma CC.o {a b c d : ℕ} (h1 : CC a b) (h2 : CC c d) (hle : c <= b := by omega) (hm : c % 48 = a % 48 := by omega) : CC a d :=
 ⟨fun t hlo hhi htm => if hlt : t < b then h1.1 t hlo hlt htm else h2.1 t (by omega) hhi (htm.trans hm.symm), h2.2.trans hm⟩
private lemma CC.u {a b t : ℕ} (h : CC a b) (h1 : a <= t := by omega) (h2 : t < b := by omega) (h3 : t % 48 = a % 48 := by omega) : OddSpectrum.HasCount t := h.1 t h1 h2 h3
private lemma c7 {a b c d e f g h b0 b1 b2 b3 b4 b5 b6 n0 n1 n2 n3 n4 n5 n6 : ℕ}
 (h0 : checkRow a b0 n0 = b) (h1 : checkRow b b1 n1 = c) (h2 : checkRow c b2 n2 = d) (h3 : checkRow d b3 n3 = e) (h4 : checkRow e b4 n4 = f) (h5 : checkRow f b5 n5 = g) (h6 : checkRow g b6 n6 = h)
 (c0 : b ≠ 0 := by omega) (c1 : c ≠ 0 := by omega) (c2 : d ≠ 0 := by omega) (c3 : e ≠ 0 := by omega) (c4 : f ≠ 0 := by omega) (c5 : g ≠ 0 := by omega) (c6 : h ≠ 0 := by omega) : CC a h :=
 (((((((z0 a).r h0 c0).r h1 c1).r h2 c2).r h3 c3).r h4 c4).r h5 c5).r h6 c6
private lemma c9 {a b c d e f g h i j b0 b1 b2 b3 b4 b5 b6 b7 b8 n0 n1 n2 n3 n4 n5 n6 n7 n8 : ℕ}
 (h0 : checkRow a b0 n0 = b) (h1 : checkRow b b1 n1 = c) (h2 : checkRow c b2 n2 = d) (h3 : checkRow d b3 n3 = e) (h4 : checkRow e b4 n4 = f) (h5 : checkRow f b5 n5 = g) (h6 : checkRow g b6 n6 = h) (h7 : checkRow h b7 n7 = i) (h8 : checkRow i b8 n8 = j)
 (c0 : b ≠ 0 := by omega) (c1 : c ≠ 0 := by omega) (c2 : d ≠ 0 := by omega) (c3 : e ≠ 0 := by omega) (c4 : f ≠ 0 := by omega) (c5 : g ≠ 0 := by omega) (c6 : h ≠ 0 := by omega) (c7 : i ≠ 0 := by omega) (c8 : j ≠ 0 := by omega) : CC a j :=
 (((((((((z0 a).r h0 c0).r h1 c1).r h2 c2).r h3 c3).r h4 c4).r h5 c5).r h6 c6).r h7 c7).r h8 c8

private lemma cov_r1 : CC 5100000001 280042487665 := (c7 c0_r1_k0 c0_r1_k1 c0_r1_k2 c0_r1_k3 c0_r1_k4 c0_r1_k5 c0_r1_k6).o ((c9 c1_r1_k0 c1_r1_k1 c1_r1_k2 c1_r1_k3 c1_r1_k4 c1_r1_k5 c1_r1_k6 c1_r1_k7 c1_r1_k8).r c1_r1_k9) |>.o ((((z0 _).r c2_r1_s0).e c2_r1_s1).r c2_r1_s2)
private lemma cov_r5 : CC 5100000005 280042221125 := (c7 c0_r5_k0 c0_r5_k1 c0_r5_k2 c0_r5_k3 c0_r5_k4 c0_r5_k5 c0_r5_k6).o ((c9 c1_r5_k0 c1_r5_k1 c1_r5_k2 c1_r5_k3 c1_r5_k4 c1_r5_k5 c1_r5_k6 c1_r5_k7 c1_r5_k8).r c1_r5_k9) |>.o ((((((z0 _).r c2_r5_s0).e c2_r5_s1).r c2_r5_s2).e c2_r5_s3).r c2_r5_s4)
private lemma cov_r7 : CC 5100000007 280020701335 := (c7 c0_r7_k0 c0_r7_k1 c0_r7_k2 c0_r7_k3 c0_r7_k4 c0_r7_k5 c0_r7_k6).o ((c9 c1_r7_k0 c1_r7_k1 c1_r7_k2 c1_r7_k3 c1_r7_k4 c1_r7_k5 c1_r7_k6 c1_r7_k7 c1_r7_k8).r c1_r7_k9) |>.o ((z0 _).r c2_r7_s0)
private lemma cov_r11 : CC 5100000011 280028270267 := (c7 c0_r11_k0 c0_r11_k1 c0_r11_k2 c0_r11_k3 c0_r11_k4 c0_r11_k5 c0_r11_k6).o ((c9 c1_r11_k0 c1_r11_k1 c1_r11_k2 c1_r11_k3 c1_r11_k4 c1_r11_k5 c1_r11_k6 c1_r11_k7 c1_r11_k8).r c1_r11_k9) |>.o ((z0 _).r c2_r11_s0)
private lemma cov_r13 : CC 5100000013 280010379325 := (c7 c0_r13_k0 c0_r13_k1 c0_r13_k2 c0_r13_k3 c0_r13_k4 c0_r13_k5 c0_r13_k6).o (c9 c1_r13_k0 c1_r13_k1 c1_r13_k2 c1_r13_k3 c1_r13_k4 c1_r13_k5 c1_r13_k6 c1_r13_k7 c1_r13_k8) |>.o ((((((((((((z0 _).r c2_r13_s0).e c2_r13_s1).e c2_r13_s2).e c2_r13_s3).e c2_r13_s4).e c2_r13_s5).e c2_r13_s6).e c2_r13_s7).e c2_r13_s8).e c2_r13_s9).e c2_r13_s10)
private lemma cov_r17 : CC 5100000017 280020274193 := (c7 c0_r17_k0 c0_r17_k1 c0_r17_k2 c0_r17_k3 c0_r17_k4 c0_r17_k5 c0_r17_k6).o ((c9 c1_r17_k0 c1_r17_k1 c1_r17_k2 c1_r17_k3 c1_r17_k4 c1_r17_k5 c1_r17_k6 c1_r17_k7 c1_r17_k8).r c1_r17_k9) |>.o ((((z0 _).r c2_r17_s0).e c2_r17_s1).r c2_r17_s2)
private lemma cov_r19 : CC 5100000019 280011360307 := (c7 c0_r19_k0 c0_r19_k1 c0_r19_k2 c0_r19_k3 c0_r19_k4 c0_r19_k5 c0_r19_k6).o ((c9 c1_r19_k0 c1_r19_k1 c1_r19_k2 c1_r19_k3 c1_r19_k4 c1_r19_k5 c1_r19_k6 c1_r19_k7 c1_r19_k8).r c1_r19_k9) |>.o ((z0 _).r c2_r19_s0)
private lemma cov_r23 : CC 5100000023 280060378487 := (c7 c0_r23_k0 c0_r23_k1 c0_r23_k2 c0_r23_k3 c0_r23_k4 c0_r23_k5 c0_r23_k6).o ((c9 c1_r23_k0 c1_r23_k1 c1_r23_k2 c1_r23_k3 c1_r23_k4 c1_r23_k5 c1_r23_k6 c1_r23_k7 c1_r23_k8).r c1_r23_k9) |>.o ((((z0 _).r c2_r23_s0).e c2_r23_s1).r c2_r23_s2)
private lemma cov_r25 : CC 5100000025 280029691945 := (c7 c0_r25_k0 c0_r25_k1 c0_r25_k2 c0_r25_k3 c0_r25_k4 c0_r25_k5 c0_r25_k6).o ((c9 c1_r25_k0 c1_r25_k1 c1_r25_k2 c1_r25_k3 c1_r25_k4 c1_r25_k5 c1_r25_k6 c1_r25_k7 c1_r25_k8).r c1_r25_k9) |>.o ((z0 _).r c2_r25_s0)
private lemma cov_r29 : CC 5100000029 280028748509 := (c7 c0_r29_k0 c0_r29_k1 c0_r29_k2 c0_r29_k3 c0_r29_k4 c0_r29_k5 c0_r29_k6).o ((c9 c1_r29_k0 c1_r29_k1 c1_r29_k2 c1_r29_k3 c1_r29_k4 c1_r29_k5 c1_r29_k6 c1_r29_k7 c1_r29_k8).r c1_r29_k9) |>.o ((z0 _).r c2_r29_s0)
private lemma cov_r31 : CC 5100000031 280022952463 := (c7 c0_r31_k0 c0_r31_k1 c0_r31_k2 c0_r31_k3 c0_r31_k4 c0_r31_k5 c0_r31_k6).o (c9 c1_r31_k0 c1_r31_k1 c1_r31_k2 c1_r31_k3 c1_r31_k4 c1_r31_k5 c1_r31_k6 c1_r31_k7 c1_r31_k8) |>.o ((z0 _).r c2_r31_s0)
private lemma cov_r35 : CC 5100000035 280021408931 := (c7 c0_r35_k0 c0_r35_k1 c0_r35_k2 c0_r35_k3 c0_r35_k4 c0_r35_k5 c0_r35_k6).o (c9 c1_r35_k0 c1_r35_k1 c1_r35_k2 c1_r35_k3 c1_r35_k4 c1_r35_k5 c1_r35_k6 c1_r35_k7 c1_r35_k8) |>.o ((z0 _).r c2_r35_s0)
private lemma cov_r37 : CC 5100000037 280062843541 := (c7 c0_r37_k0 c0_r37_k1 c0_r37_k2 c0_r37_k3 c0_r37_k4 c0_r37_k5 c0_r37_k6).o ((c9 c1_r37_k0 c1_r37_k1 c1_r37_k2 c1_r37_k3 c1_r37_k4 c1_r37_k5 c1_r37_k6 c1_r37_k7 c1_r37_k8).r c1_r37_k9) |>.o (((z0 _).e c2_r37_s0).r c2_r37_s1)
private lemma cov_r41 : CC 5100000041 280032654761 := (c7 c0_r41_k0 c0_r41_k1 c0_r41_k2 c0_r41_k3 c0_r41_k4 c0_r41_k5 c0_r41_k6).o (c9 c1_r41_k0 c1_r41_k1 c1_r41_k2 c1_r41_k3 c1_r41_k4 c1_r41_k5 c1_r41_k6 c1_r41_k7 c1_r41_k8) |>.o ((z0 _).r c2_r41_s0)
private lemma cov_r43 : CC 5100000043 280026649195 := (c7 c0_r43_k0 c0_r43_k1 c0_r43_k2 c0_r43_k3 c0_r43_k4 c0_r43_k5 c0_r43_k6).o ((c9 c1_r43_k0 c1_r43_k1 c1_r43_k2 c1_r43_k3 c1_r43_k4 c1_r43_k5 c1_r43_k6 c1_r43_k7 c1_r43_k8).r c1_r43_k9) |>.o ((z0 _).r c2_r43_s0)
private lemma cov_r47 : CC 5100000047 280031086847 := (c7 c0_r47_k0 c0_r47_k1 c0_r47_k2 c0_r47_k3 c0_r47_k4 c0_r47_k5 c0_r47_k6).o ((c9 c1_r47_k0 c1_r47_k1 c1_r47_k2 c1_r47_k3 c1_r47_k4 c1_r47_k5 c1_r47_k6 c1_r47_k7 c1_r47_k8).r c1_r47_k9) |>.o ((z0 _).r c2_r47_s0)

theorem join_covered :
    ∀ t : ℕ, Nat.Coprime t 6 → 5100000000 ≤ t → t < 280010379325 → OddSpectrum.HasCount t := by
 intro t hcop hlo hhi
 have h2 : t % 2 ≠ 0 := fun h0 => by have hd : 2 ∣ Nat.gcd t 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide); rw [hcop] at hd; omega
 have h3 : t % 3 ≠ 0 := fun h0 => by have hd : 3 ∣ Nat.gcd t 6 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (by decide); rw [hcop] at hd; omega
 have hc : t % 48 = 1 \/ t % 48 = 5 \/ t % 48 = 7 \/ t % 48 = 11 \/ t % 48 = 13 \/ t % 48 = 17 \/ t % 48 = 19 \/ t % 48 = 23 \/
   t % 48 = 25 \/ t % 48 = 29 \/ t % 48 = 31 \/ t % 48 = 35 \/ t % 48 = 37 \/ t % 48 = 41 \/ t % 48 = 43 \/ t % 48 = 47 := by omega
 rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
 · exact cov_r1.u
 · exact cov_r5.u
 · exact cov_r7.u
 · exact cov_r11.u
 · exact cov_r13.u
 · exact cov_r17.u
 · exact cov_r19.u
 · exact cov_r23.u
 · exact cov_r25.u
 · exact cov_r29.u
 · exact cov_r31.u
 · exact cov_r35.u
 · exact cov_r37.u
 · exact cov_r41.u
 · exact cov_r43.u
 · exact cov_r47.u

end OddSpectrum.Join
