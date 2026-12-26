import Mathlib
import Conjectures.Collatz.CensusPrefixDelay
import Conjectures.Collatz.CensusMarkedTime

namespace DoubleCorrection

/-- A full turn, repeated i times, is linear in i modulo the square of the modulus. -/
lemma expansion (h Q x i : ℕ) (c : ℤ) (turn : (2:ℤ)^Q = 1 + 3^h * c) :
    (2:ℤ)^(x+Q*i) ≡ 2^x + 3^h * (c * 2^x * i) [ZMOD 3^(h+h)] := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, ← add_assoc, pow_add _ _ Q, turn]
    refine (ih.mul_right _).trans ?_
    rw [Int.modEq_iff_dvd, pow_add]
    refine ⟨-c^2 * 2^x * i, ?_⟩
    push_cast
    ring

lemma scalarSolution (b e : ℕ) (c d : ℤ) :
    ∃ t : ℕ, t < 3^e ∧ ((1+3*c) * (2:ℤ)^b) * t ≡ d [ZMOD 3^e] := by
  have h1 : IsCoprime (1+3*c) 3 := ⟨1, -c, by ring⟩
  have h2 : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have hc : IsCoprime ((1+3*c) * (2:ℤ)^b) (3^e) := (h1.mul_left h2.pow_left).pow_right
  obtain ⟨u,v,hu⟩ := hc
  have hp : 0 < (3:ℤ)^e := by positivity
  have hz := Int.emod_nonneg (u*d) hp.ne'
  refine ⟨(u*d % 3^e).toNat, (Int.toNat_lt hz).mpr ?_, ?_⟩
  · push_cast
    exact Int.emod_lt_of_pos _ hp
  · rw [Int.toNat_of_nonneg hz]
    refine ((Int.mod_modEq (u*d) (3^e)).mul_left _).trans ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨v*d, by linear_combination -d * hu⟩

/-- Use a freely chosen slope 3w to write the correction as two short nonnegative digits. -/
lemma splitDigit (k t : ℕ) (ht : t < 3^(k-(k+1)/2)) :
    let s := k/4
    let w := 3^s+1
    ∃ i j : ℕ, i < 6*3^s ∧ j < 6*3^s ∧ 3*w*i+j = t := by
  intro s w
  have hp : 0 < 3^s := by positivity
  have hw : 0 < 3*w := by unfold w; omega
  refine ⟨t / (3*w), t % (3*w), ?_, ?_, by rw [add_comm, Nat.mod_add_div]⟩
  · have he : k-(k+1)/2 ≤ s+s+1 := by unfold s; omega
    apply (Nat.div_lt_iff_lt_mul hw).mpr
    refine ht.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 3) he).trans ?_)
    rw [pow_succ, pow_add]
    unfold w
    nlinarith
  · exact (Nat.mod_lt _ hw).trans_le (by unfold w; omega)

lemma shiftedHit (k h Q a b w z : ℕ) (c : ℤ)
    (hlo : h ≤ k) (hhi : k ≤ h+h) (turn : (2:ℤ)^Q = 1 + 3^h * (1+3*c))
    (slope : (2:ℤ)^a ≡ (w:ℤ) * 2^b [ZMOD 3^h])
    (start : 3 * (2:ℤ)^a + 2^b ≡ (z:ℤ) [ZMOD 3^h]) :
    ∃ t : ℕ, t < 3^(k-h) ∧ ∀ i j : ℕ, 3*w*i+j = t →
      Nat.ModEq (3^k) (3*2^(a+Q*i) + 2^(b+Q*j)) z := by
  obtain ⟨d,hd⟩ := start.dvd
  obtain ⟨t,ht,hv⟩ := scalarSolution b (k-h) c d
  refine ⟨t,ht,fun i j he => ?_⟩
  subst t
  apply Int.natCast_modEq_iff.mp
  push_cast
  have div : (3:ℤ)^k ∣ 3^(h+h) := pow_dvd_pow _ hhi
  have hA := (expansion h Q a i (1+3*c) turn).of_dvd div
  have hB := (expansion h Q b j (1+3*c) turn).of_dvd div
  refine ((hA.mul_left 3).add hB).trans ?_
  have hs := (slope.mul_left ((1+3*c)*i)).mul_left' (c := (3:ℤ)^h)
  rw [← pow_add] at hs
  have hs' := hs.of_dvd div
  have hf := hv.mul_left' (c := (3:ℤ)^h)
  rw [← pow_add, Nat.add_sub_of_le hlo] at hf
  push_cast at hf
  rw [Int.modEq_iff_dvd] at hs' hf ⊢
  obtain ⟨u,hu⟩ := hs'
  obtain ⟨v,hv⟩ := hf
  refine ⟨3*u+v, ?_⟩
  linear_combination hd + 3*hu + hv

end DoubleCorrection

namespace DoubleCorrection

theorem bigEnough (k : ℕ) (hk : 2 ≤ k) :
    (2 * 3 ^ ((k+1)/2 - 1)) * (6 * 3 ^ (k/4)) ≤
      ⌈4 * (2 + Real.log ((2 * 3 ^ (k-1) : ℕ) : ℝ)) *
        Real.rpow ((2 * 3 ^ (k-1) : ℕ) : ℝ) ((3 : ℝ) / 4)⌉₊ := by
  let q : ℕ := 2 * 3 ^ (k-1)
  let L : ℕ := (2 * 3 ^ ((k+1)/2 - 1)) * (6 * 3 ^ (k/4))
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (show 1 ≤ q from Nat.succ_le_of_lt (by dsimp [q]; positivity))
  have hq0 : 0 ≤ (q : ℝ) := Nat.cast_nonneg _
  have hfour : L ^ 4 ≤ 8 ^ 4 * q ^ 3 := by
    have hL : L = 12 * 3 ^ ((k+1)/2 - 1 + k/4) := by
      dsimp only [L]
      rw [pow_add]
      ring
    have he : ((k+1)/2 - 1 + k/4) * 4 ≤ (k-1) * 3 := by omega
    rw [hL, mul_pow, ← pow_mul]
    dsimp only [q]
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) he)
  have hL : (L : ℝ) ≤ 8 * Real.rpow (q : ℝ) ((3 : ℝ) / 4) := by
    apply le_of_pow_le_pow_left₀ (n := 4) (by decide)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg hq0 _))
    rw [mul_pow, ← Real.rpow_mul_natCast hq0]
    norm_num
    exact_mod_cast hfour
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans hL (le_trans ?_ (Nat.le_ceil _))
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_nonneg hq])
    (Real.rpow_nonneg hq0 _)

end DoubleCorrection

namespace DoubleCorrection

theorem initial (h L w z : ℕ) (hh : 1 ≤ h) (hw : w % 3 ≠ 0) (hz : z % 3 ≠ 0) :
    ∃ a b : ℕ, a < 2 * 3^(h-1) ∧ b < 2 * 3^(h-1) ∧
    (2:ℤ)^a ≡ (w:ℤ) * 2^(L+b) [ZMOD 3^h] ∧
    3 * (2:ℤ)^a + 2^(L+b) ≡ (z:ℤ) [ZMOD 3^h] := by
  let q := 2 * 3^(h-1)
  have hq : 0 < q := by unfold q; positivity
  have turn (u : ℤ) (hu : u % 3 ≠ 0) :
      ∃ i : ℕ, i < q ∧ (2:ℤ)^i ≡ u [ZMOD 3^h] := by
    obtain ⟨i, hi, hiu⟩ := LingzeDelay.unitturn u hu (h-1)
    rw [Nat.sub_add_cancel hh] at hiu
    exact ⟨i, hi, hiu⟩
  have tick : (2:ℤ)^q ≡ 1 [ZMOD 3^h] := by
    have e := Int.natCast_modEq_iff.mpr (LingzeDelay.tick (h-1))
    rw [Nat.sub_add_cancel hh] at e
    push_cast at e
    exact e
  have reduce (u : ℕ) : (2:ℤ)^u ≡ (2:ℤ)^(u % q) [ZMOD 3^h] := by
    have e := Int.natCast_modEq_iff.mpr (LingzeDelay.reduce (h-1) u)
    rw [Nat.sub_add_cancel hh] at e
    push_cast at e
    exact e
  obtain ⟨s, _, hs⟩ := turn (w:ℤ) (by omega)
  obtain ⟨r, _, hr⟩ := turn (z:ℤ) (by omega)
  obtain ⟨u, _, hu⟩ := turn (3 * (w:ℤ) + 1) (by omega)
  let t := (u+L) % q
  let v := r + q - t
  let b := v % q
  let a := (s + (L+b)) % q
  have hsum : t + v = r + q := by
    have ht : t < q := Nat.mod_lt _ hq
    unfold v
    omega
  have ha : (2:ℤ)^a ≡ (w:ℤ) * 2^(L+b) [ZMOD 3^h] := by
    apply (reduce (s+(L+b))).symm.trans
    rw [pow_add]
    exact hs.mul_right _
  have hcoef : (3 * (w:ℤ) + 1) * 2^L ≡ (2:ℤ)^t [ZMOD 3^h] := by
    apply (hu.symm.mul_right _).trans
    rw [← pow_add]
    exact reduce _
  refine ⟨a, b, Nat.mod_lt _ hq, Nat.mod_lt _ hq, ha, ?_⟩
  calc
    3 * (2:ℤ)^a + 2^(L+b) ≡ 3 * ((w:ℤ) * 2^(L+b)) + 2^(L+b) [ZMOD 3^h] :=
      (ha.mul_left 3).add_right _
    _ = (3 * (w:ℤ) + 1) * 2^L * 2^b := by rw [pow_add]; ring
    _ ≡ (2:ℤ)^t * 2^v [ZMOD 3^h] := hcoef.mul (reduce v).symm
    _ = (2:ℤ)^r * 2^q := by rw [← pow_add, hsum, pow_add]
    _ ≡ (z:ℤ) * 1 [ZMOD 3^h] := hr.mul tick
    _ = (z:ℤ) := mul_one _

end DoubleCorrection

namespace DoubleCorrection
open LingzeDelay LingzeTime

lemma doubleResidue (l B a b m y : ℕ) (ha : a < b) (hb : b < m)
    (he : 3 * 2 ^ a + 2 ^ b + 9 * B ≡ 2 ^ m * y [MOD 3 ^ (l+2)]) :
    R (l+1) (R l B a) (b-(a+1)) ≡ 2^(remn (remn m a) (b-(a+1)))*y [MOD 3^(l+2)] := by
  let d := b - (a + 1)
  have u := (req l B a).mul_left' 3
  rw [← pow_succ' 3 (l+1)] at u
  have v := (req (l+1) (R l B a) d).mul_left (2^(a+1))
  have ad : a + 1 + d = b := by unfold d; omega
  rw [mul_add, ← pow_add, ad, mul_left_comm _ 3, ← mul_assoc _ _ (R (l+1) (R l B a) d),
    ← pow_add, ← add_assoc, ad] at v
  have cp : Nat.Coprime (3^(l+2)) (2^(b+1)) := Nat.Coprime.pow _ _ (by decide)
  apply Nat.ModEq.cancel_left_of_coprime cp
  rw [← mul_assoc, ← pow_add, show b+1+remn (remn m a) (b-(a+1)) = m by unfold remn; omega]
  refine v.symm.trans ((u.symm.add_left (2^b)).trans ?_)
  rwa [show 2^b + 3*(2^a+3*B) = 3*2^a+2^b+9*B by ring]

theorem reach (k L : ℕ) (hk : 2 ≤ k)
    (cover : ∀ z : ℕ, z % 3 ≠ 0 → ∃ a b : ℕ, a < L ∧ L ≤ b ∧ b < 2 * L ∧
      Nat.ModEq (3 ^ k) (3 * 2 ^ a + 2 ^ b) z) :
    ∀ h c m y : ℕ, c < 2 ^ h → K h c + 2 = k → 2 * L ≤ m → 3 ^ k < y →
      y < 2 * 3 ^ k → y % 3 ≠ 0 → ∃ x ∈ I (h + m), x % (2 ^ h) = c ∧ U (h + m) x = y := by
  intro h c m y hc ck hm yl yu yn
  let l := k - 2
  have lk : l + 2 = k := Nat.sub_add_cancel hk
  have kh : K h c = l := Nat.add_right_cancel (ck.trans lk.symm)
  let B := U h c
  have bl : B < 3^l := by simpa [B,kh] using (block h c 1).2 (by simpa using hc)
  have b9 : 9 * B < 3^k := by
    rw [← lk, pow_add]
    change 9 * B < 3^l * 3^2
    omega
  have low : 9*B ≤ 2^m*y :=
    (b9.trans yl).le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have nz : (2^m*y-9*B) % 3 ≠ 0 := by
    have ny : ¬ 3 ∣ 2^m*y := fun H => (Nat.prime_three.dvd_mul.mp H).elim
      (fun j => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow j))
      (fun j => yn (Nat.dvd_iff_mod_eq_zero.mp j))
    omega
  obtain ⟨a,b,ha,hab,hb,e⟩ := cover _ nz
  have eq := e.add_right (9*B)
  rw [Nat.sub_add_cancel low, ← lk] at eq
  have good : Good (l+2) y := by
    rw [lk]
    exact ⟨yl,yu,yn⟩
  have pos : 0 < cnt h c m y := by
    rw [reindex h c l m y hc kh]
    change 0 < N l B m y
    rw [sumN _ _ _ _ _ bl (by omega) good]
    refine Finset.sum_pos' (fun i _ => Nat.zero_le _) ⟨a,Finset.mem_range.mpr (by omega),?_⟩
    rw [sumN _ _ _ _ _ (rlt _ _ _) (by omega) good]
    refine Finset.sum_pos' (fun i _ => Nat.zero_le _)
      ⟨b-(a+1),Finset.mem_range.mpr (by unfold remn;omega),?_⟩
    rw [noN _ _ _ _ (rlt _ _ _) good,ite_eq_left (doubleResidue l B a b m y (by omega) (by omega) eq)]
    exact Nat.zero_lt_one
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  exact ⟨x, Finset.mem_filter.mp hx⟩

end DoubleCorrection

namespace DoubleCorrection

theorem coverAll (k L : ℕ) (hk : 2 ≤ k)
    (hL : 2 * 3^((k+1)/2-1) * (6 * 3^(k/4)) ≤ L) (z : ℕ) (hz : z % 3 ≠ 0) :
    ∃ a b : ℕ, a < L ∧ L ≤ b ∧ b < 2 * L ∧ 3*2^a + 2^b ≡ z [MOD 3^k] := by
  let h := (k+1)/2
  let Q := 2*3^(h-1)
  let w := 3^(k/4)+1
  have hh : 1 ≤ h := by unfold h; omega
  have hw : w % 3 ≠ 0 := by
    unfold w
    cases k/4 with
    | zero => decide
    | succ s => rw [pow_succ]; omega
  obtain ⟨a,b,ha,hb,hs,he⟩ := initial h L w z hh hw hz
  obtain ⟨c,hc⟩ := LingzeDelay.turn (h-1)
  rw [Nat.sub_add_cancel hh] at hc
  obtain ⟨t,ht,hit⟩ := shiftedHit k h Q a (L+b) w z c (by unfold h; omega)
    (by unfold h; omega) hc hs he
  obtain ⟨i,j,hi,hj,eq⟩ := splitDigit k t ht
  have bound (u v : ℕ) (hu : u < Q) (hv : v < 6*3^(k/4)) : u + Q*v < L := by
    apply lt_of_lt_of_le _ hL
    have h1 := Nat.mul_le_mul_left Q (show v+1 ≤ 6*3^(k/4) from hv)
    rw [Nat.mul_succ] at h1
    change u + Q*v < Q * (6 * 3^(k/4))
    omega
  have hb' := bound b j hb hj
  exact ⟨a+Q*i, L+b+Q*j, bound a i ha hi, by omega, by omega, hit i j eq⟩

end DoubleCorrection

theorem Conjectures.Collatz.CensusDoubleCorrection : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let W : ℕ → ℕ → Finset ℕ := fun n x => (Finset.range n).filter (fun i => Tn i x % 2 = 1); let K : ℕ → ℕ → ℕ := fun n x => (W n x).card; let q : ℕ → ℕ := fun j => if j = 0 then 1 else 2 * 3 ^ (j - 1); let U : ℕ → ℕ := fun q => ⌈4 * (2 + Real.log (q : ℝ)) * Real.rpow (q : ℝ) ((3 : ℝ) / 4)⌉₊; ∀ k : ℕ, 2 ≤ k → (let L := U (q k); (∀ z : ℕ, z % 3 ≠ 0 → ∃ a b : ℕ, a < L ∧ L ≤ b ∧ b < 2 * L ∧ Nat.ModEq (3 ^ k) (3 * 2 ^ a + 2 ^ b) z) ∧ (∀ h c m y : ℕ, c < 2 ^ h → K h c + 2 = k → 2 * L ≤ m → 3 ^ k < y → y < 2 * 3 ^ k → y % 3 ≠ 0 → ∃ x ∈ I (h + m), x % (2 ^ h) = c ∧ Tn (h + m) x = y)))) := by
  intro T Tn I W K q U k hk L
  have bound : 2 * 3^((k+1)/2-1) * (6 * 3^(k/4)) ≤ L := by
    unfold L U q
    rw [ite_eq_right (show k ≠ 0 by omega)]
    exact DoubleCorrection.bigEnough k hk
  have cover := DoubleCorrection.coverAll k L hk bound
  exact ⟨cover, DoubleCorrection.reach k L hk cover⟩
