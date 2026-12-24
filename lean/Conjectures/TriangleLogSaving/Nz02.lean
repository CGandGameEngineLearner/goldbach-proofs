import Mathlib
import Conjectures.TriangleLogSaving.Nf01.Aux1
import Conjectures.TriangleLogSaving.Nf01.Aux2
/- SPDX-License-Identifier: Apache-2.0
Adapted from rainbowxxx, NF01, goldbach-proofs d27a3b4f4a903dc0dfd83d230c1f7831c46cc726.
The analytic estimates and block filling follow that construction. The jump
argument, variable-width bands, and the two sharp cumulative schedules are new. -/
noncomputable section
namespace NZ
open Finset Filter MeasureTheory
open scoped Classical
def tick (n : ℕ) (s : ℝ) (q : ℕ) :=
  ∃ p ∈ Finset.Icc 2 n, Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q
def cnt (n : ℕ) (F : Finset ℕ) (s : ℝ) : ℝ := (F.filter (tick n s)).card
def pts (n : ℕ) (F : Finset ℕ) (s : ℝ) : ℝ :=
  min ((F.card:ℝ) - 4*cnt n F s)
    ((F.card:ℝ) + 30*cnt n F s - 10*((F.filter fun q => ¬Nat.Prime (n-q)).card:ℝ))
def jr := Set.Icc (1/3:ℝ) (1/2)
lemma up {n : ℕ} (hn : 1 < n) {s t : ℝ} (h : s ≤ t) {q : ℕ} :
    tick n s q → tick n t q := by
  rintro ⟨p,a,b,c,d,e⟩
  exact ⟨p,a,b,c,d.trans (mul_le_mul_of_nonneg_right h
    (Real.log_nonneg (by exact_mod_cast hn.le))),e⟩
lemma cm {n : ℕ} (hn : 1 < n) (F : Finset ℕ) : Monotone (cnt n F) := by
  intro s t h
  unfold cnt
  apply Nat.cast_le.mpr
  apply card_le_card
  intro q hq
  exact mem_filter.mpr ⟨(mem_filter.mp hq).1, up hn h (mem_filter.mp hq).2⟩
lemma agree (n : ℕ) (F : Finset ℕ) (s : ℝ) :
    (((F.filter fun q => ∃ p ∈ Finset.Icc 2 n,
      Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q).card):ℝ) = cnt n F s := by
  unfold cnt
  congr 2
  ext q
  simp only [mem_filter,tick]
private lemma eventually_pow_two_log_rpow {A r : ℝ} (hr : 0 < r) :
    ∀ᶠ k : ℕ in atTop, A * Real.log ((2 ^ k : ℕ) : ℝ) ^ (12 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) ^ r := by
  have h1 : (fun x : ℝ => Real.log x) =o[atTop] (fun x : ℝ => x ^ (r / 12)) :=
    isLittleO_log_rpow_atTop (by positivity)
  have htend : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
  have h2 : ∀ᶠ x : ℝ in atTop,
      |Real.log x| ≤ (1 / (max |A| 1 + 1)) ^ (1 / 12 : ℝ) * |x ^ (r / 12)| := by
    have hc : 0 < (1 / (max |A| 1 + 1)) ^ (1 / 12 : ℝ) := by positivity
    exact (h1.bound hc).mono fun x hx => by simpa [Real.norm_eq_abs] using hx
  filter_upwards [htend.eventually h2, htend.eventually_ge_atTop 2] with k hk hx2
  set X : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by linarith
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hlog_nn, abs_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hk
  have hpow12 : Real.log X ^ (12 : ℕ) ≤ (1 / (max |A| 1 + 1)) * X ^ r := by
    have h12 := pow_le_pow_left₀ hlog_nn hk 12
    rw [mul_pow] at h12
    have hc12 : ((1 / (max |A| 1 + 1)) ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = 1 / (max |A| 1 + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hX12 : (X ^ (r / 12)) ^ (12 : ℕ) = X ^ r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
      ring_nf
    rw [hc12, hX12] at h12
    exact h12
  have hA_le : A ≤ max |A| 1 + 1 := by
    have := le_abs_self A
    have := le_max_left |A| 1
    linarith
  have hposA : 0 < max |A| 1 + 1 := by linarith [le_max_right |A| 1]
  calc A * Real.log X ^ (12 : ℕ)
      ≤ (max |A| 1 + 1) * Real.log X ^ (12 : ℕ) := mul_le_mul_of_nonneg_right hA_le (pow_nonneg hlog_nn 12)
    _ ≤ (max |A| 1 + 1) * ((1 / (max |A| 1 + 1)) * X ^ r) := mul_le_mul_of_nonneg_left hpow12 hposA.le
    _ = X ^ r := by field_simp [hposA.ne']
private lemma eventually_exp_sqrt_dominates {A c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop,
      A * Real.log ((2 ^ k : ℕ) : ℝ) ^ (8 : ℕ) *
        Real.exp (-c * Real.sqrt (Real.log ((2 ^ k : ℕ) : ℝ))) ≤ 1 := by
  have htendX : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have htendU : Tendsto (fun k : ℕ => c * Real.sqrt (Real.log ((2 ^ k : ℕ) : ℝ))) atTop atTop :=
    (Tendsto.const_mul_atTop hc (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)).comp htendX
  have htend0 : Tendsto (fun y : ℝ => y ^ (16 : ℕ) * Real.exp (-y)) atTop (nhds 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16
  have hposA : 0 < max |A| 1 + 1 := by linarith [le_max_right |A| 1]
  have hε : 0 < c ^ (16 : ℕ) / (max |A| 1 + 1) := by positivity
  have hbound : ∀ᶠ y : ℝ in atTop, y ^ (16 : ℕ) * Real.exp (-y) < c ^ (16 : ℕ) / (max |A| 1 + 1) :=
    htend0.eventually (gt_mem_nhds hε)
  filter_upwards [htendU.eventually hbound, htendX.eventually_ge_atTop 2] with k hk hx2
  set L := Real.log ((2 ^ k : ℕ) : ℝ)
  set u := Real.sqrt L
  have hLnn : 0 ≤ L := Real.log_nonneg (by linarith)
  have hu16 : u ^ (16 : ℕ) = L ^ (8 : ℕ) := by
    have hsq : u ^ (2 : ℕ) = L := Real.sq_sqrt hLnn
    rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, hsq]
  have hmul : (c * u) ^ (16 : ℕ) * Real.exp (-(c * u)) =
      c ^ (16 : ℕ) * (L ^ (8 : ℕ) * Real.exp (-c * u)) := by
    rw [mul_pow, hu16, neg_mul]; ring
  rw [hmul] at hk
  have hc16 : 0 < c ^ (16 : ℕ) := pow_pos hc 16
  have hL8 : L ^ (8 : ℕ) * Real.exp (-c * u) ≤ 1 / (max |A| 1 + 1) := by
    have h1 : c ^ (16 : ℕ) * (L ^ (8 : ℕ) * Real.exp (-c * u)) ≤ c ^ (16 : ℕ) * (1 / (max |A| 1 + 1)) := by
      rw [mul_one_div]; exact hk.le
    exact le_of_mul_le_mul_left h1 hc16
  have hA_le : A ≤ max |A| 1 + 1 := by linarith [le_abs_self A, le_max_left |A| 1]
  calc A * L ^ (8 : ℕ) * Real.exp (-c * u)
      = A * (L ^ (8 : ℕ) * Real.exp (-c * u)) := by ring
    _ ≤ (max |A| 1 + 1) * (L ^ (8 : ℕ) * Real.exp (-c * u)) :=
        mul_le_mul_of_nonneg_right hA_le (by positivity)
    _ ≤ (max |A| 1 + 1) * (1 / (max |A| 1 + 1)) := mul_le_mul_of_nonneg_left hL8 hposA.le
    _ = 1 := by field_simp [hposA.ne']
private lemma eventually_log_log_cube_le_log :
    ∀ᶠ k : ℕ in atTop,
      80 * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (3 : ℕ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) := by
  have htendL : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have ho : (fun y : ℝ => Real.log y) =o[atTop] (fun y : ℝ => y ^ (1 / 3 : ℝ)) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hbound : ∀ᶠ y : ℝ in atTop,
      |Real.log y| ≤ (1 / 5 : ℝ) * |y ^ (1 / 3 : ℝ)| :=
    (ho.bound (by norm_num : (0 : ℝ) < 1 / 5)).mono fun y hy => by
      simpa [Real.norm_eq_abs] using hy
  filter_upwards [htendL.eventually hbound, htendL.eventually_ge_atTop 2] with k hk hL2
  set L := Real.log ((2 ^ k : ℕ) : ℝ)
  have hLpos : 0 < L := by linarith
  have hll_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [abs_of_nonneg hll_nn, abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hk
  have h3 := pow_le_pow_left₀ hll_nn hk 3
  have hL3 : (L ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = L := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    norm_num
  rw [mul_pow, hL3] at h3
  norm_num at h3
  linarith
def room (N M : ℕ) (pt cap : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) :=
  ∀ j < N, ∀ a < M,
    ((S ∩ Finset.Ico (pt j) (pt (j+1))).filter fun q => q % M = a).card ≤ k * cap j
lemma room_add {N M : ℕ} {pt cap : ℕ → ℕ} {k l : ℕ} {S T : Finset ℕ}
    (h : room N M pt cap k S) (g : room N M pt cap l T) :
    room N M pt cap (k+l) (S ∪ T) := by
  intro j hj a ha
  rw [Finset.union_inter_distrib_right,Finset.filter_union,add_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add (h j hj a ha) (g j hj a ha))
def cum (e : Bool) : ℕ → ℕ
| 0 => 0
| 1 => 49
| 2 => 98
| 3 => if e then 120 else 98
| 4 => if e then 165 else 98
| 5 => if e then 165 else 120
| 6 => 165
| 7 => 230
| 8 => 295
| _ => 360
def edge (δ : ℝ) (i : ℕ) : ℝ := 34/100 + i * δ
lemma ladder {n m N M : ℕ} {pt cap : ℕ → ℕ} {δ : ℝ} (e : Bool)
    (hn : 1 < n) (hδ : 0 < δ) (hd : δ ≤ 1/100)
    (P : ℕ → Prop)
    (prime : ∃ S : Finset ℕ, S.card = 240*m ∧ room N M pt cap 1 S ∧
      ∀ q ∈ S, P q ∧ Nat.Prime (n-q) ∧ ¬tick n (1/2) q)
    (bands : ∀ i : ℕ, i < 9 → ∀ t : ℕ, t ≤ 240*m → ∃ S : Finset ℕ,
      S.card = t ∧ room N M pt cap 1 S ∧
      ∀ q ∈ S, P q ∧ ¬Nat.Prime (n-q) ∧ ¬tick n (edge δ i) q ∧ tick n (edge δ (i+1)) q) :
    ∃ S : Finset ℕ, (∀ q ∈ S, P q) ∧ room N M pt cap 10 S ∧
      S.card = 600*m ∧ (S.filter fun q => ¬Nat.Prime (n-q)).card = 360*m ∧
      (∀ i : ℕ, i ≤ 9 → cnt n S (edge δ i) = (cum e i:ℝ)*m) ∧
      cnt n S (1/2) = 360*(m:ℝ) := by
  have em : Monotone (edge δ) := by
    intro i j h
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hδ.le) _
  have small : edge δ 9 ≤ 1/2 := by unfold edge; norm_num; linarith
  have build (j : ℕ) (hj : j ≤ 9) : ∃ S : Finset ℕ, S.card = cum e j * m ∧ room N M pt cap j S ∧
      (∀ q ∈ S, P q ∧ ¬Nat.Prime (n-q) ∧ tick n (edge δ j) q) ∧
      ∀ i ≤ j, cnt n S (edge δ i) = (cum e i:ℝ)*m := by
    induction j with
    | zero =>
      refine ⟨∅, by simp [cum], by simp [room], by simp, ?_⟩
      intro i hi
      simp [show i = 0 by omega, cnt, cum]
    | succ j ih =>
      obtain ⟨S,cs,rs,ps,es⟩ := ih (by omega)
      have hh : cum e j ≤ cum e (j+1) ∧ cum e (j+1)-cum e j ≤ 240 := by
        have hi : j ≤ 8 := by omega
        cases e <;> interval_cases j <;> decide
      obtain ⟨T,ct,rt,pt'⟩ := bands j hj ((cum e (j+1)-cum e j)*m)
        (Nat.mul_le_mul_right m hh.2)
      have ds : Disjoint S T := disjoint_left.mpr fun q h k =>
        (pt' q k).2.2.1 (ps q h).2.2
      have cc : (S ∪ T).card = cum e (j+1)*m := by
        rw [card_union_of_disjoint ds,cs,ct,← add_mul,Nat.add_sub_of_le hh.1]
      have pp (q : ℕ) (hq : q ∈ S ∪ T) : P q ∧ ¬Nat.Prime (n-q) ∧ tick n (edge δ (j+1)) q := by
        rcases mem_union.mp hq with h|h
        · exact ⟨(ps q h).1,(ps q h).2.1,up hn (em (Nat.le_succ _)) (ps q h).2.2⟩
        · exact ⟨(pt' q h).1,(pt' q h).2.1,(pt' q h).2.2.2⟩
      refine ⟨_,cc,room_add rs rt,pp,?_⟩
      intro i hi
      by_cases hi' : i ≤ j
      · have h : T.filter (tick n (edge δ i)) = ∅ :=
          filter_eq_empty_iff.mpr fun q h hq => (pt' q h).2.2.1 (up hn (em hi') hq)
        unfold cnt
        rw [filter_union,h,union_empty]
        exact es _ hi'
      · rw [show i = j+1 by omega,cnt,filter_eq_self.mpr (fun q h => (pp q h).2.2),cc]
        push_cast
        rfl
  obtain ⟨S,cs,rs,ps,es⟩ := build 9 le_rfl
  obtain ⟨T,ct,rt,pt'⟩ := prime
  have ds : Disjoint S T := disjoint_left.mpr fun q h k => (ps q h).2.1 (pt' q k).2.1
  change S.card = 360*m at cs
  have he (s : ℝ) (hs : s ≤ 1/2) : cnt n (S ∪ T) s = cnt n S s := by
    have z : T.filter (tick n s) = ∅ :=
      filter_eq_empty_iff.mpr fun q h hq => (pt' q h).2.2 (up hn hs hq)
    unfold cnt
    rw [filter_union,z,union_empty]
  refine ⟨S ∪ T,?_,room_add rs rt,?_,?_,?_,?_⟩
  · intro q h
    exact (mem_union.mp h).elim (fun k => (ps q k).1) (fun k => (pt' q k).1)
  · rw [card_union_of_disjoint ds,cs,ct]; omega
  · rw [filter_union,filter_eq_self.mpr (fun q h => (ps q h).2.1),
      filter_eq_empty_iff.mpr (fun q h e' => e' (pt' q h).2.1),union_empty,cs]
  · intro i hi
    exact (he _ ((em hi).trans small)).trans (es _ hi)
  · rw [he _ le_rfl,cnt,filter_eq_self.mpr (fun q h => up hn small (ps q h).2.2),cs]
    push_cast
    rfl
lemma between (δ : ℝ) (s : ℝ) (h : s ≤ edge δ 9) (l : edge δ 0 < s) :
    ∃ i : ℕ, i ≤ 8 ∧ edge δ i ≤ s ∧ s ≤ edge δ (i+1) := by
  let G := (Finset.range 10).filter fun j => s ≤ edge δ j
  have hg : G.Nonempty := ⟨9,mem_filter.mpr ⟨by decide,h⟩⟩
  let k := G.min' hg
  obtain ⟨hk,hs⟩ := mem_filter.mp (show k ∈ G from min'_mem _ _)
  have hp : k ≠ 0 := fun e => l.not_ge (e ▸ hs : s ≤ edge δ 0)
  have hx := mem_range.mp hk
  refine ⟨k-1,by omega,le_of_not_gt ?_,by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
  intro hz
  have : k ≤ k-1 := min'_le G _ (mem_filter.mpr ⟨mem_range.mpr (by omega),hz.le⟩)
  omega
lemma tight {δ : ℝ} {m : ℕ} (f g : ℝ → ℝ) (mf : Monotone f) (mg : Monotone g)
    (fn : ∀ s, 0 ≤ f s) (gn : ∀ s, 0 ≤ g s)
    (ff : ∀ i : ℕ, i ≤ 9 → f (edge δ i) = (cum true i:ℝ)*m)
    (gg : ∀ i : ℕ, i ≤ 9 → g (edge δ i) = (cum false i:ℝ)*m)
    (f1 : f (1/2) = 360*(m:ℝ)) (g1 : g (1/2) = 360*(m:ℝ))
    (s : ℝ) (hs : s ∈ jr) : |f s - g s| ≤ 67*(m:ℝ) := by
  have hm := Nat.cast_nonneg (α := ℝ) m
  rw [abs_le]
  by_cases h0 : s ≤ edge δ 0
  · have a := (mf h0).trans_eq (ff 0 (by decide))
    have b := (mg h0).trans_eq (gg 0 (by decide))
    norm_num [cum] at a b
    constructor <;> linarith [fn s,gn s]
  by_cases h9 : s ≤ edge δ 9
  · obtain ⟨i,hi,h1,h2⟩ := between δ s h9 (not_le.mp h0)
    have hc : cum true (i+1) ≤ cum false i + 67 ∧ cum false (i+1) ≤ cum true i + 67 := by
      interval_cases i <;> decide
    have a : (cum true (i+1):ℝ) ≤ cum false i + (67:ℝ) := by exact_mod_cast hc.1
    have b : (cum false (i+1):ℝ) ≤ cum true i + (67:ℝ) := by exact_mod_cast hc.2
    have z : i+1 ≤ 9 := by omega
    have a1 := (ff i (by omega)).symm.trans_le (mf h1)
    have a2 := (mf h2).trans_eq (ff _ z)
    have b1 := (gg i (by omega)).symm.trans_le (mg h1)
    have b2 := (mg h2).trans_eq (gg _ z)
    constructor <;> linarith only [a1,a2,b1,b2,mul_le_mul_of_nonneg_right a hm,mul_le_mul_of_nonneg_right b hm]
  · have a := (ff 9 le_rfl).symm.trans_le (mf (not_le.mp h9).le)
    have b := (gg 9 le_rfl).symm.trans_le (mg (not_le.mp h9).le)
    norm_num [cum] at a b
    constructor <;> linarith [mf hs.2,mg hs.2]
def rows (n : ℕ) (δ : ℝ) (q : ℕ) : Prop :=
  (∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ n-q) ∧
  (¬ Nat.Prime (n-q) → Real.log (Nat.minFac (n-q)) / Real.log n ∈
    Set.Icc (edge δ 0) (edge δ 9))
lemma seed {n q : ℕ} {δ : ℝ} (hn : 1 < n)
    (hp : Nat.Prime (n-q)) (ht : (1/2:ℝ)*Real.log n < Real.log ((n-q:ℕ):ℝ)) :
    rows n δ q ∧ ¬tick n (1/2) q := by
  have hl := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  refine ⟨⟨?_,fun h => False.elim (h hp)⟩,?_⟩
  · intro p _ pr hc hd
    have e := (Nat.prime_dvd_prime_iff_eq pr hp).mp hd
    subst p
    have h := Real.log_le_log (by exact_mod_cast pow_pos hp.pos 3 : (0:ℝ) < (((n-q)^3:ℕ):ℝ))
      (show (((n-q)^3:ℕ):ℝ) ≤ n by exact_mod_cast hc)
    rw [Nat.cast_pow,Real.log_pow] at h
    norm_num at h
    linarith
  · rintro ⟨p,_,pr,_,he,hd⟩
    rw [(Nat.prime_dvd_prime_iff_eq pr hp).mp hd] at he
    exact ht.not_ge he
lemma duo {n q p b i : ℕ} {δ : ℝ} (hn : 1 < n) (hi : i < 9)
    (hδ : 0 < δ) (hd : δ ≤ 1/100)
    (hp : Nat.Prime p) (hb : Nat.Prime b) (eq : n-q = p*b)
    (l : edge δ i * Real.log n < Real.log p)
    (v : Real.log p ≤ edge δ (i+1) * Real.log n)
    (h : (1/2:ℝ)*Real.log n < Real.log b) (hc : n < p^3) (hc' : n < b^3) :
    rows n δ q ∧ ¬Nat.Prime (n-q) ∧ ¬tick n (edge δ i) q ∧ tick n (edge δ (i+1)) q := by
  have hL := Real.log_pos (show (1:ℝ) < n by exact_mod_cast hn)
  have em : Monotone (edge δ) := by
    intro u t hut
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hut) hδ.le) _
  have hz : edge δ 9 ≤ 1/2 := by unfold edge; norm_num; linarith
  have hi' : edge δ (i+1) ≤ 1/2 := (em hi).trans hz
  have hpb : p < b := by
    have k := (v.trans (mul_le_mul_of_nonneg_right hi' hL.le)).trans_lt h
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hp.pos : (0:ℝ)<p)
      (by exact_mod_cast hb.pos : (0:ℝ)<b)).mp k
  have pd : p ∣ n-q := eq.symm ▸ dvd_mul_right p b
  have pp : p < n-q := eq.symm ▸ lt_mul_of_one_lt_right hp.pos hb.one_lt
  have dv (a : ℕ) (pr : Nat.Prime a) (hh : a ∣ n-q) : a = p ∨ a = b := by
    rw [eq] at hh
    exact (pr.dvd_mul.mp hh).imp (Nat.prime_dvd_prime_iff_eq pr hp).mp
      (Nat.prime_dvd_prime_iff_eq pr hb).mp
  refine ⟨⟨?_,?_⟩,?_,?_,p,mem_Icc.mpr ⟨hp.two_le,by omega⟩,hp,hc,v,pd⟩
  · intro a _ pr ha dd
    rcases dv _ pr dd with rfl|rfl <;> omega
  · intro _
    have f := Nat.minFac_le_of_dvd hp.one_lt pd
    have e := dv _ (Nat.minFac_prime (by have := hp.two_le; omega)) (Nat.minFac_dvd _)
    rw [show Nat.minFac (n-q) = p by omega]
    exact ⟨(em (Nat.zero_le i)).trans ((le_div_iff₀ hL).mpr l.le),
      ((div_le_iff₀ hL).mpr v).trans (em hi)⟩
  · intro pr
    exact pp.ne ((Nat.prime_dvd_prime_iff_eq hp pr).mp pd)
  · rintro ⟨a,_,pr,_,he,dd⟩
    rcases dv _ pr dd with e|e
    · rw [e] at he; exact l.not_ge he
    · rw [e] at he
      exact h.not_ge (he.trans (mul_le_mul_of_nonneg_right
        ((em (Nat.le_succ _)).trans hi') hL.le))
def pattern (n m : ℕ) (δ : ℝ) (e : Bool) (S : Finset ℕ) : Prop :=
  (∀ q ∈ S, rows n δ q) ∧ S.card = 600*m ∧
  (S.filter fun q => ¬Nat.Prime (n-q)).card = 360*m ∧
  (∀ i : ℕ, i ≤ 9 → cnt n S (edge δ i) = (cum e i:ℝ)*m) ∧
  cnt n S (1/2) = 360*(m:ℝ)
open Nf01Proof
set_option maxHeartbeats 18000000 in
theorem engine :
    open scoped Classical in
    let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n
    let rough := fun n x : ℕ =>
      ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ x
    let scale := fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2
    let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n - q)
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
      let X : ℕ := 2 ^ k
      let L := Real.log X
      let H := ⌈L ^ 2⌉₊
      let lo := (X : ℝ) / 2
      let hi := 3 * ((X : ℝ) + 2 * H) / 4
      let J : Finset ℕ := (Finset.range (X + 2 * H)).filter fun (q : ℕ) => Odd q ∧ lo < (q : ℝ) ∧ (q : ℝ) ≤ hi
      ∃ Q ∈ J.powerset,
        (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
          ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
            let V := Q.filter fun q => q % d = a ∧
              (l < (q : ℝ) ∨ (e = true ∧ l = q)) ∧ ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))
            let main := if Nat.Coprime a d then (∫ y in l..t, 1 / Real.log y) / (Nat.totient d : ℝ) else 0
            |(V.card : ℝ) - main| ≤ Real.sqrt X * L ^ 2) ∧
        ∃ m : ℕ, c * scale X ≤ 600 * (m:ℝ) ∧
        pattern X m δ true (keep X (Q ∩ win X)) ∧
        pattern (X+2) m δ false (keep (X+2) (Q ∩ win (X+2))) := by
  intro win rough scale keep
  refine ⟨1 / (10 : ℝ) ^ (16 : ℕ), by positivity, ?_⟩
  intro δ hpδ hδ b
  obtain ⟨C_sw, hC_sw, c_sw, hc_sw, hsw⟩ :=
    LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz_piAP_sub_logIntegral
      LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz 12 (by norm_num)
  have htendX : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have htendL : Tendsto (fun k : ℕ => Real.log ((2 ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htendX
  have hEv : ∀ᶠ k : ℕ in atTop,
      11 ≤ k ∧
      5 ≤ ⌊Real.log (Real.log ((2 ^ k : ℕ) : ℝ))⌋₊ ∧
      1000 ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
      200 * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (12 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 100 : ℝ) ∧
      10 ^ (11 : ℕ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (12 : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (1 / 2 : ℝ) ∧
      80 * Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ^ (3 : ℕ) ≤ Real.log ((2 ^ k : ℕ) : ℝ) ∧
      (400 * C_sw + 1) * Real.log ((2 ^ k : ℕ) : ℝ) ^ (8 : ℕ) *
        Real.exp (-(c_sw / 2) * Real.sqrt (Real.log ((2 ^ k : ℕ) : ℝ))) ≤ 1 := by
    filter_upwards
      [Filter.eventually_ge_atTop 11,
       (Real.tendsto_log_atTop.comp htendL).eventually_ge_atTop 5,
       htendL.eventually_ge_atTop 1000,
       eventually_pow_two_log_rpow (A := 200) (r := 1 / 100) (by norm_num),
       eventually_pow_two_log_rpow (A := (10 : ℝ) ^ (11 : ℕ)) (r := 1 / 2) (by norm_num),
       eventually_log_log_cube_le_log,
       eventually_exp_sqrt_dominates (A := 400 * C_sw + 1) (c := c_sw / 2) (by positivity)]
      with k hk11 hll5 hL1000 hpow1 hpow2 hcube hexp
    refine ⟨hk11, Nat.le_floor hll5, hL1000, hpow1, hpow2, hcube, hexp⟩
  have eh : ∀ᶠ k : ℕ in atTop,
      Real.log (Real.log ((2 ^ k : ℕ) : ℝ)) ≤ δ * Real.log ((2 ^ k : ℕ) : ℝ) := by
    have ev := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).bound hpδ
    filter_upwards [htendL.eventually ev, htendL.eventually_ge_atTop 1] with k h g
    simp only [Real.norm_eq_abs,Real.rpow_one] at h
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.log ((2 ^ k : ℕ) : ℝ))] at h
    exact (le_abs_self _).trans h
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hEv.and eh)
  let k : ℕ := 2 * max b K₀ + 1
  have hbk : b ≤ k := by omega
  have hK0k : K₀ ≤ k := by omega
  obtain ⟨⟨hk11, hD5, hL1000, hpow01, hpowhalf, hcube, hexp⟩, hdel⟩ := hK₀ k hK0k
  refine ⟨k, hbk, hk11, ?_⟩
  set X : ℕ := 2 ^ k
  set L : ℝ := Real.log (X : ℝ)
  set H : ℕ := ⌈L ^ 2⌉₊
  set lo : ℝ := (X : ℝ) / 2
  set hi : ℝ := 3 * ((X : ℝ) + 2 * H) / 4
  set J : Finset ℕ := (Finset.range (X + 2 * H)).filter fun (q : ℕ) => Odd q ∧ lo < (q : ℝ) ∧ (q : ℝ) ≤ hi
  set D : ℕ := ⌊Real.log L⌋₊
  set M : ℕ := Nat.lcmUpto D
  set W : ℕ := ⌊(1 / 32 : ℝ) * Real.sqrt X * L ^ 3⌋₊
  set L_int : ℕ := X / 2
  set R_int : ℕ := ⌊hi⌋₊ + 1
  set q_lo : ℕ := X / 2 + 3
  set q_hi : ℕ := 3 * X / 4 - 3
  set I_sig : Finset ℕ := Finset.Icc q_lo q_hi
  have hX_even : 2 ∣ X := dvd_pow_self 2 (by omega : k ≠ 0)
  have hX2_even : 2 ∣ (X + 2) := dvd_add hX_even dvd_rfl
  have hX_mod3 : X % 3 = 2 := two_pow_odd_mod_three (max b K₀)
  have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) k)
  have hX_ge_200 : 200 ≤ X := by
    have : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk11
    omega
  have hL_pos : 0 < L := by linarith
  have hL_ge_1 : 1 ≤ L := by linarith
  have hD_le_logL : (D : ℝ) ≤ Real.log L := Nat.floor_le (Real.log_nonneg hL_ge_1)
  have hlogL_le_L : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
  have hD_le_L : (D : ℝ) ≤ L := hD_le_logL.trans hlogL_le_L
  have hMpos : 0 < M := Nat.lcmUpto_pos D
  have hM_le_L6 : (M : ℝ) ≤ L ^ (6 : ℕ) := lcmUpto_le_rpow_six hL_ge_1
  have hM_le_Dphi : (M : ℝ) ≤ (D : ℝ) * (M.totient : ℝ) := lcmUpto_le_mul_totient D (by omega)
  have hphi_pos : (0 : ℝ) < (M.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hMpos
  have hphi_le_L6 : (M.totient : ℝ) ≤ L ^ (6 : ℕ) :=
    (by exact_mod_cast Nat.totient_le M : (M.totient : ℝ) ≤ (M : ℝ)).trans hM_le_L6
  have hX01_ge : 200 * L ^ (12 : ℕ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := hpow01
  have hXhalf_ge : (10 : ℝ) ^ (11 : ℕ) * L ^ (12 : ℕ) ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]; exact hpowhalf
  have hsqrt_pos : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX_posR
  have hX_eq_sq : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX_posR.le).symm
  have hL_pow_le : ∀ j ≤ 12, L ^ j ≤ L ^ (12 : ℕ) := fun j hj => pow_le_pow_right₀ hL_ge_1 hj
  have hL12_ge1 : (1 : ℝ) ≤ L ^ (12 : ℕ) := one_le_pow₀ hL_ge_1
  have hH_le : (H : ℝ) ≤ L ^ 2 + 1 := (Nat.ceil_lt_add_one (sq_nonneg L)).le
  have hH_small : (H : ℝ) ≤ (X : ℝ) / 100 := by
    have hL2_le : L ^ 2 + 1 ≤ Real.sqrt X := by
      have := hL_pow_le 2 (by omega)
      linarith [hXhalf_ge, hL12_ge1]
    have hsq_le : Real.sqrt X ≤ (X : ℝ) / 100 := by
      have h100 : (100 : ℝ) ≤ Real.sqrt X := by linarith [hXhalf_ge, hL12_ge1]
      nlinarith [hX_eq_sq, hsqrt_pos]
    linarith
  have hhi_lt_X : hi + 1 < (X : ℝ) := by
    have hX100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 100 ≤ X)
    dsimp [hi]
    linarith
  have hR_int_lt_X : R_int < X := by
    have hfl : (⌊hi⌋₊ : ℝ) ≤ hi := Nat.floor_le (by dsimp [hi]; positivity)
    exact_mod_cast (show (R_int : ℝ) < (X : ℝ) by push_cast [R_int]; linarith)
  have hlo_eq : (L_int : ℝ) = lo := by
    dsimp [L_int, lo]
    have : 2 * (X / 2) = X := Nat.mul_div_cancel' hX_even
    have hcast : (2 : ℝ) * ((X / 2 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast this
    linarith
  have hlo_ge_2 : 2 ≤ lo := by
    dsimp [lo]
    have hX200 : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
    linarith
  have hhi_lt_R : hi < (R_int : ℝ) := by
    push_cast [R_int]; exact Nat.lt_floor_add_one hi
  have hlog_lo : L / 2 ≤ Real.log lo := by
    dsimp [lo]
    rw [Real.log_div hX_posR.ne' (by norm_num)]
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith [Real.exp_one_gt_d9]
    linarith
  have hW_lb : (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 ≤ (W : ℝ) := by
    have hgt : (1 / 32 : ℝ) * Real.sqrt X * L ^ 3 - 1 < (W : ℝ) := Nat.sub_one_lt_floor _
    have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL_ge_1
    have hsq_ge : (64 : ℝ) ≤ Real.sqrt X := by linarith [hXhalf_ge, hL12_ge1]
    have hbig : (64 : ℝ) ≤ Real.sqrt X * L ^ 3 := by nlinarith
    linarith
  have hW_ub : (W : ℝ) ≤ (1 / 32 : ℝ) * Real.sqrt X * L ^ 3 := Nat.floor_le (by positivity)
  have hW_pos : 0 < W := by
    have hL3_ge1 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ hL_ge_1
    have hsq_ge : (128 : ℝ) ≤ Real.sqrt X := by linarith [hXhalf_ge, hL12_ge1]
    have h1 : (1 : ℝ) < (W : ℝ) := by nlinarith [hW_lb]
    exact_mod_cast (lt_trans zero_lt_one h1)
  have hRL_diff : X / 4 ≤ R_int - L_int := by
    have hhi_ge : 3 * (X : ℝ) / 4 ≤ hi := by dsimp [hi]; linarith [Nat.cast_nonneg (α := ℝ) H]
    have hR_ge : 3 * X / 4 ≤ R_int := by
      have h1 : (3 * X / 4 : ℕ) ≤ ⌊hi⌋₊ := Nat.le_floor (by
        have h34 : ((3 * X / 4 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / 4 := by
          have := Nat.div_mul_le_self (3 * X) 4
          have hcast : ((3 * X / 4 : ℕ) : ℝ) * 4 ≤ 3 * (X : ℝ) := by exact_mod_cast this
          linarith
        linarith)
      omega
    omega
  have hW_le_RL : W ≤ R_int - L_int := by
    have hW_lt_X4 : (W : ℝ) ≤ (X : ℝ) / 8 := by
      have hL3 : L ^ 3 ≤ Real.sqrt X := by
        have := hL_pow_le 3 (by omega)
        linarith [hXhalf_ge, hL12_ge1]
      nlinarith [hW_ub, hX_eq_sq, hsqrt_pos]
    have hX8 : (X : ℝ) / 8 ≤ ((X / 4 : ℕ) : ℝ) := by
      have hdiv := Nat.div_add_mod X 4
      have hmod := Nat.mod_lt X (by norm_num : 0 < 4)
      have hcast : (4 : ℝ) * ((X / 4 : ℕ) : ℝ) + ((X % 4 : ℕ) : ℝ) = (X : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((X % 4 : ℕ) : ℝ) < 4 := by exact_mod_cast hmod
      have hX200R : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
      linarith
    have hW_le_X4 : W ≤ X / 4 := by exact_mod_cast (hW_lt_X4.trans hX8)
    omega
  set N : ℕ := (R_int - L_int) / W
  set pt := blkPt L_int R_int W
  have hN_pos : 0 < N := Nat.div_pos hW_le_RL hW_pos
  have hpt0 : pt 0 = L_int := blkPt_zero hN_pos
  have hptN : pt N = R_int := blkPt_end L_int R_int W
  have hpt_ge_L : ∀ j < N, L_int ≤ pt j := by
    intro j hj
    rw [← hpt0]
    exact blkPt_mono (L_int := L_int) (R_int := R_int) hW_pos (by dsimp [N] at hj; omega) (Nat.zero_le j)
  have hpt_le_R : ∀ j < N, pt (j + 1) ≤ R_int := by
    intro j hj
    rw [← hptN]
    exact blkPt_mono (L_int := L_int) (R_int := R_int) hW_pos le_rfl (by dsimp [N] at hj; omega)
  let T_cum : ℕ → ℕ := fun j =>
    ⌊(∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ)⌋₊
  let target : ℕ → ℕ := fun j => T_cum (j + 1) - T_cum j
  let cap : ℕ → ℕ := fun j => target j / 20
  have hW_div_phiL : 100 ≤ (W : ℝ) / ((M.totient : ℝ) * L) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 100 * ((M.totient : ℝ) * L) ≤ 100 * L ^ (7 : ℕ) := by
      have : (M.totient : ℝ) * L ≤ L ^ (6 : ℕ) * L := mul_le_mul_of_nonneg_right hphi_le_L6 hL_pos.le
      have hL7 : L ^ (6 : ℕ) * L = L ^ (7 : ℕ) := by ring
      linarith only [this, hL7]
    have h2 : 100 * L ^ (7 : ℕ) ≤ (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 := by
      have hL4 : 6400 * L ^ (4 : ℕ) ≤ Real.sqrt X := by
        have := hL_pow_le 4 (by omega)
        linarith only [hXhalf_ge, this, hL12_ge1]
      have hmul := mul_le_mul_of_nonneg_right hL4 (pow_nonneg hL_pos.le 3)
      have heq1 : 100 * L ^ (7 : ℕ) = (1 / 64 : ℝ) * (6400 * L ^ (4 : ℕ) * L ^ 3) := by ring
      have heq2 : (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 = (1 / 64 : ℝ) * (Real.sqrt X * L ^ 3) := by ring
      linarith only [hmul, heq1, heq2]
    linarith only [h1, h2, hW_lb]
  have htarget_bounds : ∀ j < N,
      (W : ℝ) / (2 * (M.totient : ℝ) * L) ≤ (target j : ℝ) ∧
      (target j : ℝ) ≤ 5 * (W : ℝ) / ((M.totient : ℝ) * L) := by
    intro j hj
    have hL_le_j : (L_int : ℝ) ≤ (pt j : ℝ) := by exact_mod_cast hpt_ge_L j hj
    have hj_le_j1 : (pt j : ℝ) ≤ (pt (j + 1) : ℝ) := by
      exact_mod_cast blkPt_mono hW_pos hj (Nat.le_succ j)
    have hj1_lt_X : (pt (j + 1) : ℝ) ≤ (X : ℝ) := by
      exact_mod_cast ((hpt_le_R j hj).trans hR_int_lt_X.le)
    have hI_diff : (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) -
        (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) =
        ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y := by
      have h1 := intervalIntegrable_one_div_log (by linarith : 1 < (L_int : ℝ)) hL_le_j
      have h2 := intervalIntegrable_one_div_log (by linarith : 1 < (pt j : ℝ)) hj_le_j1
      linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have hI_lb : (W : ℝ) / L ≤ ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y := by
      have hstep : (W : ℝ) ≤ (pt (j + 1) : ℝ) - (pt j : ℝ) := by
        have hb := (blkPt_step_bounds hW_pos hj).1
        have hle := blkPt_mono hW_pos hj (Nat.le_succ j)
        rw [← Nat.cast_sub hle]; exact_mod_cast hb
      calc (W : ℝ) / L
          ≤ ((pt (j + 1) : ℝ) - (pt j : ℝ)) / Real.log (pt (j + 1) : ℝ) :=
            div_le_div₀ (by positivity) hstep (Real.log_pos (by linarith))
              (Real.log_le_log (by linarith) hj1_lt_X)
        _ ≤ ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y :=
            integral_one_div_log_ge (by linarith) hj_le_j1
    have hI_ub : ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y ≤ 4 * (W : ℝ) / L := by
      have hstep : (pt (j + 1) : ℝ) - (pt j : ℝ) ≤ 2 * (W : ℝ) := by
        have hb := (blkPt_step_bounds hW_pos hj).2
        have hle := blkPt_mono hW_pos hj (Nat.le_succ j)
        rw [← Nat.cast_sub hle]; exact_mod_cast hb
      have hlogj : L / 2 ≤ Real.log (pt j : ℝ) :=
        hlog_lo.trans (Real.log_le_log (by linarith) (hlo_eq ▸ hL_le_j))
      calc ∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y
          ≤ ((pt (j + 1) : ℝ) - (pt j : ℝ)) / Real.log (pt j : ℝ) :=
            integral_one_div_log_le (by linarith) hj_le_j1
        _ ≤ (2 * (W : ℝ)) / (L / 2) := div_le_div₀ (by positivity) hstep (by positivity) hlogj
        _ = 4 * (W : ℝ) / L := by ring
    have hT_le : T_cum j ≤ T_cum (j + 1) := by
      apply Nat.floor_mono
      refine div_le_div_of_nonneg_right ?_ hphi_pos.le
      linarith [integral_one_div_log_nonneg (by linarith : 1 < (pt j : ℝ)) hj_le_j1]
    have hfl1_le := Nat.floor_le (div_nonneg
      (integral_one_div_log_nonneg (by linarith : 1 < (L_int : ℝ)) (hL_le_j.trans hj_le_j1)) hphi_pos.le)
    have hfl1_gt := Nat.sub_one_lt_floor
      ((∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ))
    have hfl0_le := Nat.floor_le (div_nonneg
      (integral_one_div_log_nonneg (by linarith : 1 < (L_int : ℝ)) hL_le_j) hphi_pos.le)
    have hfl0_gt := Nat.sub_one_lt_floor
      ((∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ))
    have hcast_t : (target j : ℝ) = (T_cum (j + 1) : ℝ) - (T_cum j : ℝ) := Nat.cast_sub hT_le
    rw [hcast_t]
    have hdiv_eq : (∫ y in (L_int : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) -
        (∫ y in (L_int : ℝ)..(pt j : ℝ), 1 / Real.log y) / (M.totient : ℝ) =
        (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) := by
      rw [← sub_div, hI_diff]
    have hdiv_lb : (W : ℝ) / ((M.totient : ℝ) * L) ≤
        (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) := by
      rw [show (W : ℝ) / ((M.totient : ℝ) * L) = ((W : ℝ) / L) / (M.totient : ℝ) by ring]
      exact div_le_div_of_nonneg_right hI_lb hphi_pos.le
    have hdiv_ub : (∫ y in (pt j : ℝ)..(pt (j + 1) : ℝ), 1 / Real.log y) / (M.totient : ℝ) ≤
        4 * (W : ℝ) / ((M.totient : ℝ) * L) := by
      rw [show 4 * (W : ℝ) / ((M.totient : ℝ) * L) = (4 * (W : ℝ) / L) / (M.totient : ℝ) by ring]
      exact div_le_div_of_nonneg_right hI_ub hphi_pos.le
    constructor
    · have : (W : ℝ) / (2 * (M.totient : ℝ) * L) = (1 / 2) * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
      linarith
    · have : 5 * (W : ℝ) / ((M.totient : ℝ) * L) = 4 * (W : ℝ) / ((M.totient : ℝ) * L) +
          (W : ℝ) / ((M.totient : ℝ) * L) := by ring
      linarith
  have hcap_lb : ∀ j < N, 12500 * (W : ℝ) / ((M.totient : ℝ) * L) ≤ 2000000 * (cap j : ℝ) := by
    intro j hj
    have ht := (htarget_bounds j hj).1
    have hcap_ge : (target j : ℝ) / 20 - 1 ≤ (cap j : ℝ) := by
      have hdiv := Nat.div_add_mod (target j) 20
      have hmod := Nat.mod_lt (target j) (by norm_num : 0 < 20)
      have hcast : (20 : ℝ) * (cap j : ℝ) + ((target j % 20 : ℕ) : ℝ) = (target j : ℝ) := by exact_mod_cast hdiv
      have hmodR : ((target j % 20 : ℕ) : ℝ) < 20 := by exact_mod_cast hmod
      linarith
    have h12 : (W : ℝ) / (2 * (M.totient : ℝ) * L) = (1 / 2) * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
    have h12500 : 12500 * (W : ℝ) / ((M.totient : ℝ) * L) = 12500 * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
    linarith only [ht, hcap_ge, hW_div_phiL, h12, h12500]
  obtain ⟨p₀, hp0_pr, hp0_gt, hp0_le⟩ := Nat.exists_prime_lt_and_le_two_mul D (by omega)
  obtain ⟨p₁, hp1_pr, hp1_gt, hp1_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * D) (by omega)
  have hp0_cop_M : p₀.Coprime M := by
    rw [hp0_pr.coprime_iff_not_dvd]
    intro hdvd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp0_pr, hdvd, hMpos.ne'⟩
    rw [Nat.primeFactors_lcmUpto] at hmem
    have := Nat.le_of_mem_primesLE hmem
    omega
  have hp1_cop_M : p₁.Coprime M := by
    rw [hp1_pr.coprime_iff_not_dvd]
    intro hdvd
    have hmem := Nat.mem_primeFactors.mpr ⟨hp1_pr, hdvd, hMpos.ne'⟩
    rw [Nat.primeFactors_lcmUpto] at hmem
    have := Nat.le_of_mem_primesLE hmem
    omega
  have hp0_cop_p1 : p₀.Coprime p₁ := (Nat.coprime_primes hp0_pr hp1_pr).mpr (by omega)
  have hp01_cop_M : (p₀ * p₁).Coprime M := hp0_cop_M.mul_left hp1_cop_M
  let B : Finset ℕ := (Finset.Ico L_int R_int).filter fun q =>
    q.Coprime M ∧ p₀ ∣ (X - q) ∧ p₁ ∣ (X + 2 - q)
  have hB_cell_ge : ∀ j < N, ∀ a ∈ Finset.range M, a.Coprime M →
      target j ≤ ((B ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card := by
    intro j hj a ha hcop_a
    rw [Finset.mem_range] at ha
    let crt01 := Nat.chineseRemainder hp0_cop_p1 X (X + 2)
    let crtAll := Nat.chineseRemainder hp01_cop_M.symm a crt01.1
    set Qmod := M * (p₀ * p₁)
    have hQmod_pos : 0 < Qmod := Nat.mul_pos hMpos (Nat.mul_pos hp0_pr.pos hp1_pr.pos)
    let r0 := crtAll.1 % Qmod
    have hr0_lt : r0 < Qmod := Nat.mod_lt _ hQmod_pos
    have hsub_B : (Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % Qmod = r0) ⊆
        (B ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hq
      have hq_lt_R : q < R_int := lt_of_lt_of_le hq.1.2 (hpt_le_R j hj)
      have hq_ge_L : L_int ≤ q := (hpt_ge_L j hj).trans hq.1.1
      have hq_lt_X : q < X := lt_trans hq_lt_R hR_int_lt_X
      have hmodM : q % M = a := by
        have h1 : q ≡ crtAll.1 [MOD M] := by
          have hq1 : q ≡ r0 [MOD Qmod] := by rw [Nat.ModEq, hq.2, Nat.mod_eq_of_lt hr0_lt]
          have hq2 : r0 ≡ crtAll.1 [MOD Qmod] := Nat.mod_modEq _ _
          exact (hq1.trans hq2).of_dvd (dvd_mul_right M (p₀ * p₁))
        have h2 : q ≡ a [MOD M] := h1.trans crtAll.2.1
        rw [Nat.ModEq, Nat.mod_eq_of_lt ha] at h2
        exact h2
      have hmodp0 : q ≡ X [MOD p₀] := by
        have h1 : q ≡ crtAll.1 [MOD (p₀ * p₁)] := by
          have hq1 : q ≡ r0 [MOD Qmod] := by rw [Nat.ModEq, hq.2, Nat.mod_eq_of_lt hr0_lt]
          have hq2 : r0 ≡ crtAll.1 [MOD Qmod] := Nat.mod_modEq _ _
          exact (hq1.trans hq2).of_dvd (dvd_mul_left (p₀ * p₁) M)
        have h2 : q ≡ crt01.1 [MOD (p₀ * p₁)] := h1.trans crtAll.2.2
        exact (h2.of_dvd (dvd_mul_right p₀ p₁)).trans crt01.2.1
      have hmodp1 : q ≡ X + 2 [MOD p₁] := by
        have h1 : q ≡ crtAll.1 [MOD (p₀ * p₁)] := by
          have hq1 : q ≡ r0 [MOD Qmod] := by rw [Nat.ModEq, hq.2, Nat.mod_eq_of_lt hr0_lt]
          have hq2 : r0 ≡ crtAll.1 [MOD Qmod] := Nat.mod_modEq _ _
          exact (hq1.trans hq2).of_dvd (dvd_mul_left (p₀ * p₁) M)
        have h2 : q ≡ crt01.1 [MOD (p₀ * p₁)] := h1.trans crtAll.2.2
        exact (h2.of_dvd (dvd_mul_left p₁ p₀)).trans crt01.2.2
      have hdvd0 : p₀ ∣ (X - q) :=
        (Nat.modEq_iff_dvd' hq_lt_X.le).mp hmodp0
      have hdvd1 : p₁ ∣ (X + 2 - q) :=
        (Nat.modEq_iff_dvd' (by omega : q ≤ X + 2)).mp hmodp1
      simp only [Finset.mem_filter, Finset.mem_inter, B, Finset.mem_Ico]
      refine ⟨⟨⟨⟨hq_ge_L, hq_lt_R⟩, ?_, hdvd0, hdvd1⟩, hq.1⟩, hmodM⟩
      exact coprime_mod_left_iff.mp (hmodM.symm ▸ hcop_a)
    have hcard_crt : (pt (j + 1) - pt j) / Qmod ≤
        ((B ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card :=
      (card_Ico_mod_ge hQmod_pos hr0_lt).trans (Finset.card_le_card hsub_B)
    refine le_trans ?_ hcard_crt
    have hQmod_ub : (Qmod : ℝ) ≤ 8 * (D : ℝ) ^ (3 : ℕ) * (M.totient : ℝ) := by
      have hp0R : (p₀ : ℝ) ≤ 2 * (D : ℝ) := by exact_mod_cast hp0_le
      have hp1R : (p₁ : ℝ) ≤ 4 * (D : ℝ) := by exact_mod_cast (show p₁ ≤ 4 * D by omega)
      have h1 : (Qmod : ℝ) = (M : ℝ) * ((p₀ : ℝ) * (p₁ : ℝ)) := by push_cast [Qmod]; ring
      rw [h1]
      calc (M : ℝ) * ((p₀ : ℝ) * (p₁ : ℝ))
          ≤ ((D : ℝ) * (M.totient : ℝ)) * ((2 * (D : ℝ)) * (4 * (D : ℝ))) := by gcongr
        _ = 8 * (D : ℝ) ^ (3 : ℕ) * (M.totient : ℝ) := by ring
    have h8D3_le : 8 * (D : ℝ) ^ (3 : ℕ) ≤ L / 10 := by
      have hD3 : (D : ℝ) ^ (3 : ℕ) ≤ Real.log L ^ (3 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le_logL 3
      linarith
    have hQmod_le_L : (Qmod : ℝ) ≤ (M.totient : ℝ) * L / 10 := by
      calc (Qmod : ℝ) ≤ 8 * (D : ℝ) ^ (3 : ℕ) * (M.totient : ℝ) := hQmod_ub
        _ ≤ (L / 10) * (M.totient : ℝ) := mul_le_mul_of_nonneg_right h8D3_le hphi_pos.le
        _ = (M.totient : ℝ) * L / 10 := by ring
    have hdiv_ge : (target j : ℝ) ≤ (((pt (j + 1) - pt j) / Qmod : ℕ) : ℝ) := by
      have hstep : (W : ℝ) ≤ ((pt (j + 1) - pt j : ℕ) : ℝ) := by exact_mod_cast (blkPt_step_bounds hW_pos hj).1
      have hfl : ((pt (j + 1) - pt j : ℕ) : ℝ) / (Qmod : ℝ) - 1 <
          (((pt (j + 1) - pt j) / Qmod : ℕ) : ℝ) := by
        have hdiv := Nat.div_add_mod (pt (j + 1) - pt j) Qmod
        have hmod := Nat.mod_lt (pt (j + 1) - pt j) hQmod_pos
        have hcast : (Qmod : ℝ) * (((pt (j + 1) - pt j) / Qmod : ℕ) : ℝ) +
            (((pt (j + 1) - pt j) % Qmod : ℕ) : ℝ) = ((pt (j + 1) - pt j : ℕ) : ℝ) := by exact_mod_cast hdiv
        have hmodR : (((pt (j + 1) - pt j) % Qmod : ℕ) : ℝ) < (Qmod : ℝ) := by exact_mod_cast hmod
        have hQposR : (0 : ℝ) < (Qmod : ℝ) := by exact_mod_cast hQmod_pos
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hQposR]
        nlinarith
      have hratio : 10 * (W : ℝ) / ((M.totient : ℝ) * L) ≤
          ((pt (j + 1) - pt j : ℕ) : ℝ) / (Qmod : ℝ) := by
        calc 10 * (W : ℝ) / ((M.totient : ℝ) * L)
            = (W : ℝ) / ((M.totient : ℝ) * L / 10) := by ring
          _ ≤ ((pt (j + 1) - pt j : ℕ) : ℝ) / (Qmod : ℝ) :=
              div_le_div₀ (by positivity) hstep (by exact_mod_cast hQmod_pos) hQmod_le_L
      have ht_ub := (htarget_bounds j hj).2
      have h5 : 5 * (W : ℝ) / ((M.totient : ℝ) * L) = 5 * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
      have h10 : 10 * (W : ℝ) / ((M.totient : ℝ) * L) = 10 * ((W : ℝ) / ((M.totient : ℝ) * L)) := by ring
      linarith only [hfl, hratio, ht_ub, hW_div_phiL, h5, h10]
    exact_mod_cast hdiv_ge
  have hlogX2_le : Real.log ((X + 2 : ℕ) : ℝ) ≤ 2 * L := by
    have hle : ((X + 2 : ℕ) : ℝ) ≤ (X : ℝ) ^ (2 : ℕ) := by
      have : (200 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_ge_200
      push_cast; nlinarith
    calc Real.log ((X + 2 : ℕ) : ℝ) ≤ Real.log ((X : ℝ) ^ (2 : ℕ)) :=
          Real.log_le_log (by positivity) hle
      _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
  have hlogX_le_X2 : L ≤ Real.log ((X + 2 : ℕ) : ℝ) :=
    Real.log_le_log hX_posR (by push_cast; linarith)
  have hcommon_n : ∀ n : ℕ, X ≤ n → n ≤ X + 2 →
      Real.log n ≤ 2 * L ∧
      L ≤ Real.log n ∧
      (4 * D : ℝ) < (n : ℝ) ^ (34 / 100 : ℝ) ∧
      ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) > (n : ℝ) ∧
      2 ≤ (n : ℝ) ^ (34 / 100 : ℝ) ∧
      (n : ℝ) ^ (1 / 2 : ℝ) < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ∧
      2 ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ∧
      (M : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) ^ (12 : ℝ) ∧
      (M : ℝ) ≤ Real.log ((n - q_hi : ℕ) : ℝ) ^ (12 : ℝ) ∧
      2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) ≤ 1 / 40 ∧
      2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤ 1 / 40 ∧
      6 * C_sw * Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) ≤ 1 / (2 * Real.log n) ∧
      4 ≤ ⌊(δ : ℝ) * Real.log n / Real.log 2⌋₊ ∧
      Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ (48 / 100 : ℝ) * (M : ℝ)) ∧
      Real.exp (1 / 100 * L) ≤ (W : ℝ) / (M : ℝ) ∧
      (1 / 2 : ℝ) * Real.log n < Real.log ((n - q_hi : ℕ) : ℝ) := by
    intro n hXn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_ge_X : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hXn
    have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by
      have : n ≤ 2 * X := by omega
      exact_mod_cast this
    have hlogn_le : Real.log n ≤ 2 * L :=
      (Real.log_le_log hn_pos (by exact_mod_cast hn2)).trans hlogX2_le
    have hlogn_ge : L ≤ Real.log n := Real.log_le_log hX_posR hn_ge_X
    have hX01_ge200 : 200 ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
      linarith only [hX01_ge, hL12_ge1]
    have hX01_le_n01 : (X : ℝ) ^ (1 / 100 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow hX_posR.le hn_ge_X (by norm_num)
    have h4D_lt : (4 * D : ℝ) < (n : ℝ) ^ (34 / 100 : ℝ) := by
      have h1 : (4 * D : ℝ) < 200 * L ^ (12 : ℕ) := by
        have hL12 : L ≤ L ^ (12 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
        linarith only [hD_le_L, hL12, hL1000]
      have h2 : (X : ℝ) ^ (1 / 100 : ℝ) ≤ (n : ℝ) ^ (34 / 100 : ℝ) :=
        hX01_le_n01.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num))
      linarith only [h1, hX01_ge, h2]
    have hcube34 : (n : ℝ) < ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
    have h2_le_34 : 2 ≤ (n : ℝ) ^ (34 / 100 : ℝ) := by
      have hD5R : (5 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD5
      linarith only [hD5R, h4D_lt]
    have hnq_ge_n5 : (n : ℝ) / 5 ≤ ((n - q_hi : ℕ) : ℝ) := by
      have hnat : n ≤ 5 * (n - q_hi) := by omega
      have hcast : (n : ℝ) ≤ 5 * ((n - q_hi : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith only [hcast]
    have hq_div_ge : (n : ℝ) ^ (51 / 100 : ℝ) ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) := by
      have h1 : (n : ℝ) ^ (51 / 100 : ℝ) * (n : ℝ) ^ (48 / 100 : ℝ) = (n : ℝ) ^ (99 / 100 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [le_div_iff₀ (by positivity), h1]
      have h2 : (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h5 : (5 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) := by linarith only [hX01_ge200, hX01_le_n01]
      have h3 : (n : ℝ) ^ (99 / 100 : ℝ) ≤ (n : ℝ) / 5 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
        calc (n : ℝ) ^ (99 / 100 : ℝ) * 5 ≤ (n : ℝ) ^ (99 / 100 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ = (n : ℝ) := h2
      linarith only [h3, hnq_ge_n5]
    have hp2_gt : (n : ℝ) ^ (1 / 2 : ℝ) < ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) := by
      have hlt : (n : ℝ) ^ (1 / 2 : ℝ) < (n : ℝ) ^ (51 / 100 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < n)) (by norm_num)
      exact lt_of_lt_of_le hlt hq_div_ge
    have h2_le_qdiv : 2 ≤ ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) := by
      have h1 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
        h2_le_34.trans (Real.rpow_le_rpow_of_exponent_le hn_ge_1 (by norm_num))
      linarith only [h1, hp2_gt]
    have hlog_qdiv_ge : (1 / 2 : ℝ) * L ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) := by
      have h1 : Real.log ((n : ℝ) ^ (51 / 100 : ℝ)) ≤
          Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) :=
        Real.log_le_log (by positivity) hq_div_ge
      rw [Real.log_rpow hn_pos] at h1
      linarith only [h1, hlogn_ge, hL_pos]
    have hqdiv_le_q : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ≤ ((n - q_hi : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow hn_ge_1 (by norm_num))
    have hlog_q_ge : (1 / 2 : ℝ) * L ≤ Real.log ((n - q_hi : ℕ) : ℝ) :=
      hlog_qdiv_ge.trans (Real.log_le_log (by linarith only [h2_le_qdiv]) hqdiv_le_q)
    have hM_log_qdiv : (M : ℝ) ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) ^ (12 : ℝ) := by
      have h1 : L ^ (6 : ℕ) ≤ ((1 / 2 : ℝ) * L) ^ (12 : ℕ) := by
        have hL6 : (4096 : ℝ) ≤ L ^ (6 : ℕ) := by
          have : (1000 : ℝ) ^ (6 : ℕ) ≤ L ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) hL1000 6
          norm_num at this; linarith only [this]
        calc L ^ (6 : ℕ) ≤ (L ^ (6 : ℕ) / 4096) * L ^ (6 : ℕ) := by
              have : 1 ≤ L ^ (6 : ℕ) / 4096 := (one_le_div (by norm_num)).mpr hL6
              exact le_mul_of_one_le_left (pow_nonneg hL_pos.le 6) this
          _ = ((1 / 2 : ℝ) * L) ^ (12 : ℕ) := by ring
      calc (M : ℝ) ≤ L ^ (6 : ℕ) := hM_le_L6
        _ ≤ ((1 / 2 : ℝ) * L) ^ (12 : ℕ) := h1
        _ = ((1 / 2 : ℝ) * L) ^ (12 : ℝ) := by norm_cast
        _ ≤ Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)) ^ (12 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hlog_qdiv_ge (by norm_num)
    have hM_log_q : (M : ℝ) ≤ Real.log ((n - q_hi : ℕ) : ℝ) ^ (12 : ℝ) :=
      hM_log_qdiv.trans (Real.rpow_le_rpow (by linarith only [hlog_qdiv_ge, hL_pos])
        (Real.log_le_log (by linarith only [h2_le_qdiv]) hqdiv_le_q) (by norm_num))
    have hsqrt_half : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt ((1 / 2 : ℝ) * L) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hL_pos.le]; linarith only [hL_pos]
    have hsqrt_34 : (1 / 2 : ℝ) * Real.sqrt L ≤ Real.sqrt ((34 / 100 : ℝ) * Real.log n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [mul_pow, Real.sq_sqrt hL_pos.le]; linarith only [hlogn_ge, hL_pos]
    have herr_qdiv : 2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) ≤ 1 / 40 := by
      have hexp_le : Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) ≤
          Real.exp (-(c_sw / 2) * Real.sqrt L) := by
        refine Real.exp_le_exp.mpr ?_
        have hrt := hsqrt_half.trans (Real.sqrt_le_sqrt hlog_qdiv_ge)
        have hmul := mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw] : -c_sw ≤ 0)
        linarith only [hmul]
      have hL7_le : L ^ (7 : ℕ) ≤ L ^ (8 : ℕ) := pow_le_pow_right₀ hL_ge_1 (by norm_num)
      calc 2 * C_sw * (M.totient : ℝ) * L *
            Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ))))
          ≤ 2 * C_sw * L ^ (6 : ℕ) * L * Real.exp (-(c_sw / 2) * Real.sqrt L) := by gcongr
        _ = 2 * C_sw * L ^ (7 : ℕ) * Real.exp (-(c_sw / 2) * Real.sqrt L) := by ring
        _ ≤ (1 / 40) * ((400 * C_sw + 1) * L ^ (8 : ℕ) * Real.exp (-(c_sw / 2) * Real.sqrt L)) := by
            have hepos := (Real.exp_pos (-(c_sw / 2) * Real.sqrt L)).le
            have hL8_nn : 0 ≤ L ^ (8 : ℕ) := pow_nonneg hL_pos.le 8
            have h78 : 2 * C_sw * L ^ (7 : ℕ) ≤ 2 * C_sw * L ^ (8 : ℕ) :=
              mul_le_mul_of_nonneg_left hL7_le (by positivity)
            have h1 : 2 * C_sw * L ^ (7 : ℕ) ≤ (1 / 40) * ((400 * C_sw + 1) * L ^ (8 : ℕ)) := by
              have hC8 : 0 ≤ C_sw * L ^ (8 : ℕ) := mul_nonneg hC_sw.le hL8_nn
              linarith only [h78, hL8_nn, hC8]
            have hmul := mul_le_mul_of_nonneg_right h1 hepos
            linarith only [hmul]
        _ ≤ 1 / 40 := by linarith only [hexp]
    have herr_q : 2 * C_sw * (M.totient : ℝ) * L *
        Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤ 1 / 40 := by
      refine le_trans ?_ herr_qdiv
      have hrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith only [h2_le_qdiv]) hqdiv_le_q)
      have hexp1 : Real.exp (-c_sw * Real.sqrt (Real.log ((n - q_hi : ℕ) : ℝ))) ≤
          Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw]))
      gcongr
    have herr_34 : 6 * C_sw * Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) ≤
        1 / (2 * Real.log n) := by
      rw [le_div_iff₀ (by linarith only [hlogn_ge, hL_pos])]
      have hexp_le : Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) ≤
          Real.exp (-(c_sw / 2) * Real.sqrt L) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonpos_left hsqrt_34 (by linarith only [hc_sw] : -c_sw ≤ 0)
        linarith only [hmul]
      calc 6 * C_sw * Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) * (2 * Real.log n)
          ≤ 6 * C_sw * Real.exp (-(c_sw / 2) * Real.sqrt L) * (2 * (2 * L)) := by gcongr
        _ = 24 * C_sw * L * Real.exp (-(c_sw / 2) * Real.sqrt L) := by ring
        _ ≤ (400 * C_sw + 1) * L ^ (8 : ℕ) * Real.exp (-(c_sw / 2) * Real.sqrt L) := by
            have hL18 : L ≤ L ^ (8 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
            have hepos := (Real.exp_pos (-(c_sw / 2) * Real.sqrt L)).le
            have h24 : 24 * C_sw * L ≤ 24 * C_sw * L ^ (8 : ℕ) :=
              mul_le_mul_of_nonneg_left hL18 (by positivity)
            have hL8_nn : 0 ≤ L ^ (8 : ℕ) := pow_nonneg hL_pos.le 8
            have hC8 : 0 ≤ C_sw * L ^ (8 : ℕ) := mul_nonneg hC_sw.le hL8_nn
            have h1 : 24 * C_sw * L ≤ (400 * C_sw + 1) * L ^ (8 : ℕ) := by linarith only [h24, hL8_nn, hC8]
            exact mul_le_mul_of_nonneg_right h1 hepos
        _ ≤ 1 := hexp
    have hR4 : 4 ≤ ⌊(δ : ℝ) * Real.log n / Real.log 2⌋₊ := by
      apply Nat.le_floor
      have hlog2_lt : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith only [Real.exp_one_gt_d9]
      rw [le_div_iff₀ (Real.log_pos one_lt_two)]
      have h5 : (5:ℝ) ≤ (D:ℝ) := by exact_mod_cast hD5
      have hdmin : (D:ℝ) ≤ δ * Real.log n :=
        (hD_le_logL.trans hdel).trans (mul_le_mul_of_nonneg_left hlogn_ge hpδ.le)
      change 4 * Real.log 2 ≤ δ * Real.log n
      linarith only [hlog2_lt,h5,hdmin]
    have hbt_semi : Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ (48 / 100 : ℝ) * (M : ℝ)) := by
      have hexp_eq : Real.exp (1 / 100 * L) = (X : ℝ) ^ (1 / 100 : ℝ) := by
        dsimp only [L]
        rw [Real.rpow_def_of_pos hX_posR, mul_comm]
      rw [hexp_eq, le_div_iff₀ (by positivity)]
      have hn48_le : (n : ℝ) ^ (48 / 100 : ℝ) ≤ 2 * (X : ℝ) ^ (48 / 100 : ℝ) := by
        calc (n : ℝ) ^ (48 / 100 : ℝ) ≤ (2 * (X : ℝ)) ^ (48 / 100 : ℝ) :=
              Real.rpow_le_rpow hn_pos.le hn_le_2X (by norm_num)
          _ = (2 : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ) :=
              Real.mul_rpow (by norm_num) hX_posR.le
          _ ≤ 2 * (X : ℝ) ^ (48 / 100 : ℝ) := by
              have h2le : (2 : ℝ) ^ (48 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              rw [Real.rpow_one] at h2le
              exact mul_le_mul_of_nonneg_right h2le (by positivity)
      have hpow_prod : (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ) * (X : ℝ) ^ (1 / 100 : ℝ) =
          Real.sqrt X := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_posR, ← Real.rpow_add hX_posR]
        norm_num
      have hM_le_X01 : 128 * (M : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) * L ^ 3 := by
        have hL6 := hL_pow_le 6 (by omega)
        have h1 : 128 * (M : ℝ) ≤ (X : ℝ) ^ (1 / 100 : ℝ) := by
          linarith only [hM_le_L6, hL6, hX01_ge, hL12_ge1]
        exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL_ge_1))
      calc (X : ℝ) ^ (1 / 100 : ℝ) * ((n : ℝ) ^ (48 / 100 : ℝ) * (M : ℝ))
          ≤ (X : ℝ) ^ (1 / 100 : ℝ) * ((2 * (X : ℝ) ^ (48 / 100 : ℝ)) * (M : ℝ)) := by gcongr
        _ = (1 / 64 : ℝ) * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ)) * (128 * (M : ℝ)) := by ring
        _ ≤ (1 / 64 : ℝ) * ((X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (48 / 100 : ℝ)) *
              ((X : ℝ) ^ (1 / 100 : ℝ) * L ^ 3) := by gcongr
        _ = (1 / 64 : ℝ) * Real.sqrt X * L ^ 3 := by rw [← hpow_prod]; ring
        _ ≤ (W : ℝ) := hW_lb
    have hbt_prime : Real.exp (1 / 100 * L) ≤ (W : ℝ) / (M : ℝ) := by
      refine hbt_semi.trans ?_
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (48 / 100 : ℝ) := Real.one_le_rpow hn_ge_1 (by norm_num)
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by exact_mod_cast hMpos)
        (le_mul_of_one_le_left (Nat.cast_nonneg M) h1)
    have hlogq_gt_half : (1 / 2 : ℝ) * Real.log n < Real.log ((n - q_hi : ℕ) : ℝ) := by
      have h1 : Real.log ((n : ℝ) / 5) ≤ Real.log ((n - q_hi : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) hnq_ge_n5
      rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
      have hlog5 : Real.log 5 < 5 := (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)).trans_lt (by norm_num)
      linarith
    exact ⟨hlogn_le, hlogn_ge, h4D_lt, hcube34, h2_le_34, hp2_gt, h2_le_qdiv, hM_log_qdiv,
      hM_log_q, herr_qdiv, herr_q, herr_34, hR4, hbt_semi, hbt_prime, hlogq_gt_half⟩
  have hcX := hcommon_n X le_rfl (by omega)
  have hcT := hcommon_n (X + 2) (by omega) le_rfl
  set A_X := goodSet M X
  set A_T := goodSet M (X + 2)
  set P_XP := primePool X M I_sig A_X
  set P_TP := primePool (X + 2) M I_sig A_T
  have hIsig_sub : I_sig ⊆ Finset.Ico L_int R_int := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [Finset.mem_Ico]
    have hhi_ge : 3 * X / 4 ≤ R_int := by
      have h1 : (3 * X / 4 : ℕ) ≤ ⌊hi⌋₊ := Nat.le_floor (by
        have h34 : ((3 * X / 4 : ℕ) : ℝ) ≤ 3 * (X : ℝ) / 4 := by
          have := Nat.div_mul_le_self (3 * X) 4
          have hcast : ((3 * X / 4 : ℕ) : ℝ) * 4 ≤ 3 * (X : ℝ) := by exact_mod_cast this
          linarith
        dsimp [hi]; linarith [Nat.cast_nonneg (α := ℝ) H])
      omega
    omega
  have hXP_lb : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (P_XP.card : ℝ) := by
    have h1 := primePool_lower hD5 hX_even le_rfl (by omega) hX_ge_200 rfl rfl hL_pos
      hcX.1 hcX.2.2.2.2.2.2.2.2.1 hc_sw hC_sw hsw hcX.2.2.2.2.2.2.2.2.2.2.1
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h2 : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (3 / (80 * (D : ℝ))) * (X : ℝ) / L := by
      rw [show (3 / (80 * (D : ℝ))) * (X : ℝ) / L = (3 / 80 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by
          field_simp [hL_pos.ne', hDpos.ne'],
        show (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) = (3 / 32000 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by ring]
      nlinarith [show (0 : ℝ) ≤ (X : ℝ) / (L * (D : ℝ)) by positivity]
    exact h2.trans h1
  have hTP_lb : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (P_TP.card : ℝ) := by
    have h1 := primePool_lower hD5 hX2_even (by omega) le_rfl hX_ge_200 rfl rfl hL_pos
      hcT.1 hcT.2.2.2.2.2.2.2.2.1 hc_sw hC_sw hsw hcT.2.2.2.2.2.2.2.2.2.2.1
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have h2 : (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤ (3 / (80 * (D : ℝ))) * (X : ℝ) / L := by
      rw [show (3 / (80 * (D : ℝ))) * (X : ℝ) / L = (3 / 80 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by
          field_simp [hL_pos.ne', hDpos.ne'],
        show (3 / 32000 : ℝ) * (X : ℝ) / (L * (D : ℝ)) = (3 / 32000 : ℝ) * ((X : ℝ) / (L * (D : ℝ))) by ring]
      nlinarith [show (0 : ℝ) ≤ (X : ℝ) / (L * (D : ℝ)) by positivity]
    exact h2.trans h1
  have hsemi_both : ∀ (n : ℕ) (hXn : X ≤ n) (hn2 : n ≤ X + 2) (h2n : 2 ∣ n)
      (α β : ℝ) (hα : 34 / 100 ≤ α) (hβ : β ≤ 48 / 100) (hw : β - α = δ),
      (3 * δ / 640 : ℝ) * (X : ℝ) / (L * (D : ℝ)) ≤
        ((semiPool n M I_sig (goodSet M n) α β).card : ℝ) ∧
      (∀ j < N, ∀ a < M,
        ((semiPool n M I_sig (goodSet M n) α β ∩ Finset.Ico (pt j) (pt (j + 1))).filter
          (fun q => q % M = a)).card ≤ 2000000 * cap j) := by
    intro n hXn hn2 h2n α β hα hβ hw
    have hc := hcommon_n n hXn hn2
    have hn4 : 4 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hαβ : α < β := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hnα_ge : (n : ℝ) ^ (34 / 100 : ℝ) ≤ (n : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hn1 hα
    have hnβ_le : (n : ℝ) ^ β ≤ (n : ℝ) ^ (48 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hβ
    have hD_lt : (D : ℝ) < (n : ℝ) ^ α := by
      have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      linarith [hc.2.2.1]
    have hqdiv_ge : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ≤
        ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hnβ_le
    have hSband_ge : (β - α) / 8 ≤
        ∑ p ∈ (Finset.Icc 2 n).filter
          (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
          (1 / (p : ℝ)) := by
      refine sum_inv_primes_band_ge hn4 (by linarith) hαβ (by linarith) hc_sw hsw
        (hc.2.2.2.2.1.trans hnα_ge) (by rw [hw]; exact hc.2.2.2.2.2.2.2.2.2.2.2.2.1) ?_
      have hrt : Real.sqrt ((34 / 100 : ℝ) * Real.log n) ≤ Real.sqrt (α * Real.log n) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hα (by linarith [hc.2.1]))
      have hexp1 : Real.exp (-c_sw * Real.sqrt (α * Real.log n)) ≤
          Real.exp (-c_sw * Real.sqrt ((34 / 100 : ℝ) * Real.log n)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw]))
      exact (mul_le_mul_of_nonneg_left hexp1 (by positivity)).trans hc.2.2.2.2.2.2.2.2.2.2.2.1
    have hSband_le : ∑ p ∈ (Finset.Icc 2 n).filter
          (fun p : ℕ => p.Prime ∧ α * Real.log n < Real.log p ∧ Real.log p ≤ β * Real.log n),
          (1 / (p : ℝ)) ≤ 25 :=
      sum_inv_primes_band_le hn4 hα hαβ (by linarith) (hc.2.2.2.2.1.trans hnα_ge) (by linarith [hc.2.1])
    constructor
    · have hlb := semiPool_lower hD5 h2n hXn hn2 hX_ge_200 rfl rfl hα hαβ hβ hL_pos hc.1 hD_lt
        (hc.2.2.2.2.2.1.trans_le hqdiv_ge) (hc.2.2.2.2.2.2.1.trans hqdiv_ge)
        (hc.2.2.2.2.2.2.2.1.trans (Real.rpow_le_rpow (Real.log_nonneg (by linarith [hc.2.2.2.2.2.2.1]))
          (Real.log_le_log (by linarith [hc.2.2.2.2.2.2.1]) hqdiv_ge) (by norm_num)))
        hc_sw hC_sw hsw
        (le_trans (by
          have hrt := Real.sqrt_le_sqrt (Real.log_le_log (by linarith [hc.2.2.2.2.2.2.1]) hqdiv_ge)
          have hexp1 : Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ β))) ≤
              Real.exp (-c_sw * Real.sqrt (Real.log (((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrt (by linarith only [hc_sw]))
          gcongr) hc.2.2.2.2.2.2.2.2.2.1)
        hSband_ge
      rw [hw] at hlb
      exact hlb
    · intro j hj a ha
      have hstep := blkPt_step_bounds hW_pos hj
      have hvn : pt (j + 1) ≤ n := ((hpt_le_R j hj).trans hR_int_lt_X.le).trans hXn
      have hbt_arg : Real.exp (1 / 100 * L) ≤ (W : ℝ) / ((n : ℝ) ^ β * (M : ℝ)) :=
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg W) (by positivity)
            (mul_le_mul_of_nonneg_right hnβ_le (Nat.cast_nonneg M)))
      have hub := semiPool_block_upper (I_sig := I_sig) (A_good := goodSet M n)
        hn4 hL_pos hW_pos hstep.1 hstep.2 hvn ha hα hαβ hβ
        hD_lt hbt_arg hSband_le
      exact_mod_cast (hub.trans (hcap_lb j hj))
  have hXP_ub : ∀ j < N, ∀ a < M,
      ((P_XP ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card ≤ 2000000 * cap j := by
    intro j hj a ha
    have hstep := blkPt_step_bounds hW_pos hj
    have hvn : pt (j + 1) ≤ X := (hpt_le_R j hj).trans hR_int_lt_X.le
    exact_mod_cast ((primePool_block_upper hL_pos hW_pos hstep.1 hstep.2 hvn ha
      hcX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (hcap_lb j hj))
  have hTP_ub : ∀ j < N, ∀ a < M,
      ((P_TP ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card ≤ 2000000 * cap j := by
    intro j hj a ha
    have hstep := blkPt_step_bounds hW_pos hj
    have hvn : pt (j + 1) ≤ X + 2 := ((hpt_le_R j hj).trans hR_int_lt_X.le).trans (by omega)
    exact_mod_cast ((primePool_block_upper hL_pos hW_pos hstep.1 hstep.2 hvn ha
      hcT.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (hcap_lb j hj))
  have hmod3 := goodSet_mod_three (D := D) (X := X) (by omega) hX_mod3
  have hsemi_factors : ∀ (n : ℕ) (hXn : X ≤ n) (hn2 : n ≤ X + 2)
      (α β : ℝ) (hα : 34 / 100 ≤ α) (hβ : β ≤ 48 / 100) (q : ℕ),
      q ∈ semiPool n M I_sig (goodSet M n) α β →
      ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ n - q = p₁ * p₂ ∧
        α * Real.log n < Real.log p₁ ∧ Real.log p₁ ≤ β * Real.log n ∧
        (1 / 2 : ℝ) * Real.log n < Real.log p₂ ∧
        (4 * D : ℝ) < (p₁ : ℝ) ∧ (4 * D : ℝ) < (p₂ : ℝ) ∧ n < p₁ ^ 3 ∧ n < p₂ ^ 3 := by
    intro n hXn hn2 α β hα hβ q hq
    have hc := hcommon_n n hXn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    simp only [semiPool, Finset.mem_filter, I_sig, Finset.mem_Icc] at hq
    rcases hq.2.2 with ⟨p₁, p₂, hp1, hp2, hl1, hl1u, hprod⟩
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1.pos
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast hp2.pos
    have hp1_gt34 : (n : ℝ) ^ (34 / 100 : ℝ) < (p₁ : ℝ) := by
      have h1 : (n : ℝ) ^ (34 / 100 : ℝ) ≤ (n : ℝ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le hn1 hα
      have h2 : (n : ℝ) ^ α < (p₁ : ℝ) := by
        rw [← Real.log_lt_log_iff (by positivity) hp1_pos, Real.log_rpow hn_pos]; exact hl1
      exact lt_of_le_of_lt h1 h2
    have hp1_le48 : (p₁ : ℝ) ≤ (n : ℝ) ^ (48 / 100 : ℝ) := by
      have h1 : (p₁ : ℝ) ≤ (n : ℝ) ^ β := by
        rw [← Real.log_le_log_iff hp1_pos (by positivity), Real.log_rpow hn_pos]; exact hl1u
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hn1 hβ)
    have hp2_gt_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) < (p₂ : ℝ) := by
      have hprod_ge : ((n - q_hi : ℕ) : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
        have : n - q_hi ≤ p₁ * p₂ := by omega
        exact_mod_cast this
      have hdiv_le : ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ) ≤ (p₂ : ℝ) := by
        calc ((n - q_hi : ℕ) : ℝ) / (n : ℝ) ^ (48 / 100 : ℝ)
            ≤ ((n - q_hi : ℕ) : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg _) hp1_pos hp1_le48
          _ ≤ (p₂ : ℝ) := (div_le_iff₀ hp1_pos).mpr (by linarith)
      exact lt_of_lt_of_le hc.2.2.2.2.2.1 hdiv_le
    have hlogp2 : (1 / 2 : ℝ) * Real.log n < Real.log p₂ := by
      rw [← Real.log_rpow hn_pos]
      exact Real.log_lt_log (by positivity) hp2_gt_sqrt
    have hp2_gt34 : (n : ℝ) ^ (34 / 100 : ℝ) < (p₂ : ℝ) :=
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)) hp2_gt_sqrt
    have hn_lt_p1c : n < p₁ ^ 3 := by
      have h1 : ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) < (p₁ : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hp1_gt34 (by positivity) (by norm_num)
      exact_mod_cast (lt_trans hc.2.2.2.1 h1)
    have hn_lt_p2c : n < p₂ ^ 3 := by
      have h1 : ((n : ℝ) ^ (34 / 100 : ℝ)) ^ (3 : ℕ) < (p₂ : ℝ) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hp2_gt34 (by positivity) (by norm_num)
      exact_mod_cast (lt_trans hc.2.2.2.1 h1)
    exact ⟨p₁, p₂, hp1, hp2, hprod, hl1, hl1u, hlogp2,
      hc.2.2.1.trans hp1_gt34, hc.2.2.1.trans hp2_gt34, hn_lt_p1c, hn_lt_p2c⟩
  have hp0_cube_le_X : p₀ ^ 3 ≤ X := by
    have h4D_le : (4 * D : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      have h1' : (4 * D : ℝ) ≤ 200 * L ^ (12 : ℕ) := by
        have : L ≤ L ^ (12 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
        linarith only [hD_le_L, this, hL1000]
      exact h1'.trans (hX01_ge.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)))
    have hp0_le_13 : (p₀ : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (by exact_mod_cast (show p₀ ≤ 4 * D by omega)) h4D_le
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg p₀) hp0_le_13 3
    have hX3 : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]; norm_num
    rw [hX3] at h3
    exact_mod_cast h3
  have hp1_cube_le_X2 : p₁ ^ 3 ≤ X + 2 := by
    have h4D_le : (4 * D : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
      have h1' : (4 * D : ℝ) ≤ 200 * L ^ (12 : ℕ) := by
        have : L ≤ L ^ (12 : ℕ) := le_self_pow₀ hL_ge_1 (by norm_num)
        linarith only [hD_le_L, this, hL1000]
      exact h1'.trans (hX01_ge.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)))
    have hp1_le_13 : (p₁ : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) :=
      le_trans (by exact_mod_cast (show p₁ ≤ 4 * D by omega)) h4D_le
    have h3 := pow_le_pow_left₀ (Nat.cast_nonneg p₁) hp1_le_13 3
    have hX3 : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = (X : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX_posR.le]; norm_num
    rw [hX3] at h3
    have : p₁ ^ 3 ≤ X := by exact_mod_cast h3
    omega
  have hIsig_winX : ∀ q ∈ I_sig, q ∈ win X := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    simp only [win, Finset.mem_filter, Finset.mem_range]
    omega
  have hIsig_winT : ∀ q ∈ I_sig, q ∈ win (X + 2) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    simp only [win, Finset.mem_filter, Finset.mem_range]
    omega
  have hbig : (10:ℝ)^17 ≤ scale X := by
    dsimp only [scale]
    rw [le_div_iff₀ (pow_pos hL_pos 2),hX_eq_sq]
    have e : (10:ℝ)^11*L^2 ≤ Real.sqrt X := by
      linarith only [hXhalf_ge,hL_pow_le 2 (by decide)]
    have e' : (10:ℝ)^6 ≤ Real.sqrt X := by linarith only [hXhalf_ge,hL12_ge1]
    linarith only [mul_le_mul e e' (by positivity) hsqrt_pos.le]
  let m := ⌊scale X / (10:ℝ)^16⌋₊
  have hfloor : (m:ℝ) ≤ scale X / (10:ℝ)^16 :=
    Nat.floor_le (div_nonneg (by linarith only [hbig]) (by positivity))
  have hm : 1/(10:ℝ)^16 * scale X ≤ 600*(m:ℝ) := by
    have em : scale X / (10:ℝ)^16 - 1 < m := Nat.sub_one_lt_floor _
    linarith only [em,hbig]
  have hd0 : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hden : (D:ℝ) ≤ δ*L := hD_le_logL.trans hdel
  have pick (U : Finset ℕ) (hu : U ⊆ I_sig)
      (hu1 : (3 * δ / 640) * X / (L * D) ≤ (U.card:ℝ))
      (hu2 : room N M pt cap 2000000 U) (t : ℕ) (ht : t ≤ 240*m) :
      ∃ V ⊆ U, V.card = t ∧ room N M pt cap 1 V := by
    obtain ⟨V,vu,vr,vc⟩ := exists_capped_pool (cap := cap) hW_pos hW_le_RL hMpos
      (by decide : 1 ≤ 2000000) (hu.trans hIsig_sub) hu2
    have lowerU : (3/640:ℝ) * scale X ≤ (U.card:ℝ) := by
      refine le_trans ?_ hu1
      change (3/640:ℝ) * ((X:ℝ)/L^2) ≤ _
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hden (show 0 ≤ (X:ℝ)*L by positivity)]
    have tV : t ≤ V.card := by
      have ev : (U.card:ℝ) ≤ 2000000*(V.card:ℝ) := by exact_mod_cast vc
      have a : (t:ℝ) ≤ 240*(m:ℝ) := by exact_mod_cast ht
      have : (t:ℝ) ≤ V.card := by linarith only [a,hfloor,lowerU,ev,hbig]
      exact_mod_cast this
    obtain ⟨W,wv,cw⟩ := Finset.exists_subset_card_eq tV
    refine ⟨W,wv.trans vu,cw,?_⟩
    intro j hj a ha
    rw [one_mul]
    exact (Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.inter_subset_inter wv (Finset.Subset.refl _)))).trans (vr j hj a ha)
  have create (n : ℕ) (hx : X ≤ n) (ht : n ≤ X+2) (he : 2 ∣ n) (e : Bool)
      (pl : (3/32000:ℝ)*X/(L*D) ≤ ((primePool n M I_sig (goodSet M n)).card:ℝ))
      (pu : room N M pt cap 2000000 (primePool n M I_sig (goodSet M n))) :
      ∃ S : Finset ℕ, (∀ q ∈ S, q ∈ I_sig ∧ q % M ∈ goodSet M n) ∧
        room N M pt cap 10 S ∧ pattern n m δ e S := by
    have hn : 1 < n := by omega
    let P := fun q => (q ∈ I_sig ∧ q % M ∈ goodSet M n) ∧ rows n δ q
    have prime : ∃ S : Finset ℕ, S.card = 240*m ∧ room N M pt cap 1 S ∧
        ∀ q ∈ S, P q ∧ Nat.Prime (n-q) ∧ ¬tick n (1/2) q := by
      have lp : (3*δ/640)*X/(L*D) ≤ (3/32000:ℝ)*X/(L*D) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith only [hδ]) (Nat.cast_nonneg X)
      obtain ⟨S,hs,cs,rs⟩ := pick _ (Finset.filter_subset _ _) (lp.trans pl) pu (240*m) le_rfl
      refine ⟨S,cs,rs,?_⟩
      intro q hq
      obtain ⟨hi,ha,pr⟩ := Finset.mem_filter.mp (hs hq)
      have lo := (hcommon_n n hx ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      have ql := (Finset.mem_Icc.mp hi).2
      have le : Real.log ((n-q_hi:ℕ):ℝ) ≤ Real.log ((n-q:ℕ):ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n-q_hi))
          (by exact_mod_cast (by omega : n-q_hi ≤ n-q))
      have a := seed (δ := δ) hn pr (lo.trans_le le)
      exact ⟨⟨⟨hi,ha⟩,a.1⟩,pr,a.2⟩
    have bands : ∀ i : ℕ, i < 9 → ∀ t : ℕ, t ≤ 240*m → ∃ S : Finset ℕ,
        S.card = t ∧ room N M pt cap 1 S ∧
        ∀ q ∈ S, P q ∧ ¬Nat.Prime (n-q) ∧ ¬tick n (edge δ i) q ∧ tick n (edge δ (i+1)) q := by
      intro i hi t ht'
      have a : 34/100 ≤ edge δ i := le_add_of_nonneg_right (by positivity)
      have b' : edge δ (i+1) ≤ 48/100 := by
        have hl : ((i+1:ℕ):ℝ) ≤ 9 := by exact_mod_cast hi
        unfold edge
        linarith only [mul_le_mul_of_nonneg_right hl hpδ.le,hδ]
      have hw : edge δ (i+1)-edge δ i = δ := by unfold edge; push_cast; ring
      have pools := hsemi_both n hx ht he _ _ a b' hw
      obtain ⟨S,hs,cs,rs⟩ := pick _ (Finset.filter_subset _ _) pools.1 pools.2 t ht'
      refine ⟨S,cs,rs,?_⟩
      intro q hq
      obtain ⟨h1,h2,_⟩ := Finset.mem_filter.mp (hs hq)
      obtain ⟨p,b,hp,hb,eq,hl,hv,hb',_,_,hc,hc'⟩ := hsemi_factors n hx ht _ _ a b' q (hs hq)
      have d := duo hn hi hpδ hδ hp hb eq hl hv hb' hc hc'
      exact ⟨⟨⟨h1,h2⟩,d.1⟩,d.2⟩
    obtain ⟨S,ps,rs,cs,ds,fs,es⟩ := ladder e hn hpδ hδ P prime bands
    exact ⟨S,fun q h => (ps q h).1,rs,fun q h => (ps q h).2,cs,ds,fs,es⟩
  obtain ⟨Sig_X,sx,xRm,xPat⟩ := create X le_rfl (by omega) hX_even true hXP_lb hXP_ub
  obtain ⟨Sig_T,sy,yRm,yPat⟩ := create (X+2) (by omega) le_rfl hX2_even false hTP_lb hTP_ub
  let Sig := Sig_X ∪ Sig_T
  have hSigX_AX (q) (h : q ∈ Sig_X) : q % M ∈ A_X := (sx q h).2
  have hSigT_AT (q) (h : q ∈ Sig_T) : q % M ∈ A_T := (sy q h).2
  have hSig_sub_Isig : Sig ⊆ I_sig := Finset.union_subset
    (fun _ h => (sx _ h).1) (fun _ h => (sy _ h).1)
  have hSig_disj_B : Disjoint Sig B := by
    refine Finset.disjoint_left.mpr ?_
    intro q h hq
    have bq := (Finset.mem_filter.mp hq).2.2
    rcases Finset.mem_union.mp h with h|h
    · exact (xPat.1 q h).1 p₀ (Finset.mem_Icc.mpr ⟨hp0_pr.two_le, by
        have : p₀ ≤ p₀ ^ 3 := le_self_pow₀ hp0_pr.one_lt.le (by norm_num); omega⟩)
        hp0_pr hp0_cube_le_X bq.1
    · exact (yPat.1 q h).1 p₁ (Finset.mem_Icc.mpr ⟨hp1_pr.two_le, by
        have : p₁ ≤ p₁ ^ 3 := le_self_pow₀ hp1_pr.one_lt.le (by norm_num); omega⟩)
        hp1_pr hp1_cube_le_X2 bq.2
  have hSig_cell_le : ∀ j < N, ∀ a < M,
      ((Sig ∩ Finset.Ico (pt j) (pt (j+1))).filter (fun q => q % M = a)).card ≤ target j := by
    intro j hj a ha
    exact (room_add xRm yRm j hj a ha).trans (by dsimp [cap]; omega)
  let copA : Finset ℕ := (Finset.range M).filter (fun a => a.Coprime M)
  let sigCell : ℕ × ℕ → Finset ℕ := fun ja =>
    (Sig ∩ Finset.Ico (pt ja.1) (pt (ja.1 + 1))).filter (fun q => q % M = ja.2)
  let bgCell : ℕ × ℕ → Finset ℕ := fun ja =>
    (B ∩ Finset.Ico (pt ja.1) (pt (ja.1 + 1))).filter (fun q => q % M = ja.2)
  have htop : ∀ ja : ℕ × ℕ,
      ∃ B' ⊆ bgCell ja,
        (ja.1 < N ∧ ja.2 ∈ copA → B'.card = target ja.1 - (sigCell ja).card) := by
    intro ja
    by_cases hcond : ja.1 < N ∧ ja.2 ∈ copA
    · have ha_mem := Finset.mem_filter.mp hcond.2
      have hge := hB_cell_ge ja.1 hcond.1 ja.2 ha_mem.1 ha_mem.2
      obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq
        (show target ja.1 - (sigCell ja).card ≤ (bgCell ja).card by dsimp only [bgCell]; omega)
      exact ⟨B', hB'sub, fun _ => hB'card⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => absurd h hcond⟩
  choose bgPick hbgPick_sub hbgPick_card using htop
  let idxQ := Finset.range N ×ˢ copA
  let B_used := idxQ.biUnion bgPick
  let Q := Sig ∪ B_used
  have hBused_sub_B : B_used ⊆ B := by
    intro q hq
    rcases Finset.mem_biUnion.mp hq with ⟨ja, _, hq'⟩
    have hq_c := hbgPick_sub ja hq'
    simp only [bgCell, Finset.mem_filter, Finset.mem_inter] at hq_c
    exact hq_c.1.1
  have hQ_sub_Ico : Q ⊆ Finset.Ico L_int R_int := by
    intro q hq
    rcases Finset.mem_union.mp hq with hS | hB
    · exact hIsig_sub (hSig_sub_Isig hS)
    · exact (Finset.mem_filter.mp (hBused_sub_B hB)).1
  have hQ_cop : ∀ q ∈ Q, q.Coprime M := by
    intro q hq
    rcases Finset.mem_union.mp hq with hS | hB
    · rcases Finset.mem_union.mp hS with hX | hT
      · have h1 := (Finset.mem_filter.mp (hSigX_AX q hX)).2.1
        exact coprime_mod_left_iff.mp h1
      · have h1 := (Finset.mem_filter.mp (hSigT_AT q hT)).2.1
        exact coprime_mod_left_iff.mp h1
    · exact (Finset.mem_filter.mp (hBused_sub_B hB)).2.1
  have hQ_mem_J : Q ∈ J.powerset := by
    rw [Finset.mem_powerset]
    intro q hq
    have hqIco := Finset.mem_Ico.mp (hQ_sub_Ico hq)
    have hqCop := hQ_cop q hq
    have h2M : 2 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hqOdd : Odd q := by
      rw [Nat.odd_iff]
      by_contra hev
      have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have hg : 2 ∣ Nat.gcd q M := Nat.dvd_gcd h2q h2M
      rw [hqCop.gcd_eq_one] at hg
      omega
    have hL_even : Even L_int := by
      have : L_int = 2 ^ (k - 1) := by
        dsimp [L_int, X]
        rw [show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
        exact Nat.mul_div_cancel_left _ (by norm_num)
      rw [this]
      exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : k - 1 ≠ 0))
    have hq_ne_L : q ≠ L_int := by
      intro heq; subst heq
      exact (Nat.not_even_iff_odd.mpr hqOdd) hL_even
    have hq_gt_lo : lo < (q : ℝ) := by
      rw [← hlo_eq]; exact_mod_cast (by omega : L_int < q)
    have hq_le_hi : (q : ℝ) ≤ hi := by
      have h1 : q ≤ ⌊hi⌋₊ := by omega
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by dsimp [hi]; positivity))
    simp only [J, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hqOdd, hq_gt_lo, hq_le_hi⟩
  have hQ_cell : ∀ j < N, ∀ a ∈ Finset.range M, a.Coprime M →
      ((Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a)).card = target j := by
    intro j hj a ha hcop_a
    have ha_copA : a ∈ copA := Finset.mem_filter.mpr ⟨ha, hcop_a⟩
    have hcell_eq : (Q ∩ Finset.Ico (pt j) (pt (j + 1))).filter (fun q => q % M = a) =
        sigCell (j, a) ∪ bgPick (j, a) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_union, Q, sigCell, B_used,
        Finset.mem_biUnion, idxQ, Finset.mem_product, Finset.mem_range]
      constructor
      · rintro ⟨⟨hS | ⟨⟨j', a'⟩, ⟨hj', ha'⟩, hqb⟩, hqB⟩, hqM⟩
        · exact Or.inl ⟨⟨hS, hqB⟩, hqM⟩
        · have hqc := hbgPick_sub (j', a') hqb
          simp only [bgCell, Finset.mem_filter, Finset.mem_inter] at hqc
          have hj_eq : j' = j := by
            by_contra hne
            have hbd := blk_pairwiseDisjoint hW_pos
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hj'))
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hj)) hne
            exact Finset.disjoint_left.mp hbd hqc.1.2 hqB
          have ha_eq : a' = a := hqc.2.symm.trans hqM
          subst hj_eq; subst ha_eq
          exact Or.inr hqb
      · rintro (⟨⟨hS, hqB⟩, hqM⟩ | hqb)
        · exact ⟨⟨Or.inl hS, hqB⟩, hqM⟩
        · have hqc := hbgPick_sub (j, a) hqb
          simp only [bgCell, Finset.mem_filter, Finset.mem_inter] at hqc
          exact ⟨⟨Or.inr ⟨(j, a), ⟨hj, ha_copA⟩, hqb⟩, hqc.1.2⟩, hqc.2⟩
    have hdisj_cell : Disjoint (sigCell (j, a)) (bgPick (j, a)) := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      have h1' := (Finset.mem_filter.mp h1).1
      have h2' := (Finset.mem_filter.mp (hbgPick_sub (j, a) h2)).1
      exact Finset.disjoint_left.mp hSig_disj_B (Finset.mem_inter.mp h1').1 (Finset.mem_inter.mp h2').1
    rw [hcell_eq, Finset.card_union_of_disjoint hdisj_cell, hbgPick_card (j, a) ⟨hj, ha_copA⟩]
    have hle := hSig_cell_le j hj a (Finset.mem_range.mp ha)
    dsimp only [sigCell] at *
    omega
  have hequi := equidistribution_of_block_targets (X := X) (D := D) (L_int := L_int)
    (R_int := R_int) (W := W) (L := L) (lo := lo) (hi := hi) (Q := Q)
    (by omega) hW_pos hW_le_RL hlo_eq hlo_ge_2 hhi_lt_R hL_pos hlog_lo hQ_sub_Ico hQ_cop hQ_cell
    (by
      have h1 : 16 * (W : ℝ) / L ≤ (1 / 2 : ℝ) * Real.sqrt X * L ^ 2 := by
        calc 16 * (W : ℝ) / L ≤ 16 * ((1 / 32 : ℝ) * Real.sqrt X * L ^ 3) / L := by gcongr
          _ = (1 / 2 : ℝ) * Real.sqrt X * L ^ 2 := by field_simp [hL_pos.ne']; ring
      have h2 : 5 * (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt X * L ^ 2 := by
        have hL6 := hL_pow_le 6 (by omega)
        have h5M : 5 * (M : ℝ) ≤ (1 / 2 : ℝ) * Real.sqrt X := by
          linarith only [hM_le_L6, hL6, hXhalf_ge, hL12_ge1]
        exact h5M.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL_ge_1))
      linarith only [h1, h2])
  have hkeepX : keep X (Q ∩ win X) = Sig_X := by
    ext q
    simp only [keep, rough, Finset.mem_filter, Finset.mem_inter, Q, Sig, Finset.mem_union]
    constructor
    · rintro ⟨⟨(hqX | hqT) | hqB, _⟩, hrough⟩
      · exact hqX
      · exfalso
        have haT := hSigT_AT q hqT
        have hq3 : q % 3 = 2 := by
          have h3M : 3 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [← Nat.mod_mod_of_dvd q h3M]
          exact hmod3.2.1 (q % M) haT
        have hq_le_X : q ≤ X := by
          have := (Finset.mem_Icc.mp (hSig_sub_Isig (Finset.mem_union_right _ hqT))).2
          omega
        have h3dvd : 3 ∣ (X - q) :=
          (Nat.modEq_iff_dvd' hq_le_X).mp (by rw [Nat.ModEq, hq3, hX_mod3])
        exact hrough 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Nat.prime_three (by omega) h3dvd
      · exfalso
        have hBmem := Finset.mem_filter.mp (hBused_sub_B hqB)
        exact hrough p₀ (Finset.mem_Icc.mpr ⟨hp0_pr.two_le, by
          have : p₀ ≤ p₀ ^ 3 := le_self_pow₀ hp0_pr.one_lt.le (by norm_num); omega⟩)
          hp0_pr hp0_cube_le_X hBmem.2.2.1
    · intro hqX
      have hqI : q ∈ I_sig := hSig_sub_Isig (Finset.mem_union_left _ hqX)
      refine ⟨⟨Or.inl (Or.inl hqX), hIsig_winX q hqI⟩, ?_⟩
      exact (xPat.1 q hqX).1
  have hkeepT : keep (X + 2) (Q ∩ win (X + 2)) = Sig_T := by
    ext q
    simp only [keep, rough, Finset.mem_filter, Finset.mem_inter, Q, Sig, Finset.mem_union]
    constructor
    · rintro ⟨⟨(hqX | hqT) | hqB, _⟩, hrough⟩
      · exfalso
        have haX := hSigX_AX q hqX
        have hq3 : q % 3 = 1 := by
          have h3M : 3 ∣ M := dvd_lcmUpto_of_mem_Icc (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [← Nat.mod_mod_of_dvd q h3M]
          exact hmod3.1 (q % M) haX
        have hq_le : q ≤ X + 2 := by
          have := (Finset.mem_Icc.mp (hSig_sub_Isig (Finset.mem_union_left _ hqX))).2
          omega
        have h3dvd : 3 ∣ (X + 2 - q) :=
          (Nat.modEq_iff_dvd' hq_le).mp (by rw [Nat.ModEq, hq3]; omega)
        exact hrough 3 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) Nat.prime_three (by omega) h3dvd
      · exact hqT
      · exfalso
        have hBmem := Finset.mem_filter.mp (hBused_sub_B hqB)
        exact hrough p₁ (Finset.mem_Icc.mpr ⟨hp1_pr.two_le, by
          have : p₁ ≤ p₁ ^ 3 := le_self_pow₀ hp1_pr.one_lt.le (by norm_num); omega⟩)
          hp1_pr hp1_cube_le_X2 hBmem.2.2.2
    · intro hqT
      have hqI : q ∈ I_sig := hSig_sub_Isig (Finset.mem_union_right _ hqT)
      refine ⟨⟨Or.inl (Or.inr hqT), hIsig_winT q hqI⟩, ?_⟩
      exact (yPat.1 q hqT).1
  refine ⟨Q,hQ_mem_J,hequi,m,hm,?_⟩
  rw [hkeepX,hkeepT]
  exact ⟨xPat,yPat⟩
lemma cross {n : ℕ} (hn : 1 < n) {F : Finset ℕ} (hf : ∀ q ∈ F, q ≤ n)
    {a b z : ℝ} (hab : a ≤ b) (ha : cnt n F a ≤ z) (hb : z < cnt n F b) :
    ∃ t ∈ Set.Icc a b, ∃ p : ℕ, n < p^3 ∧ z < cnt n F t ∧
      cnt n F t ≤ z + (n:ℝ)/p + 1 := by
  have hn' : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  let l := fun p : ℕ => Real.log p / Real.log n
  let G := insert a (insert b ((Finset.Icc 2 n).image l))
  let H := G.filter fun t => t ∈ Set.Icc a b ∧ z < cnt n F t
  have hnH : H.Nonempty := ⟨b, mem_filter.mpr ⟨by simp [G], ⟨hab,le_rfl⟩, hb⟩⟩
  let t := H.min' hnH
  obtain ⟨_,ht,hz⟩ := mem_filter.mp (show t ∈ H from min'_mem _ _)
  have hat : a < t := lt_of_not_ge fun h => hz.not_ge ((cm hn F h).trans ha)
  let J := G.filter fun u => a ≤ u ∧ u < t
  have hnJ : J.Nonempty := ⟨a, mem_filter.mpr ⟨by simp [G],le_rfl,hat⟩⟩
  let v := J.max' hnJ
  obtain ⟨vg,av,vt⟩ := mem_filter.mp (show v ∈ J from max'_mem _ _)
  have hv : cnt n F v ≤ z := le_of_not_gt fun h =>
    vt.not_ge (min'_le H v (mem_filter.mpr ⟨vg, ⟨av,vt.le.trans ht.2⟩, h⟩))
  let W := (F.filter (tick n t)) \ (F.filter (tick n v))
  have diff : cnt n F t = cnt n F v + W.card := by
    have hsub : F.filter (tick n v) ⊆ F.filter (tick n t) := by
      intro q h
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, up hn vt.le (mem_filter.mp h).2⟩
    have h := card_sdiff_add_card_eq_card hsub
    unfold cnt
    exact_mod_cast (show (F.filter (tick n t)).card = (F.filter (tick n v)).card + W.card by
      dsimp [W]; omega)
  have key (q : ℕ) (h : q ∈ W) : q ≤ n ∧ ∃ p : ℕ, 2 ≤ p ∧ n < p^3 ∧ l p = t ∧ p ∣ n-q := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    obtain ⟨hfq,p,hi,pr,hc,hl,hd⟩ := mem_filter.mp h1
    have hlv : v < l p := lt_of_not_ge fun hle =>
      h2 (mem_filter.mpr ⟨hfq,p,hi,pr,hc,(div_le_iff₀ hn').mp hle,hd⟩)
    exact ⟨hf q hfq,p,(mem_Icc.mp hi).1,hc,le_antisymm ((div_le_iff₀ hn').mpr hl)
      (le_of_not_gt fun hlt => hlv.not_ge (le_max' J _ (mem_filter.mpr
        ⟨mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem l hi)),av.trans hlv.le,hlt⟩))),hd⟩
  have hw : W.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,add_zero] at diff
    linarith
  obtain ⟨i,hi⟩ := hw
  obtain ⟨_,p,hp,hc,hpt,_⟩ := key i hi
  have hp0 : 0 < p := by omega
  have same (q : ℕ) (h : q ∈ W) : q ≤ n ∧ (n-q)/p * p = n-q := by
    obtain ⟨hq,r,hr,_,hrt,hd⟩ := key q h
    have e : Real.log r = Real.log p := (div_left_inj₀ hn'.ne').mp (hrt.trans hpt.symm)
    have er : r = p := by
      have hr' : (0:ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      have hp' : (0:ℝ) < p := by exact_mod_cast hp0
      exact_mod_cast le_antisymm ((Real.log_le_log_iff hr' hp').mp e.le)
        ((Real.log_le_log_iff hp' hr').mp e.ge)
    subst r
    exact ⟨hq,Nat.div_mul_cancel hd⟩
  have bound : W.card ≤ (Finset.range (n / p + 1)).card := by
    apply card_le_card_of_injOn (fun q => (n-q)/p)
    · intro q _
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le n q)))
    intro q hq r hr he
    obtain ⟨h1,h2⟩ := same q hq
    obtain ⟨h3,h4⟩ := same r hr
    change (n-q)/p = (n-r)/p at he
    rw [he,h4] at h2
    omega
  rw [card_range] at bound
  have bk : ((n / p : ℕ) : ℝ) ≤ (n:ℝ)/p :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n p)
  have bs : (W.card:ℝ) ≤ ((n / p : ℕ) : ℝ) + 1 := by exact_mod_cast bound
  exact ⟨t,ht,p,hc,hz,by linarith⟩

lemma trap {n m : ℕ} {F G : Finset ℕ} {a b R u : ℝ}
    (hn : 1 < n) (hm : 1 < m) (hg : ∀ q ∈ G, q ≤ m)
    (hr : 0 < R) (cf : (F.card:ℝ) = R) (cg : (G.card:ℝ) = R)
    (_df : 5*((F.filter fun q => ¬Nat.Prime (n-q)).card:ℝ) = 3*R)
    (dg : 5*((G.filter fun q => ¬Nat.Prime (m-q)).card:ℝ) = 3*R)
    (ha : a ∈ jr) (hb : b ∈ jr) (hab : a ≤ b)
    (fa : R/10 ≤ pts n F a) (gb : R/10 ≤ pts m G b)
    (close : ∀ s ∈ jr, |cnt n F s - cnt m G s| ≤ u*R)
    (cut : ∀ s ∈ jr, min (pts n F s) (pts m G s) ≤ -(R/10)) :
    ∃ p : ℕ, m < p^3 ∧ (67/600 - u)*R ≤ (m:ℝ)/p+1 := by
  have off : ∀ s ∈ Set.Icc a b, 165*R ≤ 600*cnt n F s ∨ 600*cnt m G s ≤ 98*R := by
    intro s hs
    have H := cut s ⟨ha.1.trans hs.1,hs.2.trans hb.2⟩
    have h1 := cm hn F hs.1
    have h2 := cm hm G hs.2
    unfold pts at H fa gb
    rw [le_min_iff] at fa gb
    simp only [min_le_iff] at H
    rcases H with (e|e)|(e|e)
    · left; linarith
    · exfalso; linarith
    · exfalso; linarith
    · right; linarith
  have ga : cnt m G a ≤ 98*R/600 := by
    have e := (le_min_iff.mp fa).1
    rcases off a ⟨le_rfl,hab⟩ with k|k <;> linarith
  have gt : 98*R/600 < cnt m G b := by
    have e := (le_min_iff.mp gb).2
    linarith
  obtain ⟨s,hs,p,hp,hj,hk⟩ := cross hm hg hab ga gt
  have z := (abs_le.mp (close s ⟨ha.1.trans hs.1,hs.2.trans hb.2⟩)).2
  refine ⟨p,hp,?_⟩
  rcases off s hs with k|k <;> linarith

lemma lower {u c : ℝ} (hc : 0 < c) (h : ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧
    let X := 2^k
    ∃ m p : ℕ, X ≤ m ∧ m ≤ X+2 ∧ m < p^3 ∧
      (67/600-u)*(c*((X:ℝ)/Real.log X^2)) ≤ (m:ℝ)/p+1) : (67:ℝ)/600 ≤ u := by
  by_contra! hu
  let a := (67/600-u)*c
  have ap : 0 < a := mul_pos (sub_pos.mpr hu) hc
  have ev := eventually_pow_two_log_rpow (A := 4/a) (r := 1/3) (by norm_num)
  have h1 : Tendsto (fun k : ℕ => ((2^k:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))
  obtain ⟨b,hb⟩ := eventually_atTop.mp (ev.and
    ((Real.tendsto_log_atTop.comp h1).eventually_ge_atTop 1 |>.and (h1.eventually_ge_atTop 2)))
  obtain ⟨k,hk,m,p,hxm,hm,hp,hq⟩ := h b
  let X : ℕ := 2^k
  let x : ℝ := X
  obtain ⟨he,hl,hx⟩ := hb k hk
  change 1 ≤ Real.log x at hl
  change 2 ≤ x at hx
  have hx0 : 0 < x := by linarith
  let y := x^(1/3:ℝ)
  have hy : 0 < y := by unfold y; positivity
  have hy3 : y^3 = x := by
    unfold y
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
  have hyx : y ≤ x := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x by linarith) (show (1/3:ℝ) ≤ 1 by norm_num)
  have hyp : y ≤ (p:ℝ) := by
    by_contra! hh
    have t := pow_lt_pow_left₀ hh (Nat.cast_nonneg _) (by decide : (3:ℕ) ≠ 0)
    rw [hy3] at t
    have v : x ≤ (p:ℝ)^3 := by unfold x X; exact_mod_cast (hxm.trans hp.le)
    linarith
  have hp' : (0:ℝ) < p := hy.trans_le hyp
  have hm' : (m:ℝ) ≤ 2*x := by
    have : (m:ℝ) ≤ x+2 := by unfold x X; exact_mod_cast hm
    linarith
  have e : 4/a * Real.log x ^ 2 ≤ y :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 2 ≤ 12))
      (by positivity)) he
  have e1 : 4 * Real.log x ^ 2 ≤ a*y := by
    rw [div_mul_eq_mul_div,div_le_iff₀ ap] at e
    linarith
  have e2 : 4*x/y ≤ a*(x/Real.log x^2) := by
    have hL : 0 < Real.log x := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hy (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right e1 hx0.le]
  have e3 : (m:ℝ)/p ≤ 2*x/y :=
    div_le_div₀ (by positivity) hm' hy hyp
  have e4 : 1 ≤ x/y := (one_le_div hy).mpr hyx
  change (67/600-u)*(c*(x/Real.log x^2)) ≤ (m:ℝ)/p+1 at hq
  unfold a at e2
  rw [mul_div_assoc] at e2 e3
  linarith only [e2, e3, e4, hq]
set_option maxHeartbeats 2200000 in
lemma first : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let d := fun (n : ℕ) (S : Finset ℕ) =>
 (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
let hits := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
   Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q).card:ℝ)
let score := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 let a := hits n S s
 min (r n S - 4*a) (r n S + 30*a - 10*d n S)
let J₀ := Set.Icc (1/3:ℝ) (1/2)
let small := fun u : ℝ =>
 ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
 let X : ℕ := 2^k
 let L := Real.log X
 let H := ⌈L^2⌉₊
 let lo := (X:ℝ)/2
 let hi := 3*((X:ℝ)+2*H)/4
 let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
 ∃ Q ∈ J.powerset,
  (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
   ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
    let V := Q.filter fun q => q % d=a ∧
     (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
    let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
    |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
  let S := Q ∩ win X
  let T := Q ∩ win (X+2)
  c*scale X ≤ r X S ∧ r X S = r (X+2) T ∧ d X S = d (X+2) T ∧
  5 * d X S = 3 * r X S ∧
  (∀ s ∈ J₀, |hits X S s - hits (X+2) T s| ≤ u * r X S) ∧
  (∃ s ∈ J₀, r X S / 10 ≤ score X S s) ∧
  (∃ t ∈ J₀, r X S / 10 ≤ score (X+2) T t) ∧
  ∀ s ∈ J₀, min (score X S s) (score (X+2) T s) ≤ -(r X S/10)
∀ u, small u → (67:ℝ)/600 ≤ u) := by
  intro win rough scale keep r d hits score J₀ small
  intro u h
  by_contra! hu
  obtain ⟨c,hc,H⟩ := h
  apply (not_le.mpr hu)
  apply lower hc
  intro b
  obtain ⟨k,bk,hk,Q,_,_,hr,hg,hd,h3,cl,⟨a,ha,fa⟩,⟨b',hb,gb⟩,hcut⟩ := H b
  let X : ℕ := 2^k
  let F := keep X (Q ∩ win X)
  let G := keep (X+2) (Q ∩ win (X+2))
  let R : ℝ := F.card
  have hx : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hy : 1 < X+2 := by omega
  have hR : c * scale X ≤ R := hr
  have rp : 0 < R := by
    have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
    exact lt_of_lt_of_le (by unfold scale; positivity) hR
  have he : (G.card:ℝ) = R := hg.symm
  have hG : 5*((G.filter fun q => ¬Nat.Prime (X+2-q)).card:ℝ) = 3*R :=
    (congrArg (fun t : ℝ => 5*t) hd.symm).trans h3
  have hf (n : ℕ) : ∀ q ∈ keep n (Q ∩ win n), q ≤ n :=
    fun q hq => le_of_lt (mem_range.mp (mem_filter.mp
      (mem_inter.mp (mem_filter.mp hq).1).2).1)
  simp only [score,r,d,hits,agree] at fa gb cl hcut
  have hs := mul_le_mul_of_nonneg_left hR (sub_pos.mpr hu).le
  refine ⟨k,bk,?_⟩
  rcases le_total a b' with hab|hab
  · obtain ⟨p,hp,h⟩ := trap (F := F) (G := G) hx hy (hf _) rp rfl he h3 hG
      ha hb hab fa gb cl hcut
    exact ⟨X+2,p,by omega,le_rfl,hp,hs.trans h⟩
  · obtain ⟨p,hp,h⟩ := trap (F := G) (G := F) hy hx (hf _) rp he rfl hG h3
      hb ha hab gb fa (fun s js => by rw [abs_sub_comm]; exact cl s js)
        (fun s js => by rw [min_comm]; exact hcut s js)
    exact ⟨X,p,le_rfl,by omega,hp,hs.trans h⟩
set_option maxHeartbeats 2400000 in
lemma second (h : (
    open scoped Classical in
    let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2 * q ∧ 4 * q ≤ 3 * n
    let rough := fun n x : ℕ =>
      ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p ^ 3 ≤ n → ¬ p ∣ x
    let scale := fun n : ℕ => (n : ℝ) / (Real.log n) ^ 2
    let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n - q)
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1/100 → ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
      let X : ℕ := 2 ^ k
      let L := Real.log X
      let H := ⌈L ^ 2⌉₊
      let lo := (X : ℝ) / 2
      let hi := 3 * ((X : ℝ) + 2 * H) / 4
      let J : Finset ℕ := (Finset.range (X + 2 * H)).filter fun (q : ℕ) => Odd q ∧ lo < (q : ℝ) ∧ (q : ℝ) ≤ hi
      ∃ Q ∈ J.powerset,
        (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
          ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
            let V := Q.filter fun q => q % d = a ∧
              (l < (q : ℝ) ∨ (e = true ∧ l = q)) ∧ ((q : ℝ) < t ∨ (f = true ∧ (q : ℝ) = t))
            let main := if Nat.Coprime a d then (∫ y in l..t, 1 / Real.log y) / (Nat.totient d : ℝ) else 0
            |(V.card : ℝ) - main| ≤ Real.sqrt X * L ^ 2) ∧
        ∃ m : ℕ, c * scale X ≤ 600 * (m:ℝ) ∧
        pattern X m δ true (keep X (Q ∩ win X)) ∧
        pattern (X+2) m δ false (keep (X+2) (Q ∩ win (X+2))))) : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let d := fun (n : ℕ) (S : Finset ℕ) =>
 (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
let hits := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
   Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q).card:ℝ)
let score := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 let a := hits n S s
 min (r n S - 4*a) (r n S + 30*a - 10*d n S)
let J₀ := Set.Icc (1/3:ℝ) (1/2)
let small := fun u : ℝ =>
 ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
 let X : ℕ := 2^k
 let L := Real.log X
 let H := ⌈L^2⌉₊
 let lo := (X:ℝ)/2
 let hi := 3*((X:ℝ)+2*H)/4
 let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
 ∃ Q ∈ J.powerset,
  (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
   ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
    let V := Q.filter fun q => q % d=a ∧
     (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
    let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
    |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
  let S := Q ∩ win X
  let T := Q ∩ win (X+2)
  c*scale X ≤ r X S ∧ r X S = r (X+2) T ∧ d X S = d (X+2) T ∧
  5 * d X S = 3 * r X S ∧
  (∀ s ∈ J₀, |hits X S s - hits (X+2) T s| ≤ u * r X S) ∧
  (∃ s ∈ J₀, r X S / 10 ≤ score X S s) ∧
  (∃ t ∈ J₀, r X S / 10 ≤ score (X+2) T t) ∧
  ∀ s ∈ J₀, min (score X S s) (score (X+2) T s) ≤ -(r X S/10)
∀ u : ℝ, (67:ℝ)/600 < u → small u) := by
  intro win rough scale keep r d hits score J₀ small
  intro u hu
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,fun b => ?_⟩
  let δ : ℝ := 1/100
  obtain ⟨k,hk,hk',Q,hq,eq,m,hm,⟨_,cx,dx,fx,ex⟩,_,cy,dy,fy,ey⟩ :=
    h δ (by unfold δ; norm_num) le_rfl b
  let X : ℕ := 2^k
  let F := keep X (Q ∩ win X)
  let G := keep (X+2) (Q ∩ win (X+2))
  have hx : 1 < X := one_lt_pow₀ (by decide) (by omega)
  have hy : 1 < X+2 := by omega
  have mm := Nat.cast_nonneg (α := ℝ) m
  refine ⟨k,hk,hk',Q,hq,eq,?_⟩
  change (keep (2^k) (Q ∩ win (2^k))).card = 600*m at cx
  change (keep (2^k+2) (Q ∩ win (2^k+2))).card = 600*m at cy
  change ((keep (2^k) (Q ∩ win (2^k))).filter fun q => ¬ Nat.Prime (2^k-q)).card = 360*m at dx
  change ((keep (2^k+2) (Q ∩ win (2^k+2))).filter fun q => ¬ Nat.Prime (2^k+2-q)).card = 360*m at dy
  simp only [score,r,d,hits,agree,cx,cy,dx,dy,Nat.cast_mul,Nat.cast_ofNat]
  refine ⟨hm,trivial,trivial,by ring,?_,?_,?_,?_⟩
  · intro s hs
    have h0 := tight (cnt X F) (cnt (X+2) G) (cm hx _) (cm hy _)
      (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) fx fy ex ey s hs
    exact h0.trans (by linarith only [mul_le_mul_of_nonneg_right hu.le mm])
  · refine ⟨edge δ 3,by norm_num [J₀,δ,edge],?_⟩
    rw [fx 3 (by decide)]
    norm_num [cum]
    constructor <;> linarith
  · refine ⟨edge δ 5,by norm_num [J₀,δ,edge],?_⟩
    rw [fy 5 (by decide)]
    norm_num [cum]
    constructor <;> linarith
  · intro s _
    rcases le_total s (edge δ 4) with hs|hs
    · have ht := (cm hy G hs).trans_eq (fy 4 (by decide))
      norm_num [cum] at ht
      apply min_le_of_right_le
      apply min_le_of_right_le
      change 600 * (m:ℝ) + 30*cnt (X+2) G s - 10*(360*m) ≤ -(600*m/10)
      linarith
    · have ht := (fx 4 (by decide)).symm.trans_le (cm hx F hs)
      norm_num [cum] at ht
      apply min_le_of_left_le
      apply min_le_of_left_le
      change 600 * (m:ℝ) - 4 * cnt X F s ≤ -(600*m/10)
      linarith
end NZ
end

theorem Conjectures.TriangleLogSaving.Nz02 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let d := fun (n : ℕ) (S : Finset ℕ) =>
 (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
let hits := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 (((keep n S).filter fun q => ∃ p ∈ Finset.Icc 2 n,
   Nat.Prime p ∧ n < p^3 ∧ Real.log p ≤ s*Real.log n ∧ p ∣ n-q).card:ℝ)
let score := fun (n : ℕ) (S : Finset ℕ) (s : ℝ) =>
 let a := hits n S s
 min (r n S - 4*a) (r n S + 30*a - 10*d n S)
let J₀ := Set.Icc (1/3:ℝ) (1/2)
let small := fun u : ℝ =>
 ∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
 let X : ℕ := 2^k
 let L := Real.log X
 let H := ⌈L^2⌉₊
 let lo := (X:ℝ)/2
 let hi := 3*((X:ℝ)+2*H)/4
 let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
 ∃ Q ∈ J.powerset,
  (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
   ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
    let V := Q.filter fun q => q % d=a ∧
     (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
    let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
    |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
  let S := Q ∩ win X
  let T := Q ∩ win (X+2)
  c*scale X ≤ r X S ∧ r X S = r (X+2) T ∧ d X S = d (X+2) T ∧
  5 * d X S = 3 * r X S ∧
  (∀ s ∈ J₀, |hits X S s - hits (X+2) T s| ≤ u * r X S) ∧
  (∃ s ∈ J₀, r X S / 10 ≤ score X S s) ∧
  (∃ t ∈ J₀, r X S / 10 ≤ score (X+2) T t) ∧
  ∀ s ∈ J₀, min (score X S s) (score (X+2) T s) ≤ -(r X S/10)
(∀ u, small u → (67:ℝ)/600 ≤ u) ∧ ∀ u : ℝ, (67:ℝ)/600 < u → small u) := by
  exact ⟨NZ.first, NZ.second NZ.engine⟩
