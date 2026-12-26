import Mathlib
import Conjectures.Goldbach.SurplusAffineMarkedLog
import Conjectures.Goldbach.DivisorCountSubpower
import Conjectures.Goldbach.CentralSieveUpper
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve

/- Three ranges of small prime factors suffice. If two occur below the
   first cutoff, take both differences of the logarithmic weight. This
   localizes the divisors. In the middle range we still have this
   localization, but also have at most one prime below the first cutoff.
   In the last range we use just the latter property at the larger cutoff.
   The paired sieve and the harmonic sum over rough divisors each save a
   power of the cutoff logarithm. All thresholds are uniform in Z. -/

section
namespace ZRR
open Finset Filter
open scoped Classical

def ps (w : ℕ) := (Finset.Icc (1:ℕ) w).filter Nat.Prime

def rough (w m : ℕ) : Prop := ∀ p ∈ ps w, ¬p ∣ m

noncomputable def goodD (_N : ℕ) (Z : ℝ) (n : ℕ) : Finset ℕ :=
  n.divisors.filter (fun d => Squarefree d ∧ (d:ℝ) ≤ Z)

noncomputable def near (N : ℕ) (Z : ℝ) (w n : ℕ) : Finset ℕ :=
  (goodD N Z n).filter (fun d => Z ≤ (d:ℝ) * (w:ℝ)^2)

def two (w n : ℕ) : Prop := ∃ p ∈ ps w, ∃ q ∈ ps w, p ≠ q ∧ p ∣ n ∧ q ∣ n

noncomputable def r (N : ℕ) : ℝ := (Real.log (N:ℝ))^((1:ℝ)/200)

noncomputable def sh (N : ℕ) (Z : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) * max (Real.log (Z/(d:ℝ))/Real.log (N:ℝ)) 0

end ZRR
end

section
open Finset Filter

namespace ZThin

noncomputable def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1

lemma twin_lower : (1 : ℝ) / 2 ≤ ∏' p : ℕ, twin p := by
  by_cases ht : Multipliable twin
  · have aux : ∀ m : ℕ, 2 ≤ m →
        (m : ℝ) / (2 * (m - 1 : ℝ)) ≤ ∏ p ∈ range (m + 1), twin p := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num [prod_range_succ, twin]
      | succ n hn ih =>
        have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℝ) < n := by linarith
        have hsub : (0 : ℝ) < n - 1 := by linarith
        have hfac : 1 - 1 / (n : ℝ)^2 ≤ twin (n+1) := by
          unfold twin
          split
          · simp
          · exact sub_le_self _ (by positivity)
        rw [prod_range_succ]
        refine le_trans ?_ (mul_le_mul ih hfac ?_ ?_)
        · push_cast
          rw [add_sub_cancel_right]
          apply le_of_eq
          field_simp
          ring
        · apply sub_nonneg.mpr
          rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)]
          nlinarith
        · exact le_trans (by positivity) ih
    apply ge_of_tendsto ht.tendsto_prod_tprod_nat
    filter_upwards [eventually_ge_atTop 3] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hm : 2 ≤ m := by omega
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    apply le_trans _ (aux m hm)
    rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (m - 1 : ℝ))]
    linarith
  · rw [tprod_eq_one_of_not_multipliable ht]
    norm_num

theorem sigma (N : ℕ) : 1 ≤ 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2) := by
  have ht : (1 : ℝ) ≤ 2 * (∏' p : ℕ, twin p) := by linarith [twin_lower]
  refine one_le_mul_of_one_le_of_one_le ht (one_le_prod₀ ?_)
  intro p hp
  have h : (2 : ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
  rw [le_div_iff₀ (by linarith : 0 < (p : ℝ) - 2)]
  linarith

end ZThin

namespace ZPair
open scoped Classical

private theorem rootIcc {p N t : ℕ} (hp : 0 < p) (ht : 0 < t) (h : p^t ≤ N) :
    p ∈ Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/t)⌋₊ := by
  refine Finset.mem_Icc.mpr ⟨hp,Nat.le_floor ?_⟩
  have hx : (p:ℝ)^t ≤ N := by exact_mod_cast h
  rw [one_div]
  exact (Real.pow_rpow_inv_natCast (by positivity : (0:ℝ) ≤ p) ht.ne').symm.le.trans
    (Real.rpow_le_rpow (by positivity) hx (by positivity))

private theorem logIcc {p N k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (h : p^k ≤ N) :
    k ∈ Finset.Icc 1 ⌊2 * Real.log N⌋₊ := by
  refine Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
  have h' : (2:ℝ)^k ≤ N := by exact_mod_cast (Nat.pow_le_pow_left hp.two_le k).trans h
  have hm := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hm
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (Nat.cast_nonneg (α := ℝ) k)]

private theorem smallOfCube {p r N : ℕ} (h : N < r^3) (le : r*p^2 ≤ N) : p^3 ≤ N := by
  have lt : p < r := by
    by_contra! hn
    have k := Nat.mul_le_mul_left r (Nat.pow_le_pow_left hn 2)
    rw [show r*r^2 = r^3 by ring] at k
    exact (not_lt.mpr (k.trans le)) h
  rw [show p^3 = p*p^2 by ring]
  exact (Nat.mul_le_mul_right _ lt.le).trans le

private theorem expBound (n a b k : ℝ) (hn : 4 ≤ n)
    (_ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (ha' : a ≤ n^((1:ℝ)/2)) (hb' : b ≤ n^((1:ℝ)/3)) (hk' : k ≤ 2*Real.log n) :
    a*k + a*(b*k) + a*b ≤ 10*n^((5:ℝ)/6)*Real.log n := by
  have hn1 : 1 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hl : (1:ℝ)/2 ≤ Real.log n := by
    linarith [Real.log_two_gt_d9,Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ n by linarith)]
  have hx : n^((1:ℝ)/2)*n^((1:ℝ)/3) = n^((5:ℝ)/6) := by
    rw [← Real.rpow_add hn0]; norm_num
  have hy : 1 ≤ n^((1:ℝ)/3) := Real.one_le_rpow hn1 (by norm_num)
  calc
    _ ≤ n^((1:ℝ)/2)*1*(2*Real.log n) +
        n^((1:ℝ)/2)*(n^((1:ℝ)/3)*(2*Real.log n)) +
        n^((1:ℝ)/2)*n^((1:ℝ)/3) := by rw [mul_one]; gcongr
    _ ≤ n^((1:ℝ)/2)*n^((1:ℝ)/3)*(2*Real.log n) +
        n^((1:ℝ)/2)*(n^((1:ℝ)/3)*(2*Real.log n)) +
        n^((1:ℝ)/2)*n^((1:ℝ)/3) := by gcongr
    _ = n^((5:ℝ)/6)*(4*Real.log n+1) := by rw [← hx]; ring
    _ ≤ _ := by
      rw [mul_comm 10, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem exc (N : ℕ) (hN : 4 ≤ N) :
    let D := (Finset.Icc (2:ℕ) N).filter fun n =>
      (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p^k) ∨
      (∃ r p k : ℕ, N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) ∧ p.Prime ∧ 2 ≤ k ∧ n = r*p^k) ∨
      (∃ r : ℕ, N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) ∧ r^2 ∣ n)
    (D.card : ℝ) ≤ 10*(N:ℝ)^((5:ℝ)/6)*Real.log N := by
  classical
  intro D
  let A := Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/2)⌋₊
  let B := Finset.Icc 1 ⌊(N:ℝ)^((1:ℝ)/3)⌋₊
  let K := Finset.Icc 1 ⌊2*Real.log N⌋₊
  let T₁ := (A ×ˢ K).image (fun v => v.1^v.2)
  let T₂ := (A ×ˢ (B ×ˢ K)).image (fun v => v.1 * v.2.1 ^ v.2.2)
  let T₃ := (A ×ˢ B).image (fun v => v.1^2*v.2)
  have sub : D ⊆ T₁ ∪ T₂ ∪ T₃ := by
    intro n hn
    obtain ⟨hm,hs⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0,hnN⟩ := Finset.mem_Icc.mp hm
    rcases hs with ⟨p,k,hp,hk,rfl⟩ | ⟨r,p,k,hr,hu,hp,hk,rfl⟩ | ⟨r,hr,hu,s,rfl⟩
    · have hb := (Nat.pow_le_pow_right hp.pos hk).trans hnN
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_image.mpr ⟨(p,k), Finset.mem_product.mpr ⟨?_,logIcc hp hk hnN⟩,rfl⟩
      simpa only [Nat.cast_ofNat] using rootIcc hp.pos (by decide : 0 < (2:ℕ)) hb
    · have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
      have hpN := (Nat.le_mul_of_pos_left (p^k) hr0).trans hnN
      have hb := smallOfCube hr ((Nat.mul_le_mul_left r (Nat.pow_le_pow_right hp.pos hk)).trans hnN)
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_image.mpr ⟨(r,p,k), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr0,Nat.le_floor hu⟩, Finset.mem_product.mpr ⟨?_,logIcc hp hk hpN⟩⟩,rfl⟩
      simpa only [Nat.cast_ofNat] using rootIcc hp.pos (by decide : 0 < (3:ℕ)) hb
    · have hr0 : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hr)
      have hs0 : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; simp at hn0)
      have hsr : s ≤ r := by
        by_contra! h
        have hh := Nat.mul_le_mul_left (r^2) h.le
        rw [← pow_succ] at hh
        exact (not_lt.mpr (hh.trans hnN)) hr
      have hb : s^3 ≤ N := by
        rw [pow_succ]
        exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsr 2)).trans hnN
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r,s), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr0,Nat.le_floor hu⟩, ?_⟩,rfl⟩)
      simpa only [Nat.cast_ofNat] using rootIcc hs0 (by decide : 0 < (3:ℕ)) hb
  have hcard : D.card ≤ A.card*K.card + A.card*(B.card*K.card) + A.card*B.card := by
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
    · exact Finset.card_image_le.trans (Finset.card_product ..).le
    · refine Finset.card_image_le.trans ?_
      rw [Finset.card_product,Finset.card_product]
    · exact Finset.card_image_le.trans (Finset.card_product ..).le
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have bound (x : ℝ) (hx : 0 ≤ x) : ((Finset.Icc 1 ⌊x⌋₊).card : ℝ) ≤ x := by
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hx
  refine (show (D.card:ℝ) ≤ (A.card:ℝ)*K.card + A.card*((B.card:ℝ)*K.card) + A.card*(B.card:ℝ)
    by exact_mod_cast hcard).trans ?_
  exact expBound N A.card B.card K.card (by exact_mod_cast hN) (by positivity) (by positivity)
    (by positivity) (bound _ (by positivity)) (bound _ (by positivity)) (bound _ (by positivity))

end ZPair

namespace ZPair

open ArithmeticFunction
open scoped Classical
noncomputable section

def ma (N : ℕ) (c : ℝ) (n : ℕ) :=
  n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c

def wt (L : ℝ) (r : ℕ) := 1/(1-Real.log r/L)

def cost (N : ℕ) (c L : ℝ) (n : ℕ) := 1 + ∑ r ∈ ma N c n, wt L r

def tr (L V : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, (moebius d : ℝ) * f d * (Real.log (V/(d:ℝ))/L)

def pr (n : ℕ) : ℝ := if n.Prime then 1 else 0

abbrev rough (N n : ℕ) := ∀ r ∈ n.primeFactors, N < r^3

def large (N n : ℕ) : ℝ := if rough N n then 1 else 0

def bi (N : ℕ) (c : ℝ) (n : ℕ) : ℝ :=
  if (∑ r ∈ n.primeFactors, n.factorization r) = 2 ∧ rough N n ∧ (ma N c n).Nonempty then 1 else 0

abbrev bad (N n : ℕ) :=
  (∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ n = p^k) ∨
  (∃ r p k : ℕ, N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) ∧ p.Prime ∧ 2 ≤ k ∧ n = r*p^k) ∨
  (∃ r : ℕ, N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) ∧ r^2 ∣ n)

lemma ma_iff {N n r : ℕ} {c : ℝ} :
    r ∈ ma N c n ↔ r.Prime ∧ r ∣ n ∧ n ≠ 0 ∧ N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c := by
  simp only [ma, Finset.mem_filter, Nat.mem_primeFactors, and_assoc]

lemma tr_one {n : ℕ} {V : ℝ} (L : ℝ) (hn : 1 < n) (hV : 0 < V) :
    tr L V (fun _ => 1) n = vonMangoldt n / L := by
  have e := Conjectures.Goldbach.SurplusAffineMarkedLog n V ∅ (fun _ => 0) hn hV (by simp)
  unfold tr
  simp only [← mul_div_assoc, ← Finset.sum_div]
  simpa using congrArg (fun x : ℝ => x / L) e

lemma tr_ma {N n : ℕ} {V : ℝ} (c L : ℝ) (hn : 1 < n) (hV : 0 < V)
    (hs : ∀ r ∈ ma N c n, r < n ∧ ¬r^2 ∣ n) :
    tr L V (cost N c L) n =
      vonMangoldt n / L - ∑ r ∈ ma N c n, wt L r * (vonMangoldt (n/r) / L) := by
  have e := Conjectures.Goldbach.SurplusAffineMarkedLog n V (ma N c n) (wt L) hn hV
    (by
      intro r hr
      exact ⟨(ma_iff.mp hr).1,(ma_iff.mp hr).2.1,hs r hr⟩)
  have e' : ∀ d ∈ n.divisors, ma N c d = (ma N c n).filter fun r => r ∣ d := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hd0 := (Nat.pos_of_dvd_of_pos hd' (show 0 < n by omega)).ne'
    ext r
    rw [Finset.mem_filter, ma_iff, ma_iff]
    exact ⟨fun ⟨p,u,_,a,b⟩ => ⟨⟨p,u.trans hd',by omega,a,b⟩,u⟩,
      fun ⟨⟨p,_,_,a,b⟩,u⟩ => ⟨p,u,hd0,a,b⟩⟩
  simp only [tr,cost, ← mul_div_assoc, ← Finset.sum_div, ← sub_div]
  congr 1
  refine Eq.trans (Finset.sum_congr rfl fun d hd => ?_) e
  rw [e' d hd]

lemma tr_drop {r n : ℕ} (L V : ℝ) (f : ℕ → ℝ) (hr : 0 < r) (hn : 0 < n)
    (hd : r^2 ∣ n) : tr L V f n = tr L V f (n/r) := by
  have h1 : r ∣ n := dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hd
  have he := Nat.mul_div_cancel' h1
  have hr' : r ∣ n/r := by
    apply Nat.dvd_of_mul_dvd_mul_left hr
    rwa [he, ← sq]
  have h0 : n/r ≠ 0 := by intro h; rw [h,mul_zero] at he; omega
  have h2 : n ∣ (n/r)^2 := by
    calc
      n = r * (n/r) := he.symm
      _ ∣ (n/r) * (n/r) := mul_dvd_mul hr' (dvd_refl (n/r))
      _ = _ := (sq (n/r)).symm
  unfold tr
  symm
  apply Finset.sum_subset
  · intro d h
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h).trans (show n/r ∣ n from ⟨r, he.symm.trans (Nat.mul_comm _ _)⟩),hn.ne'⟩
  intro d h h'
  have hd' : ¬ Squarefree d := by
    intro hs
    apply h'
    exact Nat.mem_divisors.mpr ⟨(hs.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
      ((Nat.dvd_of_mem_divisors h).trans h2),h0⟩
  simp [moebius_eq_zero_of_not_squarefree hd']

lemma vm_bound {N n : ℕ} (hN : 1 < N) (hn : 0 < n) (h : n ≤ N) :
    |vonMangoldt n / Real.log N| ≤ 1 := by
  have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  rw [abs_of_nonneg (div_nonneg vonMangoldt_nonneg hp.le), div_le_iff₀ hp, one_mul]
  exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast h))

lemma wt_bound {N n r : ℕ} {c : ℝ} (hN : 1 < N) (hc : c ≤ 1/2) (hr : r ∈ ma N c n) :
    |wt (Real.log N) r| ≤ 2 := by
  obtain ⟨p,_,_,_,hu⟩ := ma_iff.mp hr
  have hp : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := Real.log_le_log (by exact_mod_cast p.pos) hu
  rw [Real.log_rpow (by exact_mod_cast (show 0 < N by omega))] at h
  have h' := (div_le_iff₀ hp).2 h
  have he : 0 < 1 - Real.log r / Real.log N := by linarith
  unfold wt
  rw [abs_of_nonneg (by positivity), div_le_iff₀ he]
  linarith

lemma omega_eq (n : ℕ) :
    (∑ r ∈ n.primeFactors, n.factorization r) = cardFactors n := by
  rw [cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

end
end ZPair


namespace ZPair
open ArithmeticFunction
open scoped Classical

private theorem ma_card_aux (N n : ℕ) (hn : 0 < n) (hle : n ≤ N) (s : Finset ℕ)
    (h : ∀ p ∈ s, p ∈ n.primeFactors ∧ N < p^3) : s.card ≤ 2 := by
  by_contra! hgt
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := Finset.two_lt_card.mp hgt
  obtain ⟨up,vp⟩ := h p hp
  obtain ⟨uq,vq⟩ := h q hq
  obtain ⟨ur,vr⟩ := h r hr
  have sub : ({p,q,r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> assumption
  have hd : (∏ x ∈ ({p,q,r} : Finset ℕ), x) ∣ n :=
    (Finset.prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd n)
  have d : p*q*r ∣ n := by simpa [hpq,hpr,hqr,mul_assoc] using hd
  have bound := Nat.pow_le_pow_left ((Nat.le_of_dvd hn d).trans hle) 3
  have hN : 0 < N := hn.trans_le hle
  have lt : N * N * N < p^3 * q^3 * r^3 := by gcongr
  rw [mul_pow,mul_pow] at bound
  exact (not_lt_of_ge bound) (by simpa [pow_succ] using lt)

lemma ma_card {N n : ℕ} (c : ℝ) (hn : 0 < n) (h : n ≤ N) :
    (ma N c n).card ≤ 2 := by
  refine ma_card_aux N n hn h _ ?_
  intro r hr
  obtain ⟨p,u,_⟩ := Finset.mem_filter.mp hr
  exact ⟨p,u⟩

lemma tr_bound_aux {N n : ℕ} {c V : ℝ} (hN : 1 < N)
    (hc : c ≤ 1/2) (hn : 1 < n) (hle : n ≤ N) (hV : 0 < V)
    (hs : ∀ r ∈ ma N c n, r < n ∧ ¬r^2 ∣ n) :
    |tr (Real.log N) V (cost N c (Real.log N)) n| ≤ 5 := by
  rw [tr_ma c _ hn hV hs]
  have h0 : 0 < n := by omega
  have hm (r : ℕ) (hr : r ∈ ma N c n) :
      |wt (Real.log N) r * (vonMangoldt (n/r) / Real.log N)| ≤ 2 := by
    obtain ⟨p,u,_⟩ := ma_iff.mp hr
    have ht : 0 < n/r := Nat.div_pos (Nat.le_of_dvd h0 u) p.pos
    rw [abs_mul]
    exact (mul_le_mul (wt_bound hN hc hr) (vm_bound hN ht ((Nat.div_le_self n r).trans hle))
      (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [sub_eq_add_neg]
  apply (abs_add_le _ _).trans
  rw [abs_neg]
  have hsum := (Finset.abs_sum_le_sum_abs
      (fun r => wt (Real.log N) r * (vonMangoldt (n/r) / Real.log N)) (ma N c n)).trans
    (Finset.sum_le_sum hm)
  rw [Finset.sum_const,nsmul_eq_mul] at hsum
  have hcard : ((ma N c n).card : ℝ) ≤ 2 := by exact_mod_cast ma_card c h0 hle
  linarith [vm_bound hN h0 hle]

lemma tr_bound {N n : ℕ} {c V : ℝ} (hN : 1 < N)
    (hc : c ≤ 1/2) (hn : 1 < n) (hle : n ≤ N) (hV : 0 < V)
    (hbig : (N:ℝ)^c < n) (hbig2 : ((N:ℝ)^c)^2 < n) :
    |tr (Real.log N) V (cost N c (Real.log N)) n| ≤ 5 := by
  by_cases hs : ∀ r ∈ ma N c n, ¬r^2 ∣ n
  · refine tr_bound_aux hN hc hn hle hV ?_
    intro r hr
    exact ⟨by exact_mod_cast ((ma_iff.mp hr).2.2.2.2.trans_lt hbig),hs r hr⟩
  push Not at hs
  obtain ⟨r,hr,hd⟩ := hs
  obtain ⟨p,u,_,hp,hr'⟩ := ma_iff.mp hr
  have he := Nat.mul_div_cancel' u
  have h0 : 0 < n/r := Nat.div_pos (Nat.le_of_dvd (by omega) u) p.pos
  have hrn : r ∣ n/r := by
    apply Nat.dvd_of_mul_dvd_mul_left p.pos
    rwa [he, ← sq]
  have h1 : 1 < n/r := p.one_lt.trans_le (Nat.le_of_dvd h0 hrn)
  rw [tr_drop _ _ _ p.pos (by omega) hd]
  refine tr_bound_aux hN hc h1 ((Nat.div_le_self n r).trans hle) hV ?_
  intro s hs
  obtain ⟨_,_,_,hq,hs'⟩ := ma_iff.mp hs
  constructor
  · have hsr : r*s < n := by
      have cl : (r:ℝ)*s ≤ ((N:ℝ)^c)^2 := by rw [sq]; gcongr
      exact_mod_cast (cl.trans_lt hbig2)
    exact Nat.lt_of_mul_lt_mul_left (hsr.trans_eq he.symm)
  intro hd'
  have dv : r * s^2 ∣ n := he ▸ (show r * s^2 ∣ r * (n/r) from mul_dvd_mul (dvd_refl _) hd')
  have le := (Nat.le_of_dvd (show 0 < n by omega) dv).trans hle
  rcases le_total r s with hrs|hsr
  · apply (not_lt_of_ge le)
    exact hp.trans_le (by rw [show r^3 = r*r^2 by ring]; gcongr)
  · apply (not_lt_of_ge le)
    exact hq.trans_le (by rw [show s^3 = s*s^2 by ring]; gcongr)

end ZPair


namespace ZPair
open ArithmeticFunction
open scoped Classical
noncomputable section

structure Mid (N : ℕ) (c ρ : ℝ) (n : ℕ) : Prop where
  hN : 1 < N
  hc : c ≤ 1/2
  hρ : 0 ≤ ρ
  hn : 1 < n
  hle : n ≤ N
  hbig : (N:ℝ)^c < n
  hbig2 : ((N:ℝ)^c)^2 < n
  hbig3 : (N:ℝ)^((1:ℝ)/3) < n
  hlog : 1 - ρ ≤ Real.log n / Real.log N

variable {N n r : ℕ} {c V ρ : ℝ}

lemma Mid.h0 (m : Mid N c ρ n) : 0 < n := Nat.zero_lt_one.trans m.hn

lemma Mid.hp (m : Mid N c ρ n) : 0 < Real.log N :=
  Real.log_pos (by exact_mod_cast m.hN)

lemma Mid.aux (m : Mid N c ρ n) (hr : r ∈ ma N c n) :
    r < n ∧ (r:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
  have h := (ma_iff.mp hr).2.2.2.2
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast m.hN.le
  exact ⟨by exact_mod_cast (h.trans_lt m.hbig),h.trans (Real.rpow_le_rpow_of_exponent_le h1 m.hc)⟩

lemma Mid.nosq (m : Mid N c ρ n) (hg : ¬bad N n) (r : ℕ) (hr : r ∈ ma N c n) :
    r < n ∧ ¬r^2 ∣ n :=
  ⟨(m.aux hr).1,fun h => hg (Or.inr (Or.inr ⟨r,(ma_iff.mp hr).2.2.2.1,(m.aux hr).2,h⟩))⟩

lemma Mid.log_err (m : Mid N c ρ n) : |Real.log n / Real.log N - 1| ≤ ρ := by
  have he : Real.log n / Real.log N ≤ 1 := by
    rw [div_le_iff₀ m.hp, one_mul]
    exact Real.log_le_log (by exact_mod_cast m.h0) (by exact_mod_cast m.hle)
  rw [abs_le]
  constructor <;> linarith [m.hlog,m.hρ]

lemma Mid.pr_rough (m : Mid N c ρ n) (hp : n.Prime) : rough N n := by
  intro p hp'
  have hid : p = n := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp') hp).1
    (Nat.dvd_of_mem_primeFactors hp')
  subst p
  by_contra! h
  have h' : (n:ℝ)^3 ≤ N := by exact_mod_cast h
  have hw := Real.rpow_le_rpow (by positivity) h' (show 0 ≤ ((3:ℕ):ℝ)⁻¹ by positivity)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by decide : (3:ℕ) ≠ 0)] at hw
  exact (not_le.mpr m.hbig3) (by simpa only [Nat.cast_ofNat,one_div] using hw)

lemma Mid.pr_not_ma (m : Mid N c ρ n) (hp : n.Prime) (hr : r ∈ ma N c n) : False := by
  obtain ⟨p,u,_⟩ := ma_iff.mp hr
  exact (m.aux hr).1.ne ((Nat.prime_dvd_prime_iff_eq p hp).1 u)

lemma Mid.vm_zero (_m : Mid N c ρ n) (hg : ¬bad N n) (hp : ¬n.Prime) :
    vonMangoldt n = 0 := by
  apply vonMangoldt_eq_zero_iff.mpr
  intro hv
  obtain ⟨p,k,p',k',e⟩ := (isPrimePow_nat_iff _).1 hv
  by_cases h : k = 1
  · rw [h,pow_one] at e
    exact hp (e ▸ p')
  exact hg (Or.inl ⟨p,k,p',by omega,e.symm⟩)

lemma Mid.vm_div_zero (m : Mid N c ρ n) (hg : ¬bad N n) (hr : r ∈ ma N c n)
    (hp : ¬(n/r).Prime) : vonMangoldt (n/r) = 0 := by
  apply vonMangoldt_eq_zero_iff.mpr
  intro hv
  obtain ⟨p,k,p',k',e⟩ := (isPrimePow_nat_iff _).1 hv
  by_cases h : k = 1
  · rw [h,pow_one] at e
    exact hp (e ▸ p')
  obtain ⟨_,u,_,he,_⟩ := ma_iff.mp hr
  apply hg
  refine Or.inr (Or.inl ⟨r,p,k,he,(m.aux hr).2,p',by omega,?_⟩)
  rw [e, Nat.mul_div_cancel' u]

lemma Mid.omega (m : Mid N c ρ n) (hr : r ∈ ma N c n) :
    (∑ p ∈ n.primeFactors, n.factorization p) = 2 ↔ (n/r).Prime := by
  obtain ⟨p,u,_⟩ := ma_iff.mp hr
  have h0 := Nat.div_pos (Nat.le_of_dvd m.h0 u) p.pos
  have h := cardFactors_mul p.ne_zero h0.ne'
  rw [Nat.mul_div_cancel' u,cardFactors_apply_prime p] at h
  rw [omega_eq,h,← cardFactors_eq_one_iff_prime]
  omega

lemma Mid.semiprime (m : Mid N c ρ n) (hr : r ∈ ma N c n) (hq : (n/r).Prime) :
    rough N n ∧ ma N c n = {r} := by
  obtain ⟨p,u,_,he,hr'⟩ := ma_iff.mp hr
  have heq := Nat.mul_div_cancel' u
  have big : (N:ℝ)^c < ((n/r:ℕ):ℝ) := by
    by_contra! h
    have hm : (r:ℝ)*((n/r:ℕ):ℝ) ≤ ((N:ℝ)^c)^2 := by rw [sq]; gcongr
    have hn : (r:ℝ)*((n/r:ℕ):ℝ) = n := by exact_mod_cast heq
    exact (not_le.mpr m.hbig2) (hn.ge.trans hm)
  have hlt : r < n/r := by exact_mod_cast hr'.trans_lt big
  have hd (s : ℕ) (hs : s ∈ n.primeFactors) : s = r ∨ s = n/r := by
    have hs' := Nat.prime_of_mem_primeFactors hs
    have dvd : s ∣ r * (n/r) := by rw [heq]; exact Nat.dvd_of_mem_primeFactors hs
    exact (hs'.dvd_mul.mp dvd).imp (Nat.prime_dvd_prime_iff_eq hs' p).mp
      (Nat.prime_dvd_prime_iff_eq hs' hq).mp
  constructor
  · intro s hs
    rcases hd s hs with e|e
    · exact e.symm ▸ he
    rw [e]
    exact he.trans_le (Nat.pow_le_pow_left hlt.le 3)
  · ext s
    rw [Finset.mem_singleton]
    constructor
    · intro hs
      rcases hd s (Finset.mem_filter.mp hs).1 with e|e
      · exact e
      subst s
      exact False.elim ((not_le.mpr big) (ma_iff.mp hs).2.2.2.2)
    rintro rfl
    exact hr

lemma Mid.wt_err (m : Mid N c ρ n) (hr : r ∈ ma N c n) :
    |wt (Real.log N) r * (Real.log (n/r:ℕ) / Real.log N) - 1| ≤ 2 * ρ := by
  obtain ⟨p,u,_,_,hu⟩ := ma_iff.mp hr
  have h0 := Nat.div_pos (Nat.le_of_dvd m.h0 u) p.pos
  have hN : 0 < N := Nat.zero_lt_one.trans m.hN
  have h := Real.log_le_log (by exact_mod_cast p.pos) hu
  rw [Real.log_rpow (by exact_mod_cast hN)] at h
  have h' := (div_le_iff₀ m.hp).2 h
  have he : 0 < 1 - Real.log r / Real.log N := by linarith [m.hc]
  have hw : wt (Real.log N) r * (1 - Real.log r / Real.log N) = 1 :=
    div_mul_cancel₀ _ he.ne'
  have hmul : (r:ℝ) * ((n/r:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' u
  have hlog : Real.log r + Real.log (n/r:ℕ) = Real.log n := by
    rw [← Real.log_mul (by exact_mod_cast p.ne_zero) (by exact_mod_cast h0.ne'),hmul]
  rw [show wt (Real.log N) r * (Real.log (n/r:ℕ) / Real.log N) - 1 =
      wt (Real.log N) r * (Real.log n / Real.log N - 1) by
      rw [← hlog,add_div]
      linear_combination hw]
  rw [abs_mul]
  exact mul_le_mul (wt_bound m.hN m.hc hr) m.log_err (abs_nonneg _) (by norm_num)

end
end ZPair

namespace ZPair
open ArithmeticFunction
open scoped Classical
noncomputable section
variable {N n x y : ℕ} {c V ρ : ℝ}

lemma Mid.reg_one (m : Mid N c ρ n) (hg : ¬bad N n) (hV : 0 < V) :
    |tr (Real.log N) V (fun _ => 1) n| ≤ pr n ∧
    |tr (Real.log N) V (fun _ => 1) n - pr n| ≤ ρ * pr n := by
  rw [tr_one _ m.hn hV]
  unfold pr
  by_cases hp : n.Prime
  · rw [ite_eq_left hp, mul_one]
    refine ⟨vm_bound m.hN m.h0 m.hle,?_⟩
    rw [vonMangoldt_apply_prime hp]
    exact m.log_err
  simp [hp,m.vm_zero hg hp]

lemma Mid.reg_cost (m : Mid N c ρ n) (hg : ¬bad N n) (hV : 0 < V) :
    |pr n - bi N c n| ≤ large N n ∧
    |tr (Real.log N) V (cost N c (Real.log N)) n - (pr n - bi N c n)| ≤
      2 * ρ * large N n := by
  rw [tr_ma c _ m.hn hV (m.nosq hg)]
  by_cases hp : n.Prime
  · have hh : ma N c n = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ hr => m.pr_not_ma hp hr
    have h0 : |Real.log n / Real.log N - 1| ≤ 2 * ρ := by linarith [m.log_err,m.hρ]
    rw [large,ite_eq_left (m.pr_rough hp)]
    simpa [pr,bi,hp,hh,vonMangoldt_apply_prime hp] using h0
  rw [m.vm_zero hg hp,zero_div,show pr n = 0 by simp [pr,hp]]
  by_cases hs : ∃ r ∈ ma N c n, (n/r).Prime
  · obtain ⟨r,hr,hq⟩ := hs
    obtain ⟨hrough,hsing⟩ := m.semiprime hr hq
    have hb : bi N c n = 1 := ite_eq_left ⟨(m.omega hr).mpr hq,hrough,⟨r,hr⟩⟩
    rw [hb,large,ite_eq_left hrough,hsing,Finset.sum_singleton,vonMangoldt_apply_prime hq,
      zero_sub,zero_sub,abs_neg,abs_one,mul_one,neg_sub_neg,abs_sub_comm]
    exact ⟨le_rfl,m.wt_err hr⟩
  have hb : bi N c n = 0 := by
    apply ite_eq_right
    rintro ⟨he,_,r,hr⟩
    exact hs ⟨r,hr,(m.omega hr).mp he⟩
  have hs' : (∑ r ∈ ma N c n, wt (Real.log N) r * (vonMangoldt (n/r) / Real.log N)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    rw [m.vm_div_zero hg hr (fun h => hs ⟨r,hr,h⟩)]
    simp
  have h0 : 0 ≤ large N n := by unfold large; split <;> norm_num
  simp only [hb,hs',sub_zero,abs_zero]
  exact ⟨h0,mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) m.hρ) h0⟩

lemma pair_triangle {u v a b : ℝ} :
    |u*v - a*b| ≤ |u| * |v-b| + |u-a| * |b| := by
  rw [show u*v - a*b = u*(v-b) + (u-a)*b by ring]
  exact (abs_add_le _ _).trans (by rw [abs_mul,abs_mul])

lemma Mid.reg_pair (mx : Mid N c ρ x) (my : Mid N c ρ y) (hV : 0 < V)
    (hx : ¬bad N x) (hy : ¬bad N y) :
    |tr (Real.log N) V (fun _ => 1) x * tr (Real.log N) V (cost N c (Real.log N)) y -
      pr x * (pr y - bi N c y)| ≤ 3 * ρ * (pr x * large N y) := by
  obtain ⟨h1,h2⟩ := mx.reg_one hx hV
  obtain ⟨h3,h4⟩ := my.reg_cost hy hV
  apply pair_triangle.trans
  refine (add_le_add (mul_le_mul h1 h4 (abs_nonneg _) ((abs_nonneg _).trans h1))
    (mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2))).trans ?_
  exact le_of_eq (by ring)

lemma Mid.pair_bound (mx : Mid N c ρ x) (my : Mid N c ρ y) (hV : 0 < V) :
    |tr (Real.log N) V (fun _ => 1) x * tr (Real.log N) V (cost N c (Real.log N)) y -
      pr x * (pr y - bi N c y)| ≤ 7 := by
  have h1 : |tr (Real.log N) V (fun _ => 1) x| ≤ 1 := by
    rw [tr_one _ mx.hn hV]
    exact vm_bound mx.hN mx.h0 mx.hle
  have h2 := tr_bound my.hN my.hc my.hn my.hle hV my.hbig my.hbig2
  have h3 : |pr x| ≤ 1 := by unfold pr; split <;> norm_num
  have h4 : |pr y - bi N c y| ≤ 1 := by
    unfold pr bi
    split <;> split <;> norm_num
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num))
    (mul_le_mul h3 h4 (abs_nonneg _) (by norm_num))).trans (by norm_num)

lemma main_nonneg (N x y : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ) : 0 ≤ 3 * ρ * (pr x * large N y) := by
  unfold pr large
  split <;> split <;> positivity

end
end ZPair

namespace ZPair
open scoped Classical
noncomputable section

def exset (N : ℕ) := (Finset.Icc (2:ℕ) N).filter (bad N)

lemma tot_err {N : ℕ} {X : Finset ℕ} {V c ρ : ℝ}
    (hV : 0 < V) (hρ : 0 ≤ ρ)
    (hX : ∀ x ∈ X, Mid N c ρ x ∧ Mid N c ρ (N-x)) :
    |(∑ x ∈ X, tr (Real.log N) V (fun _ => 1) x * tr (Real.log N) V (cost N c (Real.log N)) (N-x)) -
     (∑ x ∈ X, pr x * (pr (N-x) - bi N c (N-x)))| ≤
      3 * ρ * (∑ x ∈ X, pr x * large N (N-x)) + 14 * ((exset N).card:ℝ) := by
  let pred := fun x => bad N x ∨ bad N (N-x)
  have hsub : X.filter pred ⊆ exset N ∪ (exset N).image (N - ·) := by
    intro x hx
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
    obtain ⟨mx,my⟩ := hX x h
    apply Finset.mem_union.mpr
    rcases h' with h1|h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨mx.hn,mx.hle⟩,h1⟩)
    exact Or.inr (Finset.mem_image.mpr ⟨N-x,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨my.hn,my.hle⟩,h2⟩, Nat.sub_sub_self mx.hle⟩)
  have hc : (X.filter pred).card ≤ (exset N).card + (exset N).card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_image_le _))
  have hsum : (∑ x ∈ X, if pred x then (7:ℝ) else 0) ≤ 14 * ((exset N).card:ℝ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hc' : ((X.filter pred).card:ℝ) ≤ ((exset N).card:ℝ) + (exset N).card := by exact_mod_cast hc
    linarith!
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (add_le_add (le_refl _) hsum)
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro x hx
  obtain ⟨mx,my⟩ := hX x hx
  by_cases hp : pred x
  · rw [ite_eq_left hp]
    exact (mx.pair_bound my hV).trans (le_add_of_nonneg_left (main_nonneg N _ _ ρ hρ))
  rw [ite_eq_right hp, add_zero]
  exact mx.reg_pair my hV (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h))

lemma norm_err {a b mass M K η ρ err : ℝ}
    (hm : 0 < M) (hρ : 0 ≤ ρ)
    (h : |a-b| ≤ 3 * ρ * mass + err)
    (h1 : mass / M ≤ K) (h2 : 3 * ρ * K ≤ η/2) (h3 : err ≤ η/2 * M) :
    |a/M - b/M| ≤ η := by
  rw [← sub_div,abs_div,abs_of_pos hm,div_le_iff₀ hm]
  refine h.trans ?_
  have h4 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hm).mp h1) (show 0 ≤ 3*ρ by positivity)
  have h5 := mul_le_mul_of_nonneg_right h2 hm.le
  linarith!

end
end ZPair

namespace ZPair
open ArithmeticFunction
open scoped Classical
noncomputable section
variable {N n x y : ℕ} {c V ρ : ℝ}

def sh (L V : ℝ) (f : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, (moebius d : ℝ) * f d * max (Real.log (V/(d:ℝ))/L) 0

def cen (N : ℕ) (lo : ℝ) := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) =>
  x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)

lemma cen_sub {lo : ℝ} (hx : x ∈ cen N lo) : N-x ∈ cen N lo := by
  obtain ⟨h,hc,hlo,hlo'⟩ := Finset.mem_filter.mp hx
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp h
  have hle : x ≤ N := by omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
    (Nat.coprime_self_sub_left hle).mpr hc,hlo',by rw [Nat.sub_sub_self hle]; exact hlo⟩

lemma cen_rev (N : ℕ) (lo : ℝ) (f g : ℕ → ℝ) :
    (∑ x ∈ cen N lo, f x * g (N-x)) = ∑ x ∈ cen N lo, g x * f (N-x) := by
  have hh : ∀ x ∈ cen N lo, N-(N-x)=x := by
    intro x hx
    exact Nat.sub_sub_self ((Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2.trans (Nat.sub_le _ _))
  refine Finset.sum_bij (fun x _ => N-x) (fun _ hx => cen_sub hx) ?_ ?_ ?_
  · intro x hx y hy h
    exact (hh x hx).symm.trans ((congrArg (N-·) h).trans (hh y hy))
  · intro x hx
    exact ⟨N-x,cen_sub hx,hh x hx⟩
  intro x hx
  rw [hh x hx,mul_comm]

lemma Mid.reg_bi (m : Mid N c ρ n) (hg : ¬bad N n) (hV : 0 < V) :
    |pr n - bi N c n| ≤ (pr n + bi N c n) ∧
    |tr (Real.log N) V (cost N c (Real.log N)) n - (pr n - bi N c n)| ≤
      2 * ρ * (pr n + bi N c n) := by
  rw [tr_ma c _ m.hn hV (m.nosq hg)]
  by_cases hp : n.Prime
  · have hh : ma N c n = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ hr => m.pr_not_ma hp hr
    have h0 : |Real.log n / Real.log N - 1| ≤ 2 * ρ := by linarith [m.log_err,m.hρ]
    simpa [pr,bi,hp,hh,vonMangoldt_apply_prime hp] using h0
  rw [m.vm_zero hg hp,zero_div,show pr n = 0 by simp [pr,hp]]
  by_cases hs : ∃ r ∈ ma N c n, (n/r).Prime
  · obtain ⟨r,hr,hq⟩ := hs
    obtain ⟨hrough,hsing⟩ := m.semiprime hr hq
    have hb : bi N c n = 1 := ite_eq_left ⟨(m.omega hr).mpr hq,hrough,⟨r,hr⟩⟩
    rw [hb,zero_add,hsing,Finset.sum_singleton,vonMangoldt_apply_prime hq,
      zero_sub,zero_sub,abs_neg,abs_one,mul_one,neg_sub_neg,abs_sub_comm]
    exact ⟨le_rfl,m.wt_err hr⟩
  have hb : bi N c n = 0 := by
    apply ite_eq_right
    rintro ⟨he,_,r,hr⟩
    exact hs ⟨r,hr,(m.omega hr).mp he⟩
  have hs' : (∑ r ∈ ma N c n, wt (Real.log N) r * (vonMangoldt (n/r) / Real.log N)) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    rw [m.vm_div_zero hg hr (fun h => hs ⟨r,hr,h⟩)]
    simp
  simp [hb,hs']

lemma sh_bound {D : ℝ} {f : ℕ → ℝ} (hN : 1 < N) (hn : 0 < n) (hn' : n ≤ N)
    (hD : 0 < D) (hd : (n.divisors.card:ℝ) ≤ D * (n:ℝ)^((1:ℝ)/12))
    (hV : 0 < V) (hv : V ≤ N) (hf : ∀ d ∈ n.divisors, |f d| ≤ 5) :
    |sh (Real.log N) V f n| ≤ 5 * D * (N:ℝ)^((1:ℝ)/12) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  unfold sh
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ n.divisors, (5:ℝ) := by
      refine Finset.sum_le_sum fun d hd' => ?_
      have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
      have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd') hn
      have h1 : (1:ℝ) ≤ d := by exact_mod_cast hp
      have ht : |max (Real.log (V/d) / Real.log N) 0| ≤ 1 := by
        rw [abs_of_nonneg (le_max_right _ _)]
        refine max_le ?_ zero_le_one
        rw [div_le_iff₀ hl,one_mul]
        exact Real.log_le_log (by positivity) ((div_le_self hV.le h1).trans hv)
      rw [abs_mul,abs_mul]
      exact (mul_le_mul (mul_le_mul hm (hf d hd') (abs_nonneg _) zero_le_one)
        ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
    _ = 5 * n.divisors.card := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ 5 * (D * (N:ℝ)^((1:ℝ)/12)) := by
      have hh : (n:ℝ) ≤ N := by exact_mod_cast hn'
      exact mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hh (by norm_num)) hD.le)) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

lemma Mid.tr_cost_err (m : Mid N c ρ n) (hV : 0 < V) :
    |tr (Real.log N) V (cost N c (Real.log N)) n - (pr n - bi N c n)| ≤ 7 := by
  have h4 : |pr n - bi N c n| ≤ 1 := by
    unfold pr bi
    split <;> split <;> norm_num
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (tr_bound m.hN m.hc m.hn m.hle hV m.hbig m.hbig2) h4).trans (by norm_num)

end
end ZPair

namespace ZPair
open scoped Classical
noncomputable section

lemma error_sum {N : ℕ} {X : Finset ℕ} {D ρ : ℝ} (hD : 0 < D) (hρ : 0 ≤ ρ)
    (f g a r : ℕ → ℝ) (hX : ∀ x ∈ X, 1 < x ∧ x ≤ N)
    (hr : ∀ x ∈ X, 0 ≤ r x)
    (hreg : ∀ x ∈ X, ¬bad N x → |(f x - g x) * a (N-x)| ≤ 3 * ρ * r x)
    (hbad : ∀ x ∈ X, |f x - g x| ≤ 7)
    (ha : ∀ x ∈ X, |a (N-x)| ≤ 5 * D * (N:ℝ)^((1:ℝ)/12)) :
    |(∑ x ∈ X, f x * a (N-x)) - (∑ x ∈ X, g x * a (N-x))| ≤
      3 * ρ * (∑ x ∈ X, r x) + 35 * D * (N:ℝ)^((1:ℝ)/12) * ((exset N).card:ℝ) := by
  let B := 35 * D * (N:ℝ)^((1:ℝ)/12)
  have hsub : X.filter (bad N) ⊆ exset N := by
    intro x hx
    obtain ⟨h,h'⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hX x h),h'⟩
  have hsum : (∑ x ∈ X, if bad N x then B else 0) ≤ B * ((exset N).card:ℝ) := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub)
      (by unfold B; positivity)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (add_le_add (le_refl _) hsum)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← sub_mul]
  by_cases hp : bad N x
  · rw [ite_eq_left hp,abs_mul]
    have hb := mul_le_mul (hbad x hx) (ha x hx) (abs_nonneg _) (show (0:ℝ) ≤ 7 by norm_num)
    refine hb.trans (le_trans ?_ (le_add_of_nonneg_left
      (mul_nonneg (mul_nonneg (by norm_num) hρ) (hr x hx))))
    exact le_of_eq (by unfold B; ring)
  rw [ite_eq_right hp,add_zero]
  exact hreg x hx hp

lemma cost_sum {N : ℕ} {X : Finset ℕ} {V c ρ D : ℝ}
    (hV : 0 < V) (hv : V ≤ N) (hρ : 0 ≤ ρ) (hD : 0 < D)
    (hdiv : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D * (n:ℝ)^((1:ℝ)/12))
    (hX : ∀ x ∈ X, Mid N c ρ x ∧ Mid N c ρ (N-x)) :
    let L := Real.log (N:ℝ)
    let U := fun _ : ℕ => (1:ℝ)
    |(∑ x ∈ X, tr L V (cost N c L) x * sh L V U (N-x)) -
     (∑ x ∈ X, (pr x - bi N c x) * sh L V U (N-x))| ≤
      3 * ρ * (∑ x ∈ X, (pr x + bi N c x) * |sh L V U (N-x)|) +
        35 * D * (N:ℝ)^((1:ℝ)/12) * ((exset N).card:ℝ) := by
  intro L U
  have hp (x : ℕ) : 0 ≤ pr x + bi N c x := by
    unfold pr bi
    split <;> split <;> norm_num
  refine error_sum hD hρ (tr L V (cost N c L)) (fun x => pr x - bi N c x) (sh L V U)
    (fun x => (pr x + bi N c x) * |sh L V U (N-x)|)
    (fun x hx => ⟨(hX x hx).1.hn,(hX x hx).1.hle⟩)
    (fun x _ => mul_nonneg (hp x) (abs_nonneg _)) ?_
    (fun x hx => (hX x hx).1.tr_cost_err hV) ?_
  · intro x hx hgood
    rw [abs_mul]
    have h := ((hX x hx).1.reg_bi hgood hV).2
    have h' : 2 * ρ * (pr x + bi N c x) ≤ 3 * ρ * (pr x + bi N c x) :=
      mul_le_mul_of_nonneg_right (by linarith) (hp x)
    rw [← mul_assoc (3*ρ)]
    exact mul_le_mul_of_nonneg_right (h.trans h') (abs_nonneg _)
  intro x hx
  have m := (hX x hx).2
  exact sh_bound m.hN m.h0 m.hle hD (hdiv _ m.h0) hV hv (by intro d hd; norm_num [U])

lemma exsmall {N : ℕ} {L M η D : ℝ}
    (hN : 0 < (N:ℝ)) (hD : 0 < D) (hη : 0 < η)
    (hM : (N:ℝ) / L^2 ≤ M)
    (hexc : ((exset N).card:ℝ) ≤ 10 * (N:ℝ)^((5:ℝ)/6) * L)
    (herr : 350 * D * (N:ℝ)^((11:ℝ)/12) * L ≤ η/2 * ((N:ℝ)/L^2)) :
    35 * D * (N:ℝ)^((1:ℝ)/12) * ((exset N).card:ℝ) ≤ η / 2 * M := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM (show 0 ≤ η/2 by positivity))
  refine le_trans ?_ herr
  refine (mul_le_mul_of_nonneg_left hexc (by positivity : 0 ≤ 35 * D * (N:ℝ)^((1:ℝ)/12))).trans ?_
  rw [show (11:ℝ)/12 = 1/12+5/6 by norm_num,Real.rpow_add hN]
  exact le_of_eq (by ring)

end
end ZPair

open Filter

set_option maxRecDepth 4096 in
theorem ZPair.threshold8 (δ η K C : ℝ) (hd : 0 < δ) (hd' : δ < 1/20) (hη : 0 < η) (hK : 0 < K) (hC : 0 < C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L := Real.log (N:ℝ)
    let c : ℝ := 1/2-δ
    let lo := (N:ℝ)/L^300
    let ρ := 300 * Real.log L / L
    4 ≤ N ∧ 0 ≤ ρ ∧ ((N:ℝ)^c)^2 < lo ∧ (N:ℝ) ^ ((1:ℝ)/3) < lo ∧
    (N:ℝ)^c < lo ∧ Real.log lo / L = 1 - ρ ∧ 3 * ρ * K ≤ η/2 ∧
    350 * C * (N:ℝ)^((11:ℝ)/12) * L ≤ η/2 * ((N:ℝ)/L^2) := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := Real.tendsto_log_atTop.comp hnat
  have hp := ((isLittleO_log_rpow_rpow_atTop (300:ℝ) hd).comp_tendsto hnat).bound
    (show (0:ℝ) < 1 by norm_num)
  have h3 := ((isLittleO_log_rpow_rpow_atTop (3:ℝ) (show (0:ℝ) < 1/12 by norm_num)).comp_tendsto
    hnat).bound (show 0 < η/(700*C) by positivity)
  have hs := (Real.isLittleO_log_id_atTop.comp_tendsto hlog).bound
    (show 0 < η / (1800 * K) by positivity)
  refine eventually_atTop.1 ?_
  filter_upwards [hp,h3,hs,hlog.eventually (eventually_ge_atTop 1),eventually_ge_atTop 4]
    with n hp' h3' hs' hL1 hn
  intro L c lo ρ
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  change 1 ≤ L at hL1
  have hL0 : 0 < L := by linarith
  have hlogL := Real.log_nonneg hL1
  have hp'' : L^300 ≤ (n:ℝ)^δ := by
    change ‖L ^ (300:ℝ)‖ ≤ 1 * ‖(n:ℝ)^δ‖ at hp'
    rw [show (300:ℝ) = ((300:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hL0.le 300), one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le δ)] at hp'
    exact hp'
  have h3'' : L^3 ≤ η/(700*C) * (n:ℝ)^((1:ℝ)/12) := by
    change ‖L ^ (3:ℝ)‖ ≤ η/(700*C) * ‖(n:ℝ)^((1:ℝ)/12)‖ at h3'
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hL0.le 3),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0.le ((1:ℝ)/12))] at h3'
    exact h3'
  have hs'' : Real.log L ≤ η / (1800 * K) * L := by
    change ‖Real.log L‖ ≤ η/(1800*K) * ‖L‖ at hs'
    rw [Real.norm_of_nonneg hlogL,Real.norm_of_nonneg hL0.le] at hs'
    exact hs'
  have aux (b : ℝ) (hb : b + δ < 1) : (n:ℝ)^b < lo := by
    apply (lt_div_iff₀ (pow_pos hL0 300)).mpr
    calc
      _ ≤ (n:ℝ)^b * (n:ℝ)^δ := by gcongr
      _ = (n:ℝ)^(b+δ) := (Real.rpow_add hn0 _ _).symm
      _ < (n:ℝ)^((1:ℝ)) := Real.rpow_lt_rpow_of_exponent_lt hn1 hb
      _ = _ := Real.rpow_one _
  refine ⟨hn,by unfold ρ; positivity,?_,aux _ (by linarith),aux _ (by unfold c; linarith),?_,?_,?_⟩
  · rw [← Real.rpow_mul_natCast hn0.le]
    apply aux
    norm_num
    unfold c
    linarith
  · unfold lo ρ
    rw [Real.log_div hn0.ne' (pow_ne_zero _ hL0.ne'), Real.log_pow]
    change (L - _)/L = _
    field_simp
    ring
  · unfold ρ
    field_simp at hs'' ⊢
    linarith
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < L^2)]
    calc
      _ = 350 * C * (n:ℝ)^((11:ℝ)/12) * L^3 := by ring
      _ ≤ 350 * C * (n:ℝ)^((11:ℝ)/12) * (η/(700*C) * (n:ℝ)^((1:ℝ)/12)) := by gcongr
      _ = η/2 * ((n:ℝ)^((11:ℝ)/12) * (n:ℝ)^((1:ℝ)/12)) := by field_simp; ring
      _ = _ := by rw [← Real.rpow_add hn0]; norm_num
end

section
namespace ZRR
open Finset Filter

noncomputable def invsum (D : Finset ℕ) : ℝ := ∑ d ∈ D, (d:ℝ)⁻¹

private lemma invsum_mono {A B : Finset ℕ} (h : A ⊆ B) : invsum A ≤ invsum B :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ => by positivity

private lemma invsum_icc (a : ℕ) : invsum (Icc 1 a) = (harmonic a : ℝ) := by
  simp only [invsum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem interval {D : Finset ℕ} {Z T : ℝ} (hz : 0 < Z) (ht : 1 ≤ T)
    (hd : ∀ d ∈ D, 1 ≤ d ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T) :
    invsum D ≤ 2 + Real.log T := by
  by_cases h : D.Nonempty
  · let a := D.min' h
    obtain ⟨ha,haZ,haT⟩ := hd a (min'_mem D h)
    have ha1 : 1 ≤ (a:ℝ) := by exact_mod_cast ha
    have hsub : D ∪ Icc 1 (a-1) ⊆ Icc 1 ⌊Z⌋₊ := by
      intro d hD
      rcases mem_union.mp hD with hd'|hd'
      · exact mem_Icc.mpr ⟨(hd d hd').1, Nat.le_floor (hd d hd').2.1⟩
      · obtain ⟨h1,h2⟩ := mem_Icc.mp hd'
        exact mem_Icc.mpr ⟨h1,(h2.trans (Nat.sub_le _ _)).trans (Nat.le_floor haZ)⟩
    have hdis : Disjoint D (Icc 1 (a-1)) := by
      refine disjoint_left.mpr fun d hD hd' => ?_
      have ha' : a ≤ d := min'_le D d hD
      have := (mem_Icc.mp hd').2
      omega
    have hi := invsum_mono hsub
    rw [show invsum (D ∪ Icc 1 (a-1)) = invsum D + invsum (Icc 1 (a-1)) by
          exact sum_union hdis, invsum_icc, invsum_icc] at hi
    have hl := log_add_one_le_harmonic (a-1)
    rw [Nat.sub_add_cancel ha] at hl
    have hu := harmonic_floor_le_one_add_log Z (ha1.trans haZ)
    have ht' := Real.log_le_log hz haT
    rw [Real.log_mul (by linarith : (a:ℝ) ≠ 0) (by linarith : T ≠ 0)] at ht'
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [invsum, sum_empty]
    linarith [Real.log_nonneg ht]

private lemma cop_small {w d j : ℕ} (hd : rough w d) (hj : j ∈ Icc 1 w) :
    d.Coprime j := by
  obtain ⟨hj1,hjw⟩ := mem_Icc.mp hj
  refine Nat.coprime_of_dvd fun p hp hpd hpj => ?_
  exact hd p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,(Nat.le_of_dvd hj1 hpj).trans hjw⟩, hp⟩) hpd

private lemma inj_product {w : ℕ} {D : Finset ℕ}
    (hd : ∀ d ∈ D, 1 ≤ d ∧ rough w d) :
    Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(D ×ˢ Icc 1 w) := by
  rintro ⟨a,i⟩ hai ⟨b,j⟩ hbj hab
  obtain ⟨ha,hi⟩ := mem_product.mp hai
  obtain ⟨hb,hj⟩ := mem_product.mp hbj
  change a * i = b * j at hab
  have he : a = b := Nat.dvd_antisymm
    ((cop_small (hd a ha).2 hj).dvd_of_dvd_mul_right (hab ▸ dvd_mul_right a i : a ∣ b*j))
    ((cop_small (hd b hb).2 hi).dvd_of_dvd_mul_right (hab.symm ▸ dvd_mul_right b j : b ∣ a*i))
  subst b
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hd a ha).1 hab)

theorem interval_rough {D : Finset ℕ} {Z T : ℝ} {w : ℕ} (hw : 2 ≤ w)
    (hz : 0 < Z) (ht : 1 ≤ T)
    (hd : ∀ d ∈ D, 1 ≤ d ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T ∧ rough w d) :
    invsum D ≤ (2 + Real.log T + Real.log (w:ℝ)) / Real.log (w:ℝ) := by
  have hw1 : 1 < (w:ℝ) := by exact_mod_cast (show 1 < w by omega)
  have hw0 : 0 < (w:ℝ) := by linarith
  have ht0 : 0 < T := by linarith
  let Q := (D ×ˢ Icc 1 w).image (fun p => p.1 * p.2)
  have hi : invsum Q = invsum D * invsum (Icc 1 w) := by
    unfold invsum Q
    rw [sum_image (inj_product (D := D) (w := w) (fun d h => ⟨(hd d h).1,(hd d h).2.2.2⟩)),
      sum_product, sum_mul]
    simp_rw [Nat.cast_mul,mul_inv,mul_sum]
  have hb : invsum Q ≤ 2 + Real.log (T * w) := by
    apply interval (Z := Z * w) (by positivity) (one_le_mul_of_one_le_of_one_le ht hw1.le)
    intro n hn
    obtain ⟨⟨d,j⟩,hp,rfl⟩ := mem_image.mp hn
    obtain ⟨hd',hj⟩ := mem_product.mp hp
    obtain ⟨hd1,hdZ,hZ,-⟩ := hd d hd'
    obtain ⟨hj1,hjw⟩ := mem_Icc.mp hj
    refine ⟨Nat.mul_pos hd1 hj1,?_,?_⟩
    · change ((d*j:ℕ):ℝ) ≤ Z * w
      rw [Nat.cast_mul]
      exact mul_le_mul hdZ (by exact_mod_cast hjw) (by positivity) hz.le
    · change Z * w ≤ ((d*j:ℕ):ℝ) * (T*w)
      have hdd : (d:ℝ) ≤ ((d*j:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right d hj1
      calc
        _ ≤ (d:ℝ) * T * w := mul_le_mul_of_nonneg_right hZ hw0.le
        _ = (d:ℝ) * (T*w) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right hdd (by positivity)
  have hl : Real.log w ≤ invsum (Icc 1 w) := by
    rw [invsum_icc]
    simpa using log_le_harmonic_floor (w:ℝ) hw0.le
  rw [hi,Real.log_mul ht0.ne' hw0.ne',← add_assoc] at hb
  rw [le_div_iff₀ (Real.log_pos hw1)]
  exact (mul_le_mul_of_nonneg_left hl (sum_nonneg fun _ _ => by positivity)).trans hb

/- The primes between the square root and N form one rough interval.
   Its reciprocal mass is bounded independently of N. -/
private lemma prime_step {N : ℕ} (hn : 4 ≤ N) :
    invsum (insert 1 (ps N)) ≤ invsum (insert 1 (ps N.sqrt)) + 9 := by
  let w := N.sqrt
  have hw : 2 ≤ w := Nat.le_sqrt.mpr hn
  have hwr : 2 ≤ (w:ℝ) := by exact_mod_cast hw
  have hnr : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hnr0 : 0 < (N:ℝ) := by linarith
  let D := (ps N).filter fun p => w < p
  have hd (p : ℕ) (hp : p ∈ D) :
      1 ≤ p ∧ (p:ℝ) ≤ (N:ℝ) ∧ (N:ℝ) ≤ (p:ℝ)*N ∧ rough w p := by
    obtain ⟨hp,hwp⟩ := mem_filter.mp hp
    obtain ⟨hi, hprime⟩ := mem_filter.mp hp
    obtain ⟨hp1,hpN⟩ := mem_Icc.mp hi
    refine ⟨hp1, by exact_mod_cast hpN, by exact_mod_cast Nat.le_mul_of_pos_left N hp1, ?_⟩
    intro q hq hqp
    obtain ⟨hq',hqpr⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hqpr hprime).mp hqp
    exact hwp.not_ge (he ▸ (mem_Icc.mp hq').2)
  have hsub : insert 1 (ps N) ⊆ insert 1 (ps w) ∪ D := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_union_left _ (mem_insert_self _ _)
    by_cases hpw : p ≤ w
    · obtain ⟨hi,hp'⟩ := mem_filter.mp hp
      exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,hpw⟩,hp'⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hp,lt_of_not_ge hpw⟩)
  have hdis : Disjoint (insert 1 (ps w)) D := by
    refine disjoint_left.mpr fun p hp hD => ?_
    have hl := (mem_filter.mp hD).2
    rcases mem_insert.mp hp with rfl | hp
    · omega
    · exact hl.not_ge (mem_Icc.mp (mem_filter.mp hp).1).2
  have hlog : (1:ℝ)/2 ≤ Real.log w := by
    refine le_trans ?_ (Real.log_le_log (by norm_num : (0:ℝ)<2) hwr)
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this
    linarith
  have hp4 : (N:ℝ) ≤ (w:ℝ)^4 := by
    have hl : N ≤ w^4 := calc
      _ ≤ (w+1)^2 := (Nat.lt_succ_sqrt' N).le
      _ ≤ (w^2)^2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = w^4 := by ring
    exact_mod_cast hl
  have hlog4 := Real.log_le_log hnr0 hp4
  rw [Real.log_pow] at hlog4
  norm_num at hlog4
  have hD9 : invsum D ≤ 9 :=
    (interval_rough hw hnr0 hnr hd).trans <| (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc
    _ ≤ invsum (insert 1 (ps w) ∪ D) := invsum_mono hsub
    _ = invsum (insert 1 (ps w)) + invsum D := sum_union hdis
    _ ≤ _ := add_le_add_right hD9 _

private lemma r_sqrt {N : ℕ} (hn : 4 ≤ N) :
    r N.sqrt ≤ ((1:ℝ)/2)^((1:ℝ)/200) * r N := by
  have hw : 2 ≤ N.sqrt := Nat.le_sqrt.mpr hn
  have hp : 0 < (N.sqrt:ℝ) := by exact_mod_cast (show 0 < N.sqrt by omega)
  have hs := Real.log_le_log (pow_pos hp 2) (by exact_mod_cast Nat.sqrt_le' N :
    (N.sqrt:ℝ)^2 ≤ N)
  rw [Real.log_pow] at hs
  norm_num at hs
  unfold r
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (Real.log_natCast_nonneg N)]
  exact Real.rpow_le_rpow (Real.log_natCast_nonneg _) (by linarith) (by norm_num)

theorem prime_sum : ∀ᶠ N : ℕ in Filter.atTop, invsum (insert 1 (ps N)) ≤ r N := by
  let a := ((1:ℝ)/2)^((1:ℝ)/200)
  have ha : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/200)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨K,hK⟩ := eventually_atTop.mp
    ((hr.eventually_ge_atTop (18/(1-a))).and (eventually_ge_atTop (4:ℕ)))
  let C := invsum (insert 1 (ps K))
  have hb (N : ℕ) : invsum (insert 1 (ps N)) ≤ C + r N / 2 := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      by_cases hNK : N < K
      · have hsub : insert 1 (ps N) ⊆ insert 1 (ps K) := by
          refine insert_subset_insert (1:ℕ) ?_
          intro p hp
          obtain ⟨hi,hp'⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
            (mem_Icc.mp hi).2.trans hNK.le⟩,hp'⟩
        have hnonneg : 0 ≤ r N := Real.rpow_nonneg (Real.log_natCast_nonneg _) _
        exact (invsum_mono hsub).trans (le_add_of_nonneg_right (by positivity))
      obtain ⟨hbig,hN⟩ := hK N (le_of_not_gt hNK)
      have hsmall := ih N.sqrt (Nat.sqrt_lt_self (by omega))
      have hroot : r N.sqrt ≤ a * r N := r_sqrt hN
      have hgap := (div_le_iff₀ (sub_pos.mpr ha)).mp hbig
      linarith [prime_step hN]
  filter_upwards [hr.eventually_ge_atTop (2*C)] with N hN
  linarith [hb N]

end ZRR
end

section
namespace ZRR
open Filter

private lemma scale_floor_exp {x : ℝ} (hx : 2 ≤ x) :
    2 ≤ ⌊Real.exp x⌋₊ ∧ x/2 ≤ Real.log (⌊Real.exp x⌋₊:ℝ) ∧
    Real.log (⌊Real.exp x⌋₊:ℝ) ≤ x := by
  let y := ⌊Real.exp x⌋₊
  have hexp : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hy : 2 ≤ y := Nat.le_floor (by simpa using hexp)
  have hy' : 2 ≤ (y:ℝ) := by exact_mod_cast hy
  have hyp : 0 < (y:ℝ) := by linarith
  have hupper : (y:ℝ) ≤ Real.exp x := Nat.floor_le (Real.exp_pos x).le
  have hfloor : Real.exp x < (y:ℝ) + 1 := Nat.lt_floor_add_one _
  have hlower : Real.exp x ≤ 2 * (y:ℝ) := by linarith
  have hi := Real.log_le_log hyp hupper
  have lo := Real.log_le_log (Real.exp_pos x) hlower
  rw [Real.log_exp, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hyp.ne'] at lo
  rw [Real.log_exp] at hi
  refine ⟨hy,?_,hi⟩
  change x/2 ≤ Real.log (y:ℝ)
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

private lemma scale_sizes {x y : ℝ} (hx : 1 < x) (hy : 0 < y)
    (hl : 16 * Real.log y ≤ Real.log x) :
    y^3 < x ∧ y * x^((501:ℝ)/1000) ≤ x^((3:ℝ)/5) := by
  have hp := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  constructor
  · rw [← Real.log_lt_log_iff (by positivity) hp, Real.log_pow]
    norm_num
    linarith
  · rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul hy.ne' (by positivity), Real.log_rpow hp, Real.log_rpow hp]
    linarith

theorem scales : ∀ᶠ N : ℕ in Filter.atTop, 4 ≤ N ∧ 2 ≤ r N ∧
    (r N)^200 = Real.log (N:ℝ) ∧
    ∃ u v w : ℕ, 2 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ (w:ℝ)^3 < N ∧
      (w:ℝ)*(N:ℝ)^((501:ℝ)/1000) ≤ (N:ℝ)^((3:ℝ)/5) ∧
      (r N)^96/2 ≤ Real.log u ∧ Real.log u ≤ (r N)^96 ∧
      (r N)^138/2 ≤ Real.log v ∧ Real.log v ≤ (r N)^138 ∧
      (r N)^198/2 ≤ Real.log w ∧ Real.log w ≤ (r N)^198 := by
  have hr : Tendsto r atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/200)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (4:ℕ), hr.eventually_ge_atTop 4] with N hn hr4
  have hr2 : 2 ≤ r N := le_trans (by norm_num) hr4
  have hr1 : 1 ≤ r N := le_trans (by norm_num) hr2
  have he : (r N)^200 = Real.log (N:ℝ) := by
    unfold r
    simpa only [Nat.cast_ofNat, one_div] using
      Real.rpow_inv_natCast_pow (Real.log_natCast_nonneg N) (by norm_num : (200:ℕ) ≠ 0)
  let u := ⌊Real.exp ((r N)^96)⌋₊
  let v := ⌊Real.exp ((r N)^138)⌋₊
  let w := ⌊Real.exp ((r N)^198)⌋₊
  have hu := scale_floor_exp (hr2.trans (le_self_pow₀ hr1 (by norm_num : (96:ℕ) ≠ 0)))
  have hv := scale_floor_exp (hr2.trans (le_self_pow₀ hr1 (by norm_num : (138:ℕ) ≠ 0)))
  have hw := scale_floor_exp (hr2.trans (le_self_pow₀ hr1 (by norm_num : (198:ℕ) ≠ 0)))
  have huv : u ≤ v := Nat.floor_le_floor (Real.exp_le_exp.mpr
    (pow_le_pow_right₀ hr1 (by norm_num : (96:ℕ) ≤ 138)))
  have hvw : v ≤ w := Nat.floor_le_floor (Real.exp_le_exp.mpr
    (pow_le_pow_right₀ hr1 (by norm_num : (138:ℕ) ≤ 198)))
  have h16 : 16 ≤ (r N)^2 := by nlinarith only [hr4]
  have hwlog : 16 * Real.log (w:ℝ) ≤ Real.log (N:ℝ) := by
    calc
      _ ≤ (r N)^2 * (r N)^198 :=
        mul_le_mul h16 hw.2.2 (Real.log_natCast_nonneg _) (sq_nonneg _)
      _ = (r N)^200 := by rw [← pow_add]
      _ = _ := he
  have hn1 : 1 < (N:ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hw0 : 0 < (w:ℝ) := by
    have hw2 : 2 ≤ w := hw.1
    exact_mod_cast (show 0 < w by omega)
  obtain ⟨h3,h5⟩ := scale_sizes hn1 hw0 hwlog
  exact ⟨hn,hr2,he,u,v,w,hu.1,huv,hvw,h3,h5,hu.2.1,hu.2.2,hv.2.1,hv.2.2,hw.2⟩

end ZRR
end

section
namespace ZRR
open Filter

theorem tiny (η : ℝ) (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let L := Real.log (N:ℝ)
      let ρ := 300 * Real.log L / L
      3 * ρ * (2000 * (r N)^196) ≤ η/2 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := ((isLittleO_log_rpow_atTop (show 0 < (1:ℝ)/50 by norm_num)).comp_tendsto
    hlog).bound (show 0 < η/3600000 by positivity)
  filter_upwards [hlog.eventually_ge_atTop 1,hsmall] with N hL1 hs
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hL1
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hr : 0 < r N := Real.rpow_pos_of_pos hL _
  have h4 : (r N)^4 = L^((1:ℝ)/50) := by
    change (L^((1:ℝ)/200))^4 = _
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have h200 : (r N)^200 = L := by
    change (L^((1:ℝ)/200))^200 = _
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  change ‖Real.log L‖ ≤ η/3600000 * ‖L^((1:ℝ)/50)‖ at hs
  rw [Real.norm_of_nonneg (Real.log_nonneg hL1),← h4,
    Real.norm_of_nonneg (by positivity)] at hs
  change 3 * (300 * Real.log L / L) * (2000 * (r N)^196) ≤ η/2
  calc
    _ ≤ 3 * (300 * (η/3600000 * (r N)^4) / L) * (2000 * (r N)^196) := by gcongr
    _ = _ := by
      rw [← h200]
      field_simp
      ring

end ZRR
end

section
namespace ZRR

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem numeric {R L N a b c : ℝ} (hR : 2 ≤ R) (hL : R^200 = L)
    (hN : 0 ≤ N) (ha : R^96/2 ≤ a) (ha' : a ≤ R^96)
    (hb : R^138/2 ≤ b) (hb' : b ≤ R^138) (hc : R^198/2 ≤ c) :
    (a/L) * ((R^2*N/c)*(2+2*a)) +
    (b/L)*(2*R*((R^3*N/a^2)*((2+2*b+2*a)/a))) +
    2*R*((R^3*N/b^2)*((2+L+2*b)/b)) ≤ 200*N/R^204 := by
  subst L
  have h1 : 1 ≤ R := by linarith
  have h0 : 0 < R := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h96 : 1 ≤ R^96 := one_le_pow₀ h1
  have h138 : R^96 ≤ R^138 := pow_le_pow_right₀ h1 (by norm_num)
  have h200 : R^138 ≤ R^200 := pow_le_pow_right₀ h1 (by norm_num)
  have hA : 2+2*a ≤ 4 * R^96 := by linarith only [h96, ha']
  have hB : 2+2*b+2*a ≤ 6 * R^138 := by linarith only [h96,h138,ha',hb']
  have hC : 2+R^200+2*b ≤ 5 * R^200 := by linarith only [h96,h138,h200,hb']
  have first : (a/R^200) * ((R^2*N/c)*(2+2*a)) ≤ 8*N/R^204 := by
    calc
      _ ≤ (R^96/R^200) * ((R^2*N/(R^198/2))*(4*R^96)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right ha' (by positivity)) ?_
          (by positivity) (by positivity)
        exact mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hc)
          hA (by positivity) (by positivity)
      _ = _ := by
        field_simp
        ring
  have second : (b/R^200)*(2*R*((R^3*N/a^2)*((2+2*b+2*a)/a))) ≤ 96*N/R^204 := by
    calc
      _ ≤ (R^138/R^200)*(2*R*((R^3*N/(R^96/2)^2)*((6*R^138)/(R^96/2)))) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hb' (by positivity)) ?_
          (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) ha 2))
          (div_le_div₀ (by positivity) hB (by positivity) ha) (by positivity) (by positivity)
      _ = 96*N/R^208 := by
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h1 (by norm_num))
  have third : 2*R*((R^3*N/b^2)*((2+R^200+2*b)/b)) ≤ 80*N/R^204 := by
    calc
      _ ≤ 2*R*((R^3*N/(R^138/2)^2)*((5*R^200)/(R^138/2))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_left₀ (by positivity) hb 2))
          (div_le_div₀ (by positivity) hC (by positivity) hb) (by positivity) (by positivity)
      _ = 80*N/R^210 := by
        field_simp
        ring
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h1 (by norm_num))
  refine (add_le_add (add_le_add first second) third).trans ?_
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hN]) (by positivity)

end ZRR
end

section
namespace ZRR
open Finset
open scoped Classical

noncomputable def cand (N w : ℕ) (Z T : ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun (g : ℕ) => (g:ℝ) ≤ Z ∧ Z ≤ (g:ℝ)*T ∧ rough w g

noncomputable def fiber (A : Finset ℕ) (w v : ℕ) : Finset ℕ :=
  A.filter fun (n : ℕ) => v ∣ n ∧ ∀ p ∈ ps w, ¬p ∣ v → ¬p ∣ n

private lemma flip_card (A I : Finset ℕ) (f : ℕ → Finset ℕ) (hf : ∀ i ∈ I, f i ⊆ A) :
    (∑ n ∈ A, ((I.filter fun i => n ∈ f i).card:ℝ)) = ∑ i ∈ I, ((f i).card:ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  have he : A.filter (fun n => n ∈ f i) = f i := by
    ext n
    exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨hf i hi h,h⟩⟩
  rw [sum_boole,he]

theorem plain_count (A : Finset ℕ) (N : ℕ) (Z T : ℝ) (D : ℕ → Finset ℕ)
    (ha : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N)
    (hd : ∀ n ∈ A, ∀ d ∈ D n, d ∣ n ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T) :
    (∑ n ∈ A, ((D n).card:ℝ)) ≤ ∑ d ∈ cand N 0 Z T, ((A.filter (d ∣ ·)).card:ℝ) := by
  rw [← flip_card A (cand N 0 Z T) (fun d => A.filter (d ∣ ·)) (fun _ _ => filter_subset _ _)]
  refine sum_le_sum ?_
  intro n hn
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd'
  obtain ⟨hn0,hnN⟩ := ha n hn
  obtain ⟨hdn,hlo,hhi⟩ := hd n hn d hd'
  have hdr : rough 0 d := by
    intro p hp
    have h := mem_Icc.mp (mem_filter.mp hp).1
    omega
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos hdn hn0,(Nat.le_of_dvd hn0 hdn).trans hnN⟩,hlo,hhi,hdr⟩,
    mem_filter.mpr ⟨hn,hdn⟩⟩

private lemma pick_prime {w n : ℕ} (hw : 2 ≤ w) (h : ¬two w n) :
    ∃ p ∈ insert 1 (ps w), p ≤ w ∧ p ∣ n ∧ ∀ q ∈ ps w, q ∣ n → q = p := by
  by_cases hex : ∃ p ∈ ps w, p ∣ n
  · obtain ⟨p,hp,hpn⟩ := hex
    refine ⟨p,mem_insert_of_mem hp,(mem_Icc.mp (mem_filter.mp hp).1).2,hpn,?_⟩
    intro q hq hqn
    by_contra hne
    exact h ⟨q,hq,p,hp,hne,hqn,hpn⟩
  exact ⟨1,mem_insert_self _ _,by omega,one_dvd _,fun q hq hqn => (hex ⟨q,hq,hqn⟩).elim⟩

private lemma strip_one {w n d p : ℕ} (hp : p ∈ insert 1 (ps w)) (hpn : p ∣ n)
    (huniq : ∀ q ∈ ps w, q ∣ n → q = p)
    (hdn : d ∣ n) (hs : Squarefree d) :
    ∃ g : ℕ, g ∣ d ∧ (d = g ∨ d = p*g) ∧ rough w g ∧ p*g ∣ n := by
  by_cases hpd : p ∣ d
  · obtain ⟨g,rfl⟩ := hpd
    refine ⟨g,dvd_mul_left _ _,Or.inr rfl,?_,hdn⟩
    intro q hq hqg
    have hqn := (hqg.trans (dvd_mul_left _ p)).trans hdn
    have he := huniq q hq hqn
    subst q
    exact Nat.squarefree_iff_prime_squarefree.mp hs p (mem_filter.mp hq).2
      (mul_dvd_mul (dvd_refl p) hqg)
  have hp' : p ∈ ps w := (mem_insert.mp hp).resolve_left (by
    intro he
    exact hpd (he.symm ▸ one_dvd d))
  have hcop := (mem_filter.mp hp').2.coprime_iff_not_dvd.mpr hpd
  refine ⟨d,dvd_refl _,Or.inl rfl,?_,hcop.mul_dvd_of_dvd_of_dvd hpn hdn⟩
  intro q hq hqd
  exact hpd ((huniq q hq (hqd.trans hdn)) ▸ hqd)

private lemma cand_of_strip {N w n d p g : ℕ} {Z T : ℝ}
    (hw : 2 ≤ w) (ht : 1 ≤ T) (hn : 1 ≤ n) (hnN : n ≤ N)
    (hpw : p ≤ w) (hdn : d ∣ n) (hlo : (d:ℝ) ≤ Z) (hhi : Z ≤ (d:ℝ)*T)
    (hgd : g ∣ d) (hrep : d = g ∨ d = p*g) (hr : rough w g) :
    g ∈ cand N w Z (T*w) := by
  have hd0 := Nat.pos_of_dvd_of_pos hdn hn
  have hg0 := Nat.pos_of_dvd_of_pos hgd hd0
  have hle := Nat.le_of_dvd hd0 hgd
  have hdw : d ≤ g*w := by
    rcases hrep with h|h
    · rw [h]
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [h,mul_comm p g]
    exact Nat.mul_le_mul_left _ hpw
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hg0,hle.trans ((Nat.le_of_dvd hn hdn).trans hnN)⟩,
    le_trans (by exact_mod_cast hle) hlo,?_,hr⟩
  have hdw' : (d:ℝ) ≤ (g:ℝ)*w := by exact_mod_cast hdw
  exact hhi.trans ((mul_le_mul_of_nonneg_right hdw' (zero_le_one.trans ht)).trans
    (le_of_eq (by ring)))

theorem sparse_count (A : Finset ℕ) (N w : ℕ) (Z T : ℝ) (D : ℕ → Finset ℕ)
    (hw : 2 ≤ w) (ht : 1 ≤ T) (ha : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ ¬two w n)
    (hd : ∀ n ∈ A, ∀ d ∈ D n, d ∣ n ∧ Squarefree d ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T) :
    (∑ n ∈ A, ((D n).card:ℝ)) ≤ 2 * ∑ p ∈ insert 1 (ps w),
      ∑ g ∈ cand N w Z (T*w), ((fiber A w (p*g)).card:ℝ) := by
  let I := cand N w Z (T*w)
  let G (n p : ℕ) := I.filter fun g => n ∈ fiber A w (p*g)
  have hper (n : ℕ) (hn : n ∈ A) :
      ((D n).card:ℝ) ≤ 2 * ∑ p ∈ insert 1 (ps w), ((G n p).card:ℝ) := by
    obtain ⟨hn0,hnN,hnot⟩ := ha n hn
    obtain ⟨p,hp,hpw,hpn,huniq⟩ := pick_prime hw hnot
    have hsub : D n ⊆ G n p ∪ (G n p).image (p * ·) := by
      intro d hd'
      obtain ⟨hdn,hs,hlo,hhi⟩ := hd n hn d hd'
      obtain ⟨g,hgd,hrep,hr,hpg⟩ := strip_one hp hpn huniq hdn hs
      have hgn : g ∈ G n p := by
        refine mem_filter.mpr ⟨cand_of_strip hw ht hn0 hnN hpw hdn hlo hhi hgd hrep hr,
          mem_filter.mpr ⟨hn,hpg,?_⟩⟩
        intro q hq hmiss hqn
        exact hmiss ((huniq q hq hqn).symm ▸ dvd_mul_right p g)
      apply mem_union.mpr
      rcases hrep with h|h
      · exact Or.inl (h.symm ▸ hgn)
      exact Or.inr (mem_image.mpr ⟨g,hgn,h.symm⟩)
    have hcard : (D n).card ≤ (G n p).card + (G n p).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
    calc
      _ ≤ ((G n p).card:ℝ) + (G n p).card := by exact_mod_cast hcard
      _ = 2 * ((G n p).card:ℝ) := (two_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun i => ((G n i).card:ℝ)) (fun _ _ => by positivity) hp)
        (by norm_num)
  refine (sum_le_sum hper).trans (le_of_eq ?_)
  rw [← mul_sum,sum_comm]
  congr 1
  exact sum_congr rfl fun p _ =>
    flip_card A I (fun g => fiber A w (p*g)) (fun _ _ => filter_subset _ _)

end ZRR
end

section
namespace ZRR
open Finset Filter
open scoped Classical

private lemma sum_indic_le {S T : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ T, 0 ≤ f p) :
    (∑ p ∈ S, if p ∈ T then f p else 0) ≤ ∑ p ∈ T, f p := by
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun _ hp => (mem_filter.mp hp).2)
    (fun p hp _ => hf p hp)

private lemma small_loss {m : ℕ} (hm : 0 < m) {L : ℝ} (hl : 2 ≤ L)
    (hml : Real.log m ≤ 2*L) :
    ∑ p ∈ m.primeFactors, (1:ℝ)/p ≤
      (⌊Real.exp 4000⌋₊:ℝ) + (1/4000)*(2*Real.log L) + 2 := by
  let T := Icc (1:ℕ) ⌊Real.exp 4000⌋₊
  let U := ⌊L⌋₊.primesLE
  have hl0 : 0 < L := by linarith
  have hone (p : ℕ) (hp : p ∈ m.primeFactors) :
      (1:ℝ)/p ≤ (if p ∈ T then 1 else 0) +
        (1/4000) * (if p ∈ U then Real.log (p:ℝ)/p else 0) + Real.log p/L := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hpr.one_le
    have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hp1
    have hlog := Real.log_nonneg hp1
    have hn : 0 ≤ (if p ∈ U then Real.log (p:ℝ)/p else 0) := by split <;> positivity
    by_cases h : Real.log p ≤ 4000
    · have hs : p ∈ T := mem_Icc.mpr ⟨hpr.one_le,Nat.le_floor ((Real.log_le_iff_le_exp hp0).mp h)⟩
      rw [ite_eq_left hs]
      exact ((div_le_one hp0).mpr hp1).trans
        ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
    · have h1 : 1 ≤ Real.log p := by linarith
      by_cases h' : (p:ℝ) ≤ L
      · have hs : p ∈ U := Nat.mem_primesLE.mpr ⟨Nat.le_floor h',hpr⟩
        rw [ite_eq_left hs,← mul_div_assoc]
        have hp' : (1:ℝ)/p ≤ 1/4000 * Real.log p / p :=
          div_le_div_of_nonneg_right (by linarith) hp0.le
        exact hp'.trans ((le_add_of_nonneg_left (by split <;> norm_num)).trans
          (le_add_of_nonneg_right (by positivity)))
      · have hp' : (1:ℝ)/p ≤ Real.log p/L :=
          div_le_div₀ hlog h1 hl0 (le_of_not_ge h')
        exact hp'.trans (le_add_of_nonneg_left (add_nonneg (by split <;> norm_num) (by positivity)))
  refine (sum_le_sum hone).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_div]
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by norm_num))) ?_
  · have t := sum_indic_le (S := m.primeFactors) (T := T) (f := fun _ => (1:ℝ))
      (fun _ _ => zero_le_one)
    simpa [T] using t
  · have hlf : 1 ≤ ⌊L⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hf (p : ℕ) (hp : p ∈ U) : 0 ≤ Real.log (p:ℝ)/p :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
        (Nat.cast_nonneg _)
    refine (sum_indic_le hf).trans ((CentralSelberg.weighted_harmonic _ hlf).trans ?_)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hlf) (Nat.floor_le hl0.le)) (by norm_num)
  · rw [div_le_iff₀ hl0]
    exact (CentralSelberg.prime_log_mass _ hm).trans hml

private theorem loss_eventual :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ N*N →
      Real.exp (2 * ∑ p ∈ m.primeFactors, (1:ℝ)/p) ≤ r N := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlog2 := Real.tendsto_log_atTop.comp hlog
  filter_upwards [eventually_ge_atTop 1,hlog.eventually (eventually_ge_atTop 2),
      hlog2.eventually (eventually_ge_atTop (1000*((⌊Real.exp 4000⌋₊:ℝ)+2)))] with N hn hL hLL
  intro m hm hmn
  change 2 ≤ Real.log (N:ℝ) at hL
  change 1000*((⌊Real.exp 4000⌋₊:ℝ)+2) ≤ Real.log (Real.log (N:ℝ)) at hLL
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by positivity
  have hml := Real.log_le_log hm' (show (m:ℝ) ≤ (N:ℝ)*N by exact_mod_cast hmn)
  rw [Real.log_mul hn'.ne' hn'.ne'] at hml
  have h0 : 0 < Real.log (N:ℝ) := by linarith
  unfold r
  rw [Real.rpow_def_of_pos h0,Real.exp_le_exp]
  linarith [small_loss hm hL (by linarith)]


private theorem primeSet (w : ℕ) : ps w = w.primesLE := by
  ext p
  simp only [ps,mem_filter,mem_Icc,Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_le,h.1⟩,h.2⟩⟩

private lemma corrected (p : ℕ) (hp : p.Prime) :
    1 ≤ (1-1/(p:ℝ)) * Real.exp (2*(1/(p:ℝ))) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hl : 0 ≤ 1-1/(p:ℝ) := by rw [sub_nonneg,div_le_one hp0];linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hl)
  field_simp
  nlinarith

private lemma invprod_le {w : ℕ} (hw : 2 ≤ w) :
    (∏ p ∈ ps w, (1-1/(p:ℝ))) ≤ 1/Real.log (w:ℝ) := by
  have h := CentralSelberg.harmonic_product w
  rw [← primeSet, prod_inv_distrib] at h
  have hw1 : (1:ℝ) < w := by exact_mod_cast (show 1 < w from hw)
  have hp : 0 < ∏ p ∈ ps w, (1-1/(p:ℝ)) := by
    apply prod_pos
    intro p hp
    have hp1 : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
    rw [sub_pos,div_lt_one (by linarith : 0 < (p:ℝ))]
    exact hp1
  simp only [one_div] at hp ⊢
  have hlog := Real.log_pos hw1
  exact (le_inv_comm₀ hp hlog).mpr
    ((Real.log_le_log (by positivity : 0 < (w:ℝ)) (by linarith : (w:ℝ) ≤ (w:ℝ)+1)).trans h)

theorem sieve_products :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ w v : ℕ, 2 ≤ w → 0 < v → v ≤ N →
    let P := (ps w).filter fun p => ¬p ∣ v
    (∏ p ∈ P, (1 - 1/(p:ℝ))) ≤ r N / Real.log w ∧
    (∏ p ∈ P, (1 - (if p ∣ N then (1:ℝ) else 2)/(p:ℝ))) ≤ (r N)^2 / (Real.log w)^2 := by
  filter_upwards [loss_eventual,eventually_ge_atTop 1] with N hlt hn
  intro hev w v hw hv hvn P
  let m := v*N
  have hm : 0 < m := Nat.mul_pos hv hn
  let z := fun p : ℕ => if p ∈ m.primeFactors then 1/(p:ℝ) else 0
  let u := fun p : ℕ => (1-1/(p:ℝ)) * Real.exp (2*z p)
  have z0 (p : ℕ) : 0 ≤ z p := by unfold z;split <;> positivity
  have hu (p : ℕ) (h : p ∈ ps w) : 1-1/(p:ℝ) ≤ u p := by
    have hp : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2.one_lt
    have h0 : 0 ≤ 1-1/(p:ℝ) := sub_nonneg.mpr
      ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp.le)
    exact le_mul_of_one_le_right h0 (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) (z0 p)))
  have hu1 (p : ℕ) (h : p ∈ ps w) (hd : p ∣ m) : 1 ≤ u p := by
    have hpr := (mem_filter.mp h).2
    have hmem := Nat.mem_primeFactors.mpr ⟨hpr,hd,hm.ne'⟩
    simpa only [u,z,ite_eq_left hmem] using corrected p hpr
  have hup : (∏ p ∈ ps w, u p) ≤ r N / Real.log w := by
    unfold u
    rw [prod_mul_distrib,← Real.exp_sum,← mul_sum]
    have hz : (∑ p ∈ ps w, z p) ≤ ∑ p ∈ m.primeFactors, (1:ℝ)/p :=
      sum_indic_le (T:=m.primeFactors) (f:=fun p => 1/(p:ℝ)) (by intros; positivity)
    have hw1 : (1:ℝ) < w := by exact_mod_cast (show 1 < w from hw)
    have hl := Real.log_pos hw1
    have hLoss := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz (show (0:ℝ) ≤ 2 by norm_num))).trans
      (hlt m hm (Nat.mul_le_mul_right _ hvn))
    exact (mul_le_mul (invprod_le hw) hLoss (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have h0 (p : ℕ) (h : p ∈ ps w) : 0 ≤ 1-1/(p:ℝ) := by
    have hp : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2.one_lt
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr hp.le)
  constructor
  · unfold P
    rw [prod_filter]
    refine le_trans ?_ hup
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p h
      split
      · exact h0 p h
      · norm_num
    · intro p h
      by_cases hvp : p ∣ v
      · simp only [hvp,not_true_eq_false,ite_false]
        exact hu1 p h (dvd_mul_of_dvd_left hvp N)
      · rw [ite_eq_left hvp]
        exact hu p h
  · have hp0 : 0 ≤ ∏ p ∈ ps w, u p :=
      prod_nonneg fun p hp => (h0 p hp).trans (hu p hp)
    have h2 := pow_le_pow_left₀ hp0 hup 2
    rw [div_pow,← prod_pow] at h2
    unfold P
    rw [prod_filter]
    refine le_trans ?_ h2
    refine Finset.prod_le_prod₀ ?_ ?_
    · intro p h
      have hpr := (mem_filter.mp h).2
      have hp : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
      split
      · rw [sub_nonneg,div_le_one (by linarith : 0 < (p:ℝ))]
        split <;> linarith
      · norm_num
    · intro p h
      by_cases hvp : p ∣ v
      · simp only [hvp,not_true_eq_false,ite_false]
        exact one_le_pow₀ (hu1 p h (dvd_mul_of_dvd_left hvp N))
      rw [ite_eq_left hvp]
      by_cases hn' : p ∣ N
      · rw [ite_eq_left hn']
        exact (sub_le_self _ (by positivity)).trans
          (one_le_pow₀ (hu1 p h (dvd_mul_of_dvd_right hn' v)))
      rw [ite_eq_right hn']
      refine le_trans ?_ (pow_le_pow_left₀ (h0 p h) (hu p h) 2)
      rw [show 2/(p:ℝ)=2*(1/p) by ring]
      nlinarith [sq_nonneg (1/(p:ℝ))]
end ZRR
end

section
namespace ZRR
open Finset Filter
open scoped Classical

private theorem sieve_card {N K w v R a : ℕ} (hK : 0 < K) (he : Even K)
    (hw : 2 ≤ w) (hv : 0 < v) (hR : 2 ≤ R)
    (hlog : 4 * Real.log w ≤ Real.log R / 2)
    (A : Finset ℕ) (g : ℕ → ℕ) (hi : Set.InjOn g ↑A)
    (hg : ∀ n ∈ A, g n ≤ N ∧ Nat.mod (g n) v = a ∧
      ∀ p ∈ ps w, ¬p ∣ v → ¬p ∣ g n ∧ Nat.mod (g n) p ≠ Nat.mod (K) p) :
    (A.card:ℝ) ≤ 2 * ((N/v+1:ℕ):ℝ) *
      (∏ p ∈ (ps w).filter (fun p => ¬p ∣ v),
        (1 - (if p ∣ K then (1:ℝ) else 2)/(p:ℝ))) +
      ((R:ℝ)*(1 + Real.log R))^2 := by
  let P := (ps w).filter fun p => ¬p ∣ v
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ ¬p ∣ v := by
    obtain ⟨h',h''⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp h').2,h''⟩
  let T := (range (N/v+1)).filter (fun i =>
    ∀ p ∈ P, ¬p ∣ (a+v*i) ∧ Nat.mod ((a+v*i)) p ≠ Nat.mod (K) p)
  have hdecomp (n : ℕ) (hn : n ∈ A) : a + v * (g n/v) = g n := by
    rw [← (hg n hn).2.1]
    exact Nat.mod_add_div (g n) v
  have hinj : A.card ≤ T.card := by
    apply card_le_card_of_injOn (fun n => g n/v)
    · intro n hn
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hg n hn).1)),?_⟩
      intro p h
      rw [hdecomp n hn]
      exact (hg n hn).2.2 p (mem_filter.mp h).1 (mem_filter.mp h).2
    · intro n hn m hm h
      apply hi hn hm
      exact (hdecomp n hn).symm.trans
        ((congrArg (fun u => a + v*u) h).trans (hdecomp m hm))
  have hsum : (∑ p ∈ P, ((if p ∣ K then (1:ℝ) else 2) / p) * Real.log p) ≤
      Real.log R / 2 := by
    calc
      _ ≤ ∑ p ∈ P, 2 * (Real.log p / p) := by
        refine sum_le_sum ?_
        intro p h
        have h₀ := Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hp p h).1.one_le)
        rw [div_mul_eq_mul_div,mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by split <;> norm_num) (by positivity)
      _ ≤ ∑ p ∈ ps w, 2 * (Real.log p / p) := by
        refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_
        intro p h _
        have h₀ := Real.log_nonneg
          (show (1:ℝ) ≤ p by exact_mod_cast (mem_filter.mp h).2.one_le)
        positivity
      _ ≤ _ := by
        have h := CentralSelberg.weighted_harmonic w (by omega)
        rw [Nat.primesLE_eq_filter_Icc_one] at h
        rw [← mul_sum]
        unfold ps
        linarith
  have hb := (Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
    K a v (N/v+1) R hK he hv hR P hp).2 hsum
  exact (Nat.cast_le.mpr hinj).trans hb

set_option maxRecDepth 4096 in
private theorem sieve_levels : ∀ᶠ N : ℕ in atTop,
    1 < (N:ℝ) ∧ 20 ≤ r N ∧
    ∀ w v : ℕ, 2 ≤ w → Real.log (w:ℝ) ≤ (r N)^198 →
      0 < v → (v:ℝ) ≤ (N:ℝ)^((3:ℝ)/5) →
    ∃ R : ℕ, 2 ≤ R ∧ 4 * Real.log w ≤ Real.log R / 2 ∧
      ((R:ℝ)*(1 + Real.log R))^2 ≤ ((N:ℝ)/v) / Real.log w ∧
      ((R:ℝ)*(1 + Real.log R))^2 ≤ ((N:ℝ)/v) / (Real.log w)^2 := by
  have hnat := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hr := (tendsto_rpow_atTop (show (0:ℝ)<1/200 by norm_num)).comp
    (Real.tendsto_log_atTop.comp hnat)
  have hpow := ((isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ)<1/5 by norm_num)).comp_tendsto
    hnat).bound (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [eventually_ge_atTop 2,hr.eventually (eventually_ge_atTop 20),hpow]
    with N hn hr' hpow'
  change 20 ≤ r N at hr'
  have hn1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hn0 : (0:ℝ) < N := by linarith
  have hl := Real.log_pos hn1
  have hr1 : 1 ≤ r N := by linarith
  have hreq : (r N)^200 = Real.log N := by
    unfold r
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have h198 : 160 * (r N)^198 ≤ Real.log N := by
    calc
      _ ≤ (r N)^2 * (r N)^198 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = _ := by rw [← pow_add];exact hreq
  have hl1 : 1 ≤ Real.log (N:ℝ) := hreq ▸ one_le_pow₀ hr1
  change ‖Real.log (N:ℝ) ^ (2:ℝ)‖ ≤ 1/16 * ‖(N:ℝ)^((1:ℝ)/5)‖ at hpow'
  rw [Real.rpow_two,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hpow'
  refine ⟨hn1,hr',?_⟩
  intro w v hw hwl hv hv'
  have hwlog := Real.log_pos (show (1:ℝ) < w by exact_mod_cast (show 1 < w by omega))
  have hv0 : (0:ℝ) < v := by exact_mod_cast hv
  let x := (N:ℝ)^((1:ℝ)/20)
  let R := ⌈x⌉₊
  have hx : 1 < x := Real.one_lt_rpow hn1 (by norm_num)
  have hR : x ≤ (R:ℝ) := Nat.le_ceil x
  have hR1 : (1:ℝ) < R := hx.trans_le hR
  have hR0 : (0:ℝ) < R := by linarith
  have hRu : (R:ℝ) ≤ 2*x := by
    have : (R:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hRlog := Real.log_le_log (show 0 < x by linarith) hR
  unfold x at hRlog
  rw [Real.log_rpow hn0] at hRlog
  have hR' : 2 ≤ R := by exact_mod_cast hR1
  refine ⟨R,hR',by linarith,?_⟩
  have hRlog0 := Real.log_pos hR1
  have herr : ((R:ℝ)*(1 + Real.log R))^2 ≤ 16 * (N:ℝ)^((1:ℝ)/5) := by
    calc
      _ ≤ ((R:ℝ)*R)^2 := by
        have hm := Real.log_le_sub_one_of_pos hR0
        gcongr
        linarith
      _ ≤ ((2*x)*(2*x))^2 := by gcongr
      _ = 16*x^4 := by ring
      _ = _ := by unfold x;rw [← Real.rpow_mul_natCast hn0.le];norm_num
  have hbig : ((R:ℝ)*(1 + Real.log R))^2 * (Real.log N)^2 * (v:ℝ) ≤ N := by
    calc
      _ ≤ 16 * (N:ℝ)^((1:ℝ)/5) * (1/16 * (N:ℝ)^((1:ℝ)/5)) *
          (N:ℝ)^((3:ℝ)/5) := by gcongr
      _ = (N:ℝ)^((1:ℝ)/5) * (N:ℝ)^((1:ℝ)/5) * (N:ℝ)^((3:ℝ)/5) := by ring
      _ = _ := by rw [← Real.rpow_add hn0,← Real.rpow_add hn0];norm_num
  have hwN : Real.log w ≤ Real.log (N:ℝ) :=
    hwl.trans ((pow_le_pow_right₀ hr1 (by decide : (198:ℕ) ≤ 200)).trans_eq hreq)
  constructor
  · rw [le_div_iff₀ hwlog,le_div_iff₀ hv0]
    have hwN' : Real.log w ≤ Real.log (N:ℝ)^2 := hwN.trans (by nlinarith)
    exact le_trans (by gcongr) hbig
  · rw [le_div_iff₀ (pow_pos hwlog 2),le_div_iff₀ hv0]
    exact le_trans (by gcongr) hbig

private theorem sieve_finish {t c x E P L : ℝ} {m : ℕ} (ht : 20 ≤ t) (hc : 1 ≤ c)
    (hx : 0 < x) (hL : 0 < L) (hm : (m:ℝ) ≤ 2*x) (hP : P ≤ c/L) (hE : E ≤ x/L) :
    2 * (m:ℝ) * P + E ≤ t*c*x/L := by
  have hc0 : 0 < c := by linarith
  calc
    _ ≤ 2 * (2*x) * (c/L) + x/L := by
      exact add_le_add (mul_le_mul_of_nonneg_left hP (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity))) hE
    _ = (4*c+1)*x/L := by ring
    _ ≤ _ := by
      have htc : 4*c+1 ≤ t*c := by nlinarith
      gcongr

theorem sieves :
    ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ w v : ℕ, 2 ≤ w →
      Real.log (w:ℝ) ≤ (r N)^198 → 0 < v → (v:ℝ) ≤ (N:ℝ)^((3:ℝ)/5) →
      ∀ A : Finset ℕ, (∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ v ∣ n ∧ rough w (N-n)) →
        (A.card:ℝ) ≤ (r N)^2 * ((N:ℝ)/v) / Real.log (w:ℝ) ∧
        ((∀ n ∈ A, ∀ p ∈ ps w, ¬p∣v → ¬p∣n) →
          (A.card:ℝ) ≤ (r N)^3 * ((N:ℝ)/v) / (Real.log (w:ℝ))^2) := by
  filter_upwards [sieve_levels,sieve_products] with N hh hp'
  obtain ⟨hn1,hr,hlev⟩ := hh
  intro he w v hw hwl hv hv' A hA
  have hn0 : (0:ℝ) < N := by linarith
  have hn : 0 < N := by exact_mod_cast hn0
  have hv0 : (0:ℝ) < v := by exact_mod_cast hv
  have hvN : (v:ℝ) ≤ N := hv'.trans
    ((Real.rpow_le_rpow_of_exponent_le hn1.le (by norm_num : (3:ℝ)/5 ≤ 1)).trans_eq (Real.rpow_one _))
  have hL := Real.log_pos (show (1:ℝ) < w by exact_mod_cast (show 1 < w by omega))
  have hr1 : 1 ≤ r N := by linarith
  have hx : 0 < (N:ℝ)/v := by positivity
  have hm : ((N/v+1:ℕ):ℝ) ≤ 2*((N:ℝ)/v) := by
    rw [Nat.cast_add,Nat.cast_one,two_mul]
    exact add_le_add Nat.cast_div_le ((one_le_div hv0).mpr hvN)
  obtain ⟨R,hR,hlog,hE,hE'⟩ := hlev w v hw hwl hv hv'
  obtain ⟨hp₁,hp₂⟩ := hp' he w v hw hv (by exact_mod_cast hvN)
  constructor
  · let K := 2 * ∏ p ∈ ps w, p
    have hK : 0 < K := mul_pos (by decide)
      (prod_pos fun _ h => (mem_filter.mp h).2.pos)
    have heK : Even K := even_iff_two_dvd.mpr (dvd_mul_right _ _)
    have hdiv (p : ℕ) (h : p ∈ ps w) : p ∣ K :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun p => p) h) _
    have hpK : (∏ p ∈ (ps w).filter (fun p => ¬p ∣ v),
        (1 - (if p ∣ K then (1:ℝ) else 2)/p)) ≤ r N / Real.log w := by
      refine le_trans (le_of_eq (prod_congr rfl ?_)) hp₁
      intro p h
      rw [ite_eq_left (hdiv p (mem_filter.mp h).1)]
    have hi : Set.InjOn (fun n => N-n) ↑A := by
      intro n hn' m hm' heq
      have hx' := (hA n hn').2.1
      have hy' := (hA m hm').2.1
      change N-n = N-m at heq
      omega
    have hg (n : ℕ) (h : n ∈ A) : N-n ≤ N ∧ Nat.mod ((N-n)) v = Nat.mod (N) v ∧
        ∀ p ∈ ps w, ¬p ∣ v → ¬p ∣ N-n ∧ Nat.mod ((N-n)) p ≠ Nat.mod (K) p := by
      obtain ⟨_,hn',hd,hrgh⟩ := hA n h
      refine ⟨Nat.sub_le _ _,?_,?_⟩
      · exact (Nat.modEq_iff_dvd' (Nat.sub_le N n)).mpr (by
          rw [Nat.sub_sub_self hn'];exact hd)
      · intro p hpv _
        have hnot := hrgh p hpv
        refine ⟨hnot,?_⟩
        have hk0 : Nat.mod K p = 0 := Nat.mod_eq_zero_of_dvd (hdiv p hpv)
        exact fun heq => hnot (Nat.dvd_of_mod_eq_zero (heq.trans hk0))
    rw [sq (r N)]
    exact (sieve_card hK heK hw hv hR hlog A _ hi hg).trans
      (sieve_finish hr hr1 hx hL hm hpK hE)
  · intro hrgh
    have hg (n : ℕ) (h : n ∈ A) : n ≤ N ∧ Nat.mod (n) v = 0 ∧
        ∀ p ∈ ps w, ¬p ∣ v → ¬p ∣ n ∧ Nat.mod (n) p ≠ Nat.mod (N) p := by
      obtain ⟨_,hn',hd,hr'⟩ := hA n h
      refine ⟨hn',Nat.mod_eq_zero_of_dvd hd,?_⟩
      intro p hpv hnv
      exact ⟨hrgh n h p hpv hnv, fun hmod => hr' p hpv ((Nat.modEq_iff_dvd' hn').mp hmod)⟩
    rw [show (r N)^3 = r N * (r N)^2 by ring]
    exact (sieve_card hn he hw hv hR hlog A id (Set.injOn_id _) hg).trans
      (sieve_finish hr (one_le_pow₀ hr1) hx (pow_pos hL 2) hm hp₂ hE')

end ZRR
end

section
namespace ZRR
open Finset Filter
open scoped Classical

def SieveAt (N : ℕ) : Prop :=
  ∀ w v : ℕ, 2 ≤ w →
    Real.log (w:ℝ) ≤ (r N)^198 → 0 < v → (v:ℝ) ≤ (N:ℝ)^((3:ℝ)/5) →
    ∀ A : Finset ℕ, (∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ v ∣ n ∧ rough w (N-n)) →
      (A.card:ℝ) ≤ (r N)^2 * ((N:ℝ)/v) / Real.log (w:ℝ) ∧
      ((∀ n ∈ A, ∀ p ∈ ps w, ¬p∣v → ¬p∣n) →
        (A.card:ℝ) ≤ (r N)^3 * ((N:ℝ)/v) / (Real.log (w:ℝ))^2)

lemma ordinary_cost {N w : ℕ} {Z T : ℝ} (hs : SieveAt N)
    (hw : 2 ≤ w) (hwl : Real.log (w:ℝ) ≤ (r N)^198)
    (hz : 0 < Z) (hz' : Z ≤ (N:ℝ)^((3:ℝ)/5)) (ht : 1 ≤ T)
    (A : Finset ℕ) (D : ℕ → Finset ℕ)
    (ha : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ rough w (N-n))
    (hd : ∀ n ∈ A, ∀ d ∈ D n, d ∣ n ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T) :
    (∑ n ∈ A, ((D n).card:ℝ)) ≤ ((r N)^2 * (N:ℝ) / Real.log w) * (2 + Real.log T) := by
  refine (plain_count A N Z T D (fun n hn => ⟨(ha n hn).1,(ha n hn).2.1⟩) hd).trans ?_
  let U := cand N 0 Z T
  have hu (d : ℕ) (h : d ∈ U) : 1 ≤ d ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T := by
    obtain ⟨hi,hs₁,hs₂,_⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp hi).1,hs₁,hs₂⟩
  have hl : 0 < Real.log (w:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w from hw))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (interval hz ht hu) (by positivity))
  unfold invsum
  rw [mul_sum]
  refine sum_le_sum fun d h => ?_
  have h0 := hu d h
  refine (hs w d hw hwl h0.1 (h0.2.1.trans hz') (A.filter (d ∣ ·)) ?_).1.trans_eq ?_
  · intro n hn
    obtain ⟨ha',hd'⟩ := mem_filter.mp hn
    exact ⟨(ha n ha').1,(ha n ha').2.1,hd',(ha n ha').2.2⟩
  · ring

lemma sparse_cost {N w : ℕ} {Z T : ℝ} (hs : SieveAt N) (hr : 0 ≤ r N)
    (hi : invsum (insert 1 (ps N)) ≤ r N)
    (hw : 2 ≤ w) (hwN : w ≤ N) (hwl : Real.log (w:ℝ) ≤ (r N)^198)
    (hz : 0 < Z) (hz' : (w:ℝ)*Z ≤ (N:ℝ)^((3:ℝ)/5)) (ht : 1 ≤ T)
    (A : Finset ℕ) (D : ℕ → Finset ℕ)
    (ha : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ rough w (N-n) ∧ ¬two w n)
    (hd : ∀ n ∈ A, ∀ d ∈ D n, d ∣ n ∧ Squarefree d ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*T) :
    (∑ n ∈ A, ((D n).card:ℝ)) ≤
      2*r N*(((r N)^3*N/(Real.log w)^2) * ((2+Real.log T+2*Real.log w)/Real.log w)) := by
  let I := insert 1 (ps w)
  let G := cand N w Z (T*w)
  have hwt : (1:ℝ) < w := by exact_mod_cast (show 1 < w from hw)
  have hwl0 := Real.log_pos hwt
  have hw0 := zero_lt_one.trans hwt
  have hT0 : 0 < T := zero_lt_one.trans_le ht
  have hG (g : ℕ) (hg : g ∈ G) : 1 ≤ g ∧ (g:ℝ) ≤ Z ∧ Z ≤ (g:ℝ)*(T*w) ∧ rough w g := by
    have h := mem_filter.mp hg
    exact ⟨(mem_Icc.mp h.1).1,h.2⟩
  have hgSum := interval_rough hw hz (one_le_mul_of_one_le_of_one_le ht hwt.le) hG
  rw [Real.log_mul hT0.ne' hw0.ne',
    show 2 + (Real.log T + Real.log (w:ℝ)) + Real.log w = 2 + Real.log T + 2*Real.log w by ring] at hgSum
  have hI (p : ℕ) (hp : p ∈ I) : 1 ≤ p ∧ p ≤ w := by
    rcases mem_insert.mp hp with rfl | hp
    · omega
    exact mem_Icc.mp (mem_filter.mp hp).1
  have hsub : I ⊆ insert 1 (ps N) := by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact mem_insert_self _ _
    have hh := mem_filter.mp hp
    exact mem_insert_of_mem (mem_filter.mpr ⟨Icc_subset_Icc_right hwN hh.1,hh.2⟩)
  have hi' : invsum I ≤ r N :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hi
  have hIg (p : ℕ) (hp : p ∈ I) (g : ℕ) (hg : g ∈ G) :
      ((fiber A w (p*g)).card:ℝ) ≤
        (p:ℝ)⁻¹ * (((r N)^3*N/(Real.log w)^2) * (g:ℝ)⁻¹) := by
    have hpp := (hI p hp).1
    have hgg := (hG g hg).1
    have hpg : ((p*g:ℕ):ℝ) ≤ (N:ℝ)^((3:ℝ)/5) := by
      rw [Nat.cast_mul]
      exact (mul_le_mul (Nat.cast_le.mpr (hI p hp).2) (hG g hg).2.1 (Nat.cast_nonneg _) hw0.le).trans hz'
    have hu : ∀ n ∈ fiber A w (p*g), 1 ≤ n ∧ n ≤ N ∧ p*g ∣ n ∧ rough w (N-n) := by
      intro n hn
      obtain ⟨hn',hv,_⟩ := mem_filter.mp hn
      have hh := ha n hn'
      exact ⟨hh.1,hh.2.1,hv,hh.2.2.1⟩
    have hb := (hs w (p*g) hw hwl (Nat.mul_pos hpp hgg) hpg _ hu).2
      (fun _ hn => (mem_filter.mp hn).2.2)
    refine hb.trans_eq ?_
    rw [Nat.cast_mul,div_eq_mul_inv (N:ℝ),mul_inv]
    ring
  refine (sparse_count A N w Z T D hw ht (fun n hn =>
    ⟨(ha n hn).1,(ha n hn).2.1,(ha n hn).2.2.2⟩) hd).trans ?_
  calc
    _ ≤ 2 * ∑ p ∈ I, ∑ g ∈ G, (p:ℝ)⁻¹ * (((r N)^3*N/(Real.log w)^2) * (g:ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => sum_le_sum (hIg p hp)) (by norm_num)
    _ = 2 * invsum I * (((r N)^3*N/(Real.log w)^2) * invsum G) := by
      unfold invsum
      simp only [← mul_sum,← sum_mul,mul_assoc]
    _ ≤ _ := by
      have hG0 : 0 ≤ invsum G := sum_nonneg fun _ _ => by positivity
      have hi0 : 0 ≤ invsum I := sum_nonneg fun _ _ => by positivity
      have ht' := Real.log_nonneg ht
      gcongr
end ZRR
end

section
namespace ZRR
open Finset Filter
open scoped Classical

private lemma no_small {N w n : ℕ} (hn : n < N)
    (hc : ∀ p ∈ (N-n).primeFactors, N < p^3) (hw : (w:ℝ)^3 < N) :
    rough w (N-n) := by
  intro p hp hd
  have h := mem_filter.mp hp
  have hpw := (mem_Icc.mp h.1).2
  have hk := hc p (Nat.mem_primeFactors.mpr ⟨h.2,hd,by omega⟩)
  exact (not_lt.mpr ((Nat.pow_le_pow_left hpw 3).trans
    (show w^3 ≤ N by exact_mod_cast hw.le))) hk

private lemma near_info {N n w : ℕ} {Z : ℝ} (d : ℕ) (hd : d ∈ near N Z w n) :
    d ∣ n ∧ Squarefree d ∧ (d:ℝ) ≤ Z ∧ Z ≤ (d:ℝ)*(w:ℝ)^2 := by
  obtain ⟨h,h'⟩ := mem_filter.mp hd
  obtain ⟨hdn,hf,hs⟩ := mem_filter.mp h
  exact ⟨Nat.dvd_of_mem_divisors hdn,hf,hs,h'⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem moment :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Z : ℝ, 1 ≤ Z → Z ≤ (N:ℝ)^((501:ℝ)/1000) →
    ∀ A : Finset ℕ, (∀ n ∈ A, 1 ≤ n ∧ n < N ∧ ∀ p ∈ (N-n).primeFactors, N < p^3) →
    ∀ f : ℕ → ℝ,
    (∀ n ∈ A, f n ≤ ((goodD N Z n).card:ℝ)) →
    (∀ y : ℕ, (y:ℝ)^3 < N → ∀ n ∈ A, two y n →
      f n ≤ (Real.log y / Real.log N) * ((near N Z y n).card:ℝ)) →
    ∑ n ∈ A, f n ≤ 200 * (N:ℝ) / (r N)^204 := by
  filter_upwards [scales,sieves,prime_sum] with N hscale hsi hi
  intro hev Z hZ hZ' A hA f hbig hnear
  obtain ⟨hN,hr,hL,u,v,w,hu,huv,hvw,hw3,hprod,ha,ha',hb,hb',hc,hc'⟩ := hscale
  have hs : SieveAt N := hsi hev
  have hN1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog := Real.log_pos hN1
  have hr0 : 0 ≤ r N := by linarith
  have hr1 : 1 ≤ r N := by linarith
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hv1 : (1:ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hw1 : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hu0 : 0 < (u:ℝ) := zero_lt_one.trans_le hu1
  have hv0 : 0 < (v:ℝ) := zero_lt_one.trans_le hv1
  have hla := Real.log_nonneg hu1
  have hlb := Real.log_nonneg hv1
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  have hzN : Z ≤ (N:ℝ) := (hZ'.trans (Real.rpow_le_rpow_of_exponent_le hN1.le
    (by norm_num : (501:ℝ)/1000 ≤ 1))).trans (Real.rpow_one _).le
  have hz6 : Z ≤ (N:ℝ)^((3:ℝ)/5) :=
    hZ'.trans (Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num))
  have hW : w ≤ N := by
    have hw' : w^3 ≤ N := by exact_mod_cast hw3.le
    exact (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) w).trans hw'
  have hdim (y : ℕ) (hy : y ≤ w) : (y:ℝ)*Z ≤ (N:ℝ)^((3:ℝ)/5) :=
    (mul_le_mul (Nat.cast_le.mpr hy) hZ' hz.le (Nat.cast_nonneg _)).trans hprod
  have hcube (y : ℕ) (hy : y ≤ w) : (y:ℝ)^3 < N :=
    lt_of_le_of_lt (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hy) 3) hw3
  have hwl (y : ℕ) (hy : 2 ≤ y) (hyw : y ≤ w) : Real.log (y:ℝ) ≤ (r N)^198 :=
    (Real.log_le_log (by exact_mod_cast (show 0 < y by omega)) (Nat.cast_le.mpr hyw)).trans hc'
  have hrgh (n : ℕ) (hn : n ∈ A) (y : ℕ) (hy : y ≤ w) : rough y (N-n) :=
    no_small (hA n hn).2.1 (hA n hn).2.2 (hcube y hy)
  let V := A.filter (two v)
  let A₀ := V.filter (two u)
  let A₁ := V.filter (fun n => ¬ two u n)
  let A₂ := A.filter (fun n => ¬ two v n)
  have eq : (∑ n ∈ A, f n) = (∑ n ∈ A₀, f n) + (∑ n ∈ A₁, f n) + (∑ n ∈ A₂, f n) := by
    dsimp [A₀,A₁,A₂,V]
    rw [sum_filter_add_sum_filter_not,sum_filter_add_sum_filter_not]
  rw [eq]
  refine (add_le_add (add_le_add ?_ ?_) ?_).trans (numeric hr hL (Nat.cast_nonneg N) ha ha' hb hb' hc)
  · have hA₀ (n : ℕ) (hn : n ∈ A₀) := (mem_filter.mp (mem_filter.mp hn).1).1
    have hc₀ := ordinary_cost hs (by omega : 2 ≤ w) hc' hz hz6 (one_le_pow₀ hu1 (n:=2))
      A₀ (near N Z u)
      (fun n hn => ⟨(hA n (hA₀ n hn)).1,(hA n (hA₀ n hn)).2.1.le,hrgh n (hA₀ n hn) w le_rfl⟩)
      (fun _ _ d hd => ⟨(near_info d hd).1,(near_info d hd).2.2⟩)
    rw [Real.log_pow,Nat.cast_ofNat] at hc₀
    refine (sum_le_sum (fun n hn => hnear u (hcube u (huv.trans hvw)) n (hA₀ n hn)
      (mem_filter.mp hn).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hc₀ (by positivity)
  · have hA₁ (n : ℕ) (hn : n ∈ A₁) := (mem_filter.mp (mem_filter.mp hn).1).1
    have hc₁ := sparse_cost hs hr0 hi hu ((huv.trans hvw).trans hW) (hwl u hu (huv.trans hvw))
      hz (hdim u (huv.trans hvw)) (one_le_pow₀ hv1 (n:=2)) A₁ (near N Z v)
      (fun n hn => ⟨(hA n (hA₁ n hn)).1,(hA n (hA₁ n hn)).2.1.le,
        hrgh n (hA₁ n hn) u (huv.trans hvw),(mem_filter.mp hn).2⟩)
      (fun _ _ d hd => near_info d hd)
    rw [Real.log_pow,Nat.cast_ofNat] at hc₁
    refine (sum_le_sum (fun n hn => hnear v (hcube v hvw) n (hA₁ n hn)
      (mem_filter.mp (mem_filter.mp hn).1).2)).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hc₁ (by positivity)
  · have hA₂ (n : ℕ) (hn : n ∈ A₂) := (mem_filter.mp hn).1
    refine (sum_le_sum (fun n hn => hbig n (hA₂ n hn))).trans ?_
    refine sparse_cost hs hr0 hi (hu.trans huv) (hvw.trans hW) (hwl v (hu.trans huv) hvw)
      hz (hdim v hvw) hN1.le A₂ (goodD N Z)
      (fun n hn => ⟨(hA n (hA₂ n hn)).1,(hA n (hA₂ n hn)).2.1.le,
        hrgh n (hA₂ n hn) v hvw,(mem_filter.mp hn).2⟩) ?_
    intro n hn d hd
    obtain ⟨hdn,hf,hle⟩ := mem_filter.mp hd
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hdn
    exact ⟨Nat.dvd_of_mem_divisors hdn,hf,hle,hzN.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hd1)⟩
end ZRR
end

section
namespace ZRR.Weighted

open Finset ArithmeticFunction

noncomputable def sw (N : ℕ) (Z : ℝ) (C : ℕ → ℝ) (n : ℕ) :=
  ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d:ℝ) * C d *
    max (Real.log (Z/(d:ℝ))/Real.log (N:ℝ)) 0

private noncomputable def pDelta (p : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if p ∣ d then 0 else f d - f (p*d)

/-- Pair off divisors d and p*d. The terms at multiples of p² vanish. -/
private lemma split_prime {p n : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n)
    (f : ℕ → ℝ) :
    (∑ d ∈ n.divisors, (moebius d : ℝ) * f d) =
      ∑ d ∈ n.divisors, (moebius d : ℝ) * pDelta p f d := by
  let S := n.divisors.filter fun d => ¬p ∣ d
  let T := n.divisors.filter fun d => p ∣ d
  have sub : S.image (p * ·) ⊆ T := by
    intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    obtain ⟨hd,hpd⟩ := mem_filter.mp hd
    have hc := hp.coprime_iff_not_dvd.mpr hpd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hc.mul_dvd_of_dvd_of_dvd hpn (Nat.dvd_of_mem_divisors hd),hn.ne'⟩,dvd_mul_right _ _⟩
  have pair : (∑ b ∈ T, (moebius b : ℝ) * f b) =
      ∑ d ∈ S, -((moebius d : ℝ) * f (p*d)) := by
    have red : (∑ b ∈ S.image (p * ·), (moebius b : ℝ) * f b) =
        ∑ b ∈ T, (moebius b : ℝ) * f b := by
      refine sum_subset sub ?_
      intro b hb hmiss
      obtain ⟨hb,hpb⟩ := mem_filter.mp hb
      obtain ⟨d,rfl⟩ := hpb
      have hpd : p ∣ d := by
        by_contra h
        apply hmiss
        have hdn := (dvd_mul_left d p).trans (Nat.dvd_of_mem_divisors hb)
        exact mem_image.mpr ⟨d,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdn,hn.ne'⟩,h⟩,rfl⟩
      have hns : ¬Squarefree (p*d) := by
        intro hs
        exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (mul_dvd_mul (dvd_refl p) hpd)
      simp [moebius_eq_zero_of_not_squarefree hns]
    rw [← red,sum_image]
    · refine sum_congr rfl ?_
      intro d hd
      have hc := hp.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2
      rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime hp]
      simp
    exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  calc
    _ = (∑ d ∈ S, (moebius d : ℝ) * f d) + (∑ b ∈ T, (moebius b : ℝ) * f b) :=
      (sum_filter_not_add_sum_filter n.divisors (fun b => p ∣ b) _).symm
    _ = ∑ d ∈ S, (moebius d : ℝ) * pDelta p f d := by
      rw [pair, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro d hd
      rw [pDelta,ite_eq_right (mem_filter.mp hd).2,mul_sub,sub_eq_add_neg]
    _ = _ := by
      refine sum_subset (filter_subset _ _) ?_
      intro d hd hmiss
      have hpd : p ∣ d := by
        by_contra h
        exact hmiss (mem_filter.mpr ⟨hd,h⟩)
      simp [pDelta,hpd]

private lemma sqfree_bound {n : ℕ} (s : Finset ℕ) (hs : s ⊆ n.divisors) (f : ℕ → ℝ)
    (hsq : ∀ d ∈ s, Squarefree d) (B : ℝ) (h : ∀ d ∈ n.divisors, Squarefree d → |f d| ≤ B ∧ (d ∉ s → f d = 0)) :
    |∑ d ∈ n.divisors, (moebius d:ℝ) * f d| ≤ B * (s.card:ℝ) := by
  have hred : (∑ d ∈ s, (moebius d:ℝ) * f d) =
      ∑ d ∈ n.divisors, (moebius d:ℝ) * f d := by
    refine sum_subset hs ?_
    intro d hd hmiss
    by_cases hsq : Squarefree d
    · rw [(h d hd hsq).2 hmiss,mul_zero]
    simp [moebius_eq_zero_of_not_squarefree hsq]
  rw [← hred]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_comm B,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  rw [abs_mul]
  have hm : |(moebius d:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=d))
  exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (h d (hs hd) (hsq d hd)).1

private noncomputable def clip (L Z : ℝ) (d : ℕ) :=
  max (Real.log (Z/(d:ℝ))/L) 0

private lemma clip_zero {L Z : ℝ} {d : ℕ} (hL : 0 < L) (hZ : 0 < Z) (hd : 0 < d)
    (h : Z ≤ (d:ℝ)) : clip L Z d = 0 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_nonpos (div_nonneg hZ.le hd'.le) ((div_le_one hd').mpr h)
  exact max_eq_right (div_nonpos_of_nonpos_of_nonneg hlog hL.le)

private lemma clip_step {L Z : ℝ} {d p : ℕ} (hL : 0 < L) (hZ : 0 < Z)
    (hd : 0 < d) (hp : 0 < p) :
    0 ≤ clip L Z d - clip L Z (p*d) ∧
    clip L Z d - clip L Z (p*d) ≤ Real.log p/L ∧
    (((p*d:ℕ):ℝ) ≤ Z → clip L Z d - clip L Z (p*d) = Real.log p/L) := by
  let x := Real.log (Z/(d:ℝ))/L
  let a := Real.log p/L
  have ha : 0 ≤ a := div_nonneg (Real.log_natCast_nonneg p) hL.le
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hpd : (0:ℝ) < ((p*d:ℕ):ℝ) := by positivity
  have he : Real.log (Z/((p*d:ℕ):ℝ))/L = x-a := by
    unfold x a
    rw [Real.log_div hZ.ne' hpd.ne', Real.log_div hZ.ne' hd'.ne',
      Nat.cast_mul, Real.log_mul hp'.ne' hd'.ne']
    ring
  change 0 ≤ max x 0 - max (Real.log (Z/((p*d:ℕ):ℝ))/L) 0 ∧
    max x 0 - max (Real.log (Z/((p*d:ℕ):ℝ))/L) 0 ≤ a ∧
    (((p*d:ℕ):ℝ) ≤ Z → max x 0 - max (Real.log (Z/((p*d:ℕ):ℝ))/L) 0 = a)
  rw [he]
  refine ⟨sub_nonneg.mpr (max_le_max (sub_le_self _ ha) le_rfl),?_,?_⟩
  · have hu : max x 0 ≤ a + max (x-a) 0 :=
      max_le (by linarith [le_max_left (x-a) (0:ℝ)]) (add_nonneg ha (le_max_right _ _))
    linarith
  intro h
  have he' : 0 ≤ x-a := he ▸ div_nonneg (Real.log_nonneg ((one_le_div hpd).mpr h)) hL.le
  rw [max_eq_left he', max_eq_left (show 0 ≤ x by linarith)]
  ring

private lemma pair_delta {p q : ℕ} (hc : p.Coprime q) (f : ℕ → ℝ) (d : ℕ) :
    pDelta q (pDelta p f) d =
    if p ∣ d ∨ q ∣ d then 0 else (f d - f (p*d)) - (f (q*d) - f (p*(q*d))) := by
  by_cases hp : p ∣ d <;> by_cases hq : q ∣ d <;>
    simp [pDelta,hc.dvd_mul_left,hp,hq]

private lemma sw_normalized (N n : ℕ) (Z : ℝ) (C : ℕ → ℝ) :
    |sw N Z C n|/5 =
    |∑ d ∈ n.divisors, (moebius d:ℝ) * (C d / 5 * clip (Real.log N) Z d)| := by
  rw [show |sw N Z C n|/5 = |sw N Z C n / 5| by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<5)]]
  unfold sw clip
  rw [sum_div]
  apply congrArg abs
  exact sum_congr rfl fun _ _ => by ring

-- Invariance makes multiplication by C commute with each prime difference.
private lemma delta_scale {w p : ℕ} (hp : p ∈ ps w) (C f : ℕ → ℝ)
    (hsmall : ∀ p ∈ ps w, ∀ d : ℕ, 0 < d → C (p*d) = C d) :
    pDelta p (fun d => C d / 5 * f d) = fun d => C d / 5 * pDelta p f d := by
  funext d
  by_cases h : p ∣ d
  · simp [pDelta,h]
  have hd : 0 < d := Nat.pos_of_ne_zero (fun he => h (he.symm ▸ dvd_zero _))
  simp only [pDelta,ite_eq_right h,hsmall p hp d hd,mul_sub]

private lemma weighted_bound {N n : ℕ} {Z B : ℝ} {C f : ℕ → ℝ} (s : Finset ℕ)
    (hs : s ⊆ goodD N Z n) (hC : ∀ d ∈ goodD N Z n, |C d| ≤ 5) (hB : 0 ≤ B)
    (h : ∀ d ∈ n.divisors, Squarefree d → |f d| ≤ B ∧ (d ∉ s → f d = 0)) :
    |∑ d ∈ n.divisors, (moebius d:ℝ) * (C d / 5 * f d)| ≤ B * (s.card:ℝ) := by
  refine sqfree_bound s (fun d hd => (mem_filter.mp (hs hd)).1) _
    (fun d hd => (mem_filter.mp (hs hd)).2.1) _ ?_
  intro d hd hsq
  obtain ⟨hb,hz⟩ := h d hd hsq
  by_cases hds : d ∈ s
  · have hc : |C d / 5| ≤ 1 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<5),div_le_one (by norm_num : (0:ℝ)<5)]
      exact hC d (hs hds)
    rw [abs_mul]
    exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hc).trans hb,fun h' => (h' hds).elim⟩
  · simp [hz hds,hB]

/-- Two small prime factors confine the sum to a short range of divisors. -/
theorem diff {N w n : ℕ} {Z : ℝ} (hN : 1 < N) (hn : 0 < n) (hZ : 0 < Z)
    (hp : two w n) (C : ℕ → ℝ) (hC : ∀ d ∈ goodD N Z n, |C d| ≤ 5)
    (hsmall : ∀ p ∈ ps w, ∀ d : ℕ, 0 < d → C (p*d) = C d) :
    |sw N Z C n|/5 ≤ (Real.log (w:ℝ)/Real.log (N:ℝ)) * ((near N Z w n).card:ℝ) := by
  obtain ⟨p,hp,q,hq,hpq,hpn,hqn⟩ := hp
  obtain ⟨ip,pp⟩ := mem_filter.mp hp
  obtain ⟨iq,pq⟩ := mem_filter.mp hq
  have hpw := (mem_Icc.mp ip).2
  have hqw := (mem_Icc.mp iq).2
  have hc := (Nat.coprime_primes pp pq).mpr hpq
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  have hw : 0 ≤ Real.log w / L := div_nonneg (Real.log_natCast_nonneg _) hL.le
  have hple : Real.log p / L ≤ Real.log w / L :=
    div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast pp.pos)
      (by exact_mod_cast hpw)) hL.le
  rw [sw_normalized,split_prime hn pp hpn,delta_scale hp C _ hsmall,
    split_prime hn pq hqn,delta_scale hq C _ hsmall]
  refine weighted_bound (near N Z w n) (filter_subset _ _) hC hw ?_
  intro d hd hs
  rw [pair_delta hc]
  split
  · exact ⟨by rw [abs_zero]; exact hw,fun _ => rfl⟩
  have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
  have hq0 := Nat.mul_pos pq.pos hd0
  have hp0 := Nat.mul_pos pp.pos hd0
  have hpq0 := Nat.mul_pos pp.pos hq0
  obtain ⟨h1,h2,h3⟩ := clip_step hL hZ hd0 pp.pos
  obtain ⟨h4,h5,h6⟩ := clip_step hL hZ hq0 pp.pos
  constructor
  · apply le_trans _ hple
    rw [abs_le]
    constructor <;> linarith
  intro hmiss
  by_cases hdZ : (d:ℝ) ≤ Z
  · have hlow : (d:ℝ) * (w:ℝ)^2 < Z := by
      by_contra! h
      exact hmiss (mem_filter.mpr ⟨mem_filter.mpr ⟨hd,hs,hdZ⟩,h⟩)
    have hq1 : d ≤ q*d := Nat.le_mul_of_pos_left _ pq.pos
    have hpqle : p*(q*d) ≤ d * w^2 := by
      calc
        _ = d * (p*q) := by ring
        _ ≤ d * (w*w) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpw hqw)
        _ = _ := by ring
    have hpqZ : ((p*(q*d):ℕ):ℝ) ≤ Z :=
      le_trans (by exact_mod_cast hpqle : ((p*(q*d):ℕ):ℝ) ≤ (d:ℝ) * (w:ℝ)^2) hlow.le
    have hpZ : ((p*d:ℕ):ℝ) ≤ Z := le_trans (by exact_mod_cast Nat.mul_le_mul_left p hq1) hpqZ
    rw [h3 hpZ,h6 hpqZ,sub_self]
  have above (b : ℕ) (hb : 0 < b) (hle : d ≤ b) : clip L Z b = 0 :=
    clip_zero hL hZ hb ((le_of_not_ge hdZ).trans (by exact_mod_cast hle))
  have hqd := Nat.le_mul_of_pos_left d pq.pos
  rw [above d hd0 le_rfl,above (p*d) hp0 (Nat.le_mul_of_pos_left _ pp.pos),
    above (q*d) hq0 hqd,above (p*(q*d)) hpq0 (hqd.trans (Nat.le_mul_of_pos_left _ pp.pos))]
  norm_num

theorem trivial_sh {N n : ℕ} {Z : ℝ} (hN : 1 < N) (hn : 0 < n)
    (hZ : 0 < Z) (hZN : Z ≤ (N:ℝ)) (C : ℕ → ℝ) (hC : ∀ d ∈ goodD N Z n, |C d| ≤ 5) :
    |sw N Z C n|/5 ≤ ((goodD N Z n).card:ℝ) := by
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hN)
  rw [sw_normalized,← one_mul ((goodD N Z n).card:ℝ)]
  refine weighted_bound (goodD N Z n) (Subset.refl _) hC zero_le_one ?_
  intro d hd hs
  have hd0 := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hn
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  constructor
  · unfold clip
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ zero_le_one
    rw [div_le_iff₀ hL,one_mul]
    exact Real.log_le_log (by positivity) ((div_le_self hZ.le hd1).trans hZN)
  intro hmiss
  apply clip_zero hL hZ hd0
  by_contra! h
  exact hmiss (mem_filter.mpr ⟨hd,hs,h.le⟩)

end ZRR.Weighted
end

section
namespace ZRR
open Finset

theorem marks {N : ℕ} {Z c : ℝ} (hN : 1 < N) (hz : Z ≤ (N:ℝ)^((501:ℝ)/1000))
    (hc : c ≤ 1/2) :
    let L := Real.log (N : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    (∀ n : ℕ, ∀ d ∈ goodD N Z n, |C d| ≤ 5) ∧
    (∀ w : ℕ, (w:ℝ)^3 < N → ∀ p ∈ ps w, ∀ d : ℕ, 0 < d → C (p*d) = C d) := by
  classical
  intro L A h C
  have hN1 : 1 < (N:ℝ) := by exact_mod_cast hN
  have hN0 : 0 < (N:ℝ) := zero_lt_one.trans hN1
  have hLp : 0 < L := Real.log_pos hN1
  constructor
  · intro n e he
    obtain ⟨hed,-,heZ⟩ := mem_filter.mp he
    have he1 := Nat.pos_of_mem_divisors hed
    have he0 : (0:ℝ) < e := by exact_mod_cast he1
    have heL : Real.log e ≤ (2/3) * L := by
      refine (Real.log_le_log he0 (heZ.trans hz)).trans ?_
      rw [Real.log_rpow hN0]
      exact mul_le_mul_of_nonneg_right (by norm_num) hLp.le
    have haux (r : ℕ) (hr : r ∈ A e) : 0 ≤ h r ∧ h r * L ≤ 6 * Real.log r := by
      obtain ⟨hrp,hr3,hrc⟩ := mem_filter.mp hr
      have hr0 : 0 < (r:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hrp).pos
      have hlow := Real.log_le_log hN0 (by exact_mod_cast hr3.le : (N:ℝ) ≤ (r:ℝ)^3)
      rw [Real.log_pow] at hlow
      norm_num at hlow
      have hupp := Real.log_le_log hr0 hrc
      rw [Real.log_rpow hN0] at hupp
      have hp : (1:ℝ)/2 ≤ 1 - Real.log r/L := by
        have hb : Real.log r / L ≤ c := (div_le_iff₀ hLp).mpr hupp
        linarith
      have hh : h r ≤ 2 :=
        (one_div_le_one_div_of_le (by norm_num) hp).trans (by norm_num)
      refine ⟨div_nonneg zero_le_one (by linarith), ?_⟩
      have hl : L ≤ 3 * Real.log r := hlow
      linarith [mul_le_mul_of_nonneg_right hh hLp.le]
    have hprod : (∏ r ∈ A e, r) ≤ e := by
      have hsub : A e ⊆ e.primeFactors := filter_subset _ _
      exact Nat.le_of_dvd he1 ((prod_dvd_prod_of_subset _ _ (fun r : ℕ => r) hsub).trans
        (Nat.prod_primeFactors_dvd e))
    have hsum : (∑ r ∈ A e, Real.log r) ≤ Real.log e := by
      have hnz (r : ℕ) (hr : r ∈ A e) : 0 < (r:ℝ) := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1).pos
      rw [← Real.log_prod (fun r hr => (hnz r hr).ne')]
      exact Real.log_le_log (prod_pos hnz) (by rw [← Nat.cast_prod]; exact_mod_cast hprod)
    have hc0 : 0 ≤ C e := add_nonneg zero_le_one (sum_nonneg fun r hr => (haux r hr).1)
    rw [abs_of_nonneg hc0]
    apply le_of_mul_le_mul_right _ hLp
    unfold C
    rw [add_mul,one_mul,sum_mul]
    have hh := sum_le_sum (s := A e) (fun r hr => (haux r hr).2)
    rw [← mul_sum] at hh
    linarith
  · intro w hw p hp d hd
    obtain ⟨hpi,hpp⟩ := mem_filter.mp hp
    have hw' : w^3 < N := by exact_mod_cast hw
    have hp3 : p^3 < N := (Nat.pow_le_pow_left (mem_Icc.mp hpi).2 3).trans_lt hw'
    have heq : A (p*d) = A d := by
      unfold A
      rw [Nat.primeFactors_mul hpp.ne_zero hd.ne', hpp.primeFactors]
      ext r
      simp only [mem_filter, mem_union, mem_singleton]
      constructor
      · rintro ⟨hr | hr,h3,hc'⟩
        · subst r
          exact (h3.not_ge hp3.le).elim
        · exact ⟨hr,h3,hc'⟩
      · rintro ⟨hr,h3,hc'⟩
        exact ⟨Or.inr hr,h3,hc'⟩
    unfold C
    rw [heq]

end ZRR
end

section
namespace ZRR
open Filter

theorem abs_left :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ Z c : ℝ, 1 ≤ Z → Z ≤ (N:ℝ)^((501:ℝ)/1000) →
    c ≤ 1/2 → ∀ A : Finset ℕ, (∀ n ∈ A, 1 ≤ n ∧ n < N ∧ ∀ p ∈ (N-n).primeFactors, N < p^3) →
    let L := Real.log (N : ℝ)
    let marks := fun n : ℕ => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h := fun r : ℕ => 1/(1-Real.log r/L)
    let C := fun n : ℕ => 1 + ∑ r ∈ marks n, h r
    (∑ n ∈ A, |Weighted.sw N Z C n|) ≤ 1000 * (N:ℝ) / (r N)^204 := by
  filter_upwards [moment,eventually_ge_atTop 2] with N hm hn
  intro he Z c hz hz' hc A hA L ma h C
  have hn1 : 1 < (N:ℝ) := by exact_mod_cast hn
  have hzN : Z ≤ (N:ℝ) := (hz'.trans (Real.rpow_le_rpow_of_exponent_le hn1.le
    (by norm_num : (501:ℝ)/1000 ≤ 1))).trans (Real.rpow_one _).le
  have hz0 := zero_lt_one.trans_le hz
  have hC := ZRR.marks hn hz' hc
  have hsm := hm he Z hz hz' A hA (fun n => |Weighted.sw N Z C n|/5)
    (fun n h' => Weighted.trivial_sh hn (hA n h').1 hz0 hzN C (hC.1 n))
    (fun y hy n h' ht => Weighted.diff hn (hA n h').1 hz0 ht C (hC.1 n) (hC.2 y hy))
  rw [← Finset.sum_div,div_le_iff₀ (by norm_num : (0:ℝ)<5)] at hsm
  exact hsm.trans_eq (by ring)
end ZRR
end

section
open Finset Filter

namespace ZPair

private lemma left_cost {N n : ℕ} {c : ℝ} (hN : 1 < N) (hc : c ≤ 1/2)
    (hn : 0 < n) (hle : n ≤ N) : |cost N c (Real.log N) n| ≤ 5 := by
  have h := (abs_sum_le_sum_abs (wt (Real.log N)) (ma N c n)).trans
    (sum_le_sum (fun _ hr => wt_bound hN hc hr))
  rw [sum_const,nsmul_eq_mul] at h
  have hcard : ((ma N c n).card:ℝ) ≤ 2 := by exact_mod_cast ma_card c hn hle
  unfold cost
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  linarith

private lemma left_sum {N : ℕ} {X : Finset ℕ} {Z c ρ D : ℝ}
    (hZ : 0 < Z) (hz : Z ≤ N) (hρ : 0 ≤ ρ) (hD : 0 < D)
    (hdiv : ∀ n : ℕ, 0 < n → (n.divisors.card:ℝ) ≤ D * (n:ℝ)^((1:ℝ)/12))
    (hX : ∀ x ∈ X, Mid N c ρ x ∧ Mid N c ρ (N-x)) :
    let L := Real.log (N:ℝ)
    let U := fun _ : ℕ => (1:ℝ)
    let C := cost N c L
    |(∑ x ∈ X, tr L Z U x * sh L Z C (N-x)) -
     (∑ x ∈ X, pr x * sh L Z C (N-x))| ≤
      3 * ρ * (∑ x ∈ X, pr x * |sh L Z C (N-x)|) +
        35 * D * (N:ℝ)^((1:ℝ)/12) * ((exset N).card:ℝ) := by
  intro L U C
  have hp (x : ℕ) : 0 ≤ pr x := by unfold pr; split <;> norm_num
  refine error_sum hD hρ (tr L Z U) pr (sh L Z C)
    (fun x => pr x * |sh L Z C (N-x)|)
    (fun x hx => ⟨(hX x hx).1.hn,(hX x hx).1.hle⟩)
    (fun x _ => mul_nonneg (hp x) (abs_nonneg _)) ?_ ?_ ?_
  · intro x hx hgood
    rw [abs_mul, ← mul_assoc (3*ρ)]
    have h := ((hX x hx).1.reg_one hgood hZ).2
    have h' : ρ * pr x ≤ 3 * ρ * pr x := mul_le_mul_of_nonneg_right (by linarith) (hp x)
    exact mul_le_mul_of_nonneg_right (h.trans h') (abs_nonneg _)
  · intro x hx
    have m := (hX x hx).1
    have h1 : |tr L Z U x| ≤ 1 := by
      unfold U
      rw [tr_one _ m.hn hZ]
      exact vm_bound m.hN m.h0 m.hle
    have h2 : |pr x| ≤ 1 := by unfold pr; split <;> norm_num
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)
  intro x hx
  have m := (hX x hx).2
  refine sh_bound m.hN m.h0 m.hle hD (hdiv _ m.h0) hZ hz ?_
  intro d hd
  exact left_cost m.hN m.hc (Nat.pos_of_mem_divisors hd)
    ((Nat.le_of_dvd m.h0 (Nat.dvd_of_mem_divisors hd)).trans m.hle)

private lemma left_mass {N : ℕ} {c ρ Z : ℝ} {X : Finset ℕ}
    (hX : ∀ x ∈ X, Mid N c ρ x ∧ Mid N c ρ (N-x))
    (habs : ∀ A : Finset ℕ,
      (∀ n ∈ A, 1 ≤ n ∧ n < N ∧ ∀ p ∈ (N-n).primeFactors, N < p^3) →
      (∑ n ∈ A, |ZRR.Weighted.sw N Z (cost N c (Real.log N)) n|) ≤
        1000 * (N:ℝ) / (ZRR.r N)^204) :
    (∑ x ∈ X, pr x * |sh (Real.log N) Z (cost N c (Real.log N)) (N-x)|) ≤
      2 * (1000 * (N:ℝ) / (ZRR.r N)^204) := by
  classical
  let Y := X.filter Nat.Prime
  let A := Y.image (N - ·)
  have hA : ∀ n ∈ A, 1 ≤ n ∧ n < N ∧ ∀ p ∈ (N-n).primeFactors, N < p^3 := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    obtain ⟨mx,my⟩ := hX x hx
    have hx' := mx.hn
    have hy' := my.hn
    rw [Nat.sub_sub_self mx.hle]
    exact ⟨by omega,by omega,mx.pr_rough hp⟩
  have hi : Set.InjOn (fun x => N-x) (↑Y : Set ℕ) := by
    intro x hx y hy he
    have h1 := (hX x (mem_filter.mp hx).1).1.hle
    have h2 := (hX y (mem_filter.mp hy).1).1.hle
    exact (Nat.sub_sub_self h1).symm.trans ((congrArg (N-·) he).trans (Nat.sub_sub_self h2))
  have hsum := habs A hA
  unfold A at hsum
  rw [sum_image hi] at hsum
  have hs : (∑ x ∈ X, pr x * |sh (Real.log N) Z (cost N c (Real.log N)) (N-x)|) =
      ∑ x ∈ Y, |ZRR.Weighted.sw N Z (cost N c (Real.log N)) (N-x)| := by
    unfold Y
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro x hx
    by_cases hp : x.Prime <;> simp [pr,hp,sh,ZRR.Weighted.sw]
  exact hs.le.trans (hsum.trans (le_mul_of_one_le_left (by positivity) (by norm_num)))

set_option maxRecDepth 4096 in
private lemma left_norm {N : ℕ} {M S : ℝ}
    (hl : 0 < Real.log N) (hm : 0 < M) (hM : (N:ℝ) / (Real.log N)^2 ≤ M)
    (hs : S ≤ 2 * (1000 * (N:ℝ) / (ZRR.r N)^204)) :
    S / M ≤ 2000 * (ZRR.r N)^196 := by
  have hr : 0 < ZRR.r N := Real.rpow_pos_of_pos hl _
  have he : (ZRR.r N)^200 = Real.log (N:ℝ) := by
    unfold ZRR.r
    simpa only [Nat.cast_ofNat, one_div] using
      Real.rpow_inv_natCast_pow hl.le (by norm_num : (200:ℕ) ≠ 0)
  rw [div_le_iff₀ hm]
  refine hs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hM
    (show 0 ≤ 2000 * (ZRR.r N)^196 by positivity))
  rw [← he,← mul_div_assoc,← mul_div_assoc]
  exact le_of_eq ((div_eq_div_iff (by positivity) (by positivity)).mpr (by ring))

end ZPair

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem ZPair.realLeft_of_abs
    (habs : ∀ᶠ N : ℕ in Filter.atTop, Even N → ∀ Z c : ℝ, 1 ≤ Z →
      Z ≤ (N:ℝ)^((501:ℝ)/1000) → c ≤ 1/2 → ∀ A : Finset ℕ,
      (∀ n ∈ A, 1 ≤ n ∧ n < N ∧ ∀ p ∈ (N-n).primeFactors, N < p^3) →
      let L := Real.log (N : ℝ)
      let marks : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
      let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
      let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ marks n, h r
      (∑ n ∈ A, |ZRR.Weighted.sw N Z C n|) ≤ 1000 * (N:ℝ) / (ZRR.r N)^204)
    (htiny : ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in Filter.atTop,
      let L := Real.log (N:ℝ)
      let ρ := 300 * Real.log L / L
      3 * ρ * (2000 * (ZRR.r N)^196) ≤ η/2) :
    (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (T U) (S Z C) - br P (S Z C)| ≤ η) := by
  classical
  intro δ hd hd' ε he he' η hη
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (habs.and (htiny η hη))
  obtain ⟨D,hD,hdiv⟩ := Conjectures.Goldbach.DivisorCountSubpower ((1:ℝ)/12) (by norm_num)
  obtain ⟨n₁,h₁⟩ := ZPair.threshold8 δ η 1 D hd hd' hη zero_lt_one hD
  refine ⟨max n₀ n₁,?_⟩
  intro N hN hev L c Z σ M lo X br μ A h C U P t S T
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hN
  let ρ := 300 * Real.log L / L
  obtain ⟨hn,hρ,hsq,hcube,hbig,hlog,_,herr⟩ := h₁ N hn₁
  have h1 : 1 < N := by omega
  have hnr : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnr1 : (1:ℝ) ≤ N := by exact_mod_cast h1.le
  have hl : 0 < L := Real.log_pos (by exact_mod_cast h1)
  have hz : 0 < Z := Real.rpow_pos_of_pos hnr _
  have hz' : Z ≤ N := (Real.rpow_le_rpow_of_exponent_le hnr1
    (show ((1:ℝ)/2 + ε) ≤ 1 by linarith)).trans (Real.rpow_one _).le
  have hσ : 1 ≤ σ := ZThin.sigma N
  have hlo : 0 < lo := div_pos hnr (pow_pos hl _)
  have hm : 0 < M := div_pos (mul_pos (zero_lt_one.trans_le hσ) hnr) (pow_pos hl _)
  have hmid (n : ℕ) (hn' : 1 < n) (hle : n ≤ N) (hlo' : lo ≤ n) : ZPair.Mid N c ρ n := by
    refine ⟨h1,by unfold c; linarith,hρ,hn',hle,hbig.trans_le hlo',hsq.trans_le hlo',
      hcube.trans_le hlo',?_⟩
    exact hlog.ge.trans (div_le_div_of_nonneg_right (Real.log_le_log hlo hlo') hl.le)
  have hpair : ∀ x ∈ X, ZPair.Mid N c ρ x ∧ ZPair.Mid N c ρ (N-x) := by
    intro x hx
    obtain ⟨hs,_,ha,hb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlx,hux⟩ := Finset.mem_Icc.mp hs
    exact ⟨hmid x hlx (by omega) ha,hmid (N-x) (by omega) (Nat.sub_le _ _) hb⟩
  have hM : (N:ℝ) / L^2 ≤ M := by
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact le_mul_of_one_le_left hnr.le hσ
  have hexc : ((ZPair.exset N).card:ℝ) ≤ 10 * (N:ℝ)^((5:ℝ)/6) * L := ZPair.exc N hn
  have hexc' := ZPair.exsmall hnr hD hη hM hexc herr
  have hz1 : 1 ≤ Z := Real.one_le_rpow hnr1 (by positivity)
  have hz2 : Z ≤ (N:ℝ)^((501:ℝ)/1000) :=
    Real.rpow_le_rpow_of_exponent_le hnr1 (by linarith)
  obtain ⟨habsN,hmass⟩ := h₀ N hn₀
  have hK' := ZPair.left_norm hl hm hM
    (ZPair.left_mass hpair (habsN hev Z c hz1 hz2 (by unfold c; linarith)))
  exact ZPair.norm_err hm hρ (ZPair.left_sum hz hz' hρ hD hdiv hpair) hK' hmass hexc'
end

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.SurplusAffineRealLeft : (by
  classical
  exact
    ∀ δ : ℝ, 0 < δ → δ < 1/20 → ∀ ε : ℝ, 0 < ε → ε < 1/1000 →
    ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let L := Real.log (N : ℝ)
    let c : ℝ := 1/2 - δ
    let Z := (N : ℝ) ^ ((1:ℝ)/2 + ε)
    let σ := 2 * (∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1) * ∏ p ∈ N.primeFactors.filter (2 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
    let M := σ * (N : ℝ) / L^2
    let lo := (N : ℝ)/L^300
    let X := (Finset.Icc (2:ℕ) (N-2)).filter fun (x : ℕ) => x.Coprime N ∧ lo ≤ (x:ℝ) ∧ lo ≤ ((N-x:ℕ):ℝ)
    let br : (ℕ → ℝ) → (ℕ → ℝ) → ℝ := fun f g => (∑ x ∈ X, f x * g (N-x)) / M
    let μ : ℕ → ℝ := fun d => (ArithmeticFunction.moebius d : ℝ)
    let A : ℕ → Finset ℕ := fun n => n.primeFactors.filter fun r => N < r^3 ∧ (r:ℝ) ≤ (N:ℝ)^c
    let h : ℕ → ℝ := fun r => 1/(1-Real.log r/L)
    let C : ℕ → ℝ := fun n => 1 + ∑ r ∈ A n, h r
    let U : ℕ → ℝ := fun _ => 1
    let P : ℕ → ℝ := fun n => if n.Prime then 1 else 0
    let t : ℝ → ℕ → ℝ := fun V d => Real.log (V/(d:ℝ))/L
    let S : ℝ → (ℕ → ℝ) → ℕ → ℝ := fun V f n => ∑ d ∈ n.divisors, μ d * f d * max (t V d) 0
    let T : (ℕ → ℝ) → ℕ → ℝ := fun f n => ∑ d ∈ n.divisors, μ d * f d * t Z d
    |br (T U) (S Z C) - br P (S Z C)| ≤ η) := by
  exact ZPair.realLeft_of_abs ZRR.abs_left ZRR.tiny
