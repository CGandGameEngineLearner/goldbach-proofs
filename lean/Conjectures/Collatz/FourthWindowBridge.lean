import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Conjectures.Collatz.FourthFibreDecay
import Mathlib.Data.Nat.Log
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Max
import Conjectures.Collatz.ReturnLayer
import Mathlib.Analysis.SpecificLimits.Normed

namespace FourthLift
open Finset

def per (r x : ℕ) := 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ R p x = x
noncomputable instance (r x : ℕ) : Decidable (per r x) := Classical.propDecidable _
def entry (r y : ℕ) := per r (R 2 y) ∧ ¬ per r (R 1 y)
noncomputable instance (r y : ℕ) : Decidable (entry r y) := Classical.propDecidable _
noncomputable def table (r n : ℕ) := (I (2*n)).filter fun x => entry r (R (2*n) x)
def pairs (n : ℕ) (A : Finset ℕ) := ((A ×ˢ A).filter fun p => tag n p.1 = tag n p.2).card
def sizeAt (m : ℕ) := 400*(3^m)^2
def goodDates := ∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∃ m : ℕ, L ≤ m ∧ m ≤ 2 * L ∧
  4 ^ m * (table (3^m) (sizeAt m)).card ^ 2 ≤
    C * 5 ^ m * pairs (sizeAt m) (table (3^m) (sizeAt m))

theorem inTable (r n x : ℕ) : x ∈ table r n ↔ x ∈ I (2*n) ∧ entry r (R (2*n) x) :=
  mem_filter

end FourthLift


namespace FourthLift
open Finset

private noncomputable def counts (n : ℕ) (A : Finset ℕ) (v : ℕ × ℕ) : ℝ :=
  (A.filter fun x => tag n x = v).card

private theorem pairsSum (n : ℕ) (A : Finset ℕ) (L : Finset (ℕ × ℕ))
    (H : ∀ x ∈ A, tag n x ∈ L) :
    (pairs n A : ℝ) = ∑ v ∈ L, (counts n A v)^2 := by
  rw [pairs, natCast_card_filter, sum_product, ← sum_fiberwise_of_maps_to (g := tag n) H]
  refine sum_congr rfl fun v _ => ?_
  rw [pow_two, counts, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_boole]
  simp only [(mem_filter.mp hx).2, eq_comm (a := v)]

theorem mix (n : ℕ) (A : Finset ℕ) (f : ℕ → ℕ) (D : Finset ℕ)
    (hD : ∀ x ∈ A, f x ∈ D) (e : ℕ → ℝ)
    (he : ∀ y ∈ D, (pairs n (A.filter fun x => f x = y) : ℝ) ≤
      e y * (((A.filter fun x => f x = y).card:ℝ)^2)) :
    (pairs n A : ℝ) ≤ (A.card:ℝ) * ∑ y ∈ D, e y * ((A.filter fun x => f x = y).card:ℝ) := by
  let L := A.image (tag n)
  let F := fun y => A.filter fun x => f x = y
  let m := fun y => ((F y).card:ℝ)
  have hl : ∀ x ∈ A, tag n x ∈ L := fun _ hx => mem_image_of_mem _ hx
  have hm : (∑ y ∈ D, m y) = (A.card:ℝ) := by
    simpa [m, F] using (sum_fiberwise_of_maps_to (g := f) hD (fun _ => (1:ℝ)))
  have total (v : ℕ × ℕ) : counts n A v = ∑ y ∈ D, counts n (F y) v := by
    simp only [counts, natCast_card_filter, F]
    rw [sum_fiberwise_of_maps_to hD]
  have cs (v : ℕ × ℕ) :
      (counts n A v)^2 ≤ (A.card:ℝ) * ∑ y ∈ D, (counts n (F y) v)^2 / m y := by
    rw [total, ← hm]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul D (fun _ _ => Nat.cast_nonneg _)
      (fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_
    intro y _
    by_cases h : F y = ∅
    · simp [counts, h]
    · have hpos : m y ≠ 0 := by simp [m, h]
      rw [mul_div_cancel₀ _ hpos]
  have bound (y : ℕ) (hy : y ∈ D) :
      (∑ v ∈ L, (counts n (F y) v)^2 / m y) ≤ e y * m y := by
    simp only [div_eq_mul_inv]
    rw [← sum_mul, ← pairsSum n (F y) L (fun x hx => hl x (mem_filter.mp hx).1),
      ← div_eq_mul_inv]
    by_cases h : F y = ∅
    · simp [m, h]
    · have hpos : 0 < m y := by
        unfold m
        exact Nat.cast_pos.mpr (card_pos.mpr (nonempty_iff_ne_empty.mpr h))
      rw [div_le_iff₀ hpos, mul_assoc, ← pow_two]
      exact he y hy
  rw [pairsSum n A L hl]
  apply (sum_le_sum (fun v _ => cs v)).trans
  rw [← mul_sum, sum_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum bound) (Nat.cast_nonneg _)

theorem fewLabels (n : ℕ) (A : Finset ℕ) (B : ℕ) (h : ∀ x ∈ A, K n x ≤ B) :
    A.card^2 ≤ ((B+1)*3^B) * pairs n A := by
  let L := range (B+1) ×ˢ range (3^B)
  have H : ∀ x ∈ A, tag n x ∈ L := by
    intro x hx
    rw [tag, mem_product, mem_range, mem_range, label]
    exact ⟨Nat.lt_succ_of_le (h x hx), (Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) (h x hx))⟩
  have hs : (∑ v ∈ L, counts n A v) = (A.card:ℝ) := by
    simpa [counts] using (sum_fiberwise_of_maps_to (g := tag n) H (fun _ => (1:ℝ)))
  have hc := sum_mul_sq_le_sq_mul_sq L (fun _ => (1:ℝ)) (counts n A)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hs, ← pairsSum n A L H] at hc
  rw [show L.card = (B+1)*3^B by simp [L]] at hc
  exact_mod_cast hc

end FourthLift


namespace FourthLift
open Finset

theorem hkBand {x n : ℕ} (hx : x ∈ I n) :
    K n x = Nat.log 3 (R n x) ∧ 3^(K n x) ≤ R n x ∧ R n x < 2*3^(K n x) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  rw [pow_succ'] at hu
  have a : 1 ≤ R n x / 3^(K n x) := by
    rw [quotient]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa using hl)
  have b : R n x / 3^(K n x) < 2 := by
    rw [quotient]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hu
  have c : 3^(K n x) ≤ R n x := by
    simpa using (Nat.le_div_iff_mul_le (by positivity)).mp a
  have d := (Nat.div_lt_iff_lt_mul (by positivity)).mp b
  refine ⟨?_,c,d⟩
  exact (Nat.log_eq_of_pow_le_of_lt_pow c (by rw [pow_succ]; omega)).symm

theorem bounded (M : ℕ) (hb : ∀ x p : ℕ, 0 < x → 0 < p → R p x = x → x ≤ M) :
    goodDates := by
  let B := 4*M
  refine ⟨(B+1)*3^B, by positivity, ?_⟩
  intro m _
  let r := 3^m
  let n := sizeAt m
  have h (x : ℕ) (hx : x ∈ table r n) : K n x ≤ B := by
    obtain ⟨hx',⟨h0,p,hp,_,he⟩,_⟩ := (inTable _ _ _).mp hx
    have hle := hb _ _ h0 hp he
    have e := (block n n x).2
    rw [← two_mul] at e
    have ek : K n x ≤ K (2*n) x := by omega
    have ha : K (2*n) x < 3^(K (2*n) x) :=
      Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
    exact ek.trans (ha.le.trans ((hkBand hx').2.1.trans ((small 2 _).trans
      (Nat.mul_le_mul_left _ hle))))
  refine ⟨m,le_rfl,by omega,?_⟩
  have low := fewLabels n (table r n) B h
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 4 ≤ 5) m) low).trans ?_
  exact le_of_eq (by ring)

theorem sameEnd {y r n : ℕ} (he : entry r y) :
    ((table r n).filter fun x => R (2*n) x = y) = subjects n y := by
  ext x
  simp only [table,subjects,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ he⟩,h.2⟩⟩

theorem oneEnd {r n L : ℕ} (hl : 0 < L)
    (hn : 100*(2*r)^2 ≤ n) (y : ℕ) (h : y ∈ (table r n).image (R (2*n)))
    (hmax : y < 3^(2*r+1)) (hL : L ≤ Nat.log 3 y) :
    (pairs n (subjects n y) : ℝ) ≤
      32 * (gamma^L + (2:ℝ)*r/n) * ((subjects n y).card:ℝ)^2 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨hv,_⟩ := (inTable _ _ _).mp hx
  obtain ⟨hlog,h0,h1⟩ := hkBand hv
  rw [← hlog] at hL
  let k := K (2*n) x
  have hk : 0 < k := hl.trans_le hL
  have hkr : k ≤ 2*r := by
    by_contra! hk'
    exact hmax.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 3) hk').trans h0)
  have hd := indiv (2*n) x hk
  have hp : 3^k < R (2*n) x := by
    refine lt_of_le_of_ne h0 ?_
    intro e
    exact hd (Nat.mod_eq_zero_of_dvd (e ▸ dvd_pow_self 3 hk.ne'))
  have bound := Conjectures.Collatz.FourthFibreDecay n k (R (2*n) x) hk
    ((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hkr 2)).trans hn) hp h1 hd
  let A := subjects n (R (2*n) x)
  have hs : 0 < A.card := bound.1
  have ha : (pairs n A:ℝ) / (A.card:ℝ)^2 ≤ 32 * (gamma^k + (k:ℝ)/n) := bound.2.2
  have g : 0 ≤ gamma := by unfold gamma; positivity
  have b : gamma ≤ 1 := by
    unfold gamma
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  apply (div_le_iff₀ (by positivity : 0 < (A.card:ℝ)^2)).mp
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact add_le_add (pow_le_pow_of_le_one g b hL)
    (div_le_div_of_nonneg_right (by exact_mod_cast hkr) (by positivity))

end FourthLift


namespace FourthLift
open Finset Function

private theorem iterR (n x : ℕ) : R n x = T^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [next, ih, iterate_succ_apply']

private theorem highPeak {x p : ℕ} (hx : 0 < x) (hp : 0 < p) (he : R p x = x) :
    ∃ M a : ℕ, x ≤ M ∧ 0 < a ∧ a ≤ M ∧ R a M = M ∧ ∀ i, R i M ≤ M := by
  have ep : IsPeriodicPt T p x := (iterR p x).symm.trans he
  let a := minimalPeriod T x
  have ha : 0 < a := ep.minimalPeriod_pos hp
  let S := (range a).image fun i => T^[i] x
  have memS (i : ℕ) : T^[i] x ∈ S :=
    mem_image.mpr ⟨i % a,mem_range.mpr (Nat.mod_lt _ ha),iterate_mod_minimalPeriod_eq⟩
  have sx : x ∈ S := memS 0
  let M := S.max' ⟨x,sx⟩
  have hm : M ∈ S := max'_mem _ _
  have ub (i : ℕ) : T^[i] x ≤ M := le_max' _ _ (memS i)
  have sub : S ⊆ Icc 1 M := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_Icc.mpr ⟨by rw [← iterR]; exact pos hx, ub i⟩
  have hc : S.card = a := by
    unfold S
    rw [card_image_of_injOn, card_range]
    intro i hi j hj eq
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi)
      (mem_range.mp hj)).mp eq
  have ham : a ≤ M := by
    have h := card_le_card sub
    rw [hc, Nat.card_Icc] at h
    omega
  refine ⟨M,a,ub 0,ha,ham,?_⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp hm
  rw [← hj]
  constructor
  · rw [iterR, ← iterate_add_apply, Nat.add_comm, iterate_add_apply]
    exact congrArg (T^[j]) (show T^[a] x = x from iterate_minimalPeriod)
  · intro i
    rw [iterR, ← iterate_add_apply]
    exact (ub (i+j)).trans_eq hj.symm

-- Adapted from Goldbach Proofs, Conjectures/Collatz/ReturnPeak.lean.
-- The entry predicate here records the return witness directly.
private theorem makeEntry {M p : ℕ} (hM : 2 < M) (hp : 0 < p) (he : R p M = M)
    (hmax : ∀ i, R i M ≤ M) :
    let d := Nat.log 3 (4*M)
    ∃ y : ℕ, 3^d < y ∧ y < 2*3^d ∧ y % 3 ≠ 0 ∧ ∀ r : ℕ, p ≤ r → entry r y := by
  intro d
  let z := R (p-1) M
  have ez : T z = M := by
    change R (p-1+1) M = M
    rwa [Nat.sub_add_cancel hp]
  have zM : 3*z+1 = 2*M := by
    have hz : z ≤ M := hmax _
    unfold T at ez
    split at ez <;> omega
  have nz (i : ℕ) : R i M % 3 ≠ 0 := by
    induction i with
    | zero => change M % 3 ≠ 0; omega
    | succ i ih => rw [next,T]; split <;> omega
  have lo : 3^d ≤ 4*M := Nat.pow_log_le_self 3 (by omega)
  have up : 4*M < 3^d*3 := by
    rw [← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have ds : 0 < d := Nat.log_pos (by decide) (by omega)
  have md : 3^d % 3 = 0 := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero ds.ne'
    rw [hb,pow_succ,Nat.mul_mod_left]
  have pick : ∃ i, M < 2*R i M ∧ 3^d < 4*R i M ∧ 4*R i M < 2*3^d := by
    by_cases h : 4*M < 2*3^d
    · refine ⟨0,?_⟩
      change M < 2*M ∧ 3^d < 4*M ∧ _
      have a : M % 3 ≠ 0 := nz 0
      exact ⟨by omega,by omega,h⟩
    · exact ⟨p-1,show M < 2*z ∧ 3^d < 4*z ∧ 4*z < 2*3^d by omega⟩
  obtain ⟨i,big,l,u⟩ := pick
  refine ⟨4*R i M,l,u,by have := nz i; omega,?_⟩
  intro r hr
  have dbl (w : ℕ) : T (2*w) = w := by unfold T; split <;> omega
  have first : T (4*R i M) = 2*R i M := by
    rw [show 4*R i M = 2*(2*R i M) by omega,dbl]
  change per r (T (T (4*R i M))) ∧ ¬per r (T (4*R i M))
  rw [first,dbl]
  constructor
  · refine ⟨by omega,p,hp,hr,?_⟩
    rw [← (block i p M).1, Nat.add_comm, (block p i M).1, he]
  · rintro ⟨_,k,hk,_,eq⟩
    rw [show k = 1+(k-1) by omega, (block 1 (k-1) _).1] at eq
    change R (k-1) (T (2*R i M)) = _ at eq
    rw [dbl,← (block i (k-1) M).1] at eq
    exact big.not_ge (eq ▸ hmax (i+(k-1)))

theorem many (hu : ¬ ∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → R p x = x → x ≤ M) (N : ℕ) :
    ∃ L d y : ℕ, N ≤ L ∧ 1 ≤ L ∧ L ≤ d ∧ 3^d < y ∧ y < 2*3^d ∧ y % 3 ≠ 0 ∧
      ∀ r : ℕ, 3^L ≤ r → entry r y := by
  push Not at hu
  obtain ⟨x,p,hx,hp,he,hl⟩ := hu (3^N+2)
  obtain ⟨M,a,hxM,ha,ham,e,hmax⟩ := highPeak hx hp he
  let L := Nat.log 3 M + 1
  let d := Nat.log 3 (4*M)
  have hM : 2 < M := (Nat.le_add_left 2 (3^N)).trans_lt (hl.trans_le hxM)
  have hlower : N ≤ Nat.log 3 M := Nat.le_log_of_pow_le (by decide) (by omega)
  have hpow : M < 3^L := Nat.lt_pow_succ_log_self (by decide) _
  have upper : L ≤ d := by
    apply Nat.le_log_of_pow_le (by decide)
    have h := Nat.pow_log_le_self 3 (show M ≠ 0 by omega)
    rw [show L = Nat.log 3 M + 1 from rfl, pow_succ]
    omega
  obtain ⟨y,h1,h2,h3,h4⟩ := makeEntry hM ha e hmax
  exact ⟨L,d,y,hlower.trans (Nat.le_succ _),Nat.succ_pos _,upper,h1,h2,h3,
    fun r hr => h4 r (ham.trans (hpow.le.trans hr))⟩

private theorem divEqBound {z a b : ℕ} (ha : 0 < a) (hab : a < b) (e : z/a = z/b) :
    z < a*b := by
  have h1 : z < (z/a+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self _)
  rw [e, Nat.add_mul, one_mul] at h1
  have h2 := Nat.mul_le_mul_left (z/b) (show a+1 ≤ b from hab)
  rw [Nat.mul_add, mul_one] at h2
  have h3 := Nat.div_mul_le_self z b
  exact (Nat.div_lt_iff_lt_mul (ha.trans hab)).mp (by omega)

theorem entryBound {r y : ℕ} (hr : 2 ≤ r) (h : entry r y) : y < 3^(2*r+1) := by
  obtain ⟨_,p,hp,hpr,he⟩ := h.1
  let z := R 2 y
  have eq : z / 3^(K p z) = z / 2^p := by
    have hq := quotient p z
    rwa [show R p z = z from he] at hq
  have ho (i : ℕ) : 3^i % 2 = 1 := by
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ]; omega
  have even : 2^p % 2 = 0 := by
    rw [← Nat.sub_add_cancel hp, pow_succ, Nat.mul_mod_left]
  have hne : 3^(K p z) ≠ 2^p := by have := ho (K p z); omega
  have hprod : z < 3^(K p z)*2^p := by
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact divEqBound (by positivity) hlt eq
    · rw [Nat.mul_comm]
      exact divEqBound (by positivity) hlt eq.symm
  have hk : K p z ≤ p := (card_filter_le _ _).trans (card_range _).le
  have hz : z < 6^r := by
    apply hprod.trans_le
    change _ ≤ (3*2)^r
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hk.trans hpr))
      (Nat.pow_le_pow_right (by decide) hpr)
  calc
    y ≤ 4*z := small 2 y
    _ < 4*6^r := Nat.mul_lt_mul_of_pos_left hz (by decide)
    _ ≤ 3^(2*r+1) := by
      rw [pow_succ, pow_mul, show (3:ℕ)^2 = 9 by decide]
      obtain ⟨t,et⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
      rw [et, pow_succ, pow_succ]
      have := Nat.pow_le_pow_left (by decide : 6 ≤ 9) t
      omega

end FourthLift


namespace FourthLift
open Finset

-- The same Bernoulli estimate as in FourthFibreDecay, here with b = 2*n.
private theorem minorChoose {n d : ℕ} (hd : 0 < d) (hn : 100*d^2 ≤ n) :
    (2*n).choose d ≤ 2 * low (2*n) d := by
  let a := 2*n - 4*d
  have hdn : 4*d ≤ n := by nlinarith only [hd,hn]
  have ha : a + 4*d = 2*n := by unfold a; omega
  have h : 2*d*(2*n) ≤ 2*n + 2*d*a := by
    nlinarith only [hn, congrArg (d * ·) ha, Nat.zero_le d]
  have hs : (2*n)^d ≤ 2*a^d := by
    have hp : 0 < n := by omega
    have hb : 0 < (n:ℝ) := Nat.cast_pos.mpr hp
    have h' : 2*(d:ℝ)*(2*n) ≤ 2*n + 2*(d:ℝ)*a := by exact_mod_cast h
    have hl : (1:ℝ)/2 ≤ 1 + (d:ℝ) * ((a:ℝ)/(2*n) - 1) := by
      field_simp
      linarith only [h']
    have he : (1:ℝ)/2 ≤ ((a:ℝ)/(2*n))^d :=
      hl.trans (one_add_mul_sub_le_pow (by
        have : 0 ≤ (a:ℝ)/(2*n) := by positivity
        linarith) d)
    rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm ((a:ℝ)^d) 2] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_left _ d.factorial_pos
  calc
    _ = (2*n).descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
    _ ≤ (2*n)^d := Nat.descFactorial_le_pow _ _
    _ ≤ 2*a^d := hs
    _ ≤ 2*(d.factorial * low (2*n) d) := by
      rw [low, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (show a ≤ 2*n-3*d+1-d by omega) d).trans
        (Nat.pow_sub_le_descFactorial _ _))
    _ = _ := by ring

private theorem minorGrow {n i d : ℕ} (hi : i ≤ d) (hn : 4*d ≤ n) :
    (2*n).choose i * 3^(d-i) ≤ (2*n).choose d := by
  induction d, hi using Nat.le_induction with
  | base => simp
  | succ d he ih =>
    have step : (2*n).choose d * 3 ≤ (2*n).choose (d+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      rw [Nat.choose_succ_right_eq, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [show d+1-i = d-i+1 by omega, pow_succ, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ (ih (by omega))).trans step

private theorem minorCount {n L r : ℕ} (hl : 0 < L) (hn : 4*L ≤ n) :
    ((table r n).filter fun x => K (2*n) x < L).card * n ≤ L^2 * (2*n).choose L := by
  let A := (table r n).filter fun x => K (2*n) x < L
  have hm : ∀ x ∈ A, K (2*n) x ∈ range L :=
    fun _ hx => mem_range.mpr (mem_filter.mp hx).2
  have ha : A.card ≤ L * (2*n).choose (L-1) := by
    calc
      _ = ∑ i ∈ range L, (A.filter fun x => K (2*n) x = i).card := by
        simpa using (sum_fiberwise_of_maps_to (g := K (2*n)) hm (fun _ => (1:ℕ))).symm
      _ ≤ ∑ _ ∈ range L, (2*n).choose (L-1) := by
        refine sum_le_sum fun i hi => ?_
        have hi' := mem_range.mp hi
        calc
          _ ≤ ((I (2*n)).filter fun x => K (2*n) x = i).card := by
            apply card_le_card
            intro x hx
            obtain ⟨h,he⟩ := mem_filter.mp hx
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,he⟩
          _ = (2*n).choose i := Conjectures.Collatz.ReturnLayer (2*n) i
          _ ≤ (2*n).choose i * 3^(L-1-i) := Nat.le_mul_of_pos_right _ (by positivity)
          _ ≤ _ := minorGrow (by omega) (by omega)
      _ = _ := by simp
  have hs : (2*n).choose (L-1) * n ≤ (2*n).choose L * L := by
    have he := Nat.choose_succ_right_eq (2*n) (L-1)
    rw [Nat.sub_add_cancel hl] at he
    rw [he]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.mul_le_mul_right n ha).trans (by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left L hs).trans_eq (by ring))

theorem minor {n r L d y : ℕ} (hl : 0 < L) (hd : L ≤ d) (hn : 100*d^2 ≤ n)
    (hey : entry r y) (hy : 3^d < y) (hu : y < 2*3^d) (h3 : y % 3 ≠ 0) :
    0 < (table r n).card ∧
    ((table r n).filter fun x => K (2*n) x < L).card * n ≤ 2*L^2*3^L*(table r n).card := by
  have hp := hl.trans_le hd
  have hdn : 4*d ≤ n := by nlinarith only [hn,hp]
  have hsub : subjects n y ⊆ table r n := by
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact (inTable r n x).mpr ⟨ha, hb.symm ▸ hey⟩
  have hw : wt d ≤ 3^d := by
    rw [wt, ite_eq_right hp.ne', q]
    calc
      _ ≤ 3 * 3^(d-1) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by rw [← pow_succ', Nat.sub_add_cancel hp]
  have HT : low (2*n) d ≤ 3^d * (table r n).card := by
    calc
      _ ≤ wt d * (subjects n y).card := by
        rw [bandEq n d y hy hu]
        exact (ordinary (2*n) d y h3).1
      _ ≤ _ := Nat.mul_le_mul hw (card_le_card hsub)
  refine ⟨Nat.pos_of_mul_pos_left ((compareBin hp hn).1.trans_le HT),?_⟩
  have hb : (2*n).choose L ≤ 2*3^L * (table r n).card := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^(d-L) by positivity)
    calc
      _ ≤ (2*n).choose d := minorGrow hd hdn
      _ ≤ 2 * low (2*n) d := minorChoose hp hn
      _ ≤ 2 * (3^d * (table r n).card) := Nat.mul_le_mul_left _ HT
      _ = _ := by
        rw [show 3^d = 3^L * 3^(d-L) by rw [← pow_add, Nat.add_sub_of_le hd]]
        ring
  exact (minorCount hl (by omega)).trans ((Nat.mul_le_mul_left _ hb).trans_eq (by ring))

end FourthLift


namespace FourthLift
open Finset

theorem allEnds {n r L : ℕ} (hr : 2 ≤ r) (hl : 0 < L)
    (hn : 100*(2*r)^2 ≤ n) :
    (pairs n (table r n):ℝ) ≤ ((table r n).card:ℝ) *
      (32*(gamma^L+(2:ℝ)*r/n)*(table r n).card +
        ((table r n).filter fun x => K (2*n) x < L).card) := by
  classical
  let A := table r n
  let f := R (2*n)
  let B : ℝ := 32 * (gamma^L+(2:ℝ)*r/n)
  let e (y : ℕ) : ℝ := B + if Nat.log 3 y < L then 1 else 0
  have he (y : ℕ) (hy : y ∈ A.image f) :
      (pairs n (A.filter fun x => f x = y) : ℝ) ≤
        e y * (((A.filter fun x => f x = y).card:ℝ)^2) := by
    have hey : entry r y := by
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ((inTable _ _ _).mp hx).2
    change (pairs n ((table r n).filter fun x => R (2*n) x = y) : ℝ) ≤
      e y * ((((table r n).filter fun x => R (2*n) x = y).card:ℝ)^2)
    rw [sameEnd hey]
    by_cases h : Nat.log 3 y < L
    · have hi : 1 ≤ e y := by
        unfold e; rw [ite_eq_left h]
        exact le_add_of_nonneg_left (by unfold B gamma; positivity)
      refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) hi)
      have eq : pairs n (subjects n y) ≤ (subjects n y).card^2 := by
        rw [sq, ← card_product]
        exact card_filter_le _ _
      exact_mod_cast eq
    · unfold e; rw [ite_eq_right h,add_zero]
      exact oneEnd hl hn y hy (entryBound hr hey) (by omega)
  refine (mix n A f (A.image f) (fun x hx => mem_image_of_mem _ hx) e he).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have eq : (∑ y ∈ A.image f, e y * ((A.filter fun x => f x = y).card:ℝ)) =
      ∑ x ∈ A, e (f x) := by
    rw [← sum_fiberwise_of_maps_to (g := f) (t := A.image f)
      (fun x hx => mem_image_of_mem f hx)]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => congrArg e (mem_filter.mp hx).2.symm
  rw [eq]
  calc
    _ = ∑ x ∈ A, (B + if K (2*n) x < L then (1:ℝ) else 0) := by
      refine sum_congr rfl fun x hx => ?_
      unfold e f
      rw [(hkBand ((inTable _ _ _).mp hx).1).1]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm,sum_boole]

end FourthLift

namespace FourthLift
open Finset

theorem exclude {m L d y C : ℕ} (hl : 1 ≤ L) (hle : L ≤ m) (hd : L ≤ d)
    (hy : 3^d < y) (hu : y < 2*3^d) (h3 : y % 3 ≠ 0) (hey : entry (3^m) y)
    (claim : 4 ^ m * (table (3^m) (sizeAt m)).card ^ 2 ≤
      C * 5 ^ m * pairs (sizeAt m) (table (3^m) (sizeAt m)))
    (contra : (C:ℝ) * (5:ℝ)^m *
      (32*(gamma^L + (2:ℝ)*(3^m:ℕ)/(sizeAt m:ℝ)) +
        (2:ℝ)*(L:ℝ)^2*(3:ℝ)^L/(sizeAt m:ℝ)) < (4:ℝ)^m) : False := by
  let r : ℕ := 3^m
  let n := sizeAt m
  let A := table r n
  let s := (A.card:ℝ)
  let t := ((A.filter fun x => K (2*n) x < L).card:ℝ)
  have hr : 2 ≤ r := le_trans (by decide : 2 ≤ 3^1)
    (Nat.pow_le_pow_right (by decide) (hl.trans hle))
  have hn : 100*(2*r)^2 ≤ n := by unfold n sizeAt r; exact le_of_eq (by ring)
  have hd' : d ≤ 2*r := by
    by_contra! e
    exact hy.not_ge ((entryBound hr hey).le.trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨hA,lowMass⟩ := minor hl hd
    ((Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left hd' 2)).trans hn) hey hy hu h3
  have hp : 0 < s := by unfold s A; exact_mod_cast hA
  have hn' : 0 < (n:ℝ) := by unfold n sizeAt; positivity
  let a := 32 * (gamma^L+(2:ℝ)*r/n)
  let b := (2:ℝ)*(L:ℝ)^2*(3:ℝ)^L/n
  have low' : t ≤ b*s := by
    unfold b
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hn').mpr
    unfold t s A
    exact_mod_cast lowMass
  have ht : (pairs n A:ℝ) ≤ (a+b)*s^2 := by
    have hi : (pairs n A:ℝ) ≤ s*(a*s+t) := allEnds hr hl hn
    refine hi.trans ?_
    calc
      _ ≤ s*(a*s+b*s) := mul_le_mul_of_nonneg_left (by linarith only [low']) hp.le
      _ = _ := by ring
  have hx : (4:ℝ)^m*s^2 ≤ (C:ℝ)*5^m*(pairs n A:ℝ) := by
    unfold s A r n
    exact_mod_cast claim
  have hcontra : (C:ℝ)*(5:ℝ)^m*(a+b) < 4^m := by
    unfold a b r n
    push_cast at contra
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using contra
  apply (lt_irrefl ((4:ℝ)^m*s^2))
  calc
    _ ≤ _ := hx
    _ ≤ (C:ℝ)*5^m*((a+b)*s^2) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ < _ := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hcontra (by positivity)

end FourthLift


namespace FourthLift
open Filter Topology

private theorem atRatio {L m r : ℕ} (hl : L ≤ m) (hr : r ≤ m) :
    (3:ℝ)^r / (sizeAt m:ℝ) ≤ (5/8:ℝ)^L := by
  unfold sizeAt
  push_cast
  calc
    _ ≤ 1 / (3:ℝ)^L := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ ≤ (3:ℝ)^m * 3^m := mul_le_mul (pow_le_pow_right₀ (by norm_num) hr)
          (pow_le_pow_right₀ (by norm_num) hl) (by positivity) (by positivity)
        _ ≤ (400:ℝ) * (3^m)^2 := by
          rw [← sq]
          exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = (1/3:ℝ)^L := by rw [div_pow,one_pow]
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) L

private theorem gammaRatio (L : ℕ) : gamma^L ≤ (5/8:ℝ)^L := by
  unfold gamma
  have h : Real.sqrt 3 ≤ 7/4 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [h]) L

private theorem dateRate {L m : ℕ} (hm : m ≤ 2*L) :
    (5:ℝ)^m * (5/8)^L ≤ 4^m * (125/128)^L := by
  have h : (5/4:ℝ)^m ≤ (5/4)^(2*L) := pow_le_pow_right₀ (by norm_num) hm
  calc
    _ = 4^m * ((5/4:ℝ)^m * (5/8)^L) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ 4^m * ((5/4:ℝ)^(2*L) * (5/8)^L) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
    _ = _ := by rw [pow_mul, ← mul_pow]; norm_num

theorem forbid (C : ℕ) : ∃ N : ℕ, ∀ L m : ℕ, N ≤ L → L ≤ m → m ≤ 2*L →
    (C:ℝ) * (5:ℝ)^m *
      (32*(gamma^L + (2:ℝ)*(3^m : ℕ)/(sizeAt m:ℝ)) +
        (2:ℝ)*(L:ℝ)^2*(3:ℝ)^L/(sizeAt m:ℝ)) < (4:ℝ)^m := by
  have hq : (0:ℝ) ≤ 125/128 := by norm_num
  have hq' : (125/128:ℝ) < 1 := by norm_num
  have ha := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
  have hb := tendsto_pow_const_mul_const_pow_of_lt_one 2 hq hq'
  have ht : Tendsto (fun L : ℕ => (C:ℝ) * (96*(125/128:ℝ)^L +
      2*((L:ℝ)^2 * (125/128:ℝ)^L))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (((ha.const_mul 96).add (hb.const_mul 2)).const_mul (C:ℝ))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1))
  refine ⟨N,fun L m hL hl hm => ?_⟩
  have bound :
      32*(gamma^L + (2:ℝ)*(3^m : ℕ)/(sizeAt m:ℝ)) +
      (2:ℝ)*(L:ℝ)^2*(3:ℝ)^L/(sizeAt m:ℝ) ≤
      (96 + 2*(L:ℝ)^2)*(5/8:ℝ)^L := by
    push_cast
    rw [mul_div_assoc, mul_div_assoc (2*(L:ℝ)^2)]
    have h := mul_le_mul_of_nonneg_left (atRatio hl hl) (by positivity : (0:ℝ) ≤ 2*(L:ℝ)^2)
    linarith only [h, gammaRatio L, atRatio hl (le_refl m)]
  calc
    _ ≤ (C:ℝ)*5^m*((96+2*(L:ℝ)^2)*(5/8)^L) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = (C:ℝ)*(96+2*(L:ℝ)^2)*(5^m*(5/8)^L) := by ring
    _ ≤ (C:ℝ)*(96+2*(L:ℝ)^2)*(4^m*(125/128)^L) :=
      mul_le_mul_of_nonneg_left (dateRate hm) (by positivity)
    _ = (4:ℝ)^m * ((C:ℝ) * (96*(125/128:ℝ)^L + 2*((L:ℝ)^2 * (125/128:ℝ)^L))) := by ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) (hN L hL)

end FourthLift

open FourthLift
theorem Conjectures.Collatz.FourthWindowBridge : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let U : ℕ → ℕ → ℕ := fun n x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) n; let I : ℕ → Finset ℕ := fun n => Finset.Ico (2 ^ n) (2 ^ (n + 1)); let K : ℕ → ℕ → ℕ := fun n x => ((Finset.range n).filter (fun t => U t x % 2 = 1)).card; let J : ℕ → ℕ → ℕ × ℕ := fun n x => (K n x, U n (x % (2 ^ n))); let P : ℕ → ℕ → Prop := fun r x => 0 < x ∧ ∃ p : ℕ, 1 ≤ p ∧ p ≤ r ∧ U p x = x; let S : ℕ → Finset ℕ := fun m => let r : ℕ := 3 ^ m; let n : ℕ := 400 * r ^ 2; (I (2 * n)).filter (fun x => P r (U (2 * n + 2) x) ∧ ¬ P r (U (2 * n + 1) x)); let R : ℕ → ℕ := fun m => let n : ℕ := 400 * (3 ^ m) ^ 2; (((S m) ×ˢ (S m)).filter (fun w => J n w.1 = J n w.2)).card; ((∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → U p x = x → x ≤ M) ↔ (∃ C : ℕ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∃ m : ℕ, L ≤ m ∧ m ≤ 2 * L ∧ 4 ^ m * (S m).card ^ 2 ≤ C * 5 ^ m * R m)))) := by
  classical
  intro step path box wt lab period rows0 col
  have hs : rows0 = (fun m => table (3^m) (sizeAt m)) := by
    funext m
    ext x
    simp only [rows0, Finset.mem_filter, inTable]
    rfl
  unfold col
  rw [hs]
  change (∃ M : ℕ, ∀ x p : ℕ, 0 < x → 0 < p → R p x = x → x ≤ M) ↔ goodDates
  constructor
  · rintro ⟨M,h⟩
    exact bounded M h
  · rintro ⟨C,_,h⟩
    by_contra hu
    obtain ⟨N,hN⟩ := forbid C
    obtain ⟨L,d,y,hL,hl,hd,hy,hy',h3,he⟩ := many hu N
    obtain ⟨m,hle,hm,hc⟩ := h L hl
    exact exclude hl hle hd hy hy' h3 (he _ (Nat.pow_le_pow_right (by decide) hle))
      hc (hN L m hL hle hm)
