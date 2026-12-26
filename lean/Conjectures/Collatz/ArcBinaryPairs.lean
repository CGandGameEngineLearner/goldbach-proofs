import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

theorem Conjectures.Collatz.ArcBinaryPairs : (by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    ∀ (K n : ℕ) (x a : ℕ → ℕ),
      128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 → K ^ 2 < 2 * 3 ^ n →
      path (K + n - 1) x a → (∀ t < K + n, x t ≤ K ^ 2) →
      let S := (Finset.range K).filter fun i => ∀ j < n, a (i + j) ≤ 2;
      K ≤ 2 * S.card → ∀ u v : ℕ, 1 ≤ u → u ≤ 2 → 1 ≤ v → v ≤ 2 →
      let hits := fun i => ((Finset.range (n - 1)).filter fun j =>
        a (i + j) = u ∧ a (i + j + 1) = v).card;
      n * S.card < 100 * (∑ i ∈ S, hits i))) := by
  classical
  intro path K n x a hn hK hk hp hcap S hS u v hu hu' hv hv' hits
  let same := fun (a : ℕ → ℕ) (i l j : ℕ) => ∀ r < j, a (i + r) = a (l + r)
  have hlt (i : ℕ) (hi : i ∈ S) : i < K := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hstep (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j < n) :
      0 < a (i+j) ∧ 2 ^ a (i+j) * x (i+j+1) = 3 * x (i+j) + 1 :=
    hp.2.2.2 _ (by have := hlt i hi; omega)
  have hend : ∀ i ∈ S, ∀ l ∈ S, same a i l n → x (i+n) ≤ x (l+n) := by
    intro i hi l hl he
    let D := fun j => x (i+j) - x (l+j)
    have hd (j : ℕ) (hj : j < n) : 2 ^ a (i+j) * D (j+1) = 3 * D j := by
      dsimp [D]
      rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_sub, (hstep i hi j hj).2, he j hj, (hstep l hl j hj).2, Nat.mul_sub]
      omega
    have hf (j : ℕ) (hj : j ≤ n) : 3 ^ j ∣ D j := by
      induction j with
      | zero => simp
      | succ j ih =>
        apply (((by decide : Nat.Coprime 3 2).pow_left (j+1)).pow_right (a (i+j))).dvd_of_dvd_mul_left
        rw [hd j hj, pow_succ']
        exact Nat.mul_dvd_mul_left 3 (ih (by omega))
    have hiK := hlt i hi
    have hlK := hlt l hl
    have h2 : 2 ∣ D n := by
      have := hp.2.2.1 (i+n) (by omega)
      have := hp.2.2.1 (l+n) (by omega)
      dsimp [D]
      omega
    have hdiv := ((by decide : Nat.Coprime 2 3).pow_right n).mul_dvd_of_dvd_of_dvd h2 (hf n le_rfl)
    by_contra! h
    have hs := Nat.le_of_dvd (show 0 < D n from Nat.sub_pos_of_lt h) hdiv
    have := hcap (i+n) (by omega)
    dsimp [D] at hs
    omega
  let pot (t : ℕ) : ℕ := if t = u then 7 else 11
  let w (b t : ℕ) : ℕ := 11 * (if b=u ∧ t=v then 1 else 16)
  let prev (i j : ℕ) : ℕ := if j=0 then 0 else a (i+(j-1))
  let W := fun i j => w (prev i j) (a (i+j))
  have wbound (b : ℕ) : (∑ t ∈ ({1,2} : Finset ℕ), pot t * w b t) ≤ 288 * pot b := by
    have hu2 : u = 1 ∨ u = 2 := by omega
    have hv2 : v = 1 ∨ v = 2 := by omega
    rcases hu2 with rfl|rfl <;> rcases hv2 with rfl|rfl <;>
      by_cases h : b = 1 <;> by_cases h' : b = 2 <;> norm_num [w, pot, h, h'] at *
  have aux : ∀ k j b : ℕ, j+k=n → ∀ U : Finset ℕ, U ⊆ S → (∀ i ∈ U, prev i j = b) →
      (∀ i ∈ U, ∀ l ∈ U, same a i l j) →
      7 * (∑ i ∈ U, ∏ r ∈ Finset.range k, W i (j+r)) ≤ 288 ^ k * pot b := by
    intro k
    induction k with
    | zero =>
      intro j b hj U hu hprev ha
      simp only [Nat.add_zero] at hj
      subst j
      have hs : U.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro i hi l hl
        have h1 := hlt i (hu hi)
        have h2 := hlt l (hu hl)
        have he := le_antisymm (hend i (hu hi) l (hu hl) (ha i hi l hl))
          (hend l (hu hl) i (hu hi) (ha l hl i hi))
        have := hp.2.1 (show i+n ∈ Set.Iic (K+n-1) from show i+n ≤ K+n-1 by omega)
          (show l+n ∈ Set.Iic (K+n-1) from show l+n ≤ K+n-1 by omega) he
        omega
      simp only [Finset.range_zero, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one, pow_zero,Nat.one_mul]
      dsimp [pot]; split <;> omega
    | succ k ih =>
      intro j b hj U hu hprev ha
      obtain hem|hne := U.eq_empty_or_nonempty
      · simp [hem]
      obtain ⟨l,hl⟩ := hne
      have hjn : j < n := by omega
      have hmap : ∀ i ∈ U, a (i+j) ∈ ({1,2} : Finset ℕ) := by
        intro i hi
        have := (hstep i (hu hi) j hjn).1
        have := (Finset.mem_filter.mp (hu hi)).2 j hjn
        simp only [Finset.mem_insert,Finset.mem_singleton]
        omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => a (i+j)) hmap]
      have hw : (∑ t ∈ ({1,2} : Finset ℕ), (288 ^ k * pot t) * w b t) ≤ 288 ^ (k+1) * pot b := by
        simp only [Nat.mul_assoc, ← Finset.mul_sum, pow_succ]
        exact Nat.mul_le_mul_left _ (wbound b)
      rw [Finset.mul_sum]
      refine le_trans ?_ hw
      apply Finset.sum_le_sum
      intro t ht
      let V := U.filter fun i => a (i+j) = t
      have hsub : V ⊆ U := Finset.filter_subset _ _
      have he : ∀ i ∈ V, a (i+j) = t := fun i hi => (Finset.mem_filter.mp hi).2
      have hi' := ih (j+1) t (by omega) V (hsub.trans hu) (by
        intro i hi
        simpa [prev] using he i hi) (by
        intro i hi u h r hr
        by_cases h' : r=j
        · subst r; exact (he i hi).trans (he u h).symm
        exact ha i (hsub hi) u (hsub h) r (by omega))
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (w b t) hi')
      rw [Nat.mul_assoc,Finset.sum_mul]
      congr 1
      apply Finset.sum_congr (show _ = V from rfl)
      intro i hi
      rw [Finset.prod_range_succ', Nat.add_zero]
      congr 1
      · apply Finset.prod_congr rfl
        intro r _
        rw [show j + (r+1) = j+1+r by omega]
      · dsimp [W]
        rw [he i hi,hprev i (hsub hi)]
  have hall : 7 * 11 ^ n * (∑ i ∈ S, 16 ^ (n - hits i)) ≤ 288 ^ n * 11 := by
    have ha := aux n 0 0 (by omega) S (by rfl) (fun _ _ => rfl) (fun _ _ _ _ _ h => by omega)
    have hz : pot 0 = 11 := by simp [pot,show 0 ≠ u by omega]
    rw [hz] at ha
    simp only [Nat.zero_add] at ha
    refine le_trans (le_of_eq ?_) ha
    rw [Nat.mul_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    let P := fun j => prev i j = u ∧ a (i+j) = v
    have hc : ((Finset.range n).filter P).card = hits i := by
      unfold hits
      rw [Finset.card_filter, Finset.card_filter]
      conv_lhs =>
        rw [show n = n-1+1 by omega, Finset.sum_range_succ']
      simp only [prev, Nat.add_sub_cancel,Nat.succ_ne_zero, ite_false, ite_true,
        show 0 ≠ u by omega, false_and, Nat.add_zero, Nat.add_assoc]
    have hk' := (Finset.card_filter_add_card_filter_not (s := Finset.range n) P).trans (Finset.card_range n)
    have hw' : W i = fun j => 11 * (if ¬ P j then 16 else 1) := by
      funext j
      by_cases h : prev i j = u ∧ a (i+j) = v
      · change 11 * (if P j then 1 else 16) = 11 * (if ¬ P j then 16 else 1)
        simp only [show P j from h, not_true, ite_true, ite_false]
      · change 11 * (if P j then 1 else 16) = 11 * (if ¬ P j then 16 else 1)
        simp only [show ¬ P j from h, not_false_eq_true, ite_false, ite_true]
    rw [hw', Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,
      ← Finset.prod_filter (fun j => ¬ P j) (fun _ => 16),Finset.prod_const]
    congr 2
    omega
  by_contra! h
  let m := n / 100 + 1
  let C := 16 ^ (n-m)
  have hw (i : ℕ) : (m+1) * C ≤ 16 ^ (n - hits i) + hits i * C := by
    by_cases hi : m < hits i
    · exact (Nat.mul_le_mul_right C hi).trans (Nat.le_add_left _ _)
    have hm : m ≤ n := by dsimp [m]; omega
    have hd : m - hits i + 1 ≤ 16 ^ (m - hits i) :=
      Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide) _)
    have := Nat.mul_le_mul_right C hd
    have hh : 16 ^ (n - hits i) = 16 ^ (m - hits i) * C := by
      dsimp [C]
      rw [← pow_add, show m - hits i + (n-m) = n - hits i by omega]
    rw [hh]
    have he : m+1 = m - hits i + 1 + hits i := by omega
    rw [he, Nat.add_mul]
    exact Nat.add_le_add_right this _
  have ht := Finset.sum_le_sum (s := S) (fun i _ => hw i)
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.sum_add_distrib,← Finset.sum_mul] at ht
  have hlow : 7 * 11 ^ n * (S.card * C) ≤ 288 ^ n * 11 := by
    refine le_trans (Nat.mul_le_mul_left _ ?_) hall
    have h1 := Nat.mul_le_mul_right C h
    have h2 := Nat.mul_le_mul_right (S.card*C) (show n ≤ 100*m by dsimp [m]; omega)
    nlinarith only [ht,h1,h2]
  have hb : 3 ^ n ≤ 6 * S.card ^ 2 := by
    have he : 3 ^ n = 3 ^ (n-1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he]
    nlinarith only [hK,Nat.pow_le_pow_left hS 2]
  have hh : 49 * 363^n ≤ 726 * 256^m * 324^n := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (16^n)^2 by positivity)
    have he : 16^n = C * 16^m := by dsimp [C];rw [← pow_add, Nat.sub_add_cancel (by dsimp [m]; omega)]
    calc
      _ = 49 * (3 ^ n) * (11 ^ n)^2 * (C * 16^m)^2 := by
        rw [he,show (363:ℕ) = 3*11^2 by decide,mul_pow,pow_right_comm 11 2 n]
        ring
      _ ≤ 49 * (6 * S.card ^ 2) * (11 ^ n)^2 * (C * 16^m)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb))
      _ = 6 * (7 * 11 ^ n * (S.card*C))^2 * (16^m)^2 := by ring
      _ ≤ 6 * (288^n *11)^2 * (16^m)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlow 2))
      _ = _ := by
        rw [show (288:ℕ)=18*16 by decide, show (324:ℕ)=18^2 by decide,show (256:ℕ)=16^2 by decide,
          mul_pow 18,pow_right_comm 18 2 n,pow_right_comm 16 2 m]
        ring
  have ha : ∀ k : ℕ, 726 * 256^(k+2) * 324^(128+72*k) < 49 * 363^(128+72*k) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 128+72*(k+1) = 128+72*k+72 by omega, pow_add 324, pow_add 363,
        show k+1+2 = k+2+1 by omega, pow_succ 256]
      calc
        _ = (726 * 256^(k+2)*324^(128+72*k))*(256*324^72) := by ring
        _ < (49 * 363^(128+72*k)) * (256*324^72) := Nat.mul_lt_mul_of_pos_right ih (by positivity)
        _ ≤ (49 * 363^(128+72*k)) * 363^72 := Nat.mul_le_mul_left _ (by norm_num)
        _ = _ := Nat.mul_assoc _ _ _
  let k := n/100 - 1
  have hm : m = k+2 := by dsimp [k,m]; omega
  have hbase : 128+72*k ≤ n := by dsimp [k];omega
  have hg : ∀ l : ℕ, 128+72*k ≤ l → 726 * 256^m * 324^l < 49 * 363^l := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => rw [hm]; exact ha k
    | succ l _ ih =>
      rw [pow_succ 324, pow_succ 363, ← Nat.mul_assoc, ← Nat.mul_assoc 49]
      exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ih (by decide)) (Nat.mul_le_mul_left _ (by decide))
  exact (hg n hbase).not_ge hh
