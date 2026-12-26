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
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

private theorem weightSum19 (p : Bool) (H : ℕ) (hH : 4 ≤ H) :
    (∑ t ∈ Finset.Icc 1 H, (if t = 1 ∨ (if p then t = 4 else 5 ≤ t) then 128 else 1) * 2^(H+1-t)) +
     (if p then 2 else 256) ≤ 145 * 2^H := by
  induction H,hH using Nat.le_induction with
  | base =>
    have he : Finset.Icc 1 4 = ({1,2,3,4} : Finset ℕ) := by decide
    cases p <;> rw [he] <;> norm_num
  | succ H h ih =>
    have he : Finset.Icc 1 (H+1) = insert (H+1) (Finset.Icc 1 H) := by
      ext t
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp)]
    have hd : (∑ t ∈ Finset.Icc 1 H, (if t = 1 ∨ (if p then t = 4 else 5 ≤ t) then 128 else 1) * 2^(H+1+1-t)) =
        2 * (∑ t ∈ Finset.Icc 1 H, (if t = 1 ∨ (if p then t = 4 else 5 ≤ t) then 128 else 1) * 2^(H+1-t)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      have := (Finset.mem_Icc.mp ht).2
      rw [show H+1+1-t = H+1-t+1 by omega, pow_succ]
      ring
    rw [hd, show H+1+1-(H+1)=1 by omega, pow_succ (2:ℕ) H]
    have ha : H+1 ≠ 1 := by omega
    have hb : H+1 ≠ 4 := by omega
    have hc : 5 ≤ H+1 := by omega
    cases p <;> simp only [ha,hb,hc, Bool.false_eq_true, ite_false, ite_true, false_or, pow_one] at * <;> omega

private theorem budget19 (K n : ℕ) (x a : ℕ → ℕ) (hn : 128 ≤ n) (hK : 2*3^(n-1) ≤ K^2)
    (hk : K^2 < 2*3^n) (hstep : ∀ i < K+n-1, 2^a i * x (i+1) = 3*x i+1)
    (hcap : ∀ t < K+n, 65 ≤ x t ∧ x t ≤ K^2) :
    1000 * (∑ j ∈ Finset.range (K+n-1), a j) ≤ 1594*K := by
  have hbig : ∀ j : ℕ, 128 ≤ j → (16384*j)^2 ≤ 2*3^(j-1) := by
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => norm_num
    | succ j h ih =>
      rw [show j+1-1 = (j-1)+1 by omega,pow_succ (3:ℕ) (j-1)]
      nlinarith only [ih, Nat.mul_le_mul_left j h, h]
  have hkey : 16384*n ≤ K := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)).not_ge ((hbig n hn).trans hK)
  have hl : 2*3^n ≤ 2^(2*n) := by
    rw [pow_mul]
    suffices ∀ j : ℕ, 3 ≤ j → 2*3^j ≤ (2^2)^j from this n (by omega)
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => norm_num
    | succ j h ih =>
      rw [pow_succ (3:ℕ), pow_succ (2^2:ℕ)]
      omega
  let d := K+n-1
  let A := fun i => ∑ j ∈ Finset.range i, a j
  have hp : ∀ i ≤ d, 65^i * 2^(A i) * x i ≤ 196^i * x 0 := by
    intro i hi
    induction i with
    | zero => simp [A]
    | succ i ih =>
      have ht := (hcap i (by dsimp [d] at hi; omega)).1
      have h1 : 65 * (2 ^ a i * x (i+1)) ≤ 196*x i := by rw [hstep i hi];omega
      have he : A (i+1) = A i + a i := Finset.sum_range_succ a i
      rw [he,pow_add,pow_succ (65:ℕ),pow_succ (196:ℕ)]
      calc
        _ = 65^i * 2^(A i) * (65 * (2 ^ a i * x (i+1))) := by ring
        _ ≤ 65^i * 2^(A i) * (196*x i) := Nat.mul_le_mul_left _ h1
        _ = 196 * (65^i * 2^(A i) * x i) := by ring
        _ ≤ 196 * (196^i * x 0) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ring
  have h1 : 65^d * 2^(A d) ≤ 196^d * 2^(2*n) :=
    calc
      _ ≤ 65^d * 2^(A d) * x d := Nat.le_mul_of_pos_right _ (by have := (hcap d (by dsimp [d];omega)).1;omega)
      _ ≤ 196^d * x 0 := hp d le_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ ((hcap 0 (by omega)).2.trans (hk.le.trans hl))
  have h2 : (2:ℕ)^(A d * 32) ≤ 2^(51*d + 2*n*32) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (65^d)^32 by positivity)
    have hb : (196:ℕ)^32 ≤ 65^32*2^51 := by norm_num
    calc
      _ = (65^d * 2^(A d))^32 := by rw [pow_mul (2:ℕ),mul_pow]
      _ ≤ (196^d*2^(2*n))^32 := Nat.pow_le_pow_left h1 32
      _ = (196^32)^d * 2^(2*n*32) := by rw [mul_pow, ← pow_mul, Nat.mul_comm d 32, pow_mul,pow_mul 2 (2*n)]
      _ ≤ (65^32*2^51)^d * 2^(2*n*32) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb d)
      _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_comm 32 d,pow_mul 65 d, pow_add, pow_mul 2 51, Nat.mul_assoc]
  have ht : A d * 32 ≤ 51*d + 2*n*32 := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge h2
  change 1000 * A d ≤ 1594*K
  dsimp [d] at *
  omega

private theorem numTail : ∀ K n : ℕ, 128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 →
    ∀ m : ℕ, 10000 * m ≤ 16010 * n → 145 ^ n * 2 ^ (m+1) < K * 256 ^ n := by
  intro K n hn hk m hm
  have hb : 2 * 3^n ≤ 3*K^2 := by
    have he : 3 ^ n = 3 ^ (n-1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he]
    nlinarith only [hk]
  have h1 : 4 * (145^2)^98 * 4^157 ≤ (3 * 256^2)^98 := by norm_num
  have h2 : 6^98 < 4^n := lt_of_lt_of_le (show (6:ℕ)^98 < 4^128 by norm_num)
    (Nat.pow_le_pow_right (by decide) hn)
  have h3 : 6 * (145^2)^n * 4^m < (3 * 256^2)^n := by
    by_contra! h
    have hbound := Nat.pow_le_pow_left h 98
    have hlt : (6 * (145^2)^n * 4^m)^98 < ((3 * 256^2)^n)^98 := by
      calc
        _ = 6^98 * ((145^2)^98)^n * 4^(m*98) := by
          rw [mul_pow, mul_pow, pow_right_comm (145^2) n 98, pow_mul]
        _ < 4^n * ((145^2)^98)^n * 4^(157*n) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h2 (by positivity))
            (by positivity)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        _ = (4 * (145^2)^98 * 4^157)^n := by rw [mul_pow, mul_pow,pow_mul]
        _ ≤ ((3 * 256^2)^98)^n := Nat.pow_le_pow_left h1 n
        _ = _ := pow_right_comm _ _ _
    exact hlt.not_ge hbound
  by_contra! h
  have h4 := Nat.pow_le_pow_left h 2
  rw [mul_pow, mul_pow, pow_right_comm 256 n 2,pow_right_comm 145 n 2,
    pow_right_comm 2 (m+1) 2,show (2:ℕ)^2 = 4 by decide, pow_succ 4] at h4
  rw [mul_pow] at h3
  nlinarith only [h3, Nat.mul_le_mul_right ((256^2)^n) hb, h4]

theorem Conjectures.Collatz.ArcTailChoice : (by
  classical
  exact (let path := fun (d : ℕ) (x a : ℕ → ℕ) =>
      0 < d ∧ Set.InjOn x (Set.Iic d) ∧
      (∀ i ≤ d, x i % 2 = 1) ∧
      (∀ i < d, 0 < a i ∧ 2 ^ a i * x (i + 1) = 3 * x i + 1);
    let same := fun (a : ℕ → ℕ) (i l j : ℕ) =>
      ∀ r < j, a (i + r) = a (l + r);
    ∀ (K n : ℕ) (x a : ℕ → ℕ) (p : ℕ → ℕ → Bool),
      128 ≤ n → 2 * 3 ^ (n - 1) ≤ K ^ 2 → K ^ 2 < 2 * 3 ^ n →
      path (K + n - 1) x a →
      (∀ i < K, ∀ l < K, ∀ j < n, same a i l j → p i j = p l j) →
      (∀ t < K + n, 65 ≤ x t ∧ x t ≤ K ^ 2) →
      let good := fun i j => a (i + j) = 1 ∨
        (if p i j then a (i + j) = 4 else 5 ≤ a (i + j));
      let err := fun i => ((Finset.range n).filter fun j => ¬ good i j).card;
      K * n < 1000 * (∑ i ∈ Finset.range K, err i))) := by
  classical
  intro path same K n x a p hn hK hk hp hpred hcap good err
  let S := Finset.range K
  have hlt (i : ℕ) (hi : i ∈ S) : i < K := Finset.mem_range.mp hi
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
    have := (hcap (i+n) (by omega)).2
    dsimp [D] at hs
    omega
  let H := 4*K^2+4
  have hH : 4 ≤ H := by unfold H;omega
  have hab (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j < n) : a (i+j) ≤ H := by
    have h0 := hlt i hi
    have h1 := (hstep i hi j hj).2
    have h2 := (hcap (i+j) (by omega)).2
    have h3 := (hcap (i+j+1) (by omega)).1
    have hh := Nat.le_mul_of_pos_right (2^a (i+j)) (show 0 < x (i+j+1) by omega)
    have h4 := Nat.lt_two_pow_self (n := a (i+j))
    dsimp [H]; omega
  let w (i j t : ℕ) : ℕ :=
    (if t = 1 ∨ (if p i j then t = 4 else 5 ≤ t) then 128 else 1) * 2^(H+1-t)
  let W := fun i j => w i j (a (i+j))
  have aux : ∀ k j : ℕ, j+k=n → ∀ U : Finset ℕ, U ⊆ S →
      (∀ i ∈ U, ∀ l ∈ U, same a i l j) →
      (∑ i ∈ U, ∏ r ∈ Finset.range k, W i (j+r)) ≤ (145 * 2^H) ^ k := by
    intro k
    induction k with
    | zero =>
      intro j hj U hu ha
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
      simpa using hs
    | succ k ih =>
      intro j hj U hu ha
      obtain hem|hne := U.eq_empty_or_nonempty
      · simp [hem]
      obtain ⟨l,hl⟩ := hne
      have hjn : j < n := by omega
      have hmap : ∀ i ∈ U, a (i+j) ∈ Finset.Icc 1 H := by
        intro i hi
        have := (hstep i (hu hi) j hjn).1
        exact Finset.mem_Icc.mpr ⟨this,hab i (hu hi) j hjn⟩
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => a (i+j)) hmap]
      have hw : (∑ t ∈ Finset.Icc 1 H, (145 * 2^H)^k * w l j t) ≤ (145 * 2^H)^(k+1) := by
        rw [← Finset.mul_sum, pow_succ]
        exact Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right _ _) (weightSum19 (p l j) H hH))
      refine le_trans ?_ hw
      apply Finset.sum_le_sum
      intro t ht
      let V := U.filter fun i => a (i+j) = t
      have hsub : V ⊆ U := Finset.filter_subset _ _
      have he : ∀ i ∈ V, a (i+j) = t := fun i hi => (Finset.mem_filter.mp hi).2
      have hi' := ih (j+1) (by omega) V (hsub.trans hu) (by
        intro i hi u h r hr
        by_cases h' : r=j
        · subst r; exact (he i hi).trans (he u h).symm
        exact ha i (hsub hi) u (hsub h) r (by omega))
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right (w l j t) hi')
      rw [Finset.sum_mul]
      apply Finset.sum_congr (show _ = V from rfl)
      intro i hi
      rw [Finset.prod_range_succ', Nat.add_zero]
      congr 1
      · apply Finset.prod_congr rfl
        intro r _
        rw [show j + (r+1) = j+1+r by omega]
      · dsimp [W,w]
        rw [he i hi,hpred i (hlt i (hu (hsub hi))) l (hlt l (hu hl)) j hjn (ha i (hsub hi) l hl)]
  let P (i : ℕ) := ∏ r ∈ Finset.range n, W i r
  have hall : (∑ i ∈ S, P i) ≤ (145 * 2^H)^n := by
    simpa only [Nat.zero_add] using aux n 0 (by omega) S (by rfl) (fun _ _ _ _ _ h => by omega)
  let A := ∑ j ∈ Finset.range (K+n-1), a j
  let E (i : ℕ) := (∑ j ∈ Finset.range n, a (i+j)) + 7 * err i
  let C := (256 * 2^H)^n
  have hprod (i : ℕ) (hi : i ∈ S) : P i * 2^(E i) = C := by
    let d (j : ℕ) := if ¬good i j then 7 else 0
    have hd : (∑ j ∈ Finset.range n, d j) = 7*err i := by
      dsimp [d,err]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,Nat.mul_comm]
    dsimp [P,E,C]
    rw [← hd, ← Finset.sum_add_distrib, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Eq.trans (Finset.prod_congr rfl (g := fun _ => 256 * 2^H) ?_) (by rw [Finset.prod_const, Finset.card_range])
    intro j hj
    have ha := hab i hi j (Finset.mem_range.mp hj)
    change (if good i j then 128 else 1) * 2^(H+1-a (i+j)) * 2^(a (i+j) + d j) = 256 * 2^H
    rw [Nat.mul_assoc,← pow_add,show H+1-a (i+j)+(a (i+j)+d j) = H+(1 + d j) by omega,pow_add]
    by_cases h : good i j <;> norm_num [h,d] <;> ring
  by_contra! h
  have hb : 1000 * A ≤ 1594*K := budget19 K n x a hn hK hk (fun i hi => (hp.2.2.2 i hi).2) hcap
  have hb' : (∑ i ∈ S, ∑ j ∈ Finset.range n, a (i+j)) ≤ n*A := by
    rw [Finset.sum_comm]
    have he : (∑ _j ∈ Finset.range n, A) = n*A := by simp
    refine le_trans ?_ he.le
    apply Finset.sum_le_sum
    intro j hj
    replace hj := Finset.mem_range.mp hj
    have hsub : S.image (fun i => i+j) ⊆ Finset.range (K+n-1) := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
      have := hlt i hi
      exact Finset.mem_range.mpr (by omega)
    have h1 := Finset.sum_le_sum_of_subset (f := a) hsub
    rw [Finset.sum_image (by intro u _ v _ he;exact Nat.add_right_cancel he)] at h1
    exact h1
  let m := 1601*n/1000
  have he : (∑ i ∈ S, E i) ≤ (m+1)*K := by
    have h1 := Nat.mul_le_mul_left n hb
    have h2 := Nat.mul_le_mul_right K (show 1601*n ≤ 1000*(m+1) by unfold m; omega)
    dsimp only [E]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    change 1000 * (∑ i ∈ S, err i) ≤ K * n at h
    nlinarith only [h,h1,h2,hb']
  have ht (i : ℕ) (hi : i ∈ S) : (m+2)*C ≤ P i*2^(m+1) + E i*C := by
    by_cases h0 : m+1 < E i
    · exact (Nat.mul_le_mul_right C h0).trans (Nat.le_add_left _ _)
    have hm : m+2 = m+1-E i+1+E i := by omega
    rw [hm,Nat.add_mul]
    apply Nat.add_le_add_right
    calc
      _ ≤ 2^(m+1-E i)*C := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = P i*2^(m+1) := by
        rw [← hprod i hi, Nat.mul_left_comm, ← pow_add, show m+1-E i+E i=m+1 by omega]
  have hsum := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id, Finset.sum_add_distrib,← Finset.sum_mul, ← Finset.sum_mul] at hsum
  have hcard : S.card = K := Finset.card_range K
  rw [hcard] at hsum
  have hu : K*C ≤ (145 * 2^H)^n * 2^(m+1) := by
    have hx1 := Nat.mul_le_mul_right C he
    have hx2 := Nat.mul_le_mul_right (2^(m+1)) hall
    nlinarith only [hx1,hx2,hsum]
  have hnum := numTail K n hn hK m (by unfold m;omega)
  have he' := Nat.mul_lt_mul_of_pos_right hnum (show 0 < (2^H)^n by positivity)
  unfold C at hu
  rw [mul_pow,mul_pow] at hu
  exact he'.not_ge (by convert hu using 1 <;> ring)
