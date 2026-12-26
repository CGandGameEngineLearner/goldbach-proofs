import Mathlib

namespace PeriodicCut

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

theorem bounds (h x n : ℕ) (lo : ∀ i < n, h ≤ step^[i] x) :
    ∃ s ≤ n, 3^s*x ≤ 2^n * step^[n] x ∧
      2^n * step^[n] x * (3*h) ≤ 3^s*x*(3*h) + 2^n * step^[n] x * s := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨s,hs,hl,hu⟩ := ih fun i hi => lo i (by omega)
    rw [Function.iterate_succ_apply']
    have hy := lo n (by omega)
    generalize step^[n] x = y at *
    by_cases e : y % 2 = 0
    · have he : 2^(n+1)*step y = 2^n*y := by
        rw [pow_succ, mul_assoc, show 2 * step y = y by unfold step; rw [ite_eq_left e]; omega]
      rw [he]
      exact ⟨s,by omega,hl,hu⟩
    · have he : 2^(n+1)*step y = 3*(2^n*y) + 2^n := by
        rw [pow_succ, mul_assoc, show 2 * step y = 3*y+1 by unfold step; rw [ite_eq_right e]; omega]
        ring
      rw [he]
      refine ⟨s+1,by omega,?_,?_⟩ <;> rw [pow_succ]
      · nlinarith only [hl, Nat.zero_le (2^n)]
      · nlinarith only [hu, Nat.mul_le_mul_left (2^n) hy,
          Nat.zero_le (2^n*s), Nat.zero_le (2^n)]

theorem growth (x i : ℕ) : step^[i] x ≤ 2^i*x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    generalize step^[i] x = y at *
    unfold step
    split <;> omega

theorem multBound (P Q r b : ℕ) (hle : Q ≤ P) (hc : r*P ≤ r*Q+b*P) (k : ℕ) :
    r*P^k ≤ r*Q^k+b*k*P^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right P ih, Nat.mul_le_mul_right (Q^k) hc,
      Nat.mul_le_mul_left (b*P) (Nat.pow_le_pow_left hle k)]

theorem above (n h a b : ℕ) (hb : 0 < b) (hbn : b ≤ 2*n)
    (hi : 3^b < 2^a) (he : (h+b)*2^a ≤ (h+b)*3^b + b*2^a) :
    h ≤ (Finset.Ioc n (2*n)).sup (fun d => d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d)) + n := by
  let k := n / b + 1
  let d := b*k
  have ld : n < d := Nat.lt_mul_div_succ n hb
  have ud : d ≤ 2*n := by
    unfold d k
    by_cases t : n < b
    · simpa [Nat.div_eq_of_lt t] using hbn
    rw [mul_add, mul_one]
    have := Nat.mul_div_le n b
    omega
  have dv : d ≤ n+b := by
    unfold d k
    rw [mul_add, mul_one]
    have := Nat.mul_div_le n b
    omega
  have p := multBound (2^a) (3^b) (h+b) b hi.le he k
  rw [← pow_mul, ← pow_mul] at p
  change (h+b)*2^(a*k) ≤ (h+b)*3^d + d*2^(a*k) at p
  have hq : 3^d < 2^(a*k) := by
    unfold d
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left hi (Nat.succ_ne_zero _)
  have lg := Nat.log_lt_of_lt_pow (by positivity) hq
  have small := Nat.pow_le_pow_right (n:=2) (by decide) (show Nat.log 2 (3^d)+1 ≤ a*k from lg)
  have pos : 0 < 2^(Nat.log 2 (3^d)+1)-3^d :=
    Nat.sub_pos_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have hj : h-n ≤ d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d) := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    apply le_trans (Nat.mul_le_mul_left (h-n) (Nat.sub_le_sub_right small (3^d)))
    by_cases e : h ≤ n
    · simp [Nat.sub_eq_zero_of_le e]
    have eq : h-n+n = h := Nat.sub_add_cancel (by omega)
    have eq' : 2^(a*k) - 3^d + 3^d = 2^(a*k) := Nat.sub_add_cancel hq.le
    nlinarith only [p, congrArg (fun z => z * (2^(a*k) - 3^d)) eq,
      congrArg (fun z => (h+b)*z) eq', congrArg (fun z => d*z) eq', Nat.mul_le_mul_right (2^(a*k)-3^d) dv]
  have t := Finset.le_sup (f:=fun u => u*3^u/(2^(Nat.log 2 (3^u)+1)-3^u))
    (Finset.mem_Ioc.mpr ⟨ld,ud⟩)
  exact (Nat.sub_le_iff_le_add).mp (hj.trans t)


theorem minimumBound (y n : ℕ) (hy : 0 < y) (hn : 0 < n)
    (e : step^[n+1] y = y) (low : ∀ i < n+1, y ≤ step^[i] y) :
    y ≤ (Finset.Ioc n (2*n)).sup (fun d => d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d)) + n := by
  obtain ⟨s,hs,hg,hu⟩ := bounds y y (n+1) low
  rw [e] at hg hu
  have hi : 3^s < 2^(n+1) := by
    apply (Nat.le_of_mul_le_mul_right hg hy).lt_of_ne
    intro w
    have q : Even (2^(n+1) : ℕ) := Nat.even_pow.mpr ⟨by decide, Nat.succ_ne_zero _⟩
    rw [← w] at q
    exact Nat.not_even_iff_odd.mpr (show Odd ((3:ℕ)^s) from Odd.pow (by decide : Odd (3:ℕ))) q
  have hh : 3*y*2^(n+1) ≤ 3*y*3^s+s*2^(n+1) := by
    apply Nat.le_of_mul_le_mul_right _ hy
    nlinarith only [hu]
  have hp : 0 < s := by
    by_contra! h
    have z := Nat.mul_lt_mul_of_pos_left hi (show 0 < 3*y by omega)
    have : s=0 := by omega
    rw [this,zero_mul] at hh
    rw [this] at z
    omega
  by_cases hm : y ≤ n
  · exact hm.trans (Nat.le_add_left _ _)
  apply above n y (n+1) s hp (by omega) hi
  nlinarith only [hh,Nat.mul_le_mul_right (2^(n+1)-3^s) (show y+s ≤ 3*y by omega),
    congrArg (fun v => (y+s)*v) (Nat.sub_add_cancel hi.le),
    congrArg (fun v => (3*y)*v) (Nat.sub_add_cancel hi.le)]

end PeriodicCut
open PeriodicCut Function

theorem Conjectures.Collatz.CrossPeriodic : (by
  classical
  exact (let A : ℕ → ℕ := fun b => Nat.log 2 (3 ^ b) + 1;
    let J : ℕ → ℕ := fun b => (b * 3 ^ b) / (2 ^ (A b) - 3 ^ b);
    let K : ℕ → ℕ := fun n => (Finset.Ioc n (2*n)).sup J;
    let U : ℕ → ℕ := fun b => (b * 3 ^ b) / (3 ^ b - 2 ^ (Nat.log 2 (3 ^ b)));
    let R : ℕ → ℕ := fun n => max (K n + n) ((Finset.Icc 1 (2*n)).sup U);
    let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3*x+1)/2;
    let Q : ℕ → ℕ → Prop := fun x n =>
      0 < x ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min x (T^[n] x) ≤ T^[i] x) ∧
      max x (T^[n] x) ≤ 2 * min x (T^[n] x) ∧ min x (T^[n] x) ≤ R n;
    let cutoff : ℕ → Prop := fun N => ∀ x n : ℕ, Q x n → n ≤ N;
    ∀ N : ℕ, cutoff N → ∀ x d : ℕ, 0 < x → 0 < d → T^[d] x = x →
      x ≤ 2^N * (2*N * 3^(2*N) + N))) := by
  intro A J K U R T Q cutoff N cut x d hx hd cycle
  let Y := 2*N*3^(2*N)+N
  have crude (n : ℕ) (hn : n ≤ N) : R n ≤ Y := by
    have f (b : ℕ) (t : b ≤ 2*n) : b*3^b ≤ 2*N*3^(2*N) := by
      have eb : b ≤ 2*N := by omega
      exact Nat.mul_le_mul eb (Nat.pow_le_pow_right (by decide) eb)
    apply max_le
    · exact Nat.add_le_add (Finset.sup_le fun b hb =>
        (Nat.div_le_self _ _).trans (f b (Finset.mem_Ioc.mp hb).2)) hn
    · exact Finset.sup_le fun b hb => (Nat.div_le_self _ _).trans
        ((f b (Finset.mem_Icc.mp hb).2).trans (Nat.le_add_right _ _))
  classical
  have hp : IsPeriodicPt step d x := cycle
  have ex : ∃ y, ∃ i : ℕ, step^[i] x = y := ⟨x,0,rfl⟩
  let y := Nat.find ex
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  change step^[i] x = y at hi
  have back : step^[d-i % d] y = x := by
    rw [←hi, ← hp.iterate_mod_apply i, ← iterate_add_apply, Nat.sub_add_cancel (Nat.mod_lt i hd).le]
    exact cycle
  have hy : 0 < y := by
    by_contra! h
    have e0 : y=0 := by omega
    rw [e0] at back
    have z0 : IsFixedPt step 0 := by rfl
    exact hx.ne ((z0.iterate (d-i % d) : step^[d-i % d] 0 = 0).symm.trans back)
  have py : IsPeriodicPt step d y := by
    change step^[d] y = y
    rw [←hi, ← iterate_add_apply, add_comm, iterate_add_apply, show step^[d] x = x from cycle]
  let n := minimalPeriod step y - 1
  have ep : n+1 = minimalPeriod step y := Nat.sub_add_cancel (py.minimalPeriod_pos hd)
  have endp : step^[n+1] y = y := by rw [ep,iterate_minimalPeriod]
  have hn : 0 < n := by
    by_contra! hh
    rw [show n=0 by omega] at endp
    change step y = y at endp
    unfold step at endp
    split at endp <;> omega
  have below (k : ℕ) : y ≤ step^[k] y := by
    apply Nat.find_min' ex
    exact ⟨k+i,by rw [iterate_add_apply,hi]⟩
  have hsmall : y ≤ K n+n := minimumBound y n hy hn endp (fun k _ => below k)
  have good : Q y n := by
    have high : step^[n] y ≤ 2*y := by
      rw [iterate_succ_apply'] at endp
      generalize step^[n] y = u at endp ⊢
      unfold step at endp
      split at endp <;> omega
    change 0 < y ∧ 0 < n ∧ Set.InjOn (fun i : ℕ => step^[i] y) (Set.Iic n) ∧
      (∀ i : ℕ, i ≤ n → min y (step^[n] y) ≤ step^[i] y) ∧
      max y (step^[n] y) ≤ 2 * min y (step^[n] y) ∧ min y (step^[n] y) ≤ R n
    rw [min_eq_left (below n),max_eq_right (below n)]
    refine ⟨hy,hn,iterate_injOn_Iio_minimalPeriod.mono ?_,fun i _ => below i,
      high,hsmall.trans (le_max_left _ _)⟩
    intro i h
    exact Set.mem_Iio.mpr (by rw [← ep];exact Nat.lt_succ_of_le h)
  have ht := cut y n good
  have sm : y ≤ Y := hsmall.trans
    ((le_max_left _ _ : K n+n ≤ R n).trans (crude n ht))
  let j := (d-i % d) % minimalPeriod step y
  have ej : step^[j] y = x := iterate_mod_minimalPeriod_eq.trans back
  have hj : j ≤ n := by
    have h : j < minimalPeriod step y := Nat.mod_lt _ (py.minimalPeriod_pos hd)
    omega
  exact ej ▸ (growth y j).trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (hj.trans ht)) sm)
