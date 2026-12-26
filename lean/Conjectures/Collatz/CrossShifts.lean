import Mathlib

namespace ShiftReturn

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

theorem noRepeat (x n : ℕ) (h : ∀ i < n, step^[n] x < step^[i] x) :
    Set.InjOn (fun i : ℕ => step^[i] x) (Set.Iic n) := by
  have aux (i j : ℕ) (hij : i < j) (hj : j ≤ n)
      (eq : step^[i] x = step^[j] x) : False := by
    have a := h (n-j+i) (by omega)
    rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hj] at a
    exact (lt_irrefl _) a
  intro i hi j hj e
  rcases lt_trichotomy i j with a | a | a
  · exact (aux i j a hj e).elim
  · exact a
  · exact (aux j i a hi e.symm).elim

theorem multBound (P Q r b : ℕ) (hle : Q ≤ P) (hc : r*P ≤ r*Q+b*P) (k : ℕ) :
    r*P^k ≤ r*Q^k+b*k*P^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    nlinarith only [Nat.mul_le_mul_right P ih, Nat.mul_le_mul_right (Q^k) hc,
      Nat.mul_le_mul_left (b*P) (Nat.pow_le_pow_left hle k)]

theorem above (n h a b : ℕ) (hb : 0 < b) (hbn : b ≤ 2*n)
    (hi : 3^b < 2^a) (he : (h+n)*2^a ≤ (h+n)*3^b + b*2^a) :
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
  have p := multBound (2^a) (3^b) (h+n) b hi.le he k
  rw [← pow_mul, ← pow_mul] at p
  change (h+n)*2^(a*k) ≤ (h+n)*3^d + d*2^(a*k) at p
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
      congrArg (fun z => (h+n)*z) eq', congrArg (fun z => d*z) eq', Nat.mul_le_mul_right (2^(a*k)-3^d) ud]
  have t := Finset.le_sup (f:=fun u => u*3^u/(2^(Nat.log 2 (3^u)+1)-3^u))
    (Finset.mem_Ioc.mpr ⟨ld,ud⟩)
  exact (Nat.sub_le_iff_le_add).mp (hj.trans t)


theorem smallOrClose (P Q h b j M : ℕ) (lo : 3*h*Q ≤ 3*h*P+4*j*Q)
    (hi : 3*h*P ≤ 3*h*Q+(b+4*j)*P)
    (hn : P ≠ Q) (ls : 2*(b+4*j) ≤ M) (hq : Q ≤ 3^M)
    (hM : M*3^M < h) : False := by
  have hm : M < h := lt_of_le_of_lt (Nat.le_mul_of_pos_right M (by positivity)) hM
  have dst := Nat.mul_le_mul ls hq
  rcases lt_or_gt_of_ne hn with z | z
  · nlinarith only [lo,dst,hM,Nat.mul_le_mul_left h (show P+1 ≤ Q from z),
      Nat.zero_le (b*Q), Nat.zero_le (j*Q)]
  · have aux := Nat.mul_le_mul_left (P-Q) (show b+4*j ≤ h by omega)
    have eq := Nat.sub_add_cancel z.le
    nlinarith only [hi,dst,hM,aux,congrArg (fun v => (b+4*j)*v) eq,
      congrArg (fun v => h*v) eq, Nat.mul_le_mul_left h (show Q+1 ≤ P from z),
      Nat.zero_le ((b+4*j)*Q)]

theorem below (h a b : ℕ) (hi : 2^a < 3^b) (he : h*3^b ≤ h*2^a+b*3^b) :
    h ≤ b*3^b / (3^b - 2^(Nat.log 2 (3^b))) := by
  have hq : 2^(Nat.log 2 (3^b)) < 3^b := by
    refine (Nat.pow_log_le_self 2 (by positivity)).lt_of_ne ?_
    intro e
    have t : Nat.log 2 (3^b) ≠ 0 := by
      intro t
      rw [t,pow_zero] at e
      have : 0 < 2^a := by positivity
      omega
    have v : Even (3^b) := e ▸ Nat.even_pow.mpr ⟨by decide,t⟩
    exact Nat.not_even_iff_odd.mpr (show Odd ((3:ℕ)^b) from Odd.pow (by decide : Odd (3:ℕ))) v
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) hi.le
  apply (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hq)).mpr
  have t := Nat.mul_le_mul_left h (Nat.pow_le_pow_right (by decide : 0 < 2) hlog)
  rw [Nat.mul_sub]
  omega

end ShiftReturn
open ShiftReturn

theorem Conjectures.Collatz.CrossShifts : (by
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
    ∀ N : ℕ, cutoff N → ∀ j : ℕ, ∃ H : ℕ, ∀ h x n : ℕ,
      3 ≤ h → h % 4 = 3 → h < x → x < 2*h → x % 2 = 1 → 0 < n →
      T^[n] x = h → (∀ i : ℕ, i < n → h < T^[i] x) →
      Nat.dist (3*h+1) (2*x) ≤ 4*j → h ≤ H)) := by
  intro A J K U R T Q cutoff N cut j
  let M := 4*(N+1+8*j)
  refine ⟨M*3^M, ?_⟩
  intro h x n hh _ hx hx' _ hn endp low shift
  change step^[n] x = h at endp
  change ∀ i < n, h < step^[i] x at low
  unfold Nat.dist at shift
  obtain ⟨s, hs, gl, gu⟩ := bounds h x n (fun i hi => (low i hi).le)
  rw [endp] at gl gu
  let P := 2^(n+1)
  let Q' := 3^(s+1)
  let b := s+1
  have hbn : b ≤ 2*n := by unfold b; omega
  have hb : 1 ≤ b := Nat.succ_pos _
  have ne : P ≠ Q' := by
    intro e
    have t : Even P := Nat.even_pow.mpr ⟨by decide, Nat.succ_ne_zero _⟩
    exact Nat.not_even_iff_odd.mpr (show Odd ((3:ℕ)^b) from Odd.pow (by decide : Odd (3:ℕ))) (show Even Q' by rw [← e];exact t)
  have lo : 3*h*Q' ≤ 3*h*P+4*j*Q' := by
    have e := Nat.mul_le_mul_right Q' (show 3*h ≤ 2*x+4*j by omega)
    have v : 2*x*Q' ≤ 3*h*P := by
      unfold Q' P
      rw [pow_succ,pow_succ]
      nlinarith only [gl]
    nlinarith only [e,v]
  have hi : 3*h*P ≤ 3*h*Q'+(b+4*j)*P ∨ P < Q' := by
    by_cases z : P < Q'
    · exact Or.inr z
    left
    have v : 3*h*P ≤ 2*x*Q'+P*s := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < h by omega)
      unfold Q' P
      rw [pow_succ,pow_succ]
      nlinarith only [gu]
    have e := Nat.mul_le_mul_right Q' (show 2*x ≤ 3*h+1+4*j by omega)
    unfold b
    nlinarith only [v,e,Nat.mul_le_mul_left (1+4*j) (le_of_not_gt z)]
  have hi' : 3*h*P ≤ 3*h*Q'+(b+4*j)*P := hi.elim id (fun hlt =>
    le_trans (Nat.mul_le_mul_left _ hlt.le) (Nat.le_add_right _ _))
  by_contra! gt
  have large : N+1+8*j < b := by
    by_contra! t
    have l : 2*(b+4*j) ≤ M := by unfold M;omega
    exact smallOrClose P Q' h b j M lo hi' ne l
      (Nat.pow_le_pow_right (by decide) (show b ≤ M by omega)) gt
  have sm : h ≤ R n := by
    by_contra! hr
    have hn' : n ≤ h := by
      have t : K n + n ≤ R n := le_max_left _ _
      omega
    rcases lt_or_gt_of_ne ne with z | z
    · have e : h*Q' ≤ h*P+b*Q' := by
        nlinarith only [lo, Nat.mul_le_mul_right Q' (show 4*j ≤ 3*b by omega)]
      have d : h ≤ U b := below h (n+1) b z e
      exact hr.not_ge (d.trans ((Finset.le_sup (f := U) (Finset.mem_Icc.mpr ⟨hb,hbn⟩)).trans
        (le_max_right _ _)))
    · have e : (h+n)*P ≤ (h+n)*Q'+b*P := by
        have g := Nat.mul_le_mul_right (P-Q') hn'
        have t := Nat.sub_add_cancel z.le
        nlinarith only [hi',g,congrArg (fun w => h*w) t,congrArg (fun w => n*w) t,
          Nat.mul_le_mul_right P (show 2*(b+4*j) ≤ 3*b by omega)]
      have d : h ≤ K n+n := above n h (n+1) b hb hbn z e
      exact hr.not_ge (d.trans (le_max_left _ _))
  have good : Q x n := by
    refine ⟨by omega,hn,noRepeat x n (by rw [endp];exact low),?_,?_,?_⟩
    · intro i hi
      change min x (step^[n] x) ≤ step^[i] x
      rcases hi.eq_or_lt with rfl|u
      · exact min_le_right _ _
      rw [endp]
      exact (min_le_right _ _).trans (low i u).le
    · change max x (step^[n] x) ≤ 2 * min x (step^[n] x)
      rw [endp]
      omega
    · change min x (step^[n] x) ≤ R n
      rw [endp]
      exact (min_le_right _ _).trans sm
  have z := cut x n good
  unfold b at large
  omega
