import Mathlib

namespace TransferProof

def step (x : ℕ) := if x % 2 = 0 then x / 2 else (3*x+1)/2

theorem simple (x n : ℕ) (h : ∀ i < n, step^[n] x ≠ step^[i] x) :
    Set.InjOn (fun i : ℕ => step^[i] x) (Set.Iic n) := by
  have aux (i j : ℕ) (hij : i < j) (hj : j ≤ n)
      (eq : step^[i] x = step^[j] x) : False := by
    have a := h (n-j+i) (by omega)
    rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hj] at a
    exact a rfl
  intro i hi j hj e
  rcases lt_trichotomy i j with a | a | a
  · exact (aux i j a hj e).elim
  · exact a
  · exact (aux j i a hi e.symm).elim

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


theorem denom (h n a b : ℕ) (hb : 0 < b) (hbn : b ≤ 2*n)
    (hi : 3^b < 2^a) (e : 2^a*h^b ≤ (3*h+1)^b) :
    h ≤ (Finset.Ioc n (2*n)).sup (fun d => d*3^d/(2^(Nat.log 2 (3^d)+1)-3^d)) + n := by
  by_cases hm : h ≤ n
  · exact hm.trans (Nat.le_add_left _ _)
  apply above n h a b hb hbn hi
  have bb := multBound (3*h+1) (3*h) (3*h) 1 (by omega) (by nlinarith) b
  rw [mul_pow,one_mul] at bb
  have hh : 3*h*2^a ≤ 3*h*3^b+b*2^a := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (3*h+1)^b by positivity)
    nlinarith only [Nat.mul_le_mul_right (2^a) bb,Nat.mul_le_mul_left (3*h*3^b) e]
  nlinarith only [hh,Nat.mul_le_mul_right (2^a-3^b) (show h+b ≤ 3*h by omega),
    congrArg (fun v => (h+b)*v) (Nat.sub_add_cancel hi.le),
    congrArg (fun v => (3*h)*v) (Nat.sub_add_cancel hi.le)]

theorem half (y c : ℕ) (hy : 0 < y) :
    step^[c] (2^c*y) = y ∧ ∀ i < c, y < step^[i] (2^c*y) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have e : step (2^(c+1)*y) = 2^c*y := by
      rw [pow_succ',mul_assoc]; unfold step; simp
    constructor
    · rw [Function.iterate_succ_apply,e,ih.1]
    · rintro (_|i) hl
      · change y < 2^(c+1)*y
        simpa using Nat.mul_lt_mul_of_pos_right
          (Nat.one_lt_pow (Nat.succ_ne_zero c) (by decide : 1 < 2)) hy
      rw [Function.iterate_succ_apply,e]
      exact ih.2 _ (by omega)

theorem oddJump (x y c : ℕ) (hx : x % 2 = 1) (hy : 0 < y) (hc : 0 < c)
    (e : 2^c*y = 3*x+1) :
    step^[c] x = y ∧ ∀ i < c, 0 < i → y < step^[i] x := by
  obtain _|c := c
  · omega
  rw [pow_succ',mul_assoc] at e
  have a : step x = 2^c*y := by unfold step;rw [ite_eq_right (by omega)];omega
  have b := half y c hy
  constructor
  · rw [Function.iterate_succ_apply,a,b.1]
  rintro (_|i) hi hp
  · omega
  rw [Function.iterate_succ_apply,a]
  exact b.2 _ (by omega)

theorem chain (d h : ℕ) (z a : ℕ → ℕ) (hp : 0 < h)
    (hf : z d = h)
    (odd : ∀ i ≤ d, z i % 2 = 1)
    (cond : ∀ i < d, h < z i ∧ 0 < a i ∧ 2^(a i)*z (i+1)=3*z i+1) :
    let m := ∑ i ∈ Finset.range d, a i
    step^[m] (z 0) = h ∧ (∀ i < m, h < step^[i] (z 0)) ∧
    3^d*z 0 ≤ 2^m*h ∧ (0 < d → 3^d*z 0 < 2^m*h) ∧ d ≤ m := by
  induction d generalizing z a with
  | zero => simp [hf]
  | succ d ih =>
    obtain ⟨h₀,ha,he⟩ := cond 0 (by omega)
    have hy : h ≤ z 1 := by
      by_cases g : d = 0
      · subst d;exact hf.ge
      exact (cond 1 (by omega)).1.le
    have hj := oddJump (z 0) (z 1) (a 0) (odd 0 (by omega)) (hp.trans_le hy) ha he
    specialize ih (fun i => z (i+1)) (fun i => a (i+1)) hf (fun i hi =>
      odd (i+1) (by omega)) (fun i hi => cond (i+1) (by omega))
    let c := ∑ i ∈ Finset.range d, a (i+1)
    obtain ⟨hg,hl,hs,_,hc⟩ := ih
    change step^[c] (z 1) = h at hg
    change ∀ i < c, h < step^[i] (z 1) at hl
    change 3^d*z 1 ≤ 2^c*h at hs
    change d ≤ c at hc
    rw [Finset.sum_range_succ']
    have strict : 3^(d+1)*z 0 < 2^(c+a 0)*h := by
      rw [pow_succ, pow_add]
      change 2^(a 0)*z 1 = 3*z 0+1 at he
      nlinarith only [Nat.mul_le_mul_left (2^(a 0)) hs,
        congrArg (fun w => 3^d*w) he, show 0 < 3^d by positivity]
    refine ⟨?_,?_,strict.le,fun _ => strict, Nat.add_le_add hc ha⟩
    · rw [Function.iterate_add_apply,hj.1];exact hg
    intro i hin
    change i < c+a 0 at hin
    by_cases t : i < a 0
    · by_cases r : i = 0
      · subst i;exact h₀
      exact lt_of_le_of_lt hy (hj.2 i t (by omega))
    have v := hl (i-a 0) (by omega)
    rw [← hj.1,← Function.iterate_add_apply,Nat.sub_add_cancel (by omega : a 0 ≤ i)] at v
    exact v

end TransferProof
open TransferProof

theorem Conjectures.Collatz.CrossTransfers : (by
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
    let W := fun n x : ℕ => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card;
    let V := fun n x : ℕ => (Finset.range (n+1)).sup (fun i => T^[i] x);
    let G := fun t x : ℕ =>
      0 < t ∧ 0 < x ∧ x ≠ T^[t] x ∧
      max x (T^[t] x) ≤ 2 * min x (T^[t] x) ∧
      (∀ i : ℕ, 0 < i → i < t → max x (T^[t] x) < T^[i] x) ∧
      (∃ a b : ℕ, 0 < b ∧ b ≤ 2*W t x ∧ 3^b < 2^a ∧ 2^a * (min x (T^[t] x))^b ≤ (3*(min x (T^[t] x))+1)^b);
    let L := fun (d : ℕ) (z a : ℕ → ℕ) =>
      0 < d ∧ (∀ i ≤ d, z i % 2 = 1) ∧
      (∀ i < d, z d < z i ∧ 0 < a i ∧ 2^(a i) * z (i+1) = 3*z i+1) ∧
      4*z d ≤ z 0 ∧ z 0 ≤ 5*z d ∧ 3 ≤ a 0 ∧
      z d * 2^(∑ i ∈ Finset.range d, a i) < 4 * 3^d * (z d+d);
    ∀ N : ℕ, cutoff N → (let Y := 2*N*3^(2*N)+N;
      (∀ t x : ℕ, G t x → V t x ≤ 2^(N+1)*Y) ∧
      (∀ (d : ℕ) (z a : ℕ → ℕ), L d z a → z d ≤ Y)))) := by
  intro A J K U R T Q cutoff W V G L N cut Y
  have crude (n : ℕ) (hn : n ≤ N) : R n ≤ Y := by
    have f (b : ℕ) (t : b ≤ 2*n) : b*3^b ≤ 2*N*3^(2*N) := by
      have eb : b ≤ 2*N := by omega
      exact Nat.mul_le_mul eb (Nat.pow_le_pow_right (by decide) eb)
    apply max_le
    · exact Nat.add_le_add (Finset.sup_le fun b hb =>
        (Nat.div_le_self _ _).trans (f b (Finset.mem_Ioc.mp hb).2)) hn
    · exact Finset.sup_le fun b hb => (Nat.div_le_self _ _).trans
        ((f b (Finset.mem_Icc.mp hb).2).trans (Nat.le_add_right _ _))
  constructor
  · rintro t x ⟨ht,hx,hne,hmax,lower,a,b,hb,hbw,ha,hm⟩
    have hp : b ≤ 2*t :=
      hbw.trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _ |>.trans (Finset.card_range _).le))
    have hs : min x (T^[t] x) ≤ R t :=
      (denom _ t a b hb hp ha hm).trans (le_max_left _ _)
    have simple' : Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iic t) := by
      apply simple
      intro i hi
      by_cases hh : i = 0
      · subst i;exact hne.symm
      exact ((le_max_right _ _).trans_lt (lower i (by omega) hi)).ne
    have ht' : t ≤ N := by
      refine cut x t ⟨hx,ht,simple',?_,hmax,hs⟩
      intro i l
      by_cases hi : i = 0
      · subst i;exact min_le_left _ _
      rcases l.eq_or_lt with rfl|hi'
      · exact min_le_right _ _
      exact min_le_max.trans (lower i (by omega) hi').le
    have hxy : x ≤ 2*Y := (le_max_left _ _).trans
      (hmax.trans (Nat.mul_le_mul_left 2 (hs.trans (crude _ ht'))))
    apply Finset.sup_le
    intro i hi
    have hit : i ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [pow_succ,mul_assoc]
    exact (growth x i).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (hit.trans ht')) hxy)
  · rintro d z a ⟨hd,ho,cond,h4,h5,h3,hu⟩
    let m := ∑ i ∈ Finset.range d, a i
    let h := z d
    have hh : 0 < h := by have := ho d le_rfl; unfold h; omega
    obtain ⟨e,lower,_,base,hle⟩ := chain d h z a hh rfl ho cond
    specialize base hd
    change 3^d*z 0 < 2^m*h at base
    change h*2^m < 4*3^d*(h+d) at hu
    have hstep : ∀ i < d, 1 ≤ a i := fun i l => (cond i l).2.1
    have hdm : d+2 ≤ m := by
      obtain _|l := d
      · omega
      unfold m
      rw [Finset.sum_range_succ']
      have f : ∑ _i ∈ Finset.range l, (1:ℕ) ≤ ∑ i ∈ Finset.range l, a (i+1) :=
        Finset.sum_le_sum fun i hi => hstep (i+1) (Nat.succ_lt_succ (Finset.mem_range.mp hi))
      simp at f
      omega
    have hgt : 3^d*4 < 2^m := by
      apply Nat.lt_of_mul_lt_mul_right (a:=h)
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ h4).trans_lt base
    have hm : 4 ≤ m := by
      have l : 3^1 ≤ (3:ℕ)^d := Nat.pow_le_pow_right (by decide) hd
      by_contra! t
      have v : 2^m ≤ (2:ℕ)^3 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    let t := m-3
    let x := step^[3] (z 0)
    have et : t+3=m := Nat.sub_add_cancel (by omega)
    have xh : step^[t] x = h := by
      unfold x
      rw [← Function.iterate_add_apply, et]
      exact e
    have lx (i : ℕ) (hi : i < t) : h < step^[i] x := by
      unfold x
      rw [← Function.iterate_add_apply]
      exact lower (i+3) (by change i+3 < m;omega)
    have xg : h < x := lx 0 (by omega)
    have xs : x ≤ 2*h := by
      have hz := (cond 0 hd).2.2
      have f : 2^3*(2^(a 0-3)*z 1) = 3*z 0+1 := by
        rw [← mul_assoc,← pow_add, Nat.add_sub_of_le h3]
        exact hz
      have pos : 0 < 2^(a 0-3)*z 1 := by omega
      have y : x = 2^(a 0-3)*z 1 :=
        (oddJump _ _ _ (ho 0 (by omega)) pos (by decide) f).1
      change z 0 ≤ 5*h at h5
      omega
    have l : h ≤ K t+t := by
      have ep : 2^m = 2^(t+1)*4 := by
        have eu : m = t+1+2 := by omega
        rw [eu,pow_add];rfl
      rw [ep] at hgt hu
      have hd' : d ≤ 2*t := by omega
      have p : 3^d < 2^(t+1) := by omega
      apply above t h (t+1) d hd hd' p
      nlinarith only [hu]
    have xt : Q x t := by
      change 0 < x ∧ 0 < t ∧ Set.InjOn (fun i : ℕ => step^[i] x) (Set.Iic t) ∧
        (∀ i : ℕ, i ≤ t → min x (step^[t] x) ≤ step^[i] x) ∧
        max x (step^[t] x) ≤ 2 * min x (step^[t] x) ∧ min x (step^[t] x) ≤ R t
      rw [xh,min_eq_right xg.le,max_eq_left xg.le]
      refine ⟨by omega,by omega,simple x t ?_,?_,xs,l.trans (le_max_left _ _)⟩
      · rw [xh]; exact fun i hi => (lx i hi).ne
      intro i hi
      rcases hi.eq_or_lt with rfl|h'
      · exact xh.ge
      exact (lx i h').le
    exact (l.trans (le_max_left _ _ : K t+t ≤ R t)).trans (crude t (cut x t xt))
