import Mathlib
import Conjectures.ArxivProblems.EvenBandQuadrupleDvdChoose
import Conjectures.ArxivProblems.EvenBandSharpValuation

/- Independent proof of the fixed-suffix assertion. The original problem and
the ternary obstruction are from Chan-Liang Chung, arXiv:2612.11603v1,
Theorem 4.5(i) and Conjecture 5.3. See also the formulation in Google
DeepMind Formal Conjectures, Arxiv/2612.11603/CentralBinomialGcd.lean.
We use the verified EvenBandQuadrupleDvdChoose and EvenBandSharpValuation.
A prior local sieve permits arbitrary subdigits. Here the digit choice is
a literal truncation and the exceptional-set estimate is qualitative. -/

open Finset

namespace CentralBand

private noncomputable def peak (n : ℕ) := sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}

private noncomputable def band (n : ℕ) :=
  (Ioo (n-peak n) (n-(n-peak n))).filter (Nat.Coprime n)

private noncomputable def content (n : ℕ) := (band n).gcd (n.choose ·)

private lemma noBorrow {n k p : ℕ} (hp : p.Prime) (kn : k ≤ n)
    (good : ∀ i : ℕ, 0 < i → k % p^i ≤ n % p^i) : ¬ p ∣ n.choose k := by
  rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos kn).ne',
    Nat.factorization_choose hp kn (Nat.lt_succ_self _)]
  intro h
  obtain ⟨i,hi⟩ := card_pos.mp h
  obtain ⟨mem,bad⟩ := mem_filter.mp hi
  let q := p^i
  have pq : 0 < q := pow_pos hp.pos _
  have b := good i (mem_Ico.mp mem).1
  have e : (k % q + (n-k) % q) % q = n % q := by
    rw [←Nat.add_mod,Nat.add_sub_of_le kn]
  have lo : q ≤ k % q + (n-k) % q := bad
  rw [Nat.mod_eq_sub_mod lo,Nat.mod_eq_of_lt
    (by have := Nat.mod_lt k pq; have := Nat.mod_lt (n-k) pq;omega)] at e
  change k % q ≤ n % q at b
  have := Nat.mod_lt (n-k) pq
  omega

private lemma from_low {n p : ℕ} (hp : p.Prime) (h : p ≤ n) :
    ¬ p ∣ n.choose (p^Nat.log p n) := by
  have pn := hp.pos.trans_le h
  have low := Nat.pow_log_le_self p pn.ne'
  apply noBorrow hp low
  intro i _
  rcases le_or_gt i (Nat.log p n) with l|l
  · rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow p l)]
    exact Nat.zero_le _
  have v : n < p^i := by
    by_contra! e
    exact l.not_ge (Nat.le_log_of_pow_le hp.one_lt e)
  rw [Nat.mod_eq_of_lt (low.trans_lt v),Nat.mod_eq_of_lt v]
  exact low

private lemma term_dvd {n k p : ℕ} (pn : 0 < n) (pk : 0 < k)
    (h : p*n ∣ n.choose k) : p ∣ (n-1).choose (k-1) := by
  have e : n*(n-1).choose (k-1) = n.choose k * k := by
    simpa only [Nat.sub_add_cancel pn,Nat.sub_add_cancel pk] using
      Nat.add_one_mul_choose_eq (n-1) (k-1)
  apply Nat.dvd_of_mul_dvd_mul_left pn
  rw [e,mul_comm n]
  exact dvd_mul_of_dvd_left h _

/-- Only one nonzero block of low ternary digits needs to give a coprime index. -/
private lemma prefix_test {M u j : ℕ} (e : u = M % 3^j) (h : u < M) :
    ¬ 9 ∣ (9*M+3).choose (9*u+2) := by
  have key : ¬ 3 ∣ (9*M+2).choose (9*u+1) := by
    apply noBorrow Nat.prime_three (by omega)
    intro i hi
    by_cases s : i = 1
    · subst i;norm_num;omega
    have z : 3^i = 9*3^(i-2) := by
      rw [show (9:ℕ)=3^2 by decide,←pow_add,show 2+(i-2)=i by omega]
    have t : u % 3^(i-2) ≤ M % 3^(i-2) := by
      rcases le_total (i-2) j with l|l
      · rw [e,Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 3 l)]
      have a := Nat.mod_lt M (show 0 < 3^j by positivity)
      have b := Nat.pow_le_pow_right (show 0 < 3 by decide) l
      rw [e,Nat.mod_eq_of_lt (a.trans_le b),←Nat.mod_mod_of_dvd M (Nat.pow_dvd_pow 3 l)]
      exact Nat.mod_le _ _
    have mod (x y : ℕ) (hy : y < 9) :
        (9*x+y) % (9*3^(i-2)) = 9*(x % 3^(i-2))+y := by
      rw [←Nat.mod_add_mod,Nat.mul_mod_mul_left]
      exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x (show 0 < 3^(i-2) by positivity);omega)
    rw [z, mod u 1 (by decide),mod M 2 (by decide)]
    omega
  intro bad
  have d := dvd_mul_of_dvd_left bad (9*u+2)
  rw [←Nat.add_one_mul_choose_eq (9*M+2) (9*u+1)] at d
  have e₂ : 3*3 ∣ 3*((3*M+1)*(9*M+2).choose (9*u+1)) := by
    rw [←mul_assoc,show 3*(3*M+1)=9*M+2+1 by ring]
    exact d
  rcases Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) e₂) with z|z
  · omega
  exact key z


private lemma same_base {x y p i : ℕ} (hp : Nat.Prime p) (h : 1 < x) (k : 1 < y)
    (e : p^i = x*y) : p ∣ x ∧ p ∣ y := by
  have go (z : ℕ) (hz : 1 < z) (d : z ∣ p^i) : p ∣ z := by
    obtain ⟨q,hq,qz⟩ := Nat.exists_prime_and_dvd hz.ne'
    rwa [←(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow (qz.trans d))]
  exact ⟨go x h (e ▸ dvd_mul_right x y),go y k (e ▸ dvd_mul_left y x)⟩

private lemma no_power {p i n : ℕ} (h : IsPrimePow n)
    (mp : p.Prime) (ip : i.Prime) (ne : p ≠ i) (a : p ∣ n) (b : i ∣ n) : False := by
  obtain ⟨q,m,pq,_,rfl⟩ := (isPrimePow_nat_iff _).mp h
  exact ne (((Nat.prime_dvd_prime_iff_eq mp pq).mp (mp.dvd_of_dvd_pow a)).trans
    ((Nat.prime_dvd_prime_iff_eq ip pq).mp (ip.dvd_of_dvd_pow b)).symm)

private lemma next_composite {t : ℕ} (ht : 0 < t) : ¬ IsPrimePow (64^t+1) := by
  let x := 4^t
  have hx : 4 ≤ x := Nat.le_self_pow ht.ne' _
  have e : 64^t+1 = (x+1)*((x-2)*(x+1)+3) := by
    have u : 64^t = x^3 := by unfold x;rw [←pow_mul,mul_comm, pow_mul];norm_num
    rw [u]
    have l : x-2+2=x := Nat.sub_add_cancel (by omega)
    nth_rw 1 2 4 [←l]
    ring
  intro h
  obtain ⟨p,i,pr,_,eq⟩ := (isPrimePow_nat_iff _).mp h
  obtain ⟨a,b⟩ := same_base pr (by omega) (by omega) (eq.trans e)
  have d : p ∣ 3 := (Nat.dvd_add_right (dvd_mul_of_dvd_right a (x-2))).mp b
  have z : p = 3 := (Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp d
  have rem : x % 3 = 1 := by
    have g := (show 4 ≡ 1 [MOD 3] by decide).pow t
    simpa [Nat.ModEq,x] using g
  rw [z] at a
  omega

private lemma basic {t : ℕ} (ht : 0 < t) :
    64 ≤ 64^t ∧ (64^t+2) % 9 = 3 ∧ 2 ∣ 64^t+2 ∧ Nat.Coprime (64^t+2) 5 := by
  have rem : 64^t % 9 = 1 := by
    simpa [Nat.ModEq] using (show 64 ≡ 1 [MOD 9] by decide).pow t
  have ev : 2 ∣ 64^t := dvd_pow (by decide) ht.ne'
  refine ⟨Nat.le_self_pow ht.ne' _,by omega,by omega,?_⟩
  apply Nat.Coprime.symm
  rw [Nat.prime_five.coprime_iff_not_dvd]
  have a : 64^t % 5 = 1 ∨ 64^t % 5 = 4 := by
    clear ht ev rem
    induction t with
    | zero => decide
    | succ i ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h <;> rw [h] <;> decide
  omega

private lemma interval {t : ℕ} (ht : 0 < t) : peak (64^t+2) = 64^t := by
  obtain ⟨_,rem,ev,_⟩ := basic ht
  let S := {m : ℕ | m ≤ 64^t+2 ∧ IsPrimePow m}
  have lo : 64^t ∈ S := by
    refine ⟨by omega,(isPrimePow_nat_iff _).mpr ⟨2,6*t,Nat.prime_two,by omega,?_⟩⟩
    rw [pow_mul];norm_num
  have bu : BddAbove S := ⟨64^t+2,fun _ h => h.1⟩
  apply Nat.le_antisymm _ (le_csSup bu lo)
  obtain ⟨cap,pp⟩ := Nat.sSup_mem (Set.nonempty_of_mem lo) bu
  change sSup S ≤ 64^t
  rcases (show sSup S ≤ 64^t ∨ sSup S = 64^t+1 ∨ sSup S = 64^t+2 by omega) with l|e|e
  · exact l
  · exact False.elim (next_composite ht (e ▸ pp))
  exact False.elim (no_power (n:=64^t+2) (e ▸ pp) Nat.prime_two Nat.prime_three
    (by decide) ev (by omega))


private lemma avoid_small {p n : ℕ} (hp : Nat.Prime p) (large : 5 ≤ p)
    (div : p ∣ n) (hn : 5 ≤ n) : ¬ p*n ∣ n.choose 5 := by
  intro h
  have u : p ∣ (n-1).choose 4 := term_dvd (by omega) (by decide : 0 < 5) h
  refine noBorrow hp (by omega : 4 ≤ n-1) ?_ u
  intro i hi
  have d : p ∣ p^i := dvd_pow_self p hi.ne'
  have np : (n-1) % p = p-1 := by
    have e : (n-1+1) % p = 0 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      exact Nat.mod_eq_zero_of_dvd div
    rw [←Nat.mod_add_mod] at e
    have b := Nat.mod_lt (n-1) hp.pos
    by_contra! bad
    rw [Nat.mod_eq_of_lt (by omega)] at e
    omega
  rw [Nat.mod_eq_of_lt ((by omega : 4 < p).trans_le (Nat.le_self_pow hi.ne' _))]
  have t := Nat.mod_le ((n-1) % p^i) p
  rw [Nat.mod_mod_of_dvd _ d,np] at t
  omega

private lemma in_band {t k : ℕ} (ht : 0 < t) :
    k ∈ band (64^t+2) ↔ 2 < k ∧ k < 64^t ∧ (64^t+2).Coprime k := by
  rw [band,interval ht,mem_filter,mem_Ioo]
  simp [and_assoc]

private lemma foreign {p t : ℕ} (ht : 0 < t) (hp : Nat.Prime p)
    (big : 5 ≤ p) (np : ¬ p ∣ 64^t+2) : ¬ p ∣ content (64^t+2) := by
  intro d
  obtain ⟨lo,_,ev,five⟩ := basic ht
  have fd : p ∣ (64^t+2).choose 5 := d.trans (gcd_dvd ((in_band ht).mpr ⟨by decide,by omega,five⟩))
  have pn : p ≤ 64^t+2 := by
    apply hp.dvd_factorial.mp
    rw [←Nat.choose_mul_factorial_mul_factorial (by omega : 5 ≤ 64^t+2)]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left fd _) _
  let i := Nat.log p (64^t+2)
  have ip : 0 < i := Nat.log_pos hp.one_lt pn
  have b : p^i ≤ 64^t+2 := Nat.pow_log_le_self p (by omega)
  have pc : p ∣ p^i := dvd_pow_self _ ip.ne'
  have l : 5 ≤ p^i := big.trans (Nat.le_self_pow ip.ne' _)
  have top : p^i < 64^t := by
    by_contra! ge
    rcases (show p^i=64^t ∨ p^i=64^t+1 ∨ p^i=64^t+2 by omega) with e|e|e
    · have even : 2 ∣ p^i := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
        (Nat.prime_two.dvd_of_dvd_pow even)
      omega
    · exact next_composite ht ((isPrimePow_nat_iff _).mpr ⟨p,i,hp,ip,e⟩)
    · exact np (e ▸ pc)
  have mem := (in_band (k:=p^i) ht).mpr ⟨by omega,top,
    ((hp.coprime_iff_not_dvd.mpr np).pow_left i).symm⟩
  exact from_low hp pn (d.trans (gcd_dvd mem))

private lemma reduce {t k : ℕ} (ht : 0 < t) (mem : k ∈ band (64^t+2))
    (nine : ¬ 9 ∣ (64^t+2).choose k) : content (64^t+2) = 4*(64^t+2) := by
  obtain ⟨lo,rem,ev,five⟩ := basic ht
  have hh : 3 ≤ 6*t := by omega
  have e : 2^(6*t) = 64^t := by rw [pow_mul];norm_num
  have lower : 4*(64^t+2) ∣ content (64^t+2) := by
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨l,u,c⟩ := (in_band ht).mp hz
    rw [←e] at u c ⊢
    exact Conjectures.ArxivProblems.EvenBandQuadrupleDvdChoose _ _ hh l u c.symm
  obtain ⟨w,ew⟩ := lower
  suffices w=1 by rw [ew,this,mul_one]
  by_contra ne
  obtain ⟨p,hp,pw⟩ := Nat.exists_prime_and_dvd ne
  have pd : p ∣ content (64^t+2) := ew ▸ dvd_mul_of_dvd_right pw _
  have dp : p*(64^t+2) ∣ content (64^t+2) := by
    rw [ew,mul_assoc,mul_comm (64^t+2) w]
    exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_right pw _) _
  by_cases two : p=2
  · subst p
    obtain ⟨l,u,c,_,fail⟩ := Conjectures.ArxivProblems.EvenBandSharpValuation _ hh
    rw [e] at u c fail
    apply fail
    apply dvd_trans _ (gcd_dvd (f:=Nat.choose (64^t+2)) ((in_band ht).mpr ⟨l,u,c.symm⟩))
    change 16 ∣ content (64^t+2)
    rw [ew]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul_left 4 ev) pw
  by_cases three : p=3
  · subst p
    exact nine ((Nat.mul_dvd_mul (by decide : 3 ∣ 3) (by omega : 3 ∣ 64^t+2)).trans
      (dp.trans (gcd_dvd mem)))
  have big : 5 ≤ p := by
    have pp := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl;exact (by decide : ¬ Nat.Prime 4) hp
    omega
  by_cases div : p ∣ 64^t+2
  · exact avoid_small hp big div (by omega) (dp.trans (gcd_dvd
      ((in_band ht).mpr ⟨by decide,by omega,five⟩)))
  exact foreign ht hp big div pd


private def digits (t : ℕ) := (64^t-1)/9

private lemma expand (t : ℕ) : 64^t=9*digits t+1 := by
  have rem : 64^t % 9 = 1 := by
    simpa [Nat.ModEq] using (show 64 ≡ 1 [MOD 9] by decide).pow t
  have hi : 0 < 64^t := by positivity
  have d : 9 ∣ 64^t-1 := by omega
  unfold digits
  rw [Nat.mul_div_cancel' d,Nat.sub_add_cancel hi]

private lemma success {t j : ℕ} (ht : 0 < t) (big : 3^j ≤ digits t)
    (cop : Nat.Coprime (64^t+2) (9*(digits t % 3^j)+2)) :
    content (64^t+2) = 4*(64^t+2) := by
  let u := digits t % 3^j
  have pu : 0 < u := by
    by_contra! z
    have a : Nat.Coprime (64^t+2) (9*u+2) := cop
    rw [show u=0 by omega] at a
    exact Nat.prime_two.coprime_iff_not_dvd.mp a.symm (basic ht).2.2.1
  have less : u < digits t := (Nat.mod_lt _ (by positivity : 0 < 3^j)).trans_le big
  have test := prefix_test (u:=u) (M:=digits t) (j:=j) rfl less
  have eq : 64^t+2=9*digits t+3 := by have := expand t;omega
  apply reduce ht ((in_band ht).mpr ⟨by omega,by omega,cop⟩)
  rw [eq]
  exact test


private lemma lte (d i : ℕ) :
    1 ≡ 64^i [MOD 9*3^d] ↔ 3^d ∣ i := by
  rcases eq_zero_or_pos i with e|p
  · simp [e,Nat.ModEq]
  have u : 1 < 64^i := Nat.one_lt_pow p.ne' (by decide)
  have h := Nat.multiplicity_pow_sub_pow (x:=64) (y:=1) (p:=3)
    (by decide) (by decide) (by decide) (by decide) p.ne'
  rw [one_pow] at h
  have val : multiplicity 3 (64-1 : ℕ) = 2 := by
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      by_contra! large
      exact (by decide : ¬ (3:ℕ)^3 ∣ 64-1) ((multiplicity_dvd_iff_le (by decide)).mpr large)
    exact (multiplicity_dvd_iff_le (by decide)).mp (by decide)
  rw [Nat.modEq_iff_dvd' u.le, show (9:ℕ)=3^2 by decide,←pow_add,
    multiplicity_dvd_iff_le (by omega),h,val,multiplicity_dvd_iff_le p.ne']
  omega

private lemma digit_iff_le {a b d : ℕ} (le : a ≤ b) :
    digits a ≡ digits b [MOD 3^d] ↔ a ≡ b [MOD 3^d] := by
  have base : Nat.Coprime (9*3^d) (64^a) := by
    rw [show (9:ℕ)=3^2 by decide,←pow_add]
    exact ((show Nat.Coprime 3 64 by decide).pow_left _).pow_right _
  have mul : 64^a*64^(b-a)=64^b := by rw [←pow_add,Nat.add_sub_of_le le]
  rw [Nat.modEq_iff_dvd' le,←lte]
  constructor
  · intro h
    apply Nat.ModEq.cancel_left_of_coprime base
    rw [mul_one,mul,expand a,expand b]
    exact (h.mul_left' 9).add_right 1
  intro h
  have v := h.mul_left (64^a)
  rw [mul_one,mul,expand a,expand b] at v
  exact Nat.ModEq.mul_left_cancel' (by decide : 9 ≠ 0) (v.add_right_cancel' 1)

private lemma digit_iff (a b d : ℕ) :
    digits a ≡ digits b [MOD 3^d] ↔ a ≡ b [MOD 3^d] := by
  rcases le_total a b with e|e
  · exact digit_iff_le e
  exact ⟨fun h => ((digit_iff_le e).mp h.symm).symm,fun h => ((digit_iff_le e).mpr h.symm).symm⟩

private def eligible (q : ℕ) := Nat.Prime q ∧ 3 < q ∧ ∃ t : ℕ, q ∣ 64^t+2
private noncomputable def cycle (q : ℕ) := orderOf (64 : ZMod q)

private lemma finite_cycle {q : ℕ} (h : eligible q) : IsOfFinOrder (64 : ZMod q) := by
  have : Fact q.Prime := ⟨h.1⟩
  have cop : ¬ q ∣ 2 := fun d => (not_lt.mpr (Nat.le_of_dvd (by decide : 0 < 2) d))
    (by have := h.2.1;omega)
  have u : (2:ZMod q) ≠ 0 := by
    simpa using (mt (ZMod.natCast_eq_zero_iff 2 q).mp cop)
  rw [show (64:ZMod q) = 2^6 by norm_num]
  exact ((isUnit_iff_ne_zero.mpr u).pow 6).isOfFinOrder

private lemma cycle_pos {q : ℕ} (h : eligible q) : 0 < cycle q := (finite_cycle h).orderOf_pos

private lemma power_iff (q t : ℕ) : q ∣ 64^t+2 ↔ (64:ZMod q)^t = -2 := by
  rw [←ZMod.natCast_eq_zero_iff,eq_neg_iff_add_eq_zero]
  push_cast
  rfl

private lemma coprime_cycle {q : ℕ} (h : eligible q) : Nat.Coprime 3 (cycle q) := by
  obtain ⟨t,u⟩ := h.2.2
  have e : (64:ZMod q)^(6*t)=(64:ZMod q)^1 := by
    rw [mul_comm,pow_mul,(power_iff q t).mp u]
    norm_num
  have a : 6*t ≡ 1 [MOD cycle q] := (finite_cycle h).pow_eq_pow_iff_modEq.mp e
  apply Nat.prime_three.coprime_iff_not_dvd.mpr
  intro d
  have t := a.of_dvd d
  unfold Nat.ModEq at t
  omega

private lemma same_residue {q : ℕ} (h : eligible q) {i j : ℕ} (r : q ∣ 64^j+2) :
    q ∣ 64^i+2 ↔ i ≡ j [MOD cycle q] := by
  rw [power_iff,←(power_iff q j).mp r]
  exact (finite_cycle h).pow_eq_pow_iff_modEq

private lemma rare_periods {A : Finset ℕ} (h : ∀ q ∈ A, eligible q) {d : ℕ}
    (pd : 0 < d) (same : ∀ q ∈ A, cycle q = d) : A.card ≤ 6*d := by
  have lo : 2^A.card ≤ ∏ q ∈ A, q := by
    rw [←prod_const]
    exact prod_le_prod fun i hi => (h _ hi).1.two_le
  let x := 64^d-1
  have px : 0 < x := Nat.sub_pos_of_lt (Nat.one_lt_pow pd.ne' (by decide))
  have sub : A ⊆ x.primeFactors := by
    intro q hq
    refine Nat.mem_primeFactors.mpr ⟨(h _ hq).1,?_,px.ne'⟩
    have e : (64:ZMod q)^d = 1 := by rw [←same q hq];exact pow_orderOf_eq_one _
    have key : 1 ≡ 64^d [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by push_cast;exact e.symm)
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ 64^d)).mp key
  have small := Nat.le_of_dvd px
    ((Finset.prod_dvd_prod_of_subset A x.primeFactors (fun x : ℕ => x) sub).trans (Nat.prod_primeFactors_dvd x))
  have high : 2^A.card ≤ 2^(6*d) := by
    rw [pow_mul];norm_num
    exact lo.trans (small.trans (Nat.sub_le _ _))
  by_contra! lt
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge high


open scoped Classical
private noncomputable def cost (q : ℕ) : ℝ :=
  if eligible q then 1 / ((q:ℝ) * cycle q) else 0

private lemma cost_nn (q) : 0 ≤ cost q := by unfold cost;split <;> positivity

private lemma split_cost {q : ℕ} (hq : eligible q) :
    cost q ≤ 1/(q:ℝ)^((4:ℝ)/3)+1/(cycle q:ℝ)^4 := by
  rw [cost,ite_eq_left hq]
  have pq : 0 < (q:ℝ) := by exact_mod_cast hq.1.pos
  have pc : 0 < (cycle q:ℝ) := by exact_mod_cast cycle_pos hq
  rcases le_total q (cycle q ^ 3) with s|s
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    rw [show (4:ℝ)/3 = 1+1/3 by norm_num,Real.rpow_add pq,Real.rpow_one]
    apply mul_le_mul_of_nonneg_left _ pq.le
    have t := Real.rpow_le_rpow pq.le (show (q:ℝ) ≤ (cycle q:ℝ)^3 by exact_mod_cast s)
      (by norm_num : (0:ℝ) ≤ 1/3)
    rw [←Real.rpow_natCast_mul pc.le] at t
    norm_num at t
    exact t
  apply le_add_of_nonneg_of_le (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast s) pc.le

private lemma costs_summable : Summable cost := by
  have h := Real.summable_one_div_nat_rpow.mpr (show (1:ℝ) < 4/3 by norm_num)
  have g := Real.summable_one_div_nat_pow.mpr (show 1 < (3:ℕ) by decide)
  refine summable_of_sum_le cost_nn (c:=(∑' q : ℕ, 1/(q:ℝ)^((4:ℝ)/3)) +
      6 * ∑' d : ℕ, 1/(d:ℝ)^3) fun A => ?_
  let S := A.filter eligible
  have good (q) (hq : q ∈ S) := (mem_filter.mp hq).2
  have same : ∑ q ∈ A, cost q = ∑ q ∈ S, cost q := by
    symm
    refine sum_subset (filter_subset _ _) fun q hq out => ?_
    exact ite_eq_right (fun a => out (mem_filter.mpr ⟨hq,a⟩))
  rw [same]
  apply (sum_le_sum (s:=S) (fun q hq => split_cost (good q hq))).trans
  rw [sum_add_distrib]
  apply add_le_add (h.sum_le_tsum S fun _ _ => by positivity)
  let U := S.image cycle
  rw [←sum_fiberwise_of_maps_to (t:=U) (g:=cycle) (fun q hq => mem_image_of_mem cycle hq)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (g.sum_le_tsum U (fun _ _ => by positivity)) (by norm_num : (0:ℝ) ≤ 6))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have pd : 0 < d := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
    exact cycle_pos (good _ hq)
  have size := rare_periods (A:=S.filter (fun q => cycle q=d))
    (fun _ e => good _ (mem_filter.mp e).1) pd (fun _ e => (mem_filter.mp e).2)
  rw [sum_congr rfl (g:=fun _ => 1/(d:ℝ)^4)
    (fun q e => by rw [(mem_filter.mp e).2]),sum_const,nsmul_eq_mul]
  calc
    _ ≤ 6*(d:ℝ)*(1/(d:ℝ)^4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
    _ = _ := by field_simp

private lemma tail_cost {ε : ℝ} (pe : 0 < ε) :
    ∃ B : ℕ, ∀ U : Finset ℕ, (∀ q ∈ U, B < q) → ∑ q ∈ U, cost q < ε := by
  obtain ⟨S,h⟩ := summable_iff_vanishing_norm.mp costs_summable ε pe
  refine ⟨S.sup id,fun U hu => lt_of_le_of_lt (Real.le_norm_self _) (h U ?_)⟩
  exact disjoint_left.mpr fun q a b => (hu _ a).not_ge (le_sup (f:=id) b)

private lemma bijective_sum {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    (e : α → β) (inj : Set.InjOn e s) (maps : ∀ x ∈ s, e x ∈ t)
    (same : s.card=t.card) (g : β → ℝ) :
    ∑ x ∈ s, g (e x) = ∑ y ∈ t, g y := by
  have cover : s.image e = t := eq_of_subset_of_card_le
    (image_subset_iff.mpr maps) (by rw [card_image_iff.mpr inj,same])
  rw [←sum_image inj,cover]

private lemma rectangles (m n : ℕ) (p : 0 < m) (f : ℕ → ℝ) :
    ∑ z ∈ range (m*n), f z = ∑ i ∈ range m, ∑ j ∈ range n, f (i+m*j) := by
  let e : ℕ × ℕ → ℕ := fun a => a.1 + m*a.2
  have dec (a : ℕ × ℕ) (ha : a ∈ range m ×ˢ range n) :
      e a / m = a.2 ∧ e a % m = a.1 :=
    (Nat.div_mod_unique p).mpr ⟨rfl,mem_range.mp (mem_product.mp ha).1⟩
  have inj : Set.InjOn e ↑(range m ×ˢ range n) := by
    intro x hx y hy eq
    have a := dec x hx
    rw [eq] at a
    exact Prod.ext (a.2.symm.trans (dec y hy).2) (a.1.symm.trans (dec y hy).1)
  have maps (a : ℕ × ℕ) (ha : a ∈ range m ×ˢ range n) : e a ∈ range (m*n) := by
    obtain ⟨u,v⟩ := mem_product.mp ha
    have x := mem_range.mp u
    have y := mem_range.mp v
    apply mem_range.mpr
    unfold e
    nlinarith [Nat.mul_le_mul_left m (show a.2+1 ≤ n from y)]
  rw [←bijective_sum e inj maps (by simp)]
  exact sum_product _ _ _

private lemma sum_blocks (m n : ℕ) (pm : 0 < m) (f : ℕ → ℝ) :
    ∑ z ∈ range (m*n), f (z % m) = n * ∑ i ∈ range m, f i := by
  rw [rectangles _ _ pm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hi)]

/-- In a complete multiple of its period there is just one residue
class where q divides the row index. -/
private lemma hit_count {q L : ℕ} (hq : eligible q) (d : cycle q ∣ L) :
    (∑ v ∈ range L, if q ∣ 64^v+2 then (1:ℝ)/q else 0) = L * cost q := by
  have p := cycle_pos hq
  obtain ⟨a,ha⟩ := hq.2.2
  let f : ℕ → ℝ := fun z => if z=a % cycle q then 1/(q:ℝ) else 0
  have e : (∑ z ∈ range (cycle q), f z) = 1/(q:ℝ) := by
    simp [f,mem_range.mpr (Nat.mod_lt a p)]
  obtain ⟨k,rfl⟩ := d
  simp_rw [same_residue hq ha,Nat.ModEq]
  change ∑ v ∈ range (cycle q*k), f (v % cycle q) = _
  rw [sum_blocks _ _ p,e,cost,ite_eq_left hq,Nat.cast_mul]
  have pq : (0:ℝ) < q := by exact_mod_cast hq.1.pos
  field_simp

private def wheel (A : Finset ℕ) := 2*∏ q ∈ A, q
private noncomputable def weight (A : Finset ℕ) := ∑ q ∈ A, (1:ℝ)/q

private lemma wheel_pos {A : Finset ℕ} (h : ∀ q ∈ A, eligible q) : 0 < wheel A :=
  Nat.mul_pos (by decide) (prod_pos fun q hq => (h q hq).1.pos)

private lemma wheel_prime {A : Finset ℕ} (h : ∀ q ∈ A, eligible q) :
    Nat.Coprime (wheel A) 3 := by
  apply Nat.Coprime.symm
  refine Nat.coprime_mul_iff_right.mpr ⟨by decide,Nat.coprime_prod_right_iff.mpr fun q hq => ?_⟩
  rw [Nat.prime_three.coprime_iff_not_dvd,Nat.prime_dvd_prime_iff_eq Nat.prime_three (h _ hq).1]
  exact (h _ hq).2.1.ne

private lemma totient_product {A : Finset ℕ} (h : ∀ q ∈ A, eligible q) :
    (wheel A:ℝ) * Real.exp (-2*weight A) ≤ 2*((wheel A).totient:ℝ) := by
  induction A using Finset.induction_on with
  | empty => simp [wheel,weight]
  | @insert q S out ih =>
    have hs : ∀ p ∈ S, eligible p := fun p hp => h p (mem_insert_of_mem hp)
    have hp := (h q (mem_insert_self q S)).1
    have lg := (h q (mem_insert_self q S)).2.1
    have cop : q.Coprime (wheel S) := by
      refine Nat.coprime_mul_iff_right.mpr ⟨hp.coprime_iff_not_dvd.mpr (fun d =>
        (Nat.le_of_dvd (by decide : 0 < 2) d).not_gt (by omega)),?_⟩
      apply Nat.coprime_prod_right_iff.mpr
      intro p mem
      rw [hp.coprime_iff_not_dvd,Nat.prime_dvd_prime_iff_eq hp (hs _ mem).1]
      exact fun e => out (e ▸ mem)
    have q2 : (2:ℝ) ≤ q := by exact_mod_cast hp.two_le
    have rem : (q:ℝ)*Real.exp (-2*(1/(q:ℝ))) ≤ q-1 := by
      have z := Real.add_one_le_exp (2/(q:ℝ))
      rw [show -2*(1/(q:ℝ))=-(2/q) by ring,Real.exp_neg,←div_eq_mul_inv]
      apply (div_le_iff₀ (by positivity)).mpr
      apply le_trans _ (mul_le_mul_of_nonneg_left z (by linarith : (0:ℝ) ≤ q-1))
      field_simp
      linarith
    have w : wheel (insert q S) = q*wheel S := by
      unfold wheel
      rw [prod_insert out];ring
    have a : weight (insert q S) = 1/(q:ℝ)+weight S := sum_insert out
    rw [w,Nat.totient_mul cop,Nat.totient_prime hp,a,mul_add,Real.exp_add]
    push_cast [Nat.cast_sub hp.one_lt.le]
    calc
      _ = ((q:ℝ)*Real.exp (-2*(1/q)))*((wheel S:ℝ)*Real.exp (-2*weight S)) := by ring
      _ ≤ ((q:ℝ)-1)*(2*((wheel S).totient:ℝ)) := mul_le_mul rem (ih hs) (by positivity) (by linarith)
      _ = _ := by ring

private lemma perm_count {m a : ℕ} (pm : 0 < m) (ca : Nat.Coprime m a) (b : ℕ) :
    (∑ z ∈ range m, if m.Coprime (a*z+b) then (1:ℝ) else 0) = m.totient := by
  let f := fun z => (a*z+b) % m
  have inj : Set.InjOn f (range m) := by
    intro x hx y hy eq
    have e : a*x+b ≡ a*y+b [MOD m] := eq
    have t := Nat.ModEq.cancel_left_of_coprime ca (e.add_right_cancel' b)
    exact t.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have cop (x : ℕ) : m.Coprime (a*x+b) ↔ m.Coprime (f x) := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,Nat.gcd_comm,Nat.coprime_iff_gcd_eq_one]
  simp_rw [cop]
  rw [bijective_sum (t:=range m) f inj (fun _ _ => mem_range.mpr (Nat.mod_lt _ pm)) rfl
    (fun z => if m.Coprime z then 1 else 0)]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.totient_eq_card_coprime]


private noncomputable def saving (K : ℝ) : ℝ := Real.exp (-2*K)/4

private lemma save_pos (K : ℝ) : 0 < saving K := by unfold saving;positivity

private lemma save_le {K : ℝ} (p : 0 ≤ K) : saving K ≤ 1 := by
  have t : Real.exp (-2*K) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold saving
  linarith

private lemma long_count {a m n : ℕ} (pm : 0 < m) (ca : Nat.Coprime m a)
    (long : m ≤ n) (b : ℕ) :
    (n:ℝ) * (m.totient:ℝ) ≤
      2*m*(∑ z ∈ range n, if m.Coprime (a*z+b) then (1:ℝ) else 0) := by
  let f (z : ℕ) := if m.Coprime (a*z+b) then (1:ℝ) else 0
  have per (z : ℕ) : f z = f (z % m) := by
    have e : z ≡ z % m [MOD m] := by simp [Nat.ModEq]
    have eq := ((e.mul_left a).add_right b).gcd_eq
    simp only [f,Nat.coprime_comm (n:=m),Nat.coprime_iff_gcd_eq_one,eq]
  have g : ↑(n/m)*(m.totient:ℝ) ≤ ∑ z ∈ range n, f z := by
    calc
      _ = ↑(n/m)*∑ x ∈ range m, f x := by rw [show ∑ x ∈ range m, f x = (m.totient:ℝ) from perm_count pm ca b]
      _ = ∑ z ∈ range (m*(n/m)), f (z % m) := (sum_blocks _ _ pm f).symm
      _ = ∑ z ∈ range (m*(n/m)), f z := sum_congr rfl fun z _ => (per z).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (Nat.mul_div_le n m))
        fun _ _ _ => by unfold f;split <;> norm_num
  have size : n ≤ 2*m*(n/m) := by
    have u := Nat.le_mul_of_pos_right m (Nat.div_pos long pm)
    rw [mul_assoc]
    have t := Nat.mod_lt n pm
    have e := Nat.mod_add_div n m
    omega
  apply le_trans _ (mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ 2*m by positivity))
  rw [←mul_assoc (2*(m:ℝ))]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)

private lemma block_saving {A : Finset ℕ} (h : ∀ p ∈ A, eligible p) {K : ℝ}
    (cheap : weight A ≤ K) {n : ℕ} (long : wheel A ≤ n) (i x : ℕ) :
    n*saving K ≤ ∑ z ∈ range n, if (wheel A).Coprime (9*(x+3^i*z)+2) then (1:ℝ) else 0 := by
  have cp : (wheel A).Coprime (9*3^i) := by
    rw [show (9:ℕ)=3^2 by decide,←pow_add]
    exact (wheel_prime h).pow_right _
  have p := wheel_pos h
  have a := long_count p cp long (9*x+2)
  simp_rw [show ∀ z : ℕ, 9*3^i*z+(9*x+2)=9*(x+3^i*z)+2 from fun _ => by ring] at a
  have e := Real.exp_le_exp.mpr (show -2*K ≤ -2*weight A by linarith)
  have u := (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) (wheel A))).trans (totient_product h)
  apply le_of_mul_le_mul_left _ (by exact_mod_cast p : (0:ℝ) < wheel A)
  unfold saving
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n),a]


private def pick (b i x : ℕ) := 9*(x % 3^(b*i))+2

private def missed (b w m x : ℕ) := ∀ i ≤ m, ¬ Nat.Coprime w (pick b i x)

/-- Each further block of b ternary digits removes a fixed fraction
of the prefixes which have not yet passed the small-prime test. -/
private lemma decay {A : Finset ℕ} (h : ∀ p ∈ A, eligible p) {K : ℝ}
    (pk : 0 ≤ K) (cheap : weight A ≤ K) {b : ℕ} (long : wheel A ≤ 3^b) (m : ℕ) :
    (∑ x ∈ range (3^(b*m)), if missed b (wheel A) m x then (1:ℝ) else 0) ≤
      (3:ℝ)^(b*m)*(1-saving K)^m := by
  have nonneg := sub_nonneg.mpr (save_le pk)
  induction m with
  | zero => simp only [mul_zero,pow_zero,range_one,sum_singleton,mul_one];split <;> norm_num
  | succ m ih =>
    let R := 3^(b*m)
    let L := 3^b
    let w := wheel A
    let f (m x : ℕ) : ℝ := if missed b w m x then 1 else 0
    have rp : 0 < R := by unfold R;positivity
    have one (x : ℕ) (hx : x ∈ range R) :
        ∑ z ∈ range L, f (m+1) (x+R*z) ≤ f m x * (L*(1-saving K)) := by
      have xr := mem_range.mp hx
      have inherit (z : ℕ) (miss : missed b w (m+1) (x+R*z)) : missed b w m x := by
        intro i hi
        have e : (x+R*z) % R=x := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt xr]
        have d : 3^(b*i) ∣ R := Nat.pow_dvd_pow _ (Nat.mul_le_mul_left _ hi)
        have eq : pick b i (x+R*z) = pick b i x := by
          unfold pick
          rw [←Nat.mod_mod_of_dvd (x+R*z) d,e]
        exact eq ▸ miss i (by omega)
      by_cases hit : missed b w m x
      · rw [show f m x = 1 by simp [f,hit],one_mul]
        let g (z : ℕ) : ℝ := if w.Coprime (9*(x+R*z)+2) then 1 else 0
        have estimate : (∑ z ∈ range L, f (m+1) (x+R*z)) + ∑ z ∈ range L, g z ≤ L := by
          rw [←sum_add_distrib]
          calc
            _ ≤ ∑ _z ∈ range L, (1:ℝ) := by
              refine sum_le_sum fun z hz => ?_
              have bound : x+R*z < 3^(b*(m+1)) := by
                rw [Nat.mul_succ,pow_add]
                change x+R*z < R*L
                have e := Nat.mul_le_mul_left R (show z+1 ≤ L from mem_range.mp hz)
                rw [Nat.mul_succ] at e
                omega
              unfold f g
              split_ifs with u v v
              · have fail := u (m+1) le_rfl
                rw [pick,Nat.mod_eq_of_lt bound] at fail
                contradiction
              all_goals norm_num
            _ = _ := by simp
        have floor : (L:ℝ)*saving K ≤ ∑ z ∈ range L, g z := block_saving h cheap long (b*m) x
        linarith
      rw [show f m x=0 by simp [f,hit],zero_mul]
      exact le_of_eq (sum_eq_zero fun z _ => ite_eq_right (fun t => hit (inherit z t)))
    rw [Nat.mul_succ,pow_add,rectangles _ _ rp]
    apply (sum_le_sum one).trans
    rw [←sum_mul]
    apply (mul_le_mul_of_nonneg_right ih
      (show (0:ℝ) ≤ L*(1-saving K) by positivity)).trans
    unfold L
    rw [pow_add,pow_succ (1-saving K),Nat.cast_pow]
    push_cast
    exact le_of_eq (by ring)


private lemma scarce {q : ℕ} (pq : 0 < q) (R : ℕ) :
    (∑ x ∈ range R, if q ∣ 9*x+2 then (1:ℝ) else 0) ≤ 9*R * (1/(q:ℝ)) := by
  let U := (range R).filter fun x => q ∣ 9*x+2
  have a : U.card ≤ (Icc 1 (9*R/q)).card := by
    apply card_le_card_of_injOn (fun x => (9*x+2)/q)
    · intro x hx
      obtain ⟨l,d⟩ := mem_filter.mp hx
      have u := mem_range.mp l
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) d) pq,
        Nat.div_le_div_right (by omega)⟩
    intro x hx y hy eq
    have t := congrArg (q*·) eq
    change q*((9*x+2)/q) = q*((9*y+2)/q) at t
    rw [Nat.mul_div_cancel' (mem_filter.mp hx).2,Nat.mul_div_cancel' (mem_filter.mp hy).2] at t
    omega
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at a
  apply (Nat.cast_le.mpr a).trans
  rw [←mul_div_assoc,mul_one]
  simpa using (Nat.cast_div_le (α:=ℝ) (m:=9*R) (n:=q))

private lemma rare_prefix {q b i m : ℕ} (pq : 0 < q) (le : i ≤ m) :
    (∑ x ∈ range (3^(b*m)), if q ∣ pick b i x then (1:ℝ) else 0) ≤
    (3:ℝ)^(b*m)*9*(1/(q:ℝ)) := by
  have d : 3^(b*i) ∣ (3:ℕ)^(b*m) := Nat.pow_dvd_pow _ (Nat.mul_le_mul_left _ le)
  obtain ⟨w,e⟩ := d
  let f (x : ℕ) := if q ∣ 9*x+2 then (1:ℝ) else 0
  change (∑ x ∈ range (3^(b*m)), f (x % 3^(b*i))) ≤ _
  rw [e,sum_blocks _ _ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (scarce pq _) (Nat.cast_nonneg (α:=ℝ) w)).trans
  have t : (3:ℝ)^(b*m)=3^(b*i)*w := by exact_mod_cast e
  rw [t]
  push_cast
  exact le_of_eq (by ring)

private lemma missed_compared {A E : Finset ℕ} (good : ∀ q ∈ E, eligible q)
    (m b : ℕ) :
    (∑ x ∈ range (3^(b*m)), if missed b (wheel (A ∪ E)) m x then (1:ℝ) else 0) ≤
    (∑ x ∈ range (3^(b*m)), if missed b (wheel A) m x then (1:ℝ) else 0) +
      (3:ℝ)^(b*m)*(9*(m+1)*weight E) := by
  let f (i q x : ℕ) : ℝ := if q ∣ pick b i x then 1 else 0
  have pos (i q x) : 0 ≤ f i q x := by unfold f;split <;> norm_num
  let R := 3^(b*m)
  have budget : ∑ x ∈ range R, ∑ i ∈ range (m+1), ∑ q ∈ E, f i q x ≤
      (3:ℝ)^(b*m)*(9*(m+1)*weight E) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ range (m+1), ((3:ℝ)^(b*m)*9*weight E) := by
        refine sum_le_sum fun i hi => ?_
        rw [sum_comm,weight,mul_sum]
        exact sum_le_sum fun q hq => rare_prefix (good _ hq).1.pos (Nat.le_of_lt_succ (mem_range.mp hi))
      _ = _ := by rw [sum_const,nsmul_eq_mul,card_range];push_cast;ring
  apply le_trans _ (add_le_add le_rfl budget)
  rw [←sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have none : 0 ≤ ∑ i ∈ range (m+1), ∑ q ∈ E, f i q x :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => pos _ _ _
  split_ifs with all bad bad
  · exact le_add_of_nonneg_right none
  · unfold missed at bad
    push Not at bad
    obtain ⟨i,hi,hit⟩ := bad
    have out := all i hi
    have d : ∃ q ∈ E, q ∣ pick b i x := by
      by_contra! survive
      rw [wheel,Nat.coprime_mul_iff_left,Nat.coprime_prod_left_iff] at hit out
      refine out ⟨hit.1,fun q hq => ?_⟩
      rcases mem_union.mp hq with a|e
      · exact hit.2 q a
      exact (good _ e).1.coprime_iff_not_dvd.mpr (survive _ e)
    obtain ⟨q,hq,div⟩ := d
    rw [zero_add]
    have t : f i q x = 1 := ite_eq_left div
    rw [←t]
    exact (single_le_sum (f:=fun p => f i p x) (fun _ _ => pos _ _ _) hq).trans
      (single_le_sum (f:=fun j => ∑ p ∈ E, f j p x) (fun _ _ => sum_nonneg fun _ _ => pos _ _ _)
        (mem_range.mpr (Nat.lt_succ_of_le hi)))
  all_goals linarith only [none]


private lemma column {A E : Finset ℕ} (good : ∀ q ∈ A, eligible q)
    (other : ∀ q ∈ E, eligible q) {K : ℝ} (pk : 0 < K) {b : ℕ}
    (long : wheel A ≤ 3^b) (m : ℕ) :
    (∑ x ∈ range (3^(b*m)), if missed b (wheel (A ∪ E)) m x then (1:ℝ) else 0) ≤
      (3:ℝ)^(b*m)*((1-saving K)^m+weight A/K+9*(m+1)*weight E) := by
  apply (missed_compared other m b).trans
  rw [mul_add ((3:ℝ)^(b*m))]
  apply add_le_add_left
  rcases le_total (weight A) K with cheap|expensive
  · apply (decay good pk.le cheap long m).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by unfold weight;positivity)
  have one : (1:ℝ) ≤ (1-saving K)^m+weight A/K :=
    le_add_of_nonneg_of_le (pow_nonneg (sub_nonneg.mpr (save_le pk.le)) _)
      ((one_le_div pk).mpr expensive)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) one)
  calc
    _ ≤ ∑ _ ∈ range (3^(b*m)), (1:ℝ) := sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

private def active (Q : Finset ℕ) (v : ℕ) := Q.filter fun q => q ∣ 64^v+2

private lemma exact_mean {Q : Finset ℕ} (ok : ∀ p ∈ Q, eligible p)
    {L : ℕ} (period : ∀ p ∈ Q, cycle p ∣ L) :
    (∑ v ∈ range L, weight (active Q v)) = L * ∑ q ∈ Q, cost q := by
  simp only [weight,active,sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun q hq => hit_count (ok _ hq) (period _ hq)

private lemma averaged {S T : Finset ℕ} {L : ℕ} (valid : ∀ p ∈ S ∪ T, eligible p)
    (period : ∀ p ∈ S ∪ T, cycle p ∣ L) {K : ℝ} (pk : 0 < K)
    {b : ℕ} (long : wheel S ≤ 3^b) (m : ℕ) :
    (∑ v ∈ range L, ∑ x ∈ range (3^(b*m)),
      if missed b (wheel (active (S ∪ T) v)) m x then (1:ℝ) else 0) ≤
    L * (3:ℝ)^(b*m) * ((1-saving K)^m+(∑ q ∈ S, cost q)/K+
      9*(m+1)*(∑ q ∈ T, cost q)) := by
  have vs (p) (h : p ∈ S) := valid p (mem_union_left _ h)
  have vt (p) (h : p ∈ T) := valid p (mem_union_right _ h)
  calc
    _ ≤ ∑ v ∈ range L, (3:ℝ)^(b*m) * ((1-saving K)^m + weight (active S v)/K
        +9*(m+1)*weight (active T v)) := by
      refine sum_le_sum fun v _ => ?_
      rw [show active (S ∪ T) v = active S v ∪ active T v from filter_union _ _ _]
      have sub : active S v ⊆ S := filter_subset _ _
      apply column (fun p hp => vs p (sub hp))
        (fun p hp => vt p (mem_filter.mp hp).1) pk _ m
      apply le_trans _ long
      exact Nat.le_of_dvd (wheel_pos vs) (Nat.mul_dvd_mul_left 2
        (prod_dvd_prod_of_subset _ _ _ sub))
    _ = _ := by
      rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range,
        ←sum_div,←mul_sum,exact_mean vs (fun p h => period p (mem_union_left _ h)),
        exact_mean vt (fun p h => period p (mem_union_right _ h))]
      ring

/-- Choose the mean-cost cutoff, number of trials and small-prime cutoff
in that order. The estimate then holds for any finite large-prime tail. -/
private lemma parameters {ε : ℝ} (pos : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∃ m B : ℕ, ∀ S T : Finset ℕ, (∀ q ∈ T, B < q) →
      (1-saving K)^m+(∑ q ∈ S, cost q)/K+9*(m+1)*(∑ q ∈ T, cost q) ≤ ε := by
  let C := ∑' q : ℕ, cost q
  have nn : 0 ≤ C := tsum_nonneg cost_nn
  let K := (C+1)/(ε/3)
  have pk : 0 < K := by unfold K; positivity
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε/3 by positivity)
    (sub_lt_self 1 (save_pos K))
  obtain ⟨B,hb⟩ := tail_cost (show 0 < ε/3/(9*((m:ℝ)+1)) by positivity)
  refine ⟨K,pk,m,B,fun S T ht => ?_⟩
  have small : (∑ q ∈ S, cost q)/K ≤ ε/3 := by
    apply (div_le_iff₀ pk).mpr
    apply (show (∑ q ∈ S, cost q) ≤ C from
      costs_summable.sum_le_tsum S fun q _ => cost_nn q).trans
    unfold K
    rw [mul_div_cancel₀ _ (show ε/3 ≠ 0 by positivity)]
    linarith
  have tail := (lt_div_iff₀' (by positivity)).mp (hb T ht)
  linarith

/-- Exact rectangular distribution: discrete logarithm periods are
prime to 3, while the normalized ternary digits permute all residues. -/
private lemma uniform {L : ℕ} (pl : 0 < L) (cop : Nat.Coprime L 3) (d : ℕ)
    (f : ℕ → ℕ → ℝ) :
    ∑ a ∈ range (L*3^d), f (a % L) (digits a % 3^d) =
      ∑ v ∈ range L, ∑ x ∈ range (3^d), f v x := by
  let e : ℕ → ℕ × ℕ := fun a => (a % L,digits a % 3^d)
  have inj : Set.InjOn e ↑(range (L*3^d)) := by
    intro x hx y hy eq
    have l : x ≡ y [MOD L] := congrArg Prod.fst eq
    have r : digits x ≡ digits y [MOD 3^d] := congrArg Prod.snd eq
    have both := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_right d)).mp
      ⟨l,(digit_iff x y d).mp r⟩
    exact both.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have maps (a) (_ : a ∈ range (L*3^d)) : e a ∈ range L ×ˢ range (3^d) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt a pl),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  rw [← sum_product (range L) (range (3^d)) (fun z => f z.1 z.2)]
  exact bijective_sum e inj maps (by simp) (fun z => f z.1 z.2)


private noncomputable def good (Q : Finset ℕ) (L b m : ℕ) :=
  (range (L*3^(b*m))).filter
    fun a => ¬ missed b (wheel (active Q (a % L))) m (digits a % 3^(b*m))

private lemma mass {S T : Finset ℕ} {L : ℕ} (valid : ∀ p ∈ S ∪ T, eligible p)
    (pl : 0 < L) (cop : Nat.Coprime L 3) (period : ∀ p ∈ S ∪ T, cycle p ∣ L)
    {K : ℝ} (pk : 0 < K) {b : ℕ} (long : wheel S ≤ 3^b) {m : ℕ} {ε : ℝ}
    (bound : (1-saving K)^m+(∑ q ∈ S, cost q)/K+9*(m+1)*(∑ q ∈ T, cost q) ≤ ε) :
    (1-ε)*↑(L*3^(b*m)) ≤ ((good (S ∪ T) L b m).card : ℝ) := by
  let bad := fun a => missed b (wheel (active (S ∪ T) (a % L))) m (digits a % 3^(b*m))
  let W := L*3^(b*m)
  have count : (((range W).filter bad).card : ℝ) ≤ L*(3:ℝ)^(b*m)*ε := by
    calc
      _ = ∑ a ∈ range W, if bad a then (1:ℝ) else 0 := by
        rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      _ = _ := uniform pl cop (b*m) (fun v x =>
        if missed b (wheel (active (S ∪ T) v)) m x then (1:ℝ) else 0)
      _ ≤ _ := (averaged valid period pk long m).trans
        (mul_le_mul_of_nonneg_left bound (by positivity))
  have exactCount : (((range W).filter bad).card : ℝ) + (good (S ∪ T) L b m).card = W := by
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast : ℕ → ℝ)
      ((card_filter_add_card_filter_not (s := range W) bad).trans (card_range W))
  unfold W at exactCount count
  push_cast at exactCount ⊢
  linarith

/-- The sieve includes precisely the extra primes needed up to the
candidate bound. Larger primes cannot divide a positive candidate. -/
private lemma actual {Q : Finset ℕ} {L t a k C : ℕ}
    (complete : ∀ q ≤ C, eligible q → q ∈ Q)
    (period : ∀ q ∈ Q, cycle q ∣ L) (same : t ≡ a [MOD L])
    (pk : 0 < k) (small : k ≤ C) (three : ¬ 3 ∣ k)
    (safe : Nat.Coprime (wheel (active Q (a % L))) k) :
    Nat.Coprime (64^t+2) k := by
  obtain ⟨two,rest⟩ := Nat.coprime_mul_iff_left.mp safe
  by_contra fail
  obtain ⟨p,hp,pn,pk'⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
  have nt : p ≠ 2 := fun e => Nat.prime_two.coprime_iff_not_dvd.mp two (e ▸ pk')
  have nth : p ≠ 3 := fun e => three (e ▸ pk')
  have ep : eligible p := ⟨hp,by have := hp.two_le;omega,t,pn⟩
  have inp := complete p ((Nat.le_of_dvd pk pk').trans small) ep
  have hit : p ∣ 64^(a % L)+2 := (same_residue ep pn).mpr
    (((Nat.mod_modEq a L).trans same.symm).of_dvd (period _ inp))
  exact hp.coprime_iff_not_dvd.mp
    (Nat.coprime_prod_left_iff.mp rest p (mem_filter.mpr ⟨inp,hit⟩)) pk'


/-- A good class gives a single witness, independent of the exponent
within that class. It is a genuine band member for every sufficiently
large exponent, with one and the same threshold for all classes. -/
private lemma witness {Q : Finset ℕ} {L b m a : ℕ}
    (complete : ∀ q ≤ 9*3^(b*m), eligible q → q ∈ Q)
    (period : ∀ q ∈ Q, cycle q ∣ L) (ha : a ∈ good Q L b m) :
    ∃ j k : ℕ, 9*3^j ≤ 9*3^(b*m) ∧ 2 < k ∧ k ≤ 9*3^(b*m) ∧ ∀ t : ℕ, 9*3^(b*m) < 64^t →
      t % (L*3^(b*m)) = a → k = 64^t % (9*3^j) + 1 ∧ k < 64^t ∧ Nat.Coprime (64^t+2) k ∧
        (¬ 9 ∣ (64^t+2).choose k) ∧ content (64^t+2) = 4*(64^t+2) := by
  obtain ⟨_,ok⟩ := mem_filter.mp ha
  unfold missed at ok
  push Not at ok
  obtain ⟨i,hi,safe⟩ := ok
  let k := pick b i (digits a % 3^(b*m))
  have odd : ¬ 2 ∣ k :=
    Nat.prime_two.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_left.mp safe).1
  have step := Nat.mul_le_mul_left b hi
  have cap : 3^(b*i) ≤ 3^(b*m) := Nat.pow_le_pow_right (by decide) step
  have low : 2 < k := by unfold k pick at odd ⊢;omega
  have high : k ≤ 9*3^(b*m) := by
    have := Nat.mod_lt (digits a % 3^(b*m)) (by positivity : 0 < 3^(b*i))
    unfold k pick
    omega
  refine ⟨b*i,k,Nat.mul_le_mul_left 9 cap,low,high,fun t ht e => ?_⟩
  have pt : 0 < t := by
    by_contra! bad
    rw [show t = 0 by omega, pow_zero] at ht
    have : 0 < 3^(b*m) := by positivity
    omega
  have congr : t ≡ a [MOD L*3^(b*m)] := by
    rw [← e]
    exact (Nat.mod_modEq ..).symm
  have cop : Nat.Coprime (64^t+2) k := actual complete period
    (congr.of_dvd (dvd_mul_right ..)) (by omega) high (by unfold k pick;omega) safe
  have equal : digits t % 3^(b*m) = digits a % 3^(b*m) :=
    (digit_iff t a _).mpr (congr.of_dvd (dvd_mul_left ..))
  have ek : k = 9*(digits t % 3^(b*i))+2 := by
    unfold k pick
    rw [← equal,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 3 step)]
  have truncation : k = 64^t % (9*3^(b*i)) + 1 := by
    rw [ek,expand,← Nat.mod_add_mod, Nat.mul_mod_mul_left]
    have sm := Nat.mod_lt (digits t) (by positivity : 0 < 3^(b*i))
    rw [Nat.mod_eq_of_lt (show 9*(digits t % 3^(b*i))+1 < 9*3^(b*i) by omega)]
  have row := expand t
  have big : 3^(b*i) ≤ digits t := by omega
  refine ⟨truncation,by omega,cop,?_,success pt big (ek ▸ cop)⟩
  have less : digits t % 3^(b*i) < digits t :=
    (Nat.mod_lt _ (by positivity : 0 < 3^(b*i))).trans_le big
  rw [ek,show 64^t+2=9*digits t+3 by omega]
  exact prefix_test (j:=b*i) rfl less

end CentralBand

open CentralBand
open scoped Classical

theorem Conjectures.ArxivProblems.EvenBandSuffixCover : (by
  classical
  exact
    let P := fun n : ℕ => sSup {m : ℕ | m ≤ n ∧ IsPrimePow m}
    let D := fun n : ℕ => ((Finset.Ioo (n-P n) (n-(n-P n))).filter (Nat.Coprime n)).gcd (n.choose ·)
    ∀ ε : ℝ, 0 < ε → ∃ C W : ℕ, 0 < C ∧ 0 < W ∧ ∃ G : Finset ℕ,
      G ⊆ Finset.range W ∧ (1-ε)*(W : ℝ) ≤ G.card ∧
      ∀ a ∈ G, ∃ j k : ℕ, 9*3^j ≤ C ∧ 2 < k ∧ k ≤ C ∧
        ∀ t : ℕ, C < 2^(6*t) → t % W = a → k = 2^(6*t) % (9*3^j) + 1 ∧
        k < 2^(6*t) ∧ Nat.Coprime (2^(6*t)+2) k ∧
        (¬ 9 ∣ (2^(6*t)+2).choose k) ∧ D (2^(6*t)+2) = 2^(6*t+2)+8) := by
  intro P D ε pos
  obtain ⟨K,pk,m,B,bound⟩ := parameters pos
  let S := (range (B+1)).filter eligible
  obtain ⟨b,long⟩ := pow_unbounded_of_one_lt (wheel S) (by decide : 1 < (3:ℕ))
  let C := 9*3^(b*m)
  let T := (range (C+1)).filter fun q => B < q ∧ eligible q
  let Q := S ∪ T
  have valid (p) (h : p ∈ Q) : eligible p := by
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2
    · exact (mem_filter.mp h).2.2
  have covers (p) (h : p ≤ C) (ep : eligible p) : p ∈ Q := by
    apply mem_union.mpr
    rcases le_or_gt p B with hs|ht
    · exact Or.inl (mem_filter.mpr ⟨mem_range.mpr (by omega),ep⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega),ht,ep⟩)
  let L := ∏ q ∈ Q, cycle q
  have pl : 0 < L := prod_pos fun q h => cycle_pos (valid q h)
  have cop : Nat.Coprime L 3 :=
    Nat.coprime_prod_left_iff.mpr fun q h => (coprime_cycle (valid q h)).symm
  have period : ∀ q ∈ Q, cycle q ∣ L := fun q h => dvd_prod_of_mem _ h
  refine ⟨C,L*3^(b*m),by unfold C;positivity,by positivity,good Q L b m,
    filter_subset _ _,mass valid pl cop period pk long.le
      (bound S T fun q h => (mem_filter.mp h).2.1),fun a ha => ?_⟩
  obtain ⟨j,k,hj,lo,hi,f⟩ := witness covers period ha
  refine ⟨j,k,hj,lo,hi,fun t ht e => ?_⟩
  have norm : 2^(6*t) = 64^t := by rw [pow_mul];rfl
  rw [show 2^(6*t+2)+8 = 4*(64^t+2) by rw [pow_add,norm];ring,norm]
  exact f t (by rwa [← norm]) e
