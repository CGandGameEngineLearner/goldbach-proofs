import Mathlib

namespace SieveStart
open Finset

def moduli (S : Finset ℕ) (e : ℕ → ℕ) := ∏ p ∈ S, p^(e p)

lemma positive {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) :
    0 < moduli S e := prod_pos (fun p hp => pow_pos (pr p hp).pos _)

lemma exponents {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p) (e : ℕ → ℕ) (p : ℕ) :
    (moduli S e).factorization p = if p ∈ S then e p else 0 := by
  unfold moduli
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero (e q) (pr q hq).ne_zero)]
  have h (q : ℕ) (hq : q ∈ S) (ne : q ≠ p) :
      (q^(e q)).factorization p = 0 := by
    rw [(pr q hq).factorization_pow]
    simp [ne]
  split
  next hp =>
    rw [sum_eq_single_of_mem p hp h,(pr p hp).factorization_pow,Finsupp.single_eq_same]
  next hp =>
    exact sum_eq_zero (fun q hq => h q hq (by rintro rfl;exact hp hq))

theorem fixed {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    {e : ℕ → ℕ} {j : ℕ} (hj : 0 < j)
    (h : ∀ p ∈ S, j.factorization p = e p) :
    moduli S e ∣ j ∧ ∀ p ∈ S, ¬ p ∣ j / moduli S e := by
  have pos := positive pr e
  have hd : moduli S e ∣ j := by
    apply (Nat.factorization_le_iff_dvd pos.ne' hj.ne').mp
    intro p
    rw [exponents pr]
    split
    next hp => rw [h p hp]
    next => exact Nat.zero_le _
  refine ⟨hd,fun p hp pd => ?_⟩
  have hn : j / moduli S e ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hj hd) pos).ne'
  have hs := ((pr p hp).dvd_iff_one_le_factorization hn).mp pd
  have mul := Nat.mul_div_cancel' hd
  have z := congrArg (fun x : ℕ => x.factorization p) mul
  simp only [Nat.factorization_mul pos.ne' hn,Finsupp.add_apply,exponents pr,h p hp,
    hp,ite_true] at z
  omega

lemma lift {p d a b : ℕ} (hp : p.Prime) (hb : 0 < b)
    (lo : p^d ∣ a) (hi : ¬p^(d+1) ∣ a) (m : ℕ)
    (bd : d < m) (cong : b ≡ a [MOD p^m]) : b.factorization p = d := by
  have e := (cong.dvd_iff (pow_dvd_pow p bd.le)).mpr lo
  have f := mt (cong.dvd_iff (pow_dvd_pow p bd)).mp hi
  rw [hp.pow_dvd_iff_le_factorization hb.ne'] at e f
  omega

theorem translation {V : Type} (x : V → ℕ) {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (m a : ℕ → ℕ) (e : V → ℕ → ℕ)
    (bd : ∀ v, ∀ p ∈ S, e v p < m p)
    (lo : ∀ v, ∀ p ∈ S, p^(e v p) ∣ a p+x v)
    (hi : ∀ v, ∀ p ∈ S, ¬p^(e v p+1) ∣ a p+x v) :
    ∃ T : ℕ, 0 < T ∧ ∀ (z : ℕ) (v : V) (p : ℕ), p ∈ S →
      (T+z*moduli S m+x v).factorization p = e v p := by
  obtain ⟨t,h⟩ := Nat.chineseRemainderOfFinset a (fun p => p^(m p)) S
    (fun p hp => pow_ne_zero _ (pr p hp).ne_zero)
    (fun p hp q hq hn => Nat.coprime_pow_primes _ _ (pr p hp) (pr q hq) hn)
  have pos := positive pr m
  refine ⟨t+moduli S m,by omega,fun z v p hp => ?_⟩
  have cm : t+moduli S m+z*moduli S m ≡ t [MOD moduli S m] := by
    simp
  have sub : p^m p ∣ moduli S m := dvd_prod_of_mem (fun q => q^(m q)) hp
  apply lift (pr p hp) (by omega) (lo v p hp) (hi v p hp) (m p) (bd v p hp)
  exact ((cm.of_dvd sub).trans (h p hp)).add_right (x v)

end SieveStart
namespace SieveStart
open Finset

lemma avoid {V : Type} [Fintype V] (A B : V → ℕ) (p : ℕ) (hp : p.Prime)
    (big : Fintype.card V < p) (ok : ∀ v, ¬ p ∣ A v) :
    ∃ z : ℕ, ∀ v, ¬ p ∣ B v + z*A v := by
  classical
  let : Fact (Nat.Prime p) := ⟨hp⟩
  let root (v : V) : ZMod p := -(B v : ZMod p) / (A v : ZMod p)
  have no : ¬ Function.Surjective root := by
    intro h
    have le := Fintype.card_le_of_surjective root h
    rw [ZMod.card] at le
    omega
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨w,hw⟩ := no
  refine ⟨w.val,fun v dvd => hw v ?_⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
  rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val] at h
  have a : (A v : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ p).mp (ok v)
  exact (div_eq_iff a).mpr (neg_eq_iff_add_eq_zero.mpr h)

theorem split_affine {V : Type} (x : V → ℕ) {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (m : ℕ → ℕ) (e : V → ℕ → ℕ) (T : ℕ) (tpos : 0 < T)
    (bd : ∀ v, ∀ p ∈ S, e v p < m p)
    (h : ∀ (z : ℕ) (v : V) (p : ℕ), p ∈ S →
      (T+z*moduli S m+x v).factorization p = e v p) :
    ∃ A B : V → ℕ, (∀ v, 0 < A v) ∧
      (∀ v, moduli S m = moduli S (e v)*A v) ∧
      (∀ v z, T+z*moduli S m+x v = moduli S (e v)*(B v+z*A v)) ∧
      (∀ v z, ∀ p ∈ S, ¬ p ∣ B v+z*A v) := by
  have sub (v : V) : moduli S (e v) ∣ moduli S m :=
    prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (bd v p hp).le
  have val (v : V) (z : ℕ) := fixed pr (e:=e v) (j:=T+z*moduli S m+x v)
    (by omega) (h z v)
  have div (v : V) : moduli S (e v) ∣ T+x v := by simpa using (val v 0).1
  choose A ha using sub
  choose B hb using div
  have id (v : V) (z : ℕ) :
      T+z*moduli S m+x v = moduli S (e v)*(B v+z*A v) := by
    rw [add_right_comm,hb v,ha v]
    ring
  refine ⟨A,B,?_,ha,id,?_⟩
  · intro v
    have p := positive pr m
    rw [ha v] at p
    exact Nat.pos_of_mul_pos_left p
  · intro v z p hp
    have t := (val v z).2 p hp
    rw [id v z,Nat.mul_div_cancel_left _ (positive pr (e v))] at t
    exact t

end SieveStart
namespace SieveStart

theorem prepare {V : Type} [Fintype V] (x : V → ℕ) (diff : Function.Injective x)
    {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p)
    (bound : ∀ p : ℕ, Nat.Prime p → p ∉ S → Fintype.card V < p)
    (m a : ℕ → ℕ) (e : V → ℕ → ℕ)
    (bd : ∀ v, ∀ p ∈ S, e v p < m p)
    (lo : ∀ v, ∀ p ∈ S, p^(e v p) ∣ a p+x v)
    (hi : ∀ v, ∀ p ∈ S, ¬p^(e v p+1) ∣ a p+x v) :
    ∃ (T : ℕ) (A B : V → ℕ), 0 < T ∧ (∀ v, 0 < A v) ∧
      (∀ v z, T+z*moduli S m+x v = moduli S (e v)*(B v+z*A v)) ∧
      (∀ v z, ∀ p ∈ S, ¬ p ∣ B v+z*A v) ∧
      (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ v, ¬ p ∣ B v+z*A v) ∧
      (∀ v w : V, v ≠ w → B v*A w ≠ B w*A v) := by
  obtain ⟨T,pt,h⟩ := translation x pr m a e bd lo hi
  obtain ⟨A,B,pa,ha,hb,hunit⟩ := split_affine x pr m e T pt bd h
  refine ⟨T,A,B,pt,pa,hb,hunit,?_,?_⟩
  · intro p hp
    by_cases c : p ∈ S
    · exact ⟨0,fun v => hunit v 0 p c⟩
    apply avoid A B p hp (bound p hp c)
    intro v hv
    have dvd : p ∣ moduli S m := by rw [ha v];exact dvd_mul_of_dvd_right hv _
    have hle := (hp.dvd_iff_one_le_factorization (positive pr m).ne').mp dvd
    simp only [exponents pr,c,ite_false] at hle
    omega
  · have rat (v : V) : (T+x v)*A v = moduli S m*B v := by
      have t := hb v 0
      simp only [zero_mul,add_zero] at t
      rw [ha v,t]
      ac_rfl
    intro v w vw he
    have eq : (T+x v)*(A v*A w) = (T+x w)*(A v*A w) := by
      calc
        _ = moduli S m*(B v*A w) := by rw [← mul_assoc,rat v,mul_assoc]
        _ = moduli S m*(B w*A v) := by rw [he]
        _ = _ := by rw [mul_comm (A v),← mul_assoc,← mul_assoc,rat w]
    exact vw (diff (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pa v) (pa w)) eq)))

end SieveStart

namespace DivisorCounts
open Finset

def tau (n : ℕ) := n.divisors.card

theorem outside {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_contra h
  apply hp
  rw [← Nat.support_factorization]
  exact Finsupp.mem_support_iff.mpr h

theorem pad {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hs : n.primeFactors ⊆ S) :
    tau n = ∏ p ∈ S, (n.factorization p + 1) := by
  rw [tau,Nat.card_divisors hn]
  exact prod_subset hs fun p _ hp => by simp [outside hp]

theorem squarefree {n : ℕ} (hn : Squarefree n) (k : ℕ) (hk : k ≠ 0) :
    tau (n^k) = (k+1)^n.primeFactors.card := by
  rw [tau,Nat.card_divisors (pow_ne_zero k hn.ne_zero),Nat.primeFactors_pow n hk,
    Nat.factorization_pow,← prod_const]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
  simp [Finsupp.smul_apply,Nat.factorization_eq_one_of_squarefree hn pr dv]

theorem endpoint {j r : ℕ} {B : Finset ℕ} (hj : j ≠ 0) (hr : Squarefree r)
    (cp : Nat.Coprime j r) (hb : j.primeFactors ⊆ B) :
    tau (j*r) = (∏ p ∈ B, (j.factorization p+1))*2^r.primeFactors.card := by
  have t : tau (j*r) = tau j * tau r := cp.card_divisors_mul
  rw [t,pad hj hb]
  have sq := squarefree hr 1 (by decide)
  rw [pow_one] at sq
  rw [sq]

theorem center_core {n j : ℕ} {A B : Finset ℕ} (hn : n ≠ 0) (hj : j ≠ 0)
    (ha : n.primeFactors ⊆ A) (hb : j.primeFactors ⊆ A ∪ B) (ab : Disjoint A B)
    (small : ∀ p ∈ A, j.factorization p = n.factorization p + 1) :
    tau (n*j^2) = tau n * 3^A.card * ∏ p ∈ B, (2*j.factorization p+1) := by
  have hs : (n*j^2).primeFactors ⊆ A ∪ B := by
    rw [Nat.primeFactors_mul hn (pow_ne_zero _ hj),Nat.primeFactors_pow j (by decide : 2 ≠ 0)]
    exact union_subset (ha.trans subset_union_left) hb
  rw [pad (mul_ne_zero hn (pow_ne_zero _ hj)) hs,pad hn ha,prod_union ab,
    Nat.factorization_mul hn (pow_ne_zero _ hj),Nat.factorization_pow]
  apply congrArg₂ (· * ·)
  · rw [← prod_const,← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    simp only [Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,small p hp]
    omega
  · refine prod_congr rfl fun p hp => ?_
    have h : p ∉ n.primeFactors := fun hx => disjoint_left.mp ab (ha hx) hp
    simp [Finsupp.add_apply,Finsupp.smul_apply,outside h]

theorem center {n j r : ℕ} {A B : Finset ℕ} (hn : n ≠ 0) (hj : j ≠ 0)
    (ha : n.primeFactors ⊆ A) (hb : j.primeFactors ⊆ A ∪ B) (ab : Disjoint A B)
    (small : ∀ p ∈ A, j.factorization p = n.factorization p + 1)
    (cp : Nat.Coprime (n*j) r) (hr : Squarefree r) :
    tau (n*(j*r)^2) =
      tau n * 3^(A.card+r.primeFactors.card) * ∏ p ∈ B, (2*j.factorization p+1) := by
  obtain ⟨cn,cj⟩ := Nat.coprime_mul_iff_left.mp cp
  have h : Nat.Coprime (n*j^2) (r^2) := (cn.mul_left (cj.pow_left 2)).pow_right 2
  have t : tau (n*j^2*r^2) = tau (n*j^2)*tau (r^2) := h.card_divisors_mul
  rw [mul_pow,← mul_assoc,t,center_core hn hj ha hb ab small,squarefree hr 2 (by decide),pow_add]
  change _ * 3^r.primeFactors.card = _
  ac_rfl

end DivisorCounts

namespace FiveLayers

def center (a : ℕ) : ℚ := 3 * (2*a+1:ℚ) / (2*a+3)
def side (a : ℕ) : ℚ := 2 * (a+1:ℚ) / (a+2)

theorem knobs :
    center 0 = 1 ∧ side 0 = 1 ∧
    center 0 * center 0 * center 4 = 27/11 ∧
    center 13 * center 14 * center 15 = 9*(27/11) ∧
    side 0 * side 0 * side 3 = 8/5 ∧
    side 6 * side 15 * side 33 = 4*(8/5) := by
  norm_num [center,side]

def weight (b : ℕ) : ℕ :=
  if b=1 then 0 else if b=2 then 1 else if b=4 ∨ b=7 then 2 else
  if b=5 ∨ b=8 then 3 else 4

def adjust (b : ℕ) := (b:ℚ)*side (if 5 ∣ b then 3 else 0)*side (if b=7 then 0 else 6)

theorem adjust_ok {b : ℕ} (hb : b ∈ ({1,2,4,5,7,8,10} : Finset ℕ)) :
    adjust b = 7/4 * 2^(weight b) ∧ weight b ≤ 4 := by
  simp at hb
  rcases hb with h|h|h|h|h|h|h <;> subst b <;> norm_num [adjust,side,weight]

def digits (n : Fin 16) (k : ℕ) : ℕ := n.val / 2^k % 2

def first (n : Fin 16) := min (8*digits n 0) (1+8*digits n 1)
def next (n : Fin 16) := min (4+8*digits n 2) (7+8*digits n 3)
def last1 (n : Fin 16) := max (8*digits n 0) (1+8*digits n 1)
def last2 (n : Fin 16) := max (4+8*digits n 2) (7+8*digits n 3)
def b1 (n : Fin 16) :=
  if first n < next n then min (last1 n) (next n) - first n + 1 else 1
def b2 (n : Fin 16) :=
  if next n < first n then min (last2 n) (first n) - next n + 1 else 1

theorem list_ok : ∀ n : Fin 16,
    first n ≠ next n ∧ b1 n ∈ ({1,2,4,5,7,8,10} : Finset ℕ) ∧
    b2 n ∈ ({1,2,4,5,7,8,10} : Finset ℕ) := by decide

def signs (f : Fin 16 → ℕ) := ((List.finRange 16).map (fun n => weight (f n) % 2)).sum

theorem sign_table : signs b1 = 9 ∧ signs b2 = 2 ∧ Odd (signs b1 + signs b2) := by
  refine ⟨by decide,by decide,⟨5,by decide⟩⟩

theorem numerical (e : ℕ) (he : 80 ≤ e) :
    8 * 7^16 < (8:ℕ)^16 ∧
    24 + 2*(5*512:ℕ) = 5144 ∧
    2*5144 + 4*(512:ℕ) = 12336 ∧
    40*5144*(12336+1)^3 < (2:ℕ)^e := by
  refine ⟨by decide,by decide,by decide,?_⟩
  exact lt_of_lt_of_le (show 40*5144*(12336+1)^3 < (2:ℕ)^80 by decide)
    (Nat.pow_le_pow_right (by decide) he)

end FiveLayers
namespace FiveLayers

lemma center_label {f z R J : ℕ} (hf : 1 ≤ f) (fz : f ≤ R) (hz : 1 ≤ z)
    (zr : z ≤ R) :
    ∃ ε i : ℕ, ε ≤ 1 ∧ i ≤ 2*R+4*J ∧ f+ε+2*i = 2*R+4*J+z := by
  let x := 2*R+4*J+z-f
  exact ⟨x % 2,x/2,by omega,by omega,by omega⟩

lemma side_label {f g z E R J : ℕ} (hf : f ≤ R) (hg : g ≤ R) (hz : z ≤ R)
    (he : E ≤ 4*J) (parity : (f+g+E) % 2=0) :
    ∃ j : ℕ, j ≤ 2*R+4*J ∧ f+g+E+2*j = 2*R+4*J+2*z := by
  exact ⟨(2*R+4*J+2*z-(f+g+E))/2,by omega,by omega⟩

theorem signs_suffice {x y z good count : ℤ}
    (h1 : 8*|x| ≤ count) (h2 : 8*|y| ≤ count) (h3 : 8*|z| ≤ count)
    (score : 4*good = count+x+y+z) : count ≤ 8*good := by
  have a := neg_le_abs x
  have b := neg_le_abs y
  have c := neg_le_abs z
  have d := abs_nonneg x
  omega

theorem split : Nat.Coprime (3*11*29*31) (2*5*7*17) ∧
    (∀ p ∈ ({3,11,29,31,33} : Finset ℕ), p ∣ (3*11*29*31)) ∧
    (∀ p ∈ ({2,5,8,17,35} : Finset ℕ), p ∣ (2*5*7*17)^3) := by decide

end FiveLayers

namespace Simultaneous

open Finset

lemma growth (a j : ℕ) : (a+j)*a^j ≤ a*(a+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (a+1) ih,Nat.zero_le (j*a^j)]

lemma double (a : ℕ) (ha : 0 < a) :
    2*a^(a+1) ≤ (a+1)^(a+1) := by
  apply le_of_mul_le_mul_left _ ha
  exact le_trans (by nlinarith only [Nat.zero_le (a^(a+1))]) (growth a (a+1))

lemma fewer {s b k r N : ℕ} (hs : 1 < s) (size : k < 2^b)
    (rge : s*b ≤ r) (rle : r ≤ N) :
    k * ((s-1)^r * s^(N-r)) < s^N := by
  have p : 0 < s-1 := by omega
  have t : 2*(s-1)^s ≤ s^s := by
    have t := double (s-1) p
    rw [Nat.sub_add_cancel hs.le] at t
    exact t
  have small : k * (s-1)^(s*b) < s^(s*b) := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right size (pow_pos p (s*b)))
    rw [pow_mul,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left t b
  have first : k*(s-1)^r < s^r := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le rge
    rw [pow_add,pow_add,← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right small (pow_pos p w))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) w))
  rw [← mul_assoc]
  have u := Nat.mul_lt_mul_of_pos_right first (pow_pos (show 0<s by omega) (N-r))
  rw [← pow_add,Nat.add_sub_of_le rle] at u
  exact u

theorem simultaneous {C G S : Type} [Fintype C] [Fintype G] [Fintype S]
    [Nonempty C] (good : C → Finset G) (demand : C → G → S)
    (b : ℕ) (large : 1 < Fintype.card S) (small : Fintype.card C < 2^b)
    (many : ∀ c, Fintype.card S*b ≤ (good c).card) :
    ∃ label : G → S, ∀ c : C, ∃ g ∈ good c, label g = demand c g := by
  classical
  let bad (c : C) := Fintype.piFinset (fun g : G =>
    if g ∈ good c then univ.erase (demand c g) else univ)
  have cnt (c : C) :
      Fintype.card C * (bad c).card < Fintype.card S ^ Fintype.card G := by
    have comp : (univ.filter fun g : G => g ∉ good c).card =
        Fintype.card G - (good c).card := by
      have h := card_filter_add_card_filter_not (s:=univ) (fun g => g ∈ good c)
      simp only [filter_mem_eq_inter,univ_inter,card_univ] at h
      omega
    unfold bad
    rw [Fintype.card_piFinset]
    simp only [apply_ite Finset.card, card_erase_of_mem (mem_univ _),card_univ]
    rw [prod_ite]
    simp only [prod_const,filter_mem_eq_inter,univ_inter,comp]
    exact fewer large small (many c) (card_le_univ _)
  have ub : (univ.biUnion bad).card < (univ : Finset (G → S)).card := by
    apply lt_of_le_of_lt card_biUnion_le
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (Fintype.card C))
    rw [mul_sum,card_univ,Fintype.card_fun,← smul_eq_mul,← card_univ (α:=C),← sum_const]
    exact sum_lt_sum_of_nonempty univ_nonempty (fun c _ => cnt c)
  by_contra! fail
  apply (not_le.mpr ub)
  apply card_le_card
  intro lab _
  obtain ⟨c,hc⟩ := fail lab
  refine mem_biUnion.mpr ⟨c,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
  intro g
  split
  · exact mem_erase.mpr ⟨hc g (by assumption),mem_univ _⟩
  · exact mem_univ _

end Simultaneous
namespace Simultaneous
open Finset
abbrev Count := Fin 5144
abbrev Triplet := Fin 12337 × Fin 12337 × Fin 12337

def cnt (x : Count) := x.val+1
def atEnd (w : Triplet) (d : Bool) := if d then w.2.1.val else w.2.2.val
def eps (d : Bool) : ℕ := if d then 1 else 0

theorem mass {V G : Type} [Fintype V] [Fintype G]
    (m : ℕ) (big : 2^80 ≤ m) (nv : Fintype.card V = 5*m^4)
    (ng : Fintype.card G = m^5)
    (good : (V → Count) → Finset G) (want : (V → Count) → G → Triplet)
    (fraction : ∀ f, Fintype.card G ≤ 8*(good f).card) :
    ∃ label : G → Triplet, ∀ f : V → Count, ∃ g ∈ good f, label g = want f g := by
  classical
  have p : 0 < m := lt_of_lt_of_le (by decide) big
  have s : Fintype.card Triplet = 12337^3 := by simp [Triplet]
  apply simultaneous good want (14*Fintype.card V)
  · rw [s];decide
  · rw [Fintype.card_fun,show Fintype.card Count=5144 by simp [Count],nv]
    have l : 5144^(5*m^4) ≤ (2^13)^(5*m^4) := Nat.pow_le_pow_left (by decide) _
    rw [← pow_mul] at l
    exact l.trans_lt (pow_lt_pow_right₀ (by decide)
      (Nat.mul_lt_mul_of_pos_right (by decide : 13 < 14) (by positivity : 0 < 5*m^4)))
  · intro f
    rw [s,nv]
    have t := fraction f
    rw [ng,pow_succ m 4] at t
    have e : 8 * (12337^3 * (14 * 5)) ≤ m := le_trans (by decide) big
    have z := Nat.mul_le_mul_left (m^4) e
    nlinarith only [t,z]

structure Words (G V : Type) where
  mid : G → V
  left : G → Bool → V
  right : G → Bool → V
  gap : G → Bool → ℕ
  z : G → Count
  cap : ∀ g d, gap g d ≤ 2048

variable {G V : Type}

def score (A : Words G V) (f : V → Count) (g : G) (d : Bool) :=
    cnt (f (A.left g d)) + cnt (f (A.right g d)) + A.gap g d

def goodSet [Fintype G] (A : Words G V) (f : V → Count) :=
  univ.filter fun g : G => ∀ d : Bool, (score A f g d) % 2 = 0

def fits (A : Words G V) (f : V → Count) (g : G) (w : Triplet) : Prop :=
  (∃ d : Bool, cnt (f (A.mid g)) + eps d + 2*w.1.val = 12336+cnt (A.z g)) ∧
  ∀ d : Bool, score A f g d + 2*atEnd w d = 12336+2*cnt (A.z g)

lemma one_label [Fintype G] (A : Words G V) (f : V → Count) (g : G) :
    ∃ w : Triplet, g ∈ goodSet A f → fits A f g w := by
  by_cases h : g ∈ goodSet A f
  · have ok := (mem_filter.mp h).2
    have l (x : Count) : 1 ≤ cnt x ∧ cnt x ≤ 5144 := by unfold cnt;omega
    let v := 12336+cnt (A.z g)-cnt (f (A.mid g))
    have hv : v ≤ 24672 ∧ 1 ≤ v := by
      unfold v;have u := l (A.z g);have w := l (f (A.mid g));omega
    have bound (d : Bool) : score A f g d ≤ 12336 := by
      unfold score
      have x := l (f (A.left g d))
      have y := l (f (A.right g d))
      have q := A.cap g d
      omega
    let p (d : Bool) := 12336+2*cnt (A.z g)-score A f g d
    have hp (d : Bool) : p d / 2 < 12337 ∧ score A f g d + 2*(p d / 2) =
          12336+2*cnt (A.z g) := by
      unfold p;have t := ok d;have y := bound d;have z := l (A.z g);omega
    refine ⟨(⟨v/2,by omega⟩,⟨p true/2,(hp true).1⟩,⟨p false/2,(hp false).1⟩),fun _ => ⟨?_,?_⟩⟩
    · refine ⟨decide (v % 2 = 1),?_⟩
      change cnt (f (A.mid g)) + eps (decide (v % 2 = 1)) + 2*(v/2) = _
      unfold eps
      simp only [decide_eq_true_eq]
      unfold v at *
      split <;> omega
    · intro d
      cases d
      · exact (hp false).2
      · exact (hp true).2
  · exact ⟨(0,0,0),fun e => False.elim (h e)⟩

theorem labelled [Fintype V] [Fintype G]
    (m : ℕ) (big : 2^80 ≤ m) (nv : Fintype.card V = 5*m^4)
    (ng : Fintype.card G = m^5)
    (A : Words G V) (fraction : ∀ f, Fintype.card G ≤ 8*(goodSet A f).card) :
    ∃ label : G → Triplet, ∀ f : V → Count, ∃ g : G, fits A f g (label g) := by
  choose want eq using one_label A
  obtain ⟨label,h⟩ := mass m big nv ng (goodSet A) want fraction
  refine ⟨label,fun f => ?_⟩
  obtain ⟨g,hg,he⟩ := h f
  exact ⟨g,by rw [he];exact eq f g hg⟩

end Simultaneous

namespace ThreeShifts

def tau (n : ℕ) := n.divisors.card

lemma tprod {m n : ℕ} (h : m.Coprime n) : tau (m*n) = tau m * tau n :=
  h.card_divisors_mul

theorem positiveBezout {u v : ℕ} (hu : 0 < u) (hv : 1 < v)
    (cp : u.Coprime v) (ev : Even v) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd x ∧ u*x = v*y+1 := by
  obtain ⟨z,zu,zv⟩ := Nat.chineseRemainder cp 0 1
  have h : 1 < z+u*v := by nlinarith [show 1 ≤ u from hu]
  have d : u ∣ z+u*v := dvd_add (Nat.modEq_zero_iff_dvd.mp zu) (dvd_mul_right _ _)
  have c : 1 ≡ z+u*v [MOD v] := Nat.modEq_add_mul_modulus_iff.mpr zv.symm
  have b := (Nat.modEq_iff_dvd' h.le).mp c
  obtain ⟨x,hx⟩ := d
  obtain ⟨y,hy⟩ := b
  have ab : u*x = v*y+1 := by omega
  have ox : Odd (u*x) := by
    rw [ab]
    obtain ⟨j,hj⟩ := ev.mul_right y
    exact ⟨j,by omega⟩
  exact ⟨x,y,by by_contra! m;rw [show x=0 by omega,mul_zero] at hx;omega,
    by by_contra! m;rw [show y=0 by omega,mul_zero] at hy;omega,
    (Nat.odd_mul.mp ox).2,ab⟩

theorem multipliers (i j b : ℕ) (hb : 0 < b) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd x ∧ 3^i * 7^j * x = 2^b * y+1 := by
  have od : Odd (3^i * 7^j : ℕ) :=
    (Odd.pow (by decide : Odd (3:ℕ))).mul (Odd.pow (by decide : Odd (7:ℕ)))
  apply positiveBezout (by positivity) (one_lt_pow₀ (by decide) hb.ne')
    (od.coprime_two_right.pow_right b)
  exact Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hb.ne'

lemma two_neighbors {n t : ℕ} (ht : 1 < t) (nt : n ∣ t) (ev : Even t) :
    n.Coprime ((t-1)*(t+1)) ∧ (t-1).Coprime (t+1) := by
  have h : t.Coprime (t-1) := (Nat.coprime_self_sub_right ht.le).mpr (by simp)
  have k : t.Coprime (t+1) := Nat.coprime_self_add_right.mpr (by simp)
  refine ⟨(h.mul_right k).of_dvd_left nt,?_⟩
  have odd : Odd (t-1) := by obtain ⟨j,hj⟩ := ev; exact ⟨j-1,by omega⟩
  rw [show t+1=t-1+2 by omega,Nat.coprime_self_add_right]
  exact odd.coprime_two_right

theorem produce {n t U V x y : ℕ} (hn : 0 < n) (ht : 1 < t)
    (nt : n ∣ t) (ev : Even t)
    (center : tau (n*t^2) = tau n * (U*x))
    (ends : tau (t-1)*tau (t+1) = V*y)
    (eq : U*x=V*y+1) :
    ∃ k : ℕ, t ≤ k ∧ tau n + tau k = tau (n+k) := by
  have id : 1+(t-1)*(t+1)=t^2 := by
    have v := congrArg (fun z => z*(t+1)) (Nat.sub_add_cancel ht.le)
    nlinarith
  obtain ⟨a,b⟩ := two_neighbors ht nt ev
  refine ⟨n*((t-1)*(t+1)),?_,?_⟩
  · have u : t ≤ (t-1)*(t+1) := by nlinarith
    exact u.trans (le_mul_of_one_le_left (Nat.zero_le _) hn)
  · rw [show n+n*((t-1)*(t+1))=n*t^2 by rw [← id];ring,
      center,eq,tprod a,tprod b,ends]
    ring

theorem oddCase {n : ℕ} (hn : Odd n) :
    ∃ k : ℕ, k ≥ 1 ∧ n.divisors.card + k.divisors.card = (n+k).divisors.card := by
  refine ⟨n,hn.pos,?_⟩
  rw [← two_mul n,hn.coprime_two_left.card_divisors_mul]
  have h : (2:ℕ).divisors.card = 2 := by simp [Nat.prime_two.divisors]
  rw [h,two_mul]

end ThreeShifts

namespace FiveBridge
open ThreeShifts Simultaneous

def u0 (s H K C : ℕ) := 3^(s+H-K+4*C) * 11^(H-C) * (29*31)^H
def w0 (H K C J : ℕ) := 2^(2*H-2*K+4*C-2*J) * 5^(2*H-C) * 7^(2*H+J) * 17^(2*H)

lemma clean (s H K C J : ℕ) :
    Nat.Coprime (u0 s H K C) (w0 H K C J) := by
  unfold u0 w0
  repeat' first | apply Nat.Coprime.mul_left | apply Nat.Coprime.mul_right | apply Nat.Coprime.pow_left | apply Nat.Coprime.pow_right
  all_goals decide

theorem tune (s H K C J : ℕ) (p : K+J < H) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ Odd x ∧ u0 s H K C * x = w0 H K C J * y+1 := by
  have a : 0 < 2*H-2*K+4*C-2*J := by omega
  refine positiveBezout ?_ ?_ (clean s H K C J) ?_
  · unfold u0;positivity
  · have t : 1 < 2^(2*H-2*K+4*C-2*J) := one_lt_pow₀ (by decide) a.ne'
    unfold w0
    exact lt_of_lt_of_le t
      ((le_mul_of_one_le_right (Nat.zero_le _) (show 1 ≤ 5^(2*H-C) by apply Nat.succ_le_of_lt;positivity)).trans
        ((le_mul_of_one_le_right (Nat.zero_le _) (show 1 ≤ 7^(2*H+J) by apply Nat.succ_le_of_lt;positivity)).trans
         (le_mul_of_one_le_right (Nat.zero_le _) (show 1 ≤ 17^(2*H) by apply Nat.succ_le_of_lt;positivity))))
  · unfold w0
    exact (((Even.pow_of_ne_zero (by decide : Even (2:ℕ)) a.ne').mul_right _).mul_right _).mul_right _

variable {G V : Type}

def supply (A : Words G V) (n U W : ℕ) : Prop :=
  ∀ (label : G → Triplet) (x y bound : ℕ), 0 < x → 0 < y → Odd x →
    ∃ f : V → Count, ∀ (g : G) (d : Bool), ∃ t : ℕ,
      bound < t ∧ 1 < t ∧ n ∣ t ∧ Even t ∧
      tau (n*t^2)*3^(12336+cnt (A.z g)) =
        tau n*(U*x)*3^(cnt (f (A.mid g))+eps d+2*(label g).1.val) ∧
      tau (t-1)*tau (t+1)*2^(12336+2*cnt (A.z g)) =
        W*y*2^(score A f g d+2*atEnd (label g) d)

theorem finish [Fintype V] [Fintype G]
    (m : ℕ) (big : 2^80 ≤ m) (nv : Fintype.card V = 5*m^4)
    (ng : Fintype.card G = m^5)
    (A : Words G V) (fraction : ∀ f, Fintype.card G ≤ 8*(goodSet A f).card)
    (n s H : ℕ) (hn : 0 < n) (hh : 113072+512 < H)
    (sieve : supply A n (u0 s H 113072 12336) (w0 H 113072 12336 512)) (bound : ℕ) :
    ∃ k : ℕ, bound < k ∧ (Nat.divisors n).card +
      (Nat.divisors k).card = (Nat.divisors (n+k)).card := by
  obtain ⟨label,hlabel⟩ := labelled m big nv ng A fraction
  obtain ⟨x,y,xp,yp,xo,xy⟩ := tune s H 113072 12336 512 hh
  obtain ⟨f,hf⟩ := sieve label x y bound xp yp xo
  obtain ⟨g,⟨d,hd⟩,hs⟩ := hlabel f
  obtain ⟨t,bt,ht,nt,ev,cen,ends⟩ := hf g d
  rw [hd] at cen
  rw [hs d] at ends
  obtain ⟨k,tk,hk⟩ := produce hn ht nt ev
      (Nat.eq_of_mul_eq_mul_right (by positivity) cen)
      (Nat.eq_of_mul_eq_mul_right (by positivity) ends) xy
  exact ⟨k,bt.trans_le tk,hk⟩

end FiveBridge

/- Four applications of Cauchy--Schwarz on finite probability spaces. -/
namespace FiveBox
open scoped BigOperators

section Bases
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

lemma pairAvg (f : A × B → ℚ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product Finset.univ Finset.univ f

lemma cs_binary [Nonempty B] (f : A → B → ℚ) (g : B → ℚ)
    (hg : ∀ b, g b ^ 2 ≤ 1) :
    (𝔼 a, 𝔼 b, f a b * g b) ^ 2 ≤
      𝔼 b, 𝔼 a : A × A, f a.1 b * f a.2 b := by
  rw [Finset.expect_comm]
  simp_rw [← Finset.expect_mul]
  refine (Finset.expect_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  have hi : (𝔼 b, g b ^ 2) ≤ 1 := by
    exact (Finset.expect_le_expect (fun b _ => hg b)).trans_eq (Fintype.expect_const _)
  refine (mul_le_mul_of_nonneg_left hi
    (Finset.expect_nonneg (fun _ _ => sq_nonneg _))).trans ?_
  rw [mul_one]
  apply le_of_eq
  refine Finset.expect_congr rfl fun b _ => ?_
  rw [sq, Fintype.expect_mul_expect, pairAvg]

def av (F : A → B → C → D → ℚ) : ℚ :=
  𝔼 a, 𝔼 b, 𝔼 c, 𝔼 d, F a b c d

def dub (F : A → B → C → D → ℚ) : B → C → D → A × A → ℚ :=
  fun b c d a => F a.1 b c d * F a.2 b c d

lemma cs_rotate [Nonempty B] [Nonempty C] [Nonempty D]
    (F : A → B → C → D → ℚ) (G : B → C → D → ℚ)
    (hG : ∀ b c d, G b c d ^ 2 ≤ 1) :
    av (fun a b c d => F a b c d * G b c d) ^ 2 ≤ av (dub F) := by
  have h := cs_binary (fun a (x : B × C × D) => F a x.1 x.2.1 x.2.2)
    (fun x => G x.1 x.2.1 x.2.2) (fun x => hG _ _ _)
  simp only [pairAvg] at h
  simpa only [av, dub, pairAvg] using h

def bounded (g : A → B → C → ℚ) : Prop := ∀ a b c, g a b c ^ 2 ≤ 1

def pairLift (g : A → B → C → ℚ) : B → C → A × A → ℚ :=
  fun b c a => g a.1 b c * g a.2 b c

omit [Fintype A] [Fintype B] [Fintype C] in
lemma bounded.pair {g : A → B → C → ℚ} (h : bounded g) : bounded (pairLift g) := by
  intro b c a
  rw [pairLift, mul_pow]
  simpa only [one_mul] using
    mul_le_mul (h a.1 b c) (h a.2 b c) (sq_nonneg _) (by norm_num)

def corr (F : A → B → C → D → ℚ) (g : B → C → D → ℚ)
    (h : A → C → D → ℚ) (i : A → B → D → ℚ) (j : A → B → C → ℚ) : ℚ :=
  av (fun a b c d => F a b c d * j a b c * i a b d * h a c d * g b c d)

lemma cycle [Nonempty B] [Nonempty C] [Nonempty D]
    (F : A → B → C → D → ℚ) (g : B → C → D → ℚ)
    (h : A → C → D → ℚ) (i : A → B → D → ℚ) (j : A → B → C → ℚ)
    (hg : bounded g) :
    corr F g h i j ^ 2 ≤
      corr (dub F) (pairLift h) (pairLift i) (pairLift j) (fun _ _ _ => 1) := by
  refine (cs_rotate (fun a b c d => F a b c d * j a b c * i a b d * h a c d)
      g hg).trans_eq ?_
  unfold corr
  apply congrArg av
  funext b c d a
  simp only [dub, pairLift, mul_one]
  ring

def box (F : A → B → C → D → ℚ) := dub (dub (dub (dub F)))

lemma lift_square {x y z : ℚ} (h : x^2 ≤ y) (k : y^2 ≤ z) : x^4 ≤ z := by
  rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg x) h 2).trans k

theorem box_cs [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (F : A → B → C → D → ℚ) (g : B → C → D → ℚ)
    (h : A → C → D → ℚ) (i : A → B → D → ℚ) (j : A → B → C → ℚ)
    (hg : bounded g) (hh : bounded h) (hi : bounded i) (hj : bounded j) :
    corr F g h i j ^ 16 ≤ av (box F) := by
  have s₁ := cycle F g h i j hg
  have s₂ := cycle (dub F) (pairLift h) (pairLift i) (pairLift j)
    (fun _ _ _ => 1) hh.pair
  have s₃ := cycle (dub (dub F)) (pairLift (pairLift i)) (pairLift (pairLift j))
    (pairLift (fun _ _ _ => 1)) (fun _ _ _ => 1) hi.pair.pair
  have s₄ := cycle (dub (dub (dub F))) (pairLift (pairLift (pairLift j)))
    (pairLift (pairLift (fun _ _ _ => 1))) (pairLift (fun _ _ _ => 1))
    (fun _ _ _ => 1) hj.pair.pair.pair
  have a := lift_square s₁ s₂
  have b := lift_square s₃ s₄
  have c := (pow_le_pow_left₀ (by positivity) a 4).trans b
  rw [← pow_mul] at c
  simpa only [corr, pairLift, mul_one, box] using c

section Bits
variable {I : Type} [Fintype I] [DecidableEq I]

lemma avg_pi (f : I → A → ℚ) :
    (𝔼 x : I → A, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp_rw [Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Fintype.prod_sum, Fintype.card_fun]
  simp

lemma av_pi (f : I → A → B → C → D → ℚ) :
    av (fun (a : I → A) (b : I → B) (c : I → C) (d : I → D) =>
      ∏ i, f i (a i) (b i) (c i) (d i)) = ∏ i, av (f i) := by
  unfold av
  have h1 (a : I → A) (b : I → B) (c : I → C) :=
    avg_pi (fun i d => f i (a i) (b i) (c i) d)
  have h2 (a : I → A) (b : I → B) :=
    avg_pi (fun i c => 𝔼 d, f i (a i) (b i) c d)
  have h3 (a : I → A) :=
    avg_pi (fun i b => 𝔼 c, 𝔼 d, f i (a i) b c d)
  simp_rw [h1, h2, h3]
  exact avg_pi (fun i a => 𝔼 b, 𝔼 c, 𝔼 d, f i a b c d)

lemma swap_pair (f : (I → A) × (I → A) → ℚ) :
    (𝔼 a, f a) = 𝔼 a : I → A × A, f (fun i => (a i).1, fun i => (a i).2) := by
  symm
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow I (fun _ => A)
      (fun _ => A)) _ _ (fun _ => rfl)

def tensor (f : I → A → B → C → D → ℚ) (a : I → A) (b : I → B)
    (c : I → C) (d : I → D) : ℚ :=
  ∏ i, f i (a i) (b i) (c i) (d i)

theorem box_tensor (f : I → A → B → C → D → ℚ) :
    av (box (tensor f)) = ∏ i, av (box (f i)) := by
  refine Eq.trans ?_ (av_pi (fun i => box (f i)))
  simp only [av, swap_pair, box, dub, tensor, ← Finset.prod_mul_distrib]

end Bits

section Boolean

def cross (x : ℚ) : ℚ := (1 + x) / 2

abbrev Flip := Bool × Bool
abbrev lowHigh : Flip := (false, true)
abbrev Bit := Bool → Bool → Bool → Bool → ℚ

lemma avg_cross (f : Flip → ℚ) :
    (𝔼 a, cross (f a)) = cross (𝔼 a, f a) := by
  rw [pairAvg, pairAvg]
  simp only [cross, Fintype.expect_eq_sum_div_card, Fintype.sum_bool,
    Fintype.card_bool]
  push_cast
  ring

lemma avg_symm (f : Flip → ℚ) (diag : ∀ u, f (u,u) = 1)
    (off : f (true,false) = f (false,true)) :
    (𝔼 a, f a) = cross (f lowHigh) := by
  rw [pairAvg]
  simp only [cross, lowHigh, Fintype.expect_eq_sum_div_card, Fintype.sum_bool,
    Fintype.card_bool, diag, off]
  push_cast
  ring

def cubeSign (f : Bit) := box f lowHigh lowHigh lowHigh lowHigh

theorem bit_mean (f : Bit) (hf : ∀ a b c d, f a b c d ^ 2 = 1) :
    av (box f) = (15 + cubeSign f) / 16 := by
  have hd (a b c : Flip) : (𝔼 d, box f a b c d) = cross (box f a b c lowHigh) := by
    apply avg_symm
    · intro u
      simp only [box, dub, ← sq, mul_pow, hf, one_pow]
    · simp only [box, dub, mul_comm]
  have hc (a b : Flip) :
      (𝔼 c, box f a b c lowHigh) = cross (box f a b lowHigh lowHigh) := by
    apply avg_symm
    · intro u
      simp only [box, dub, ← sq, mul_pow, hf, one_pow]
    · simp only [box, dub, mul_comm]
  have hb (a : Flip) :
      (𝔼 b, box f a b lowHigh lowHigh) = cross (box f a lowHigh lowHigh lowHigh) := by
    apply avg_symm
    · intro u
      simp only [box, dub, ← sq, mul_pow, hf, one_pow]
    · simp only [box, dub, mul_comm]
  have ha :
      (𝔼 a, box f a lowHigh lowHigh lowHigh) = cross (cubeSign f) := by
    unfold cubeSign
    apply avg_symm
    · intro u
      simp only [box, dub, ← sq, hf, one_pow]
    · simp only [box, dub, mul_comm]
  unfold av
  simp_rw [hd, avg_cross, hc, avg_cross, hb, avg_cross, ha]
  unfold cross
  ring

end Boolean

section Discrepancy
variable {I : Type} [Fintype I] [DecidableEq I]

def IsSign (f : Bit) := ∀ a b c d, f a b c d ^ 2 = 1

def Rich (f : I → Bit) :=
  (∀ i, IsSign (f i)) ∧
    ∃ S : Finset I, S.card = 256 ∧ ∀ i ∈ S, cubeSign (f i) = -1

lemma bit_bounds (f : Bit) (hf : IsSign f) : 0 ≤ av (box f) ∧ av (box f) ≤ 1 := by
  have hs : cubeSign f ^ 2 = 1 := by
    unfold IsSign at hf
    simp only [cubeSign, box, dub, mul_pow, hf, one_mul]
  rw [bit_mean f hf]
  constructor <;> nlinarith [sq_nonneg (cubeSign f - 1), sq_nonneg (cubeSign f + 1)]

theorem rich_box (f : I → Bit) (hf : Rich f) :
    av (box (tensor f)) ≤ (7/8:ℚ)^256 := by
  obtain ⟨ht,S,hS,hs⟩ := hf
  rw [box_tensor]
  calc
    _ ≤ ∏ i, if i ∈ S then (7/8:ℚ) else 1 := by
      refine Finset.prod_le_prod₀ (fun i _ => (bit_bounds _ (ht i)).1) ?_
      intro i _
      split
      · rename_i h
        rw [bit_mean _ (ht i), hs i h]
        norm_num
      · exact (bit_bounds _ (ht i)).2
    _ = _ := by
      rw [← Finset.prod_filter]
      simp [hS, div_pow]

lemma small_corr {x : ℚ} (hx : x^16 ≤ (7/8:ℚ)^256) : |x| < 1/8 := by
  by_contra! h
  have lo := pow_le_pow_left₀ (by norm_num : (0:ℚ) ≤ 1/8) h 16
  rw [Even.pow_abs (by decide : Even 16)] at lo
  have hi : (7/8:ℚ)^256 < (1/8:ℚ)^16 := by norm_num
  exact (not_lt_of_ge (lo.trans hx)) hi

abbrev Face (I : Type) := (I → Bool) → (I → Bool) → (I → Bool) → ℚ

theorem discrepancy (f : I → Bit) (hf : Rich f) (g h i j : Face I)
    (hg : bounded g) (hh : bounded h) (hi : bounded i) (hj : bounded j) :
    |corr (tensor f) g h i j| < 1/8 := by
  exact small_corr ((box_cs (tensor f) _ _ _ _ hg hh hi hj).trans (rich_box f hf))

end Discrepancy

section Density
variable [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]

def joint (X Y : A → B → C → D → ℚ) (a : A) (b : B) (c : C) (d : D) : ℚ :=
  if X a b c d = 1 ∧ Y a b c d = 1 then 1 else 0

lemma indicator_eq {x y : ℚ} (hx : x^2 = 1) (hy : y^2 = 1) :
    4 * (if x = 1 ∧ y = 1 then (1:ℚ) else 0) = 1 + x + y + x*y := by
  rcases sq_eq_one_iff.mp hx with h|h <;>
    rcases sq_eq_one_iff.mp hy with k|k <;> norm_num [h,k]

lemma average_joint (X Y : A → B → C → D → ℚ)
    (hx : ∀ a b c d, X a b c d ^ 2 = 1)
    (hy : ∀ a b c d, Y a b c d ^ 2 = 1) :
    4 * av (joint X Y) = 1 + av X + av Y +
      av (fun a b c d => X a b c d * Y a b c d) := by
  have eq : (fun a b c d => 4 * joint X Y a b c d) =
      (fun a b c d => 1 + X a b c d + Y a b c d + X a b c d * Y a b c d) := by
    funext a b c d
    exact indicator_eq (hx a b c d) (hy a b c d)
  have h := congrArg av eq
  simpa only [av, ← Finset.mul_expect, Finset.expect_add_distrib,
    Fintype.expect_const] using h
end Density

section TwoTests
variable {I : Type} [Fintype I] [DecidableEq I]

def bitMul (f g : I → Bit) (k : I) : Bit :=
  fun a b c d => f k a b c d * g k a b c d

def Signed (g : Face I) := ∀ a b c, g a b c ^ 2 = 1

omit [Fintype I] [DecidableEq I] in
lemma Signed.bound {g : Face I} (h : Signed g) : bounded g :=
  fun a b c => (h a b c).le

omit [DecidableEq I] in
lemma tensor_sign {f : I → Bit} (hf : Rich f) (a b c d : I → Bool) :
    tensor f a b c d ^ 2 = 1 := by
  have ht : ∀ k x y z w, f k x y z w ^ 2 = 1 := hf.1
  simp only [tensor, ← Finset.prod_pow, ht, Finset.prod_const_one]

def firstTest (f : I → Bit) (g h : Face I) (a b c d : I → Bool) :=
  tensor f a b c d * h a c d * g b c d

def lastTest (f : I → Bit) (i j : Face I) (a b c d : I → Bool) :=
  tensor f a b c d * j a b c * i a b d

lemma combine (f f' : I → Bit) (g h i j : Face I) :
    av (fun a b c d => firstTest f g h a b c d * lastTest f' i j a b c d) =
      corr (tensor (bitMul f f')) g h i j := by
  unfold corr
  apply congrArg av
  funext a b c d
  simp only [firstTest, lastTest, tensor, bitMul, Finset.prod_mul_distrib]
  ring

/-- The density of the simultaneous plus signs exceeds one eighth. -/
theorem both_positive (f f' : I → Bit) (hf : Rich f) (hf' : Rich f')
    (ht : Rich (bitMul f f')) (g h i j : Face I)
    (hg : Signed g) (hh : Signed h) (hi : Signed i) (hj : Signed j) :
    1/8 < av (joint (firstTest f g h) (lastTest f' i j)) := by
  have hone : bounded (fun (_ _ _ : I → Bool) => 1) := by
    intro a b c
    norm_num
  have left : |av (firstTest f g h)| < 1/8 := by
    change |av (fun a b c d => tensor f a b c d * h a c d * g b c d)| < 1/8
    simpa only [corr, mul_one] using
      discrepancy f hf g h _ _ hg.bound hh.bound hone hone
  have right : |av (lastTest f' i j)| < 1/8 := by
    change |av (fun a b c d => tensor f' a b c d * j a b c * i a b d)| < 1/8
    simpa only [corr, mul_one] using
      discrepancy f' hf' _ _ i j hone hone hi.bound hj.bound
  have full := discrepancy (bitMul f f') ht g h i j hg.bound hh.bound hi.bound hj.bound
  have sign1 : ∀ a b c d, firstTest f g h a b c d ^ 2 = 1 := by
    intro a b c d
    simp only [firstTest, mul_pow, tensor_sign hf, hg b c d, hh a c d, one_mul]
  have sign2 : ∀ a b c d, lastTest f' i j a b c d ^ 2 = 1 := by
    intro a b c d
    simp only [lastTest, mul_pow, tensor_sign hf', hi a b d, hj a b c, one_mul]
  have lin := average_joint _ _ sign1 sign2
  rw [combine] at lin
  linarith only [lin, (abs_lt.mp left).1, (abs_lt.mp right).1, (abs_lt.mp full).1]

end TwoTests

section Orientations

abbrev Blocks := Bool × Fin 256

def turn (f : Bit) : Bit := fun a b c d => f c d a b

def alternate (f g : Bit) (p : Blocks) : Bit :=
  if p.1 then turn g else f

lemma turn_cube (f : Bit) : cubeSign (turn f) = cubeSign f := by
  simp only [cubeSign, box, dub, turn]
  ac_rfl

lemma mul_cube (f g : Bit) :
    cubeSign (fun a b c d => f a b c d * g a b c d) = cubeSign f * cubeSign g := by
  simp only [cubeSign, box, dub]
  ac_rfl

def half (b : Bool) := Finset.univ.image fun i : Fin 256 => (b,i)

lemma half_card (b : Bool) : (half b).card = 256 := by
  unfold half
  rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.snd h)]
  simp

lemma alt_sign {f g : Bit} (hf : IsSign f) (hg : IsSign g) (p : Blocks) :
    IsSign (alternate f g p) := by
  intro a b c d
  unfold alternate
  split
  · exact hg _ _ _ _
  · exact hf _ _ _ _

lemma half_first {f g : Bit} (hf : IsSign f) (hg : IsSign g) (h : cubeSign f = -1) :
    Rich (alternate f g) := by
  refine ⟨alt_sign hf hg, half false, half_card _, ?_⟩
  intro p hp
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
  exact h

lemma half_second {f g : Bit} (hf : IsSign f) (hg : IsSign g) (h : cubeSign f = -1) :
    Rich (alternate g f) := by
  refine ⟨alt_sign hg hf, half true, half_card _, ?_⟩
  intro p hp
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
  exact (turn_cube f).trans h

lemma half_product {f g : Bit} (hf : IsSign f) (hg : IsSign g)
    (h : cubeSign f = -1) (k : cubeSign g = 1) :
    Rich (bitMul (alternate f g) (alternate g f)) := by
  refine ⟨?_, half false, half_card _, ?_⟩
  · intro p a b c d
    rw [bitMul, mul_pow, alt_sign hf hg p a b c d, alt_sign hg hf p a b c d, one_mul]
  · intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    change cubeSign (fun a b c d => f a b c d * g a b c d) = -1
    rw [mul_cube, h, k, mul_one]

theorem sign_coverage (f g : Bit) (hf : IsSign f) (hg : IsSign g)
    (h : cubeSign f = -1) (k : cubeSign g = 1)
    (p q r s : Face Blocks) (hp : Signed p) (hq : Signed q)
    (hr : Signed r) (hs : Signed s) :
    1/8 < av (joint (firstTest (alternate f g) p q)
      (lastTest (alternate g f) r s)) :=
  both_positive _ _ (half_first hf hg h) (half_second hf hg h)
    (half_product hf hg h k) p q r s hp hq hr hs

end Orientations

section WeightTable

/-- The first coordinate is the least significant bit. -/
def row (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat, by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def signBit (w : Fin 16 → ℕ) : Bit :=
  fun a b c d => (-1:ℚ) ^ (w (row a b c d) % 2)

def parityCount (w : Fin 16 → ℕ) : ℕ :=
  ((List.finRange 16).map (fun n => w n % 2)).sum

lemma signBit_ok (w : Fin 16 → ℕ) : IsSign (signBit w) := by
  intro a b c d
  rw [signBit, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma cube_weight (w : Fin 16 → ℕ) :
    cubeSign (signBit w) = (-1:ℚ)^parityCount w := by
  have h : List.finRange 16 =
      [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide
  simp only [cubeSign, box, dub, signBit, ← pow_add]
  apply congrArg (fun n : ℕ => (-1:ℚ)^n)
  simp only [parityCount, h, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Nat.add_zero, Nat.add_assoc]
  rfl

/-- Direct input from the two column parity counts in the sixteen-row table. -/
theorem sign_table_density (u v : Fin 16 → ℕ) (hu : parityCount u = 9)
    (hv : parityCount v = 2) (p q r s : Face Blocks) (hp : Signed p) (hq : Signed q)
    (hr : Signed r) (hs : Signed s) :
    1/8 < av (joint (firstTest (alternate (signBit u) (signBit v)) p q)
      (lastTest (alternate (signBit v) (signBit u)) r s)) := by
  apply sign_coverage _ _ (signBit_ok _) (signBit_ok _) _ _ p q r s hp hq hr hs
  · rw [cube_weight, hu]; norm_num
  · rw [cube_weight, hv]; norm_num

end WeightTable

section WordCounts

abbrev Digit := Blocks → Bool
abbrev Quad := Digit × Digit × Digit × Digit
abbrev CountFn := Digit → Digit → Digit → ℕ

def localW (u v : Fin 16 → ℕ) (k : Blocks) (a b c d : Bool) : ℕ :=
  if k.1 then v (row c d a b) else u (row a b c d)

def score (u v : Fin 16 → ℕ) (a b c d : Digit) : ℕ :=
  ∑ k, localW u v k (a k) (b k) (c k) (d k)

def mask (p : CountFn) : Face Blocks := fun a b c => (-1:ℚ)^(p a b c)

lemma mask_ok (p : CountFn) : Signed (mask p) := by
  intro a b c
  rw [mask, ← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

lemma sign_rem (n : ℕ) : (-1:ℚ)^(n % 2) = (-1:ℚ)^n := by
  calc
    _ = (-1:ℚ)^(n % 2) * ((-1:ℚ)^2)^(n/2) := by norm_num
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

lemma sign_parity (n : ℕ) : ((-1:ℚ)^n = 1) ↔ n % 2 = 0 := by
  rw [← sign_rem]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> norm_num [h]

lemma tensor_score (u v : Fin 16 → ℕ) (a b c d : Digit) :
    tensor (alternate (signBit u) (signBit v)) a b c d =
       (-1:ℚ)^(score u v a b c d) := by
  rw [tensor, score, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl ?_
  intro k _
  rcases k with ⟨e,k⟩
  cases e <;> simp [alternate, localW, turn, signBit, sign_rem]

def eligible (u v : Fin 16 → ℕ) (p q r s : CountFn) : Finset Quad :=
  Finset.univ.filter fun w =>
    let a := w.1
    let b := w.2.1
    let c := w.2.2.1
    let d := w.2.2.2
    (score u v a b c d + q a c d + p b c d) % 2 = 0 ∧
      (score v u a b c d + s a b c + r a b d) % 2 = 0

lemma quadruple (F : Digit → Digit → Digit → Digit → ℚ) :
    av F = 𝔼 w : Quad, F w.1 w.2.1 w.2.2.1 w.2.2.2 := by
  unfold Quad
  simp only [av, pairAvg]

lemma count_formula (u v : Fin 16 → ℕ) (p q r s : CountFn) :
    av (joint (firstTest (alternate (signBit u) (signBit v)) (mask p) (mask q))
      (lastTest (alternate (signBit v) (signBit u)) (mask r) (mask s))) =
      ((eligible u v p q r s).card : ℚ) / Fintype.card Quad := by
  rw [quadruple, Fintype.expect_eq_sum_div_card]
  simp only [joint, firstTest, lastTest, tensor_score, mask, ← pow_add, sign_parity]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, eligible]

theorem fixed_center (u v : Fin 16 → ℕ) (hu : parityCount u = 9)
    (hv : parityCount v = 2) (p q r s : CountFn) :
    Fintype.card Quad < 8 * (eligible u v p q r s).card := by
  have h := sign_table_density u v hu hv _ _ _ _ (mask_ok p) (mask_ok q)
    (mask_ok r) (mask_ok s)
  rw [count_formula, div_lt_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm] at h
  exact_mod_cast h

end WordCounts

section AllWords

lemma block_card : Fintype.card Blocks = 512 := by
  unfold Blocks
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

lemma digit_card : Fintype.card Digit = 2^512 := by
  calc
    Fintype.card Digit = Fintype.card Bool ^ Fintype.card Blocks := Fintype.card_fun
    _ = (2:ℕ)^512 := congrArg₂ (fun a b : ℕ => a^b) Fintype.card_bool block_card

lemma four_card (X : Type) [Fintype X] :
    Fintype.card (X × X × X × X) = Fintype.card X ^ 4 := by
  simp only [Fintype.card_prod]
  ring

lemma quad_card : Fintype.card Quad = Fintype.card Digit ^ 4 := four_card Digit

lemma aggregate {X : Type} [Fintype X] [Nonempty X] (n : ℕ) (m : Fintype.card X = n)
    (f : X → ℕ) (large : ∀ z, Fintype.card (X × X × X × X) < 8 * f z) :
    n^5 < 8 * ∑ z, f z := by
  have tot : n^5 = ∑ _ : X, Fintype.card (X × X × X × X) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, four_card, m]
    ring
  rw [tot, Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun z _ => large z)

/-- Each fifth digit may carry an arbitrary choice of the four face functions.
The sum counts all words for which the two required parities hold at once. -/
theorem eligible_count (u v : Fin 16 → ℕ) (hu : parityCount u = 9)
    (hv : parityCount v = 2) (p q r s : Digit → CountFn) :
    (2^512:ℕ)^5 < 8 * ∑ z, (eligible u v (p z) (q z) (r z) (s z)).card :=
  aggregate (X := Digit) (2^512) digit_card
    (fun z => (eligible u v (p z) (q z) (r z) (s z)).card)
    (fun z => fixed_center u v hu hv (p z) (q z) (r z) (s z))

end AllWords

end Bases
end FiveBox

namespace Concrete
open FiveBox Simultaneous

abbrev Word := Digit × Quad
abbrev Node := Fin 5 × Quad
def firstWeight (i : Fin 16) := FiveLayers.weight (FiveLayers.b1 i)
def otherWeight (i : Fin 16) := FiveLayers.weight (FiveLayers.b2 i)

lemma boundScore (u v : Fin 16 → ℕ) (hu : ∀ i, u i ≤ 4) (hv : ∀ i, v i ≤ 4)
    (a b c d : Digit) : FiveBox.score u v a b c d ≤ 2048 := by
  unfold FiveBox.score
  calc
    _ ≤ ∑ _ : Blocks, (4 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold localW
      split
      · exact hv _
      · exact hu _
    _ = 2048 := by simp [Blocks]

def words (z : Word → Count) : Words Word Node where
  mid := fun g => (0,g.2)
  left := fun g d => if d then (1,g.1,g.2.2) else (3,g.1,g.2.1,g.2.2.1,g.2.2.2.2)
  right := fun g d => if d then (2,g.1,g.2.1,g.2.2.2) else (4,g.1,g.2.1,g.2.2.1,g.2.2.2.1)
  gap := fun g d =>
    if d then FiveBox.score firstWeight otherWeight g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
    else FiveBox.score otherWeight firstWeight g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  z := z
  cap := by
    have f : ∀ i, firstWeight i ≤ 4 := by decide
    have o : ∀ i, otherWeight i ≤ 4 := by decide
    intro g d
    split
    · exact boundScore _ _ f o _ _ _ _
    · exact boundScore _ _ o f _ _ _ _

theorem shapeV : Fintype.card Node = 5 * (2^512:ℕ)^4 := by
  rw [Fintype.card_prod,Fintype.card_fin,quad_card,digit_card]

lemma powers (n : ℕ) : n*n^4=n^5 := by ring

theorem shapeG : Fintype.card Word = (2^512:ℕ)^5 := by
  rw [Fintype.card_prod,quad_card,digit_card]
  exact powers (2^512)

lemma slices {X Y : Type} [Fintype X] [Fintype Y]
    (p : X × Y → Prop) [DecidablePred p] (sets : X → Finset Y)
    (eq : ∀ x y, y ∈ sets x ↔ p (x,y)) :
    (Finset.univ.filter p).card = ∑ x : X, (sets x).card := by
  classical
  rw [Finset.card_filter,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  have s : sets x = Finset.univ.filter fun y => p (x,y) := by
    ext y
    simp [eq]
  rw [s,Finset.card_filter]

theorem fraction (z : Word → Count) (f : Node → Count) :
    Fintype.card Word ≤ 8*(goodSet (words z) f).card := by
  let p := fun t a b c : Digit => cnt (f (1,t,a,b,c))
  let q := fun t a b c : Digit => cnt (f (2,t,a,b,c))
  let r := fun t a b c : Digit => cnt (f (3,t,a,b,c))
  let s := fun t a b c : Digit => cnt (f (4,t,a,b,c))
  let sets := fun t => eligible firstWeight otherWeight (p t) (q t) (r t) (s t)
  have eq : (goodSet (words z) f).card = ∑ t, (sets t).card := by
    unfold goodSet
    apply slices
    rintro t ⟨a,b,c,d⟩
    simp only [sets,eligible,Finset.mem_filter,Finset.mem_univ,true_and,Bool.forall_bool,
      Simultaneous.score,words,p,q,r,s,Bool.false_eq_true,ite_false,ite_true]
    rw [and_comm]
    apply and_congr <;> constructor <;> intro h <;> omega
  rw [shapeG,eq]
  exact (eligible_count firstWeight otherWeight FiveLayers.sign_table.1
    FiveLayers.sign_table.2.1 p q r s).le

def arithmetic (n : ℕ) : Prop :=
  ∃ (z : Word → Count) (s H : ℕ), 113072+512 < H ∧
    FiveBridge.supply (words z) n (FiveBridge.u0 s H 113072 12336)
      (FiveBridge.w0 H 113072 12336 512)

lemma grow (a b : ℕ) (h : a ≤ b) : 2^a ≤ (2:ℕ)^b :=
  Nat.pow_le_pow_right (by decide) h

theorem large : 2^80 ≤ (2:ℕ)^512 := grow 80 512 (by decide)

theorem arbitrarily_large {n : ℕ} (hn : 0 < n) (h : arithmetic n) (b : ℕ) :
    ∃ k : ℕ, b < k ∧ (Nat.divisors n).card + (Nat.divisors k).card =
      (Nat.divisors (n+k)).card := by
  obtain ⟨z,s,H,hh,h⟩ := h
  exact FiveBridge.finish _ large shapeV shapeG (words z) (fraction z) n s H hn hh h b

theorem target (h : ∀ n : ℕ, 0 < n → arithmetic n) :
    ∀ n : ℕ, n ≥ 1 → ∃ k : ℕ, k ≥ 1 ∧ (Nat.divisors n).card +
      (Nat.divisors k).card = (Nat.divisors (n + k)).card := by
  intro n hn
  exact arbitrarily_large hn (h n hn) 0

end Concrete
namespace Reduction
open ThreeShifts Simultaneous SieveStart

variable {G V : Type}

def Sieve (V : Type) : Prop :=
  ∀ A B : V → ℕ, (∀ v, 0 < A v) →
    (∀ p : ℕ, p.Prime → ∃ z : ℕ, ∀ v, ¬ p ∣ B v+z*A v) →
    (∀ v w : V, v ≠ w → B v*A w ≠ B w*A v) →
    ∀ N : ℕ, ∃ z : ℕ, N < z ∧ ∀ v : V,
      Squarefree (B v + z*A v) ∧ 1 ≤ (B v + z*A v).primeFactors.card ∧
        (B v + z*A v).primeFactors.card ≤ 5144

structure LocalData (A : Words G V) (n U W x y : ℕ) (label : G → Triplet) where
  shift : V → ℕ
  different : Function.Injective shift
  S : Finset ℕ
  primes : ∀ p ∈ S, Nat.Prime p
  contains : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S
  away : ∀ p : ℕ, p.Prime → p ∉ S → ∀ (I : Finset V), I.card < p
  m : ℕ → ℕ
  a : ℕ → ℕ
  e : V → ℕ → ℕ
  bd : ∀ v, ∀ p ∈ S, e v p < m p
  lo : ∀ v, ∀ p ∈ S, p^(e v p) ∣ a p+shift v
  hi : ∀ v, ∀ p ∈ S, ¬p^(e v p+1) ∣ a p+shift v
  D : G → Bool → ℕ
  L : G → Bool → ℕ
  C : G → Bool → ℕ
  R : G → Bool → ℕ
  pd : ∀ g d, 0 < D g d
  even : ∀ g d, Even (C g d)
  mult : ∀ g d, n ∣ C g d
  xl : ∀ g d, shift (A.mid g) = shift (A.left g d)+D g d
  xr : ∀ g d, shift (A.right g d) = shift (A.mid g)+D g d
  jl : ∀ g d, moduli S (e (A.left g d)) = D g d * L g d
  jc : ∀ g d, moduli S (e (A.mid g)) = D g d * C g d
  jr : ∀ g d, moduli S (e (A.right g d)) = D g d * R g d
  central : ∀ g d, tau (n*(C g d)^2) * 3^(12336+cnt (A.z g)) =
    tau n*(U*x) * 3^(eps d+2*(label g).1.val)
  sides : ∀ g d, tau (L g d)*tau (R g d)*2^(12336+2*cnt (A.z g)) =
    W*y*2^(A.gap g d + 2*atEnd (label g) d)

lemma unit {S : Finset ℕ} (pr : ∀ p ∈ S, Nat.Prime p) {v r : ℕ} {e : ℕ → ℕ}
    (sub : v ∣ moduli S e) (rough : ∀ p ∈ S, ¬ p ∣ r) : v.Coprime r := by
  apply Nat.coprime_of_dvd'
  intro p hp pv pd
  by_cases h : p ∈ S
  · exact False.elim (rough p h pd)
  have le := (hp.dvd_iff_one_le_factorization (positive pr e).ne').mp (pv.trans sub)
  simp only [exponents pr,h,ite_false] at le
  omega

lemma sq_count {n c r : ℕ} (cp : (n*c).Coprime r) (sq : Squarefree r) :
    tau (n*(c*r)^2) = tau (n*c^2)*3^r.primeFactors.card := by
  obtain ⟨a,b⟩ := Nat.coprime_mul_iff_left.mp cp
  have h : (n*c^2).Coprime (r^2) := (a.mul_left (b.pow_left 2)).pow_right 2
  have l : tau (r^2) = 3^r.primeFactors.card := DivisorCounts.squarefree sq 2 (by decide)
  rw [mul_pow,←mul_assoc,tprod h,l]

lemma linear_count {c r : ℕ} (cp : c.Coprime r) (sq : Squarefree r) :
    tau (c*r) = tau c * 2^r.primeFactors.card := by
  have s : tau (r^1) = 2^r.primeFactors.card := DivisorCounts.squarefree sq 1 (by decide)
  rw [pow_one] at s
  rw [tprod cp,s]

lemma neighbors {t l r D Z a b c : ℕ} (pos : 0 < D)
    (xl : b = a+D) (xr : c = b+D)
    (hl : Z+a = D*l) (ht : Z+b = D*t) (hr : Z+c = D*r) :
    t-1 = l ∧ t+1 = r := by
  have e : t = l+1 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [mul_add,mul_one,←ht,←hl,xl,add_assoc]
  have g : t+1 = r := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [mul_add,mul_one,←ht,←hr,xr,add_assoc]
  exact ⟨by omega,g⟩

end Reduction
namespace Reduction
open ThreeShifts Simultaneous SieveStart
variable {G V : Type}

theorem supply_from_data [Fintype V] (A : Words G V) (n U W : ℕ)
    (sieve : Sieve V)
    (data : ∀ (label : G → Triplet) (x y : ℕ), 0 < x → 0 < y → Odd x →
      Nonempty (LocalData A n U W x y label)) :
    FiveBridge.supply A n U W := by
  intro label x y bound hx hy odd
  obtain ⟨P⟩ := data label x y hx hy odd
  have small (p : ℕ) (hp : p.Prime) (ps : p ∉ P.S) : Fintype.card V < p := by
    simpa only [Finset.card_univ] using P.away p hp ps Finset.univ
  obtain ⟨T,u,v,pt,pu,id,units,avoid,diff⟩ :=
    prepare P.shift P.different P.primes small P.m P.a P.e P.bd P.lo P.hi
  obtain ⟨z,hz,free⟩ := sieve u v pu avoid diff (bound+1)
  let F (w : V) := v w+z*u w
  have powers (w : V) : 1 ≤ (F w).primeFactors.card ∧ (F w).primeFactors.card ≤ 5144 :=
    (free w).2
  let f (w : V) : Count := ⟨(F w).primeFactors.card-1,by have h := powers w;omega⟩
  have cf (w : V) : cnt (f w) = (F w).primeFactors.card :=
    Nat.sub_add_cancel (powers w).1
  refine ⟨f,fun g d => ?_⟩
  let t := P.C g d * F (A.mid g)
  have ec := P.jc g d
  have el := P.jl g d
  have er := P.jr g d
  have nt : n ∣ t := dvd_mul_of_dvd_left (P.mult g d) _
  have ev : Even t := (P.even g d).mul_right _
  have pc : 0 < P.C g d := by
    have h := positive P.primes (P.e (A.mid g))
    rw [ec] at h
    exact Nat.pos_of_mul_pos_left h
  have lt : bound+1 < t :=
    hz.trans_le ((le_mul_of_one_le_right (Nat.zero_le _) (pu (A.mid g))).trans
      ((Nat.le_add_left _ _).trans (le_mul_of_one_le_left (Nat.zero_le _) pc)))
  refine ⟨t,by omega,by omega,nt,ev,?_,?_⟩
  · have hcn : n.Coprime (F (A.mid g)) := by
      apply Nat.coprime_of_dvd'
      intro p hp hn hf
      exact False.elim (units _ z p (P.contains p hp hn) hf)
    have hc : (P.C g d).Coprime (F (A.mid g)) :=
      unit P.primes (e:=P.e (A.mid g)) (by rw [ec];exact dvd_mul_left _ _) (units _ z)
    have h1 := sq_count (hcn.mul_left hc) (free (A.mid g)).1
    unfold t
    rw [h1,cf,add_assoc (F (A.mid g)).primeFactors.card,pow_add 3 (F (A.mid g)).primeFactors.card,
      mul_right_comm (tau (n*P.C g d^2)),P.central g d]
    ac_rfl
  · have hl : (P.L g d).Coprime (F (A.left g d)) :=
      unit P.primes (e:=P.e (A.left g d)) (by rw [el];exact dvd_mul_left _ _) (units _ z)
    have hr : (P.R g d).Coprime (F (A.right g d)) :=
      unit P.primes (e:=P.e (A.right g d)) (by rw [er];exact dvd_mul_left _ _) (units _ z)
    have l := id (A.left g d) z
    have r := id (A.right g d) z
    have c := id (A.mid g) z
    rw [el,mul_assoc] at l
    rw [er,mul_assoc] at r
    rw [ec,mul_assoc] at c
    have h : t-1 = P.L g d * F (A.left g d) ∧ t+1 = P.R g d * F (A.right g d) :=
      neighbors (P.pd g d) (P.xl g d) (P.xr g d) l c r
    rw [h.1,h.2,linear_count hl (free _).1,linear_count hr (free _).1]
    unfold score
    rw [cf,cf]
    let i := (F (A.left g d)).primeFactors.card
    let j := (F (A.right g d)).primeFactors.card
    calc
      _ = tau (P.L g d) * tau (P.R g d) * 2^(12336+2*cnt (A.z g)) * (2^i*2^j) := by
        unfold i j
        ac_rfl
      _ = _ := by
        rw [P.sides g d,← pow_add,mul_assoc (W*y),← pow_add]
        congr 2
        unfold i j
        omega

end Reduction
namespace Reduction
open Concrete Simultaneous FiveBridge

def firstStage (n : ℕ) : Prop :=
  ∃ (z : Word → Count) (s H : ℕ), 113072+512 < H ∧
    ∀ (label : Word → Triplet) (x y : ℕ), 0 < x → 0 < y → Odd x →
      Nonempty (LocalData (words z) n (u0 s H 113072 12336)
        (w0 H 113072 12336 512) x y label)

theorem unbounded (sieve : Sieve Node) (n : ℕ) (hn : 0 < n)
    (local_data : firstStage n) (b : ℕ) :
    ∃ k : ℕ, b < k ∧ (Nat.divisors n).card + (Nat.divisors k).card =
      (Nat.divisors (n+k)).card := by
  obtain ⟨z,s,H,hh,data⟩ := local_data
  exact arbitrarily_large hn ⟨z,s,H,hh,supply_from_data (words z) n _ _ sieve data⟩ b

theorem conditional (sieve : Sieve Node)
    (data : ∀ n : ℕ, 0 < n → firstStage n) :
    ∀ n : ℕ, n ≥ 1 → ∃ k : ℕ, k ≥ 1 ∧ (Nat.divisors n).card +
      (Nat.divisors k).card = (Nat.divisors (n+k)).card := by
  intro n hn
  exact unbounded sieve n hn (data n hn) 0

end Reduction
