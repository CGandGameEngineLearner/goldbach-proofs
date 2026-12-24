import Mathlib

/-
Copyright (c) 2026 Goldbach contributors. All rights reserved.
Released under Apache 2.0 license as described in the file Apache-2.0.txt.
Frozen problem from the Goldbach Sun Twenty Four research program.
Source for the underlying conjecture: https://arxiv.org/abs/1701.05868
The proof below is original.

We count four types of contributions. Small moduli are estimated by residue
classes and divisor moments. At primes with square above the side of the box,
a nonsingular class has one free coordinate and the singular class is sparse.
An elementary square divisor decomposition handles the overlap with the
squarefree lifting modulus. For the largest primes only short divisor moments
are needed, allowing the logarithmic saving from Chebyshev's bound to persist.
-/
noncomputable section

section
namespace SunD
lemma sum_nn_real {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b :=
  ha.trans (le_add_of_nonneg_right hb)

def L : ℕ := 16 * 3 * 577
def F (a t : ℕ) := a ^ 4 + (t * (a + 6*t))^2
def Fa (a t : ℕ) := 4*a^3 + 2*t^2*(a+6*t)
def Ft (a t : ℕ) := 2*t*(a+6*t)*(a+12*t)

lemma smooth_field {K : Type} [Field K] (a t : K)
    (h : (16:K)*3*577 ≠ 0)
    (ha : 4*a^3 + 2*t^2*(a+6*t) = 0)
    (ht : 2*t*(a+6*t)*(a+12*t) = 0) :
    a = 0 ∧ t = 0 := by
  have hn : (2:K) ≠ 0 ∧ (3:K) ≠ 0 ∧ (577:K) ≠ 0 := by
    rw [show (16:K) = 2^4 by norm_num] at h
    simpa only [ne_eq, mul_eq_zero, pow_eq_zero_iff (by decide : 4 ≠ 0),
      not_or, and_assoc] using h
  obtain ⟨h2,h3,h577⟩ := hn
  have h4 : (4:K) ≠ 0 := by rw [show (4:K) = 2*2 by norm_num]; exact mul_ne_zero h2 h2
  have h6 : (6:K) ≠ 0 := by rw [show (6:K) = 2*3 by norm_num]; exact mul_ne_zero h2 h3
  have h0 (hz : t = 0) : a = 0 ∧ t = 0 := by
    subst t
    simpa [h4] using ha
  simp only [mul_eq_zero,h2,false_or] at ht
  rcases ht with (ht|hb)|hc
  · exact h0 ht
  · rw [hb] at ha
    have ha0 : a = 0 := by simpa [h4] using ha
    exact h0 (by simpa [ha0,h6] using hb)
  · have he : a = -(12*t) := eq_neg_of_add_eq_zero_left hc
    rw [he] at ha
    have heq : -(4*3*577*t^3) = 0 := by linear_combination ha
    exact h0 (by simpa [h4,h3,h577] using heq)

lemma smooth {p : ℕ} (hp : p.Prime) (hc : p.Coprime L) (a t : ℕ)
    (ha : p ∣ Fa a t) (ht : p ∣ Ft a t) : p ∣ a ∧ p ∣ t := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : (L : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp hc
  rw [← ZMod.natCast_eq_zero_iff] at ha ht ⊢
  rw [← ZMod.natCast_eq_zero_iff t p]
  unfold L at h
  unfold Fa at ha
  unfold Ft at ht
  push_cast at h ha ht
  exact smooth_field _ _ (by norm_num; exact h) ha ht

lemma taylor (a t r u v : ℕ) :
    ∃ b : ℕ, F (a+r*u) (t+r*v) = F a t + r*(Fa a t*u + Ft a t*v) + r^2*b := by
  let B := t*(a+6*t)
  let C := t*(u+6*v)+v*(a+6*t)
  let D := v*(u+6*v)
  refine ⟨6*a^2*u^2+4*a*r*u^3+r^2*u^4+C^2+2*B*D+2*r*C*D+r^2*D^2,?_⟩
  unfold B C D F Fa Ft
  ring

lemma fourth_dvd {a t p : ℕ} (ha : p ∣ a) (ht : p ∣ t) : p^4 ∣ F a t := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := ht
  exact ⟨F x y,by unfold F;ring⟩
end SunD
end

section
open Finset Polynomial
namespace SunD

def red (d : ℕ) (z : ℕ × ℕ) := (z.1 % d, z.2 % d)
def sol (d N : ℕ) := (range d ×ˢ range d).filter
    (fun z => F z.1 z.2 % d = N % d)
def fib (d r N : ℕ) (x : ℕ × ℕ) :=
    (sol d N).filter fun z => red r z = red r x

lemma mem_sol {d N : ℕ} {z : ℕ × ℕ} :
    z ∈ sol d N ↔ (z.1 < d ∧ z.2 < d) ∧ F z.1 z.2 ≡ N [MOD d] := by
  simp only [sol,mem_filter,mem_product,mem_range,Nat.ModEq]

lemma mem_fib {d r N : ℕ} {x z : ℕ × ℕ} :
    z ∈ fib d r N x ↔ z ∈ sol d N ∧ red r z = red r x :=
  mem_filter

lemma red_id {d N : ℕ} {z : ℕ × ℕ} (h : z ∈ sol d N) : red d z = z := by
  obtain ⟨⟨u,v⟩,_⟩ := mem_sol.mp h
  simp [red,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v]

lemma red_red {r d : ℕ} (h : r ∣ d) (z : ℕ × ℕ) : red r (red d z) = red r z := by
  simp [red,Nat.mod_mod_of_dvd _ h]

lemma red_sol {d r N : ℕ} (hr : 0 < r) (h : r ∣ d) {z : ℕ × ℕ} (hz : z ∈ sol d N) :
    red r z ∈ sol r N := by
  refine mem_sol.mpr ⟨⟨Nat.mod_lt _ hr,Nat.mod_lt _ hr⟩,?_⟩
  have u := ((mem_sol.mp hz).2.of_dvd h)
  have h1 : z.1 % r ≡ z.1 [MOD r] := Nat.mod_mod _ _
  have h2 : z.2 % r ≡ z.2 [MOD r] := Nat.mod_mod _ _
  exact ((h1.pow 4).add ((h2.mul (h1.add (h2.mul_left 6))).pow 2)).trans u

lemma quartic_count {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (sol p N).card ≤ 4*p := by
  let _ : Fact p.Prime := ⟨hp⟩
  suffices (sol p N).card ≤ 4*(range p).card by simpa using this
  refine card_le_mul_card_image_of_maps_to (f := Prod.snd)
    (fun z hz => mem_range.mpr (mem_sol.mp hz).1.2) _ ?_
  intro t _
  let B : Polynomial (ZMod p) := (C (t : ZMod p) * (X + C (6*(t : ZMod p))))^2 + C (-(N : ZMod p))
  let Q : Polynomial (ZMod p) := X^4 + B
  have hB : B.natDegree < 4 := by
    unfold B
    apply lt_of_le_of_lt (natDegree_add_le _ _)
    rw [natDegree_C, natDegree_pow]
    have hdeg := natDegree_mul_le (p := C (t : ZMod p)) (q := X + C (6*(t : ZMod p)))
    rw [natDegree_C, natDegree_X_add_C] at hdeg
    omega
  have hd : Q.natDegree = 4 :=
    (natDegree_add_eq_left_of_natDegree_lt (by simpa only [natDegree_X_pow] using hB)).trans
      (natDegree_X_pow _)
  have hn : Q ≠ 0 := by intro h; simp [h] at hd
  refine le_trans (b := Q.roots.toFinset.card) ?_
    (Q.roots.toFinset_card_le.trans ((card_roots' Q).trans hd.le))
  refine card_le_card_of_injOn (fun z => (z.1 : ZMod p)) ?_ ?_
  · intro z hz
    obtain ⟨hz,hzt⟩ := mem_filter.mp hz
    have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (mem_sol.mp hz).2
    rw [hzt] at hh
    unfold F at hh
    push_cast at hh
    change (z.1 : ZMod p) ∈ Q.roots.toFinset
    rw [Multiset.mem_toFinset,mem_roots hn,IsRoot]
    simp only [Q,B,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    rw [← add_assoc, hh, add_neg_cancel]
  · intro z hz w hw h
    obtain ⟨hz,hzt⟩ := mem_filter.mp hz
    obtain ⟨hw,hwt⟩ := mem_filter.mp hw
    have he := congrArg ZMod.val h
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_sol.mp hz).1.1,
      Nat.mod_eq_of_lt (mem_sol.mp hw).1.1] at he
    exact Prod.ext he (hzt.trans hwt.symm)

end SunD
end

section
open Finset
namespace SunD

lemma mod_cancel {a b r : ℕ} (h : a % r = b % r) (h' : a/r = b/r) : a = b := by
  have hi := Nat.mod_add_div a r
  rw [h,h',Nat.mod_add_div] at hi
  exact hi.symm

lemma linear_lift {r p N : ℕ} (hpr : p ∣ r)
    {z x : ℕ × ℕ} (hz : z ∈ fib (r*p) r N x) :
    let a := x.1 % r
    let t := x.2 % r
    F a t + r*(Fa a t*(z.1/r) + Ft a t*(z.2/r)) ≡ N [MOD r*p] := by
  obtain ⟨hz,he⟩ := mem_fib.mp hz
  have hx : z.1 % r = x.1 % r := congrArg Prod.fst he
  have hy : z.2 % r = x.2 % r := congrArg Prod.snd he
  obtain ⟨b,hb⟩ := taylor (z.1 % r) (z.2 % r) r (z.1/r) (z.2/r)
  rw [Nat.mod_add_div,Nat.mod_add_div,hx,hy] at hb
  have H := (mem_sol.mp hz).2
  rw [hb] at H
  have hm : r^2*b ≡ 0 [MOD r*p] := Nat.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_left (by rw [sq]; exact Nat.mul_dvd_mul_left r hpr) b)
  exact (show _ ≡ F (x.1 % r) (x.2 % r) + r*(Fa (x.1 % r) (x.2 % r)*(z.1/r)
      + Ft (x.1 % r) (x.2 % r)*(z.2/r)) + r^2*b [MOD r*p] from
      by simpa only [add_zero] using (hm.symm.add_left
        (F (x.1 % r) (x.2 % r) + r*(Fa (x.1 % r) (x.2 % r)*(z.1/r)
        + Ft (x.1 % r) (x.2 % r)*(z.2/r))))).trans H

lemma linear_pair {r p N : ℕ} (hr : 0 < r) (hpr : p ∣ r)
    {z w x : ℕ × ℕ} (hz : z ∈ fib (r*p) r N x) (hw : w ∈ fib (r*p) r N x) :
    let a := x.1 % r
    let t := x.2 % r
    Fa a t*(z.1/r) + Ft a t*(z.2/r) ≡ Fa a t*(w.1/r) + Ft a t*(w.2/r) [MOD p] :=
  Nat.ModEq.mul_left_cancel' hr.ne'
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _)
      ((linear_lift hpr hz).trans (linear_lift hpr hw).symm))

lemma div_pair {r p N : ℕ} (hr : 0 < r) {z x : ℕ × ℕ}
    (hz : z ∈ fib (r*p) r N x) : z.1/r < p ∧ z.2/r < p := by
  have h := (mem_sol.mp (mem_fib.mp hz).1).1
  simpa only [Nat.div_lt_iff_lt_mul hr, mul_comm p r] using h

lemma lift_smooth {r p N : ℕ} (hp : p.Prime) (hc : p.Coprime L) (hr : 0 < r)
    (hpr : p ∣ r) (x : ℕ × ℕ) (hs : ¬ (p ∣ x.1 ∧ p ∣ x.2)) :
    (fib (r*p) r N x).card ≤ p := by
  have hn : ¬(p ∣ Fa (x.1 % r) (x.2 % r) ∧ p ∣ Ft (x.1 % r) (x.2 % r)) := by
    rintro ⟨ha,ht⟩
    apply hs
    have hu := smooth hp hc _ _ ha ht
    simpa only [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hpr] using hu
  suffices (fib (r*p) r N x).card ≤ (range p).card by simpa using this
  rcases not_and_or.mp hn with ha|ht
  · refine card_le_card_of_injOn (fun z => z.2/r)
      (fun z hz => mem_range.mpr (div_pair hr hz).2) ?_
    intro z hz w hw he
    change z.2/r = w.2/r at he
    have hu := linear_pair hr hpr hz hw
    dsimp at hu
    rw [he] at hu
    have ht := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr ha)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hu)
    have eq := (mem_fib.mp hz).2.trans (mem_fib.mp hw).2.symm
    exact Prod.ext (mod_cancel (congrArg Prod.fst eq)
      (ht.eq_of_lt_of_lt (div_pair hr hz).1 (div_pair hr hw).1))
      (mod_cancel (congrArg Prod.snd eq) he)
  · refine card_le_card_of_injOn (fun z => z.1/r)
      (fun z hz => mem_range.mpr (div_pair hr hz).1) ?_
    intro z hz w hw he
    change z.1/r = w.1/r at he
    have hu := linear_pair hr hpr hz hw
    dsimp at hu
    rw [he] at hu
    have ha := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr ht)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hu)
    have eq := (mem_fib.mp hz).2.trans (mem_fib.mp hw).2.symm
    exact Prod.ext (mod_cancel (congrArg Prod.fst eq) he)
      (mod_cancel (congrArg Prod.snd eq)
      (ha.eq_of_lt_of_lt (div_pair hr hz).2 (div_pair hr hw).2))

lemma lift_crt {r p N : ℕ} (hp : p.Prime) (h : ¬ p ∣ r) (x : ℕ × ℕ) :
    (fib (r*p) r N x).card ≤ 4*p := by
  refine le_trans ?_ (quartic_count hp N)
  refine card_le_card_of_injOn (red p)
    (fun z hz => red_sol hp.pos (dvd_mul_left p r) (mem_fib.mp hz).1) ?_
  intro z hz w hw he
  have h0 := (mem_fib.mp hz).2.trans (mem_fib.mp hw).2.symm
  have h1 := (mem_sol.mp (mem_fib.mp hz).1).1
  have h2 := (mem_sol.mp (mem_fib.mp hw).1).1
  have hh := (hp.coprime_iff_not_dvd.mpr h).symm
  exact Prod.ext
    (((Nat.modEq_and_modEq_iff_modEq_mul hh).mp
      ⟨congrArg Prod.fst h0,congrArg Prod.fst he⟩).eq_of_lt_of_lt h1.1 h2.1)
    (((Nat.modEq_and_modEq_iff_modEq_mul hh).mp
      ⟨congrArg Prod.snd h0,congrArg Prod.snd he⟩).eq_of_lt_of_lt h1.2 h2.2)

end SunD
end

section
open Finset
namespace SunD

lemma fib_bound {r g N : ℕ} (hr : 0 < r) (x : ℕ × ℕ) :
    (fib (r*g) r N x).card ≤ g^2 := by
  have he : (range g ×ˢ range g).card = g^2 := by simp [sq]
  rw [← he]
  refine card_le_card_of_injOn (fun z => (z.1/r,z.2/r)) ?_ ?_
  · intro z hz
    have h := div_pair hr hz
    exact mem_product.mpr ⟨mem_range.mpr h.1,mem_range.mpr h.2⟩
  · intro z hz w hw h
    have heq := (mem_fib.mp hz).2.trans (mem_fib.mp hw).2.symm
    exact Prod.ext (mod_cancel (congrArg Prod.fst heq) (congrArg Prod.fst h))
      (mod_cancel (congrArg Prod.snd heq) (congrArg Prod.snd h))

def primitive (p d N : ℕ) := (sol d N).filter (fun z => ¬ (p ∣ z.1 ∧ p ∣ z.2))

lemma primitive_step {r p N : ℕ} (hp : p.Prime) (hc : p.Coprime L)
    (hr : 0 < r) (hpr : p ∣ r) :
    (primitive p (r*p) N).card ≤ p * (primitive p r N).card := by
  refine card_le_mul_card_image_of_maps_to (f := red r) ?_ _ ?_
  · intro z hz
    obtain ⟨hu,hs⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨red_sol hr (dvd_mul_right _ _) hu, by
      simpa only [red,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hpr] using hs⟩
  · intro x hx
    obtain ⟨hx,hs⟩ := mem_filter.mp hx
    refine le_trans (card_le_card ?_) (lift_smooth (N:=N) hp hc hr hpr x hs)
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_fib.mpr ⟨(mem_filter.mp hz).1,he.trans (red_id hx).symm⟩

lemma primitive_bound {p : ℕ} (hp : p.Prime) (hc : p.Coprime L) (N e : ℕ) :
    (primitive p (p^(e+1)) N).card ≤ 4*p^(e+1) := by
  induction e with
  | zero =>
    simp only [zero_add,pow_one]
    exact le_trans (card_le_card (filter_subset _ _)) (quartic_count hp N)
  | succ e ih =>
    rw [pow_succ p (e+1)]
    refine (primitive_step hp hc (pow_pos hp.pos _) (dvd_pow_self _ (by omega))).trans ?_
    simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_left p ih

lemma prime_bound {p : ℕ} (hp : p.Prime) (hc : p.Coprime L) {N : ℕ}
    (hn : ¬ p^4 ∣ N) (e : ℕ) :
    (sol (p^(e+1)) N).card ≤ 5*p^(e+1)*(if e = 2 then p else 1) := by
  let X := sol (p^(e+1)) N
  let Y := X.filter fun z => p ∣ z.1 ∧ p ∣ z.2
  have eq : (primitive p (p^(e+1)) N).card + Y.card = X.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (s := X) (fun z => p ∣ z.1 ∧ p ∣ z.2)
  have hh : Y.card ≤ (p^e)^2 := by
    have hsub : Y ⊆ fib (p*p^e) p N (0,0) := by
      intro z hz
      obtain ⟨hz,h1,h2⟩ := mem_filter.mp hz
      rw [← pow_succ']
      exact mem_fib.mpr ⟨hz, by simp [red,Nat.mod_eq_zero_of_dvd h1,Nat.mod_eq_zero_of_dvd h2]⟩
    exact (card_le_card hsub).trans (fib_bound hp.pos _)
  have hprim := primitive_bound hp hc N e
  change X.card ≤ _
  rw [← eq]
  by_cases h : 3 ≤ e
  · have hy : Y = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      intro z hz
      obtain ⟨hz,h1,h2⟩ := mem_filter.mp hz
      exact hn ((((mem_sol.mp hz).2).dvd_iff (pow_dvd_pow p (by omega : 4 ≤ e+1))).mp
        (fourth_dvd h1 h2))
    rw [hy,card_empty,ite_eq_right (by omega : e ≠ 2)]
    omega
  · have hv := hp.pos
    interval_cases e <;> norm_num at * <;> nlinarith [Nat.pow_le_pow_right hv (by decide : 3 ≤ 4)]

end SunD
end

section
open Finset
open scoped Pointwise

namespace SunD

def tau (n : ℕ) : ℝ := n.divisors.card

@[simp] lemma tau_one : tau 1 = 1 := by simp [tau]

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

lemma tau_ge_one {n : ℕ} (hn : n ≠ 0) : 1 ≤ tau n := by
  unfold tau
  exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hn⟩⟩ : 0 < n.divisors.card)

lemma tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

lemma tau_mono {a b : ℕ} (hb : b ≠ 0) (hab : a ∣ b) : tau a ≤ tau b := by
  unfold tau
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hb hab)

lemma hyperbola (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n) (X : ℕ) :
    ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f d * g (n/d) ≤
      (∑ d ∈ Icc 1 X, f d) * ∑ d ∈ Icc 1 X, g d := by
  let S := Icc 1 X
  let A := S.sigma Nat.divisors
  let h : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2,p.1/p.2)
  have hmul : ∀ z ∈ A, (h z).1 * (h z).2 = z.1 := by
    intro z hz
    exact Nat.mul_div_cancel' (Nat.mem_divisors.mp (mem_sigma.mp hz).2).1
  have inj : Set.InjOn h ↑A := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc eq
    have h1 := hmul _ ha
    rw [eq, hmul _ hc] at h1
    have h2 : b = d := congrArg Prod.fst eq
    change c = a at h1
    subst c d
    rfl
  have sub : A.image h ⊆ S ×ˢ S := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have h1 := hmul _ hw
    have h2 := mem_Icc.mp (mem_sigma.mp hw).1
    have hp : 0 < (h w).1 * (h w).2 := h1.symm ▸ h2.1
    have hp1 := Nat.pos_of_mul_pos_right hp
    have hp2 := Nat.pos_of_mul_pos_left hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hp1, (Nat.le_mul_of_pos_right _ hp2).trans
        (h1.le.trans h2.2)⟩, mem_Icc.mpr ⟨hp2, (Nat.le_mul_of_pos_left _ hp1).trans
        (h1.le.trans h2.2)⟩⟩
  have H := Finset.sum_le_sum_of_injOn (f := fun z => f z.2 * g (z.1/z.2))
    (g := fun w => f w.1 * g w.2) h inj sub (fun _ _ => le_rfl)
    (fun _ _ _ => mul_nonneg (hf _) (hg _))
  rw [sum_sigma, sum_product] at H
  rw [sum_mul]
  simpa only [S, mul_sum] using H

def mass (k n : ℕ) := tau n ^ k / n

lemma moment (k X : ℕ) :
    ∑ n ∈ Icc 1 X, mass k n ≤ (1 + Real.log (X : ℝ)) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero =>
    simpa [mass, harmonic_eq_sum_Icc, Rat.cast_sum] using harmonic_le_one_add_log X
  | succ k ih =>
    have h0 (i : ℕ) : 0 ≤ mass k i := div_nonneg (pow_nonneg (tau_nonneg i) _) (by positivity)
    calc
      _ ≤ ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, mass k d * mass k (n/d) := by
        refine sum_le_sum fun n hn => ?_
        have hn' : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
        calc
          _ = ∑ _ ∈ n.divisors, mass k n := by
            rw [sum_const, nsmul_eq_mul]
            unfold mass tau
            rw [pow_succ', mul_div_assoc]
          _ ≤ _ := by
            refine sum_le_sum fun d hd => ?_
            have eq := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
            unfold mass
            rw [div_mul_div_comm, ← Nat.cast_mul, eq, ← mul_pow]
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (tau_nonneg _) (by simpa only [eq] using tau_mul d (n/d)) k) (by positivity)
      _ ≤ _ := hyperbola _ _ h0 h0 X
      _ ≤ _ := by
        rw [pow_succ, pow_mul, sq]
        exact mul_self_le_mul_self (sum_nonneg fun n _ => h0 n) ih

end SunD
end

section
open Finset

namespace SunD

lemma peel {n P : ℕ} (hP : 1 ≤ P) (hn : P < n) :
    ∃ t, t ∣ n ∧ P < t^2 ∧ (t ≤ P ∨ Nat.Prime t) := by
  let S := n.divisors.filter (fun t => P < t^2)
  have ne : S.Nonempty := by
    refine ⟨n, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩, ?_⟩⟩
    nlinarith
  obtain ⟨t,ht,hmin⟩ := exists_min_image S id ne
  obtain ⟨hdt,ht2⟩ := mem_filter.mp ht
  have hd := (Nat.mem_divisors.mp hdt).1
  refine ⟨t,hd,ht2,?_⟩
  by_cases pr : t.Prime
  · exact Or.inr pr
  left
  have small (z : ℕ) (hz : z ∣ t) (hlt : z < t) : z^2 ≤ P := by
    by_contra! h
    exact hlt.not_ge (hmin z (mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hz.trans hd, by omega⟩,h⟩))
  have ht1 : 1 < t := by nlinarith
  have hf := (Nat.minFac_prime ht1.ne').one_lt
  have he := Nat.mul_div_cancel' (Nat.minFac_dvd t)
  have ha : t.minFac < t := by
    have := Nat.minFac_sq_le_self (by omega : 0 < t) pr
    nlinarith
  have hb : t/t.minFac < t := Nat.div_lt_self (by omega) hf
  have h1 := small _ (Nat.minFac_dvd t) ha
  have h2 := small _ (Nat.div_dvd_of_dvd (Nat.minFac_dvd t)) hb
  rcases le_total t.minFac (t / t.minFac) with h|h
  · rw [← he]; exact (Nat.mul_le_mul_right _ h).trans (by simpa [sq] using h2)
  · rw [← he]; exact (Nat.mul_le_mul_left _ h).trans (by simpa [sq] using h1)

lemma small_control (k P n : ℕ) (w : ℝ) (hP : 1 ≤ P) (hn : 0 < n)
    (hs : n^2 ≤ P^k) (hw : 2 ≤ w)
    (hit : ∀ d, d ∣ n → d ≤ P → tau d ≤ w) : tau n ≤ w^k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hs ⊢
    have : n = 1 := by nlinarith
    simp [this]
  | succ k ih =>
    by_cases h : n ≤ P
    · exact (hit n (dvd_refl _) h).trans (le_self_pow₀ (by linarith) (by omega))
    obtain ⟨t,ht,ht2,htp⟩ := peel hP (lt_of_not_ge h)
    have htau : tau t ≤ w := by
      rcases htp with hle|hpr
      · exact hit t ht hle
      · simpa [tau,hpr.divisors,hpr.ne_one.symm] using hw
    have he := Nat.mul_div_cancel' ht
    have hq : 0 < n/t := Nat.pos_of_mul_pos_left (by rw [he]; exact hn : 0 < t*(n/t))
    have hq2 : (n/t)^2 ≤ P^k := by
      apply le_of_mul_le_mul_left _ (by omega : 0 < P)
      calc
        _ ≤ t^2 * (n/t)^2 := Nat.mul_le_mul_right _ ht2.le
        _ = n^2 := by rw [← mul_pow, he]
        _ ≤ _ := by rwa [pow_succ' P k] at hs
    have hh := ih (n/t) hq hq2 (fun d hd => hit d (hd.trans (Nat.div_dvd_of_dvd ht)))
    calc
      tau n ≤ tau t * tau (n/t) := by simpa only [he] using tau_mul t (n/t)
      _ ≤ w * w ^ k := mul_le_mul htau hh (tau_nonneg _) (by linarith)
      _ = _ := (pow_succ' _ _).symm

end SunD
end

section
open Finset
namespace SunD

lemma good_exists {m : ℕ} (hm : 0 < m) (l : ℕ) :
    ∃ r : ℕ, r ∣ m ∧ r.Coprime l ∧ ∀ d : ℕ, d ∣ m → d.Coprime l → d ∣ r := by
  let T := m.divisors.filter (fun t => t.Coprime l)
  have hT : T.Nonempty := ⟨1,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩, Nat.coprime_one_left _⟩⟩
  obtain ⟨r,hr,hmax⟩ := exists_max_image T id hT
  obtain ⟨hrd,hrc⟩ := mem_filter.mp hr
  have rd := (Nat.mem_divisors.mp hrd).1
  refine ⟨r,rd,hrc,?_⟩
  intro d hd hdc
  have hc : (r.lcm d).Coprime l := (hrc.mul_left hdc).of_dvd_left
    (Nat.lcm_dvd (dvd_mul_right r d) (dvd_mul_left d r))
  have hlo := hmax (r.lcm d) (mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨Nat.lcm_dvd rd hd,hm.ne'⟩,hc⟩)
  have eq := le_antisymm (show r.lcm d ≤ r from hlo)
    (Nat.le_of_dvd (Nat.lcm_pos (Nat.pos_of_dvd_of_pos rd hm) (Nat.pos_of_dvd_of_pos hd hm))
      (Nat.dvd_lcm_left r d))
  simpa only [eq] using Nat.dvd_lcm_right r d

lemma small_witness {r P : ℕ} (hP : 2 ≤ P) (hr : 0 < r) (hs : r ≤ 2*P^4) :
    ∃ d ∈ r.divisors, d ≤ P ∧ tau r ≤ (2*tau d)^10 := by
  let S := r.divisors.filter (· ≤ P)
  have hS : S.Nonempty := ⟨1,mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _,hr.ne'⟩,by omega⟩⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image S tau hS
  have hd1 := (mem_filter.mp hd).1
  have hp : 1 ≤ tau d := tau_ge_one (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd1).1 hr).ne'
  refine ⟨d,hd1,(mem_filter.mp hd).2,small_control 10 P r _ (by omega) hr ?_ (by linarith) ?_⟩
  · calc
      _ ≤ (P*P^4)^2 := Nat.pow_le_pow_left (hs.trans (Nat.mul_le_mul_right _ hP)) _
      _ = _ := by ring
  · intro e he heP
    exact (hmax _ (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨he,hr.ne'⟩,heP⟩)).trans (by linarith)

lemma majorant {r P : ℕ} (hP : 2 ≤ P) (hr : 0 < r) (hs : r ≤ 2*P^4) (j : ℕ) :
    tau r^j ≤ 2^(10*j) * ∑ d ∈ r.divisors.filter (· ≤ P), tau d^(10*j) := by
  obtain ⟨d,hd,he,h⟩ := small_witness hP hr hs
  have hh := pow_le_pow_left₀ (tau_nonneg _) h j
  rw [← pow_mul, mul_pow] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun n => tau n^(10*j)) (fun i _ => pow_nonneg (tau_nonneg _) _)
    (mem_filter.mpr ⟨hd,he⟩)) (by positivity))
end SunD
end

section
open Finset
namespace SunD

lemma sol_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) (N : ℕ) :
    (sol (a*b) N).card ≤ (sol a N).card * (sol b N).card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun z => (red a z, red b z)) ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨red_sol ha (dvd_mul_right _ _) hz,red_sol hb (dvd_mul_left _ _) hz⟩
  · intro z hz w hw he
    have h1 := (mem_sol.mp hz).1
    have h2 := (mem_sol.mp hw).1
    have hr : red a z = red a w := congrArg Prod.fst he
    have hs : red b z = red b w := congrArg Prod.snd he
    exact Prod.ext
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst hr,congrArg Prod.fst hs⟩).eq_of_lt_of_lt h1.1 h2.1)
      (((Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.snd hr,congrArg Prod.snd hs⟩).eq_of_lt_of_lt h1.2 h2.2)

lemma rho_nat {N : ℕ} (hN : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N) (d : ℕ) (hd : 0 < d)
    (hc : d.Coprime L) :
    ∃ u : ℕ, u^3 ∣ d ∧ (sol d N).card ≤ d.divisors.card^3*d*u := by
  induction d using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p e hp =>
    cases e with
    | zero =>
      refine ⟨1,by simp,?_⟩
      simp only [pow_zero]
      have he : (sol 1 N).card ≤ (range 1 ×ˢ range 1).card := card_le_card (filter_subset _ _)
      simpa using he
    | succ e =>
      have hl := hc.of_dvd_left (dvd_pow_self p (by omega : e+1 ≠ 0))
      refine ⟨if e = 2 then p else 1, ?_, (prime_bound hp hl (hN p hp) e).trans ?_⟩
      · split
        · subst e; exact dvd_refl _
        · simp
      · rw [Nat.divisors_prime_pow hp,card_map,card_range]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
          (show 5 ≤ (e+1+1)^3 from le_trans (by decide : 5 ≤ 2^3)
            (Nat.pow_le_pow_left (by omega) _)))
  | coprime a b ha hb hab ia ib =>
    obtain ⟨ua,hua,hra⟩ := ia (by omega) (hc.of_dvd_left (dvd_mul_right _ _))
    obtain ⟨ub,hub,hrb⟩ := ib (by omega) (hc.of_dvd_left (dvd_mul_left _ _))
    refine ⟨ua*ub, by rw [mul_pow];exact Nat.mul_dvd_mul hua hub, ?_⟩
    rw [hab.card_divisors_mul]
    refine (sol_mul (by omega : 0 < a) (by omega : 0 < b) hab N).trans
      ((Nat.mul_le_mul hra hrb).trans (le_of_eq ?_))
    ring

lemma rho_bound {N : ℕ} (hN : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N) (d : ℕ) (hd : 0 < d)
    (hc : d.Coprime L) :
    ∃ u : ℕ, u^3 ∣ d ∧ ((sol d N).card:ℝ) ≤ tau d^3*d*u := by
  obtain ⟨u,hu,hh⟩ := rho_nat hN d hd hc
  exact ⟨u,hu,by unfold tau;exact_mod_cast hh⟩

end SunD
end

section
open Finset
namespace SunD

lemma tau_pow (m e : ℕ) : tau (m^e) ≤ tau m^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,pow_succ]
    exact (tau_mul _ _).trans (mul_le_mul_of_nonneg_right ih (tau_nonneg _))

lemma mass_nn (k n : ℕ) : 0 ≤ mass k n :=
  div_nonneg (pow_nonneg (tau_nonneg _) _) (by positivity)

lemma weight_one (k e a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    mass k (a^(e+1)*b) * (a:ℝ)^e ≤ mass ((e+1)*k) a * mass k b := by
  have ht := (tau_mul (a^(e+1)) b).trans
    (mul_le_mul_of_nonneg_right (tau_pow _ _) (tau_nonneg _))
  unfold mass
  calc
    _ ≤ (tau a ^ (e+1)*tau b)^k / ((a^(e+1)*b:ℕ):ℝ) * (a:ℝ)^e :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (tau_nonneg _) ht _) (by positivity)) (by positivity)
    _ = _ := by
      push_cast
      rw [mul_pow, ← pow_mul, pow_succ (a:ℝ)]
      field_simp

def logM (X k : ℕ) := (1 + Real.log (X : ℝ)) ^ (2 ^ k : ℕ)

lemma logM_nn (X k : ℕ) : 0 ≤ logM X k :=
  (sum_nonneg (fun n _ => mass_nn _ n)).trans (moment k X)

lemma weight_sum (k e X : ℕ) (S : Finset ℕ) (hs : S ⊆ Icc 1 X)
    (u : ℕ → ℕ) (hu : ∀ n ∈ S, u n ^ (e+1) ∣ n) :
    ∑ n ∈ S, mass k n * (u n : ℝ)^e ≤ logM X ((e+1)*k) * logM X k := by
  let h : ℕ → ℕ × ℕ := fun n => (u n,n / (u n ^ (e+1)))
  have eq : ∀ n ∈ S, (h n).1^(e+1)*(h n).2 = n :=
    fun n hn => Nat.mul_div_cancel' (hu n hn)
  have inj : Set.InjOn h ↑S := by
    intro x hx y hy he
    exact (eq x hx).symm.trans (by rw [he,eq y hy])
  have pair (n : ℕ) (hn : n ∈ S) : h n ∈ Icc 1 X ×ˢ Icc 1 X := by
    have hx := mem_Icc.mp (hs hn)
    have h1 : (h n).1 ∣ n := (dvd_pow_self _ (by omega : e+1 ≠ 0)).trans (hu n hn)
    have h2 : (h n).2 ∣ n := Nat.div_dvd_of_dvd (hu n hn)
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h1 hx.1,(Nat.le_of_dvd hx.1 h1).trans hx.2⟩,
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos h2 hx.1,(Nat.le_of_dvd hx.1 h2).trans hx.2⟩⟩
  have sub : S.image h ⊆ Icc 1 X ×ˢ Icc 1 X := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact pair n hn
  calc
    _ ≤ ∑ z ∈ Icc 1 X ×ˢ Icc 1 X, mass ((e+1)*k) z.1 * mass k z.2 := by
      refine sum_le_sum_of_injOn h inj sub ?_ (fun _ _ _ => mul_nonneg (mass_nn _ _) (mass_nn _ _))
      intro n hn
      obtain ⟨h1,h2⟩ := mem_product.mp (pair n hn)
      have hh := weight_one k e (h n).1 (h n).2 (mem_Icc.mp h1).1 (mem_Icc.mp h2).1
      rw [eq n hn] at hh
      exact hh
    _ = (∑ z ∈ Icc 1 X, mass ((e+1)*k) z) * ∑ z ∈ Icc 1 X, mass k z := by
      rw [sum_product, sum_mul]
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul (moment _ _) (moment _ _) (sum_nonneg fun i _ => mass_nn _ _) (logM_nn _ _)
end SunD
end

section
open Finset
namespace SunD

def density (N d : ℕ) := ((sol d N).card : ℝ) / (d:ℝ)^2

def budget (X k : ℕ) :=
  logM X (3*(k+3))*logM X (k+3) + logM X (2*(k+3))*logM X (k+3)

lemma density_bound {N : ℕ} (hN : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N)
    {d : ℕ} (hd : 0 < d) (hc : d.Coprime L) (k : ℕ) :
    ∃ u : ℕ, u^3 ∣ d ∧ tau d^k * density N d ≤ mass (k+3) d * u := by
  obtain ⟨u,hu,hb⟩ := rho_bound hN d hd hc
  refine ⟨u,hu,?_⟩
  unfold density mass
  calc
    _ ≤ tau d^k * (tau d^3*d*u/(d:ℝ)^2) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hb (sq_nonneg _)) (pow_nonneg (tau_nonneg _) _)
    _ = _ := by rw [pow_add];field_simp

lemma density_saving {N X : ℕ} (hN : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 X) (hc : ∀ d ∈ S, d.Coprime L) (k : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (hv : ∀ d ∈ S, ∃ v : ℕ, v^2 ∣ d ∧ T^2 ≤ v) :
    T * ∑ d ∈ S, tau d^k * density N d ≤ budget X k := by
  classical
  choose! u hu hb using (fun d hd => density_bound hN (mem_Icc.mp (hs hd)).1 (hc d hd) k)
  choose! v hvd hvT using hv
  rw [mul_sum]
  calc
    _ ≤ ∑ d ∈ S, (mass (k+3) d * (u d : ℝ)^2 + mass (k+3) d * (v d : ℝ)^1) := by
      refine sum_le_sum fun d hd => ?_
      have h : T*(u d:ℝ) ≤ (u d:ℝ)^2 + (v d:ℝ) := by
        nlinarith [hvT d hd,sq_nonneg (T - (u d:ℝ))]
      rw [← mul_add,pow_one]
      exact (mul_le_mul_of_nonneg_left (hb d hd) hT).trans
        ((le_of_eq (by ring : T * (mass (k+3) d * (u d:ℝ)) =
          mass (k+3) d * (T*(u d:ℝ)))).trans
          (mul_le_mul_of_nonneg_left h (mass_nn _ _)))
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (weight_sum _ 2 X S hs u hu) (weight_sum _ 1 X S hs v hvd)

lemma density_sum {N X : ℕ} (hN : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N)
    (S : Finset ℕ) (hs : S ⊆ Icc 1 X) (hc : ∀ d ∈ S, d.Coprime L) (k : ℕ) :
    ∑ d ∈ S, tau d^k * density N d ≤ budget X k := by
  simpa only [one_mul] using density_saving hN S hs hc k 1 zero_le_one
    (fun d _ => ⟨1,by simp,by simp⟩)

end SunD
end

section
open Finset
namespace SunD

def kp (d : ℕ) := ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)

lemma kp_dvd {d : ℕ} (hd : d ≠ 0) : kp d ^ 2 ∣ d := by
  have he : (∏ p ∈ d.primeFactors, p^d.factorization p) = d := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd
  unfold kp
  rw [← prod_pow]
  refine dvd_trans ?_ he.dvd
  apply prod_dvd_prod_of_dvd
  intro p _
  rw [← pow_mul]
  exact pow_dvd_pow _ (by omega)

lemma split_square {r g v : ℕ} (hg : Squarefree g) (hd : v^2 ∣ r*g) :
    ∃ u w : ℕ, v = u*w ∧ u ∣ g.gcd r ∧ w^2 ∣ r := by
  let u := v.gcd g
  let w := v/u
  let a := g/u
  have hu : 0 < u := Nat.gcd_pos_of_pos_right v (Nat.pos_of_ne_zero hg.ne_zero)
  have hv : u*w = v := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he : u*a = g := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hp : u.Coprime a := Nat.coprime_of_squarefree_mul (he.symm ▸ hg)
  have hw : w.Coprime a := Nat.coprime_div_gcd_div_gcd hu
  have ht : u*w^2 ∣ r := by
    apply (hp.mul_left (hw.pow_left 2)).dvd_of_dvd_mul_right
    apply Nat.dvd_of_mul_dvd_mul_left hu
    rw [show u*(u*w^2) = (u*w)^2 by ring, hv, show u*(r*a) = r*(u*a) by ring,he]
    exact hd
  exact ⟨u,w,hv.symm,Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
    ((dvd_mul_right u _).trans ht),(dvd_mul_left _ _).trans ht⟩

lemma square_extract {m P T : ℕ} (_hm : 0 < m) (hT : 1 ≤ T)
    (hP : T^4 ≤ P) (hs : ∃ v : ℕ, v^2 ∣ m ∧ T ≤ v) :
    (∃ v : ℕ, v^2 ∣ m ∧ T ≤ v ∧ v^2 ≤ P) ∨
      ∃ p : ℕ, p.Prime ∧ p^2 ∣ m ∧ P < p^2 := by
  obtain ⟨v,hv,hvt⟩ := hs
  by_cases big : ∃ p : ℕ, p.Prime ∧ p ∣ v ∧ T ≤ p
  · obtain ⟨p,hp,hpd,hpt⟩ := big
    have hd := (pow_dvd_pow_of_dvd hpd 2).trans hv
    by_cases h : p^2 ≤ P
    · exact .inl ⟨p,hd,hpt,h⟩
    exact .inr ⟨p,hp,hd,lt_of_not_ge h⟩
  left
  let S := v.divisors.filter (T ≤ ·)
  have hne : S.Nonempty := ⟨v,mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_refl _,by omega⟩,hvt⟩⟩
  obtain ⟨d,hd,hmin⟩ := exists_min_image S id hne
  obtain ⟨hd,hdt⟩ := mem_filter.mp hd
  have hdv := (Nat.mem_divisors.mp hd).1
  refine ⟨d,(pow_dvd_pow_of_dvd hdv 2).trans hv,hdt,?_⟩
  by_cases h1 : d = 1
  · subst d;exact le_trans (by simpa using Nat.one_le_pow 4 T hT) hP
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h1
  have hpT : p < T := lt_of_not_ge (fun h => big ⟨p,hp,hpd.trans hdv,h⟩)
  have hdT : d/p < T := by
    by_contra! h
    have hh := hmin (d/p) (mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨(Nat.div_dvd_of_dvd hpd).trans hdv,by omega⟩,h⟩)
    exact (Nat.div_lt_self (by omega : 0 < d) hp.one_lt).not_ge hh
  have he : d ≤ T*T := by
    simpa only [Nat.mul_div_cancel' hpd] using Nat.mul_le_mul hpT.le hdT.le
  exact (Nat.pow_le_pow_left he 2).trans (by convert hP using 1;ring)

end SunD
end

section
open Finset
namespace SunD

abbrev Pt := ℕ × ℕ
def Inside (P : ℕ) (B : Finset Pt) : Prop :=
  ∀ z ∈ B, (0 < z.1 ∧ z.1 < P) ∧ (0 < z.2 ∧ z.2 < P)
def hits (B : Finset Pt) (N d : ℕ) := B.filter fun z => F z.1 z.2 % d = N % d

lemma to_sol {N d : ℕ} (hd : 0 < d) {z : Pt} (hz : F z.1 z.2 ≡ N [MOD d]) :
    red d z ∈ sol d N := by
  refine mem_sol.mpr ⟨⟨Nat.mod_lt _ hd,Nat.mod_lt _ hd⟩,?_⟩
  have h1 : z.1 % d ≡ z.1 [MOD d] := Nat.mod_mod _ _
  have h2 : z.2 % d ≡ z.2 [MOD d] := Nat.mod_mod _ _
  exact ((h1.pow 4).add ((h2.mul (h1.add (h2.mul_left 6))).pow 2)).trans hz

lemma residue_card {P d : ℕ} {S : Finset Pt} (hs : Inside P S) (x : Pt)
    (hx : ∀ z ∈ S, red d z = x) : S.card ≤ (P/d+1)^2 := by
  let A := range (P/d+1)
  rw [show (P/d+1)^2 = (A ×ˢ A).card by simp [A,sq]]
  refine card_le_card_of_injOn (fun z => (z.1/d,z.2/d)) ?_ ?_
  · intro z hz
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (hs z hz).1.2.le)),mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (hs z hz).2.2.le))⟩
  · intro z hz w hw h
    have heq := (hx z hz).trans (hx w hw).symm
    exact Prod.ext (mod_cancel (congrArg Prod.fst heq) (congrArg Prod.fst h))
      (mod_cancel (congrArg Prod.snd heq) (congrArg Prod.snd h))

lemma box_small {P d : ℕ} {B : Finset Pt} (hb : Inside P B) (N : ℕ) (hd : 0 < d)
    (hdp : d ≤ P) : ((hits B N d).card : ℝ) ≤ 4*P^2*density N d := by
  have h : (hits B N d).card ≤ (P/d+1)^2 * (sol d N).card := by
    refine card_le_mul_card_image_of_maps_to (f := red d)
      (fun z hz => to_sol hd (mem_filter.mp hz).2) _ ?_
    intro x _
    exact residue_card (fun z hz => hb z (mem_filter.mp (mem_filter.mp hz).1).1)
      x (fun z hz => (mem_filter.mp hz).2)
  have hu : (P/d+1)*d ≤ 2*P := by
    rw [add_mul,one_mul]; have := Nat.div_mul_le_self P d;omega
  have hh := Nat.mul_le_mul_right (sol d N).card (Nat.pow_le_pow_left hu 2)
  unfold density
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<(d:ℝ)^2)]
  norm_cast
  exact (Nat.mul_le_mul_right (d^2) h).trans (by convert hh using 1 <;> ring)

end SunD
end

section
open Finset
namespace SunD

def front (Y m : ℕ) := m.divisors.filter (· ≤ Y)
def cnt (Y m : ℕ) : ℝ := (front Y m).card

lemma short_major {m : ℕ} (hm : 0 < m) (Y j : ℕ) :
    cnt Y m ^ j ≤ ∑ d ∈ front (Y^j) m, tau d ^ j := by
  classical
  let A := Fintype.piFinset (fun _ : Fin j => front Y m)
  let f := fun v : Fin j → ℕ => (∏ i, v i).gcd m
  have hf : ∀ v ∈ A, f v ∈ front (Y^j) m := by
    intro v hv
    have h := Fintype.mem_piFinset.mp hv
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hm.ne'⟩,?_⟩
    have hp : 0 < ∏ i, v i := prod_pos fun i _ =>
      Nat.pos_of_mem_divisors (mem_filter.mp (h i)).1
    refine (Nat.gcd_le_left _ hp).trans ?_
    simpa using (prod_le_prod (s:=univ) (f:=v) (g:=fun _ => Y)
      (fun i _ => (mem_filter.mp (h i)).2))
  have he : cnt Y m ^ j = ∑ _ ∈ A, (1:ℝ) := by
    simp [cnt,A,Fintype.card_piFinset]
  rw [he,← sum_fiberwise_of_maps_to hf]
  refine sum_le_sum fun d hd => ?_
  have hsub : (A.filter fun v => f v = d) ⊆
      Fintype.piFinset (fun _ : Fin j => d.divisors) := by
    intro v hv
    obtain ⟨hv,heq⟩ := mem_filter.mp hv
    refine Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨?_,
      (Nat.pos_of_mem_divisors (mem_filter.mp hd).1).ne'⟩
    rw [← heq]
    exact Nat.dvd_gcd (dvd_prod_of_mem _ (mem_univ i))
      (Nat.mem_divisors.mp (mem_filter.mp (Fintype.mem_piFinset.mp hv i)).1).1
  have hi := card_le_card hsub
  simp only [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin] at hi
  simp only [sum_const,nsmul_eq_mul,mul_one,tau]
  exact_mod_cast hi

end SunD
end

section
open Finset
namespace SunD

lemma mass_split {a b : ℕ} (k : ℕ) (ha : 0 < a) :
    mass k (a*b) * a ≤ tau a ^ k * mass k b := by
  unfold mass
  calc
    _ ≤ (tau a*tau b)^k / ((a*b:ℕ):ℝ) * a :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (tau_nonneg _) (tau_mul _ _) _) (by positivity)) (by positivity)
    _ = _ := by
      push_cast
      rw [mul_pow]
      field_simp

lemma gcd_sum {h X : ℕ} (k : ℕ) (hh : 0 < h) (S : Finset ℕ) (hs : S ⊆ Icc 1 X) :
    ∑ g ∈ S, mass k g * (g.gcd h : ℝ) ≤ tau h ^ (k+1) * logM X k := by
  let f : ℕ → ℕ × ℕ := fun g => (g.gcd h,g/(g.gcd h))
  have prod (g : ℕ) : (f g).1*(f g).2 = g := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have inj : Set.InjOn f ↑S := by
    intro a _ b _ he
    exact (prod a).symm.trans (by rw [he,prod])
  have sub : S.image f ⊆ h.divisors ×ˢ Icc 1 X := by
    intro z hz
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
    have he := mem_Icc.mp (hs hg)
    have hd : (f g).2 ∣ g := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hh.ne'⟩,
      mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hd he.1,(Nat.le_of_dvd he.1 hd).trans he.2⟩⟩
  calc
    _ ≤ ∑ z ∈ h.divisors ×ˢ Icc 1 X, tau h ^ k * mass k z.2 := by
      refine sum_le_sum_of_injOn f inj sub ?_
        (fun _ _ _ => mul_nonneg (pow_nonneg (tau_nonneg _) _) (mass_nn _ _))
      intro g hg
      have h1 : 0 < (f g).1 := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp (hs hg)).1
      have h2 := mass_split (b:=(f g).2) k h1
      rw [prod] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (tau_nonneg _) (tau_mono hh.ne' (Nat.gcd_dvd_right _ _)) _) (mass_nn _ _))
    _ = tau h ^ (k+1) * ∑ g ∈ Icc 1 X, mass k g := by
      simp only [sum_product]
      rw [sum_const,nsmul_eq_mul, ← mul_sum, pow_succ', mul_assoc]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (moment _ _) (pow_nonneg (tau_nonneg _) _)

end SunD
end

section
open Finset
namespace SunD

def height (x : ℕ × ℕ) := Nat.gcd x.1 x.2

lemma gcd_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (h : ℕ) :
    a.gcd h * b.gcd h ≤ (a*b).gcd h := by
  have h1 := (hab.of_dvd_left (Nat.gcd_dvd_left a h)).of_dvd_right (Nat.gcd_dvd_left b h)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left h (Nat.mul_pos ha hb))
    (Nat.dvd_gcd (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
      (h1.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))

lemma lift_layer {p u r N : ℕ} (hp : p.Prime) (hc : p.Coprime L) (hu : 0 < u)
    (hpu : p.Coprime u) (hr : 0 < r) {x z : ℕ × ℕ} (hz : z ∈ fib (r*u) r N x) :
    (fib (r*u*p) (r*u) N z).card ≤ 4*p*(p.gcd (height x)) := by
  have hg := Nat.gcd_pos_of_pos_left (height x) hp.pos
  by_cases h : p ∣ r*u
  · have hpr := hpu.dvd_of_dvd_mul_right h
    by_cases hs : p ∣ z.1 ∧ p ∣ z.2
    · have he := (mem_fib.mp hz).2
      have ht : p ∣ height x := Nat.dvd_gcd
        ((Nat.ModEq.dvd_iff (show z.1 ≡ x.1 [MOD r] from congrArg Prod.fst he) hpr).mp hs.1)
        ((Nat.ModEq.dvd_iff (show z.2 ≡ x.2 [MOD r] from congrArg Prod.snd he) hpr).mp hs.2)
      rw [Nat.gcd_eq_left ht]
      exact (fib_bound (Nat.mul_pos hr hu) z).trans (by nlinarith)
    · exact (lift_smooth hp hc (Nat.mul_pos hr hu) h z hs).trans
        ((show p ≤ 4*p by omega).trans (Nat.le_mul_of_pos_right _ hg))
  · exact (lift_crt hp h z).trans (Nat.le_mul_of_pos_right _ hg)

lemma lift_many {r N : ℕ} (hr : 0 < r) (x : ℕ × ℕ) (g : ℕ)
    (hf : Squarefree g) (hc : g.Coprime L) :
    (fib (r*g) r N x).card ≤ g.divisors.card^2*g*(g.gcd (height x)) := by
  induction g using Nat.strong_induction_on with
  | ind g ih =>
    by_cases h1 : g = 1
    · subst g
      simpa using (fib_bound (g:=1) (N:=N) hr x)
    have hg := Nat.pos_of_ne_zero hf.ne_zero
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨u,rfl⟩ := hd
    have hu := Nat.pos_of_mul_pos_left hg
    have hpu := Nat.coprime_of_squarefree_mul hf
    have hi := ih u (by nlinarith [hp.one_lt]) hf.of_mul_right
      (hc.of_dvd_left (dvd_mul_left _ _))
    have hcp := hc.of_dvd_left (dvd_mul_right p u)
    rw [mul_comm p u,← mul_assoc r u p]
    have key : (fib (r*u*p) r N x).card ≤ 4*p*(p.gcd (height x)) * (fib (r*u) r N x).card := by
      refine card_le_mul_card_image_of_maps_to (f := red (r*u)) ?_ _ ?_
      · intro w hw
        obtain ⟨hw,hwx⟩ := mem_fib.mp hw
        exact mem_fib.mpr ⟨red_sol (Nat.mul_pos hr hu) (dvd_mul_right _ _) hw,
          (red_red (dvd_mul_right _ _) w).trans hwx⟩
      · intro z hz
        refine le_trans (card_le_card ?_) (lift_layer hp hcp hu hpu hr hz)
        intro w hw
        obtain ⟨hw,hwz⟩ := mem_filter.mp hw
        exact mem_fib.mpr ⟨(mem_fib.mp hw).1,hwz.trans (red_id (mem_fib.mp hz).1).symm⟩
    rw [hpu.symm.card_divisors_mul, show p.divisors.card = 2 by
      simpa using congrArg Finset.card (Nat.divisors_prime_pow hp 1)]
    refine key.trans ((Nat.mul_le_mul_left _ hi).trans ?_)
    refine le_trans ?_ (Nat.mul_le_mul_left _ (gcd_pair hu hp.pos hpu.symm (height x)))
    exact le_of_eq (by ring)

end SunD
end

section
open Finset
namespace SunD

structure Sample (P N : ℕ) (B : Finset Pt) (m : Pt → ℕ) : Prop where
  big : 2 ≤ P
  free : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N
  box : Inside P B
  pos : ∀ z ∈ B, 0 < m z
  size : ∀ z ∈ B, m z ≤ 2*P^4
  cop : ∀ z ∈ B, (m z).Coprime L
  corr : ∀ z ∈ B, ∀ d : ℕ, d.Coprime L → (d ∣ m z ↔ F z.1 z.2 ≡ N [MOD d])

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

lemma Sample.mem (s : Sample P N B m) {z : Pt} (hz : z ∈ B) {d : ℕ} (hd : d ∣ m z) :
    d.Coprime L ∧ z ∈ hits B N d := by
  have hc := (s.cop z hz).of_dvd_left hd
  exact ⟨hc,mem_filter.mpr ⟨hz,(s.corr z hz d hc).mp hd⟩⟩

lemma budget_nn (X k : ℕ) : 0 ≤ budget X k :=
  sum_nn_real (mul_nonneg (logM_nn _ _) (logM_nn _ _)) (mul_nonneg (logM_nn _ _) (logM_nn _ _))

lemma cnt_nn (Y m : ℕ) : 0 ≤ cnt Y m := by unfold cnt; positivity

lemma front_mem {X n d : ℕ} (hd : d ∈ front X n) : d ∈ Icc 1 X ∧ d ∣ n := by
  obtain ⟨h,hx⟩ := mem_filter.mp hd
  exact ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,hx⟩,(Nat.mem_divisors.mp h).1⟩

end SunD
end

section
open Finset
namespace SunD

lemma sum_cover {α β : Type} (B : Finset α) (T : Finset β) (U : α → Finset β)
    (H : β → Finset α) (f : β → ℝ) (hf : ∀ d, 0 ≤ f d)
    (h : ∀ z ∈ B, ∀ d ∈ U z, d ∈ T ∧ z ∈ H d) :
    ∑ z ∈ B, ∑ d ∈ U z, f d ≤ ∑ d ∈ T, f d * ((H d).card : ℝ) := by
  classical
  calc
    _ ≤ ∑ z ∈ B, ∑ d ∈ T, if z ∈ H d then f d else 0 := by
      refine sum_le_sum fun z hz => ?_
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_filter.mpr (h z hz d hd))
        (fun d _ _ => hf d)
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun d _ => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun z hz =>
        (mem_filter.mp hz).2)) (hf d)

def ht (z : Pt) := z.1.gcd z.2

lemma ht_pos {P : ℕ} {B : Finset Pt} (hb : Inside P B) {z : Pt} (hz : z ∈ B) :
    0 < ht z := Nat.gcd_pos_of_pos_left _ (hb z hz).1.1

lemma ht_le {P : ℕ} {B : Finset Pt} (hb : Inside P B) {z : Pt} (hz : z ∈ B) :
    ht z ≤ P := (Nat.gcd_le_left _ (hb z hz).1.1).trans (hb z hz).1.2.le

def both (B : Finset Pt) (d : ℕ) := B.filter (fun z => d ∣ ht z)

lemma both_card {P : ℕ} {B : Finset Pt} (hb : Inside P B) {d : ℕ} (hd : 0 < d) :
    ((both B d).card : ℝ) * d ≤ (P:ℝ)^2 / d := by
  have hc : (both B d).card ≤ (P/d)^2 := by
    let A := Icc 1 (P/d)
    rw [show (P/d)^2 = (A ×ˢ A).card by simp [A,sq]]
    have H (z : Pt) (hz : z ∈ both B d) :
        d * (z.1 / d) = z.1 ∧ d * (z.2 / d) = z.2 := by
      have hh : d ∣ ht z := (mem_filter.mp hz).2
      exact ⟨Nat.mul_div_cancel' (hh.trans (Nat.gcd_dvd_left _ _)),
        Nat.mul_div_cancel' (hh.trans (Nat.gcd_dvd_right _ _))⟩
    refine card_le_card_of_injOn (fun z => (z.1/d,z.2/d)) ?_ ?_
    · intro z hz
      obtain ⟨ha,ht⟩ := hb z (mem_filter.mp hz).1
      have hl {a : ℕ} (ha : 0 < a ∧ a < P) (he : d*(a/d)=a) : a/d ∈ A :=
        mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he;omega),
          Nat.div_le_div_right ha.2.le⟩
      exact mem_product.mpr ⟨hl ha (H z hz).1,hl ht (H z hz).2⟩
    · intro z hz w hw h
      exact Prod.ext ((H z hz).1.symm.trans ((congrArg (d * ·) (congrArg Prod.fst h)).trans
        (H w hw).1)) ((H z hz).2.symm.trans ((congrArg (d * ·) (congrArg Prod.snd h)).trans
        (H w hw).2))
  rw [le_div_iff₀ (by positivity : (0:ℝ)<d),mul_assoc,← sq]
  norm_cast
  exact (Nat.mul_le_mul_right _ hc).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left (Nat.div_mul_le_self _ _) _)

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

lemma front_m (s : Sample P N B m) (j X : ℕ) (hx : X ≤ P) :
    ∑ z ∈ B, ∑ d ∈ front X (m z), tau d^j ≤ (P:ℝ)^2 * (4 * budget X j) := by
  let T := (Icc 1 X).filter (fun d => d.Coprime L)
  have he : T ⊆ Icc 1 X := filter_subset _ _
  refine (sum_cover B T _ (hits B N) _ (fun i => pow_nonneg (tau_nonneg i) j)
    (fun z hz d hd => ⟨mem_filter.mpr ⟨(front_mem hd).1,(s.mem hz (front_mem hd).2).1⟩,
      (s.mem hz (front_mem hd).2).2⟩)).trans ?_
  rw [← mul_assoc,mul_comm ((P:ℝ)^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (density_sum s.free T he
    (fun d hd => (mem_filter.mp hd).2) j) (by positivity : (0:ℝ) ≤ 4*P^2))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (he hd)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (box_small s.box N hd1 (hd2.trans hx))
    (pow_nonneg (tau_nonneg _) _)

lemma front_h (hb : Inside P B) (j X : ℕ) :
    ∑ z ∈ B, ∑ d ∈ front X (ht z), tau d^j * (d:ℝ) ≤ (P:ℝ)^2 * logM X j := by
  refine (sum_cover B (Icc 1 X) _ (both B) _
    (fun i => mul_nonneg (pow_nonneg (tau_nonneg i) j) (Nat.cast_nonneg _))
    (fun z hz d hd => ⟨(front_mem hd).1,mem_filter.mpr ⟨hz,(front_mem hd).2⟩⟩)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (moment j X) (sq_nonneg (P:ℝ)))
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  rw [mul_assoc,mul_comm (d:ℝ)]
  refine (mul_le_mul_of_nonneg_left (both_card hb (mem_Icc.mp hd).1)
    (pow_nonneg (tau_nonneg d) j)).trans ?_
  unfold mass
  exact le_of_eq (by ring)

lemma front_h' (hb : Inside P B) (j X : ℕ) :
    ∑ z ∈ B, ∑ d ∈ front X (ht z), tau d^j ≤ (P:ℝ)^2 * logM X j := by
  refine le_trans ?_ (front_h hb j X)
  exact sum_le_sum fun z _ => sum_le_sum fun d hd => le_mul_of_one_le_right
    (pow_nonneg (tau_nonneg _) _) (by exact_mod_cast (mem_Icc.mp (front_mem hd).1).1)

lemma avg_h (hb : Inside P B) :
    ∑ z ∈ B, (ht z : ℝ) ≤ (P:ℝ)^2 * logM P 0 := by
  refine le_trans ?_ (front_h hb 0 P)
  refine sum_le_sum fun z hz => ?_
  have hd : ht z ∈ front P (ht z) := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_refl _,(ht_pos hb hz).ne'⟩,ht_le hb hz⟩
  simpa only [pow_zero,one_mul] using single_le_sum (f:=fun d : ℕ => (d:ℝ))
    (fun d _ => Nat.cast_nonneg _) hd

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

def fullR (P j : ℕ) := (2:ℝ)^(10*j) * (4 * budget P (10*j))

lemma fullR_nn (P j : ℕ) : 0 ≤ fullR P j :=
  mul_nonneg (by positivity) (mul_nonneg (by norm_num) (budget_nn _ _))

lemma full_m (s : Sample P N B m) (j : ℕ) :
    ∑ z ∈ B, tau (m z)^j ≤ (P:ℝ)^2 * fullR P j := by
  calc
    _ ≤ ∑ z ∈ B, (2:ℝ)^(10*j) * ∑ d ∈ front P (m z), tau d^(10*j) :=
      sum_le_sum fun z hz => majorant s.big (s.pos z hz) (s.size z hz) j
    _ ≤ _ := by
      rw [← mul_sum,fullR,mul_left_comm ((P:ℝ)^2)]
      exact mul_le_mul_of_nonneg_left (front_m s (10*j) P le_rfl) (by positivity)

lemma short_m (s : Sample P N B m) (j Y : ℕ) (hy : Y^j ≤ P) :
    ∑ z ∈ B, cnt Y (m z)^j ≤ (P:ℝ)^2 * (4 * budget (Y^j) j) :=
  (sum_le_sum fun z hz => short_major (s.pos z hz) Y j).trans (front_m s j _ hy)

lemma short_h (hb : Inside P B) (j Y : ℕ) :
    ∑ z ∈ B, cnt Y (ht z)^j ≤ (P:ℝ)^2 * logM (Y^j) j :=
  (sum_le_sum fun _ hz => short_major (ht_pos hb hz) Y j).trans (front_h' hb j _)

lemma cnt_eq {Y d : ℕ} (hd : d ≤ Y) : cnt Y d = tau d := by
  have he : front Y d = d.divisors := filter_true_of_mem fun _ h =>
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2)
      (Nat.mem_divisors.mp h).1).trans hd
  rw [cnt,he,tau]

lemma full_h (hb : Inside P B) (j : ℕ) :
    ∑ z ∈ B, tau (ht z)^j ≤ (P:ℝ)^2 * logM (P^j) j := by
  refine le_trans (le_of_eq ?_) (short_h hb j P)
  exact sum_congr rfl fun z hz => by rw [cnt_eq (ht_le hb hz)]

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

def Inner (P : ℕ) (B : Finset Pt) : Prop :=
  ∀ z ∈ B, z.1 ∈ Icc (P/10) (P/5) ∧ z.2 ∈ Icc (P/10) (P/5)

lemma inner_box (hP : 10 ≤ P) (hi : Inner P B) : Inside P B := by
  intro z hz
  obtain ⟨ha,ht⟩ := hi z hz
  rw [mem_Icc] at ha ht
  omega

lemma below (hP : 10 ≤ P) (hl : P^4 ≤ N) (hi : Inner P B) {z : Pt} (hz : z ∈ B) :
    F z.1 z.2 < N := by
  obtain ⟨ha,ht⟩ := hi z hz
  rw [mem_Icc] at ha ht
  have ha' : 5*z.1 ≤ P := by omega
  have ht' : 5*z.2 ≤ P := by omega
  have hab : 5*(z.1+6*z.2) ≤ 7*P := by omega
  have h1 := Nat.pow_le_pow_left ha' 4
  have h2 := Nat.pow_le_pow_left (Nat.mul_le_mul ht' hab) 2
  have hp : 0 < P^4 := by positivity
  unfold F
  nlinarith

lemma sample_exists (hP : 10 ≤ P) (hl : P^4 ≤ N) (hu : N ≤ 2*P^4)
    (hf : ∀ p : ℕ, p.Prime → ¬ p^4 ∣ N) (hi : Inner P B) :
    ∃ m, Sample P N B m := by
  have hp (z : Pt) (hz : z ∈ B) : 0 < N-F z.1 z.2 := Nat.sub_pos_of_lt (below hP hl hi hz)
  choose! m hm hc he using (fun z hz => good_exists (hp z hz) L)
  refine ⟨m,by omega,hf,inner_box hP hi,(fun z hz => Nat.pos_of_dvd_of_pos (hm z hz) (hp z hz)),
    (fun z hz => (Nat.le_of_dvd (hp z hz) (hm z hz)).trans ((Nat.sub_le _ _).trans hu)),hc,?_⟩
  intro z hz d hd
  rw [Nat.modEq_iff_dvd' (below hP hl hi hz).le]
  exact ⟨fun h => h.trans (hm z hz),fun h => he z hz d h hd⟩

lemma inside_card (h : Inside P B) : (B.card:ℝ) ≤ (P:ℝ)^2 := by
  have hsub : B ⊆ range P ×ˢ range P := fun z hz =>
    mem_product.mpr ⟨mem_range.mpr (h z hz).1.2,mem_range.mpr (h z hz).2.2⟩
  norm_cast
  simpa [sq] using card_le_card hsub

end SunD
end

section
open Finset
namespace SunD

lemma real_end {p z l c f M ε R : ℝ}
    (_hp : 0 ≤ p) (hz : 0 < z) (hl : 1 ≤ l) (hm : 0 ≤ M) (he : 0 < ε)
    (hc : c*l ≤ z) (hf : f ≤ R*l^ε) :
    M * (p^2*c/z + p^2*f/l) ≤ M*(1+R)*p^2/l^(1-ε) := by
  have hl' := zero_lt_one.trans_le hl
  have hu : c/z ≤ 1/l := (div_le_div_iff₀ hz hl').mpr (by simpa using hc)
  have he' := Real.one_le_rpow hl he.le
  calc
    _ = M * (p^2*(c/z) + p^2*(f/l)) := by ring
    _ ≤ M * (p^2*(l^ε/l) + p^2*(R*l^ε/l)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hu.trans (div_le_div_of_nonneg_right he' hl'.le)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf hl'.le) (sq_nonneg _))) hm
    _ = _ := by rw [Real.rpow_sub hl',Real.rpow_one,div_div_eq_mul_div];ring

lemma uniform_W {W : ℝ × ℝ → ℝ} (hw : ContDiff ℝ ⊤ W) (hn : ∀ u, 0 ≤ W u)
    (hs : ∀ u, W u ≠ 0 → (1:ℝ)/10 < u.1 ∧ u.1 < (1:ℝ)/5 ∧
      (1:ℝ)/10 < u.2 ∧ u.2 < (1:ℝ)/5) : ∃ M : ℝ, 0 < M ∧ ∀ u, W u ≤ M := by
  have h : (Set.Icc ((0,0):ℝ × ℝ) (1,1)).Nonempty :=
    ⟨(0,0),le_rfl,by exact Prod.mk_le_mk.mpr ⟨zero_le_one,zero_le_one⟩⟩
  obtain ⟨v,_,hv⟩ := isCompact_Icc.exists_isMaxOn h hw.continuous.continuousOn
  refine ⟨W v+1,by linarith [hn v],?_⟩
  intro u
  by_cases hu : W u = 0
  · linarith [hn v]
  obtain ⟨ha,hb,hc,hd⟩ := hs u hu
  have hm : u ∈ Set.Icc ((0,0):ℝ × ℝ) (1,1) :=
    ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,⟨by dsimp;linarith,by dsimp;linarith⟩⟩
  exact (hv hm).trans (le_add_of_nonneg_right zero_le_one)

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

def factors (d : ℕ) := d.divisors.filter Squarefree
def term (N : ℕ) (z : Pt) (d g : ℕ) : ℝ :=
  (1 / (g:ℝ)^2) * ((fib d (d/g) N z).card : ℝ)
def raw (D : Finset ℕ) (N : ℕ) (z : Pt) := ∑ d ∈ D, ∑ g ∈ factors d, term N z d g
def wt (h g : ℕ) := mass 2 g * (g.gcd h : ℝ)
lemma wt_nn (h g : ℕ) : 0 ≤ wt h g := mul_nonneg (mass_nn _ _) (Nat.cast_nonneg _)
lemma term_nn (N : ℕ) (z : Pt) (d g : ℕ) : 0 ≤ term N z d g := by unfold term; positivity

structure Moduli (P Z : ℕ) (D : Finset ℕ) : Prop where
  pos : ∀ d ∈ D, 0 < d
  size : ∀ d ∈ D, d ≤ 2*P^2
  cop : ∀ d ∈ D, d.Coprime L
  large : ∀ d ∈ D, Z^8 ≤ kp d

lemma term_le {r g : ℕ} (hr : 0 < r) (hg : Squarefree g) (hc : g.Coprime L) :
    term N z (r*g) g ≤ wt (ht z) g := by
  have hp := Nat.pos_of_ne_zero hg.ne_zero
  have he : ((fib (r*g) r N z).card:ℝ) ≤ tau g^2*g*(g.gcd (ht z) : ℝ) := by
    unfold tau ht
    exact_mod_cast lift_many (N:=N) hr z g hg hc
  rw [term,Nat.mul_div_cancel _ hp]
  refine (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1/(g:ℝ)^2)).trans ?_
  unfold wt mass
  exact le_of_eq (by field_simp)

lemma term_dvd (s : Sample P N B m) (hz : z ∈ B) {r g : ℕ} (_hr : 0 < r)
    (hc : r.Coprime L) (h : term N z (r*g) g ≠ 0) : r ∣ m z := by
  have hn : (fib (r*g) r N z).Nonempty := by
    by_contra! he
    apply h
    simp [term,Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (show g ≠ 0 from by
      intro hg; apply h; simp [term,hg])),he]
  obtain ⟨w,hw⟩ := hn
  obtain ⟨hw,he⟩ := mem_fib.mp hw
  have ha : z.1 ≡ w.1 [MOD r] := congrArg Prod.fst he.symm
  have ht : z.2 ≡ w.2 [MOD r] := congrArg Prod.snd he.symm
  exact (s.corr z hz r hc).mpr (((ha.pow 4).add ((ht.mul (ha.add (ht.mul_left 6))).pow 2)).trans
    ((mem_sol.mp hw).2.of_dvd (dvd_mul_right _ _)))

lemma raw_le (s : Sample P N B m) (hd : Moduli P Z D) (hz : z ∈ B)
    (f : ℕ → ℕ → ℝ) (hf : ∀ r g, 0 ≤ f r g)
    (h : ∀ r g : ℕ, r ∣ m z → r*g ∈ D → Squarefree g → wt (ht z) g ≤ f r g) :
    raw D N z ≤ ∑ r ∈ (m z).divisors, ∑ g ∈ Icc 1 (2*P^2), f r g := by
  classical
  let A := D.sigma factors
  let u := fun i : Σ _ : ℕ, ℕ => term N z i.1 i.2
  let S := A.filter (fun i => u i ≠ 0)
  let e := fun i : Σ _ : ℕ, ℕ => (i.1/i.2,i.2)
  have data (i : Σ _ : ℕ, ℕ) (hi : i ∈ S) :
      (e i).1 * i.2 = i.1 ∧ i.1 ∈ D ∧ Squarefree i.2 ∧ (e i).1 ∣ m z ∧ i.2 ≤ 2*P^2 := by
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_sigma.mp hi
    obtain ⟨ha,hb⟩ := mem_filter.mp h2
    have hg := (Nat.mem_divisors.mp ha).1
    have eq : (e i).1*i.2 = i.1 := Nat.div_mul_cancel hg
    have hr : (e i).1 ∣ i.1 := Nat.div_dvd_of_dvd hg
    refine ⟨eq,h1,hb,term_dvd s hz (Nat.pos_of_dvd_of_pos hr (hd.pos _ h1))
      ((hd.cop _ h1).of_dvd_left hr) (g:=i.2) (by rw [eq];exact hu),
      (Nat.le_of_dvd (hd.pos _ h1) hg).trans (hd.size _ h1)⟩
  have he : raw D N z = ∑ i ∈ S, u i := by
    unfold S
    rw [sum_filter_of_ne (by simp)]
    exact (sum_sigma D factors u).symm
  rw [he,← sum_product' (f:=f)]
  refine sum_le_sum_of_injOn e ?_ ?_ ?_ (fun i _ _ => hf _ _)
  · intro i hi j hj he
    have eq := ((data i hi).1.symm.trans ((congrArg (fun p : Pt => p.1*p.2) he).trans
      (data j hj).1))
    exact Sigma.ext eq (heq_of_eq (congrArg Prod.snd he))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨_,_,hg,hr,hg'⟩ := data i hi
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hr,(s.pos _ hz).ne'⟩,
      mem_Icc.mpr ⟨Nat.pos_of_ne_zero hg.ne_zero,hg'⟩⟩
  · intro i hi
    obtain ⟨eq,hi,hg,hr,_⟩ := data i hi
    have hm : (e i).1*i.2 ∈ D := eq.symm ▸ hi
    refine le_trans ?_ (h _ _ hr hm hg)
    exact (show u i = term N z ((e i).1*i.2) i.2 by rw [eq]).le.trans
      (term_le (Nat.pos_of_dvd_of_pos hr (s.pos _ hz)) hg
       ((hd.cop _ hm).of_dvd_left (dvd_mul_left _ _)))

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

def act (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) (d g : ℕ) :=
  ∑ z ∈ B, w z * term N z d g
def expct (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) (d : ℕ) :=
  density N d * ∑ z ∈ B, w z
def total (D : Finset ℕ) (B : Finset Pt) (N : ℕ) (w : Pt → ℝ) :=
  ∑ d ∈ D, ∑ g ∈ factors d, (act B N w d g + expct B N w d)

variable {w : Pt → ℝ}
lemma act_nn (hw : ∀ z, 0 ≤ w z) (B : Finset Pt) (N d g : ℕ) :
    0 ≤ act B N w d g := sum_nonneg fun z _ => mul_nonneg (hw z) (term_nn _ _ _ _)
lemma expct_nn (hw : ∀ z, 0 ≤ w z) (B : Finset Pt) (N d : ℕ) :
    0 ≤ expct B N w d := mul_nonneg (by unfold density; positivity)
      (sum_nonneg fun z _ => hw z)

lemma actual_le (hw : ∀ z, 0 ≤ w z) (B : Finset Pt) (N : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ z ∈ B, if F z.1 z.2 ≤ N ∧ d ∣ N-F z.1 z.2 then w z else 0) ≤ act B N w d 1 := by
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i h
    have hsol := to_sol hd ((Nat.modEq_iff_dvd' h.1).mpr h.2)
    have hne : (fib d d N z).Nonempty :=
      ⟨red d z,mem_fib.mpr ⟨hsol,red_red (dvd_refl _) z⟩⟩
    apply le_mul_of_one_le_right (hw _)
    simp only [term,Nat.div_one,Nat.cast_one,one_pow,div_one,one_mul]
    exact_mod_cast card_pos.mpr hne
  exact mul_nonneg (hw _) (term_nn _ _ _ _)

lemma abs_sub_small {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : |a-b| ≤ a+b :=
  (abs_sub _ _).trans (by rw [abs_of_nonneg ha,abs_of_nonneg hb])

lemma unlift_le (hd : Moduli P Z D) (hw : ∀ z, 0 ≤ w z) :
    ∑ d ∈ D, |(∑ z ∈ B, if F z.1 z.2 ≤ N ∧ d ∣ N-F z.1 z.2 then w z else 0)
      - expct B N w d| ≤ total D B N w := by
  refine sum_le_sum fun d h => ?_
  have h1 : 1 ∈ factors d := mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨one_dvd _,(hd.pos d h).ne'⟩,squarefree_one⟩
  refine le_trans ?_ (single_le_sum (f:=fun g => act B N w d g + expct B N w d)
    (fun g _ => sum_nn_real (act_nn hw _ _ _ _) (expct_nn hw _ _ _)) h1)
  exact (abs_sub_small (sum_nonneg fun z _ => by split <;> first | exact hw _ | exact le_rfl)
    (expct_nn hw _ _ _)).trans (add_le_add (actual_le hw B N (hd.pos _ h)) le_rfl)

lemma lift_le (hw : ∀ z, 0 ≤ w z) :
    ∑ d ∈ D, ∑ g ∈ factors d, |act B N w d g - expct B N w d| ≤ total D B N w :=
  sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    abs_sub_small (act_nn hw _ _ _ _) (expct_nn hw _ _ _)

end SunD
end

section
open Finset
namespace SunD

lemma lift_short {r p N : ℕ} (hp : p.Prime) (hc : p.Coprime L) (hr : 0 < r)
    (hpr : p ∣ r) (x : ℕ × ℕ) (hs : ¬ (p ∣ x.1 ∧ p ∣ x.2))
    {P : ℕ} {S : Finset Pt} (hsb : Inside P S) (hf : S ⊆ fib (r*p) r N x) :
    S.card ≤ P/r+1 := by
  have hn : ¬(p ∣ Fa (x.1 % r) (x.2 % r) ∧ p ∣ Ft (x.1 % r) (x.2 % r)) := by
    rintro ⟨ha,ht⟩
    apply hs
    have hu := smooth hp hc _ _ ha ht
    simpa only [Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hpr] using hu
  suffices S.card ≤ (range (P/r+1)).card by simpa using this
  rcases not_and_or.mp hn with ha|ht
  · refine card_le_card_of_injOn (fun z => z.2/r)
      (fun z hz => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hsb z hz).2.2.le))) ?_
    intro z hz w hw he
    change z.2/r = w.2/r at he
    replace hz := hf hz
    replace hw := hf hw
    have hu := linear_pair hr hpr hz hw
    dsimp at hu
    rw [he] at hu
    have ht := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr ha)
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) hu)
    have eq := (mem_fib.mp hz).2.trans (mem_fib.mp hw).2.symm
    exact Prod.ext (mod_cancel (congrArg Prod.fst eq)
      (ht.eq_of_lt_of_lt (div_pair hr hz).1 (div_pair hr hw).1))
      (mod_cancel (congrArg Prod.snd eq) he)
  · refine card_le_card_of_injOn (fun z => z.1/r)
      (fun z hz => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hsb z hz).1.2.le))) ?_
    intro z hz w hw he
    change z.1/r = w.1/r at he
    replace hz := hf hz
    replace hw := hf hw
    have hu := linear_pair hr hpr hz hw
    dsimp at hu
    rw [he] at hu
    have ha := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr ht)
      (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hu)
    have eq := (mem_fib.mp hz).2.trans (mem_fib.mp hw).2.symm
    exact Prod.ext (mod_cancel (congrArg Prod.fst eq) he)
      (mod_cancel (congrArg Prod.snd eq)
      (ha.eq_of_lt_of_lt (div_pair hr hz).2 (div_pair hr hw).2))


lemma box_prime {P p : ℕ} {B : Finset Pt} (hb : Inside P B) (N : ℕ) (hp : p.Prime)
    (hc : p.Coprime L) (hlt : P < p^2) (hle : p ≤ 2*P) :
    (hits B N (p^2)).card ≤ 16*P := by
  let H := hits B N (p^2)
  let C := fun z : Pt => red p z = (0,0)
  have hi : Inside P H := fun z hz => hb z (mem_filter.mp hz).1
  have hsol (z : Pt) (hz : z ∈ H) : z ∈ sol (p*p) N := by
    rw [← sq]
    exact mem_sol.mpr ⟨⟨(hi z hz).1.2.trans hlt,(hi z hz).2.2.trans hlt⟩,(mem_filter.mp hz).2⟩
  have h0 := residue_card (S:=H.filter C) (fun z hz => hi z (mem_filter.mp hz).1)
    (0,0) (fun z hz => show red p z = (0,0) from (mem_filter.mp hz).2)
  have h1 : (H.filter (fun z => ¬ C z)).card ≤ (P/p+1)*(sol p N).card := by
    refine card_le_mul_card_image_of_maps_to (f := red p) ?_ _ ?_
    · exact fun z hz => red_sol hp.pos (dvd_mul_right _ _) (hsol z (mem_filter.mp hz).1)
    intro x hx
    by_cases hn : p ∣ x.1 ∧ p ∣ x.2
    · have eq : x = (0,0) := (red_id hx).symm.trans (by
        simp [red,Nat.mod_eq_zero_of_dvd hn.1,Nat.mod_eq_zero_of_dvd hn.2])
      rw [filter_eq_empty_iff.mpr (by
        intro z hz he
        exact (mem_filter.mp hz).2 (he.trans eq)),card_empty]
      exact Nat.zero_le _
    refine lift_short (N:=N) hp hc hp.pos (dvd_refl _) x hn
      (fun z hz => hi z (mem_filter.mp (mem_filter.mp hz).1).1) ?_
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_fib.mpr ⟨hsol z (mem_filter.mp hz).1,he.trans (red_id hx).symm⟩
  have h2 := h1.trans (Nat.mul_le_mul_left _ (quartic_count hp N))
  have h3 : P/p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [sq] using hlt)
  have h4 := Nat.div_mul_le_self P p
  have h5 := Nat.mul_le_mul_left (P/p) h3.le
  have h6 := Nat.div_le_self P p
  change H.card ≤ _
  rw [← card_filter_add_card_filter_not C]
  have := hp.pos
  nlinarith

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

def largePs (P : ℕ) := (Ioc 0 (2*P)).filter (fun p => Nat.Prime p ∧ p.Coprime L ∧ P < p^2)
def reach (B : Finset Pt) (N : ℕ) (S : Finset ℕ) := S.biUnion (fun p => hits B N (p^2))

lemma large_count (P : ℕ) : (largePs P).card * Real.log P ≤ 4*Real.log 4*P := by
  have hu := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ ((2*P:ℕ):ℝ) by positivity)
  rw [Chebyshev.theta,Nat.floor_natCast] at hu
  calc
    _ = ∑ _p ∈ largePs P, Real.log P := by simp
    _ ≤ ∑ p ∈ largePs P, 2*Real.log p := by
      refine sum_le_sum fun p hp => ?_
      have h := (mem_filter.mp hp).2.2.2
      by_cases h0 : P = 0
      · subst P; simp [largePs] at hp
      have h1 := Real.log_le_log (by positivity : (0:ℝ)<P)
        (show (P:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast h.le)
      rwa [Real.log_pow,Nat.cast_ofNat] at h1
    _ ≤ _ := by
      rw [← mul_sum]
      have hv := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => Real.log p)
        (t:=(Ioc 0 (2*P)).filter Nat.Prime) (s:=largePs P) (by
          intro p hp;exact mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩)
        (fun p hp _ => Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le))
      push_cast at hu
      linarith [hv.trans hu]

lemma reach_le (hb : Inside P B) {S : Finset ℕ} (hs : S ⊆ largePs P) (N : ℕ) :
    (reach B N S).card ≤ S.card * (16*P) := by
  refine card_biUnion_le.trans ?_
  rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨h,hp,hc,hl⟩ := mem_filter.mp (hs hp)
  exact box_prime hb N hp hc hl (mem_Ioc.mp h).2

lemma reach_large (hb : Inside P B) (hl : 0 ≤ Real.log P) (N : ℕ) :
    ((reach B N (largePs P)).card:ℝ) * Real.log P ≤ (P:ℝ)^2*(64*Real.log 4) := by
  have h : ((reach B N (largePs P)).card:ℝ) ≤ ((largePs P).card:ℝ)*(16*P) := by
    exact_mod_cast reach_le hb (Subset.refl (largePs P)) N
  refine (mul_le_mul_of_nonneg_right h hl).trans ?_
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (large_count P) (by positivity : (0:ℝ) ≤ 16*P)).trans
    (le_of_eq (by ring))

def middlePs (P Z : ℕ) := (largePs P).filter (· ≤ P/(Z^2))

lemma reach_middle (hb : Inside P B) (N Z : ℕ) :
    (Z:ℝ)^2 * ((reach B N (middlePs P Z)).card:ℝ) ≤ (P:ℝ)^2*16 := by
  have h : (middlePs P Z).card ≤ P/(Z^2) := by
    have hh : middlePs P Z ⊆ Ioc 0 (P/(Z^2)) := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,hp'⟩
    simpa using card_le_card hh
  norm_cast
  have hr := reach_le hb (show middlePs P Z ⊆ largePs P from filter_subset _ _) N
  refine (Nat.mul_le_mul_left _ (hr.trans (Nat.mul_le_mul_right _ h))).trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_div_le P (Z^2))).trans (le_of_eq (by ring))

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

open scoped Classical in
def modset (P Z : ℕ) := (Icc 1 P).filter (fun d => d.Coprime L ∧
    ∃ v : ℕ, v^2 ∣ d ∧ Z^4 ≤ v)
def rare (B : Finset Pt) (P N Z : ℕ) := (modset P Z).biUnion (hits B N)

lemma modset_mem {d Z : ℕ} (hd : 0 < d) (hle : d ≤ P) (hc : d.Coprime L)
    (h : ∃ v : ℕ, v^2 ∣ d ∧ Z^4 ≤ v) : d ∈ modset P Z := by
  classical
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hle⟩,hc,h⟩

lemma rare_le (s : Sample P N B m) (Z : ℕ) :
    (Z:ℝ)^2 * ((rare B P N Z).card : ℝ) ≤ (P:ℝ)^2 * (4*budget P 0) := by
  classical
  have he : modset P Z ⊆ Icc 1 P := filter_subset _ _
  have h := density_saving s.free (modset P Z) he (fun d hd => (mem_filter.mp hd).2.1)
    0 ((Z:ℝ)^2) (by positivity) (by
      intro d hd
      obtain ⟨v,hv,hle⟩ := (mem_filter.mp hd).2.2
      exact ⟨v,hv,by rw [← pow_mul];exact_mod_cast hle⟩)
  simp only [pow_zero,one_mul] at h
  have hc : ((rare B P N Z).card : ℝ) ≤ ∑ d ∈ modset P Z, ((hits B N d).card : ℝ) := by
    unfold rare
    exact_mod_cast card_biUnion_le
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  rw [← mul_assoc,mul_comm ((P:ℝ)^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4*P^2))
  rw [mul_left_comm (4*(P:ℝ)^2)]
  conv_rhs => arg 2; rw [mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun d hd =>
    box_small s.box N (mem_Icc.mp (he hd)).1 (mem_Icc.mp (he hd)).2) (sq_nonneg _)

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}

def high (P n : ℕ) := n.primeFactors.filter (fun p => P < p^2)
def pool (P Y n : ℕ) := (high P n).biUnion fun p => (front Y n).image (p^2 * ·)

lemma high_le {n : ℕ} (hP : 2 ≤ P) (hn : 0 < n) (hs : n ≤ 2*P^4) :
    (high P n).card ≤ 10 := by
  have hp : 0 < P := by omega
  have hd : (∏ p ∈ high P n, p) ∣ n :=
    (prod_dvd_prod_of_subset (high P n) n.primeFactors (fun p => p) (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hu : P^(high P n).card ≤ n^2 := by
    rw [← prod_const]
    refine le_trans (b := ∏ p ∈ high P n, p^2)
      (prod_le_prod fun p h => (mem_filter.mp h).2.le) ?_
    rw [prod_pow]
    exact Nat.pow_le_pow_left (Nat.le_of_dvd hn hd) 2
  have he : n^2 ≤ P^10 := by
    refine (Nat.pow_le_pow_left (hs.trans (Nat.mul_le_mul_right _ hP)) 2).trans ?_
    exact le_of_eq (by ring)
  exact (pow_le_pow_iff_right₀ (by omega : 1 < P)).mp (hu.trans he)

lemma pool_card {n Y : ℕ} (hP : 2 ≤ P) (hn : 0 < n) (hs : n ≤ 2*P^4) :
    ((pool P Y n).card : ℝ) ≤ 10 * cnt Y n := by
  unfold cnt
  norm_cast
  refine card_biUnion_le.trans ?_
  refine le_trans (b:= ∑ _p ∈ high P n, (front Y n).card) (sum_le_sum fun _ _ => card_image_le) ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (high_le hP hn hs)

lemma close_bound {p r g Z : ℕ} (hp : 0 < p) (hz : 0 < Z)
    (hl : P/Z^2 < p) (hd : p^2 ∣ r) (hg : 0 < g) (hr : 0 < r) (hdp : r*g ≤ 2*P^2) :
    r / p^2 ≤ 2*Z^4 ∧ g ≤ 2*Z^4 := by
  have he : P < p*Z^2 := (Nat.div_lt_iff_lt_mul (by positivity)).mp hl
  have hr' := Nat.mul_div_cancel' hd
  have hs : r / p^2 * g ≤ 2*Z^4 := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<p^2)
    rw [← mul_assoc,hr']
    exact hdp.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left he.le 2)).trans
      (le_of_eq (by ring)))
  have hq : 0 < r/p^2 := Nat.div_pos (Nat.le_of_dvd hr hd) (by positivity)
  exact ⟨(Nat.le_mul_of_pos_right _ hg).trans hs,(Nat.le_mul_of_pos_left _ hq).trans hs⟩

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

def tall (B : Finset Pt) (Z : ℕ) := B.filter fun z => Z^2 ≤ ht z
def bad (B : Finset Pt) (P N Z : ℕ) :=
  tall B Z ∪ rare B P N Z ∪ reach B N (middlePs P Z)
def badR (P : ℕ) := logM P 0 + 4*budget P 0 + 16

lemma tall_le (hb : Inside P B) (Z : ℕ) :
    (Z:ℝ)^2 * ((tall B Z).card : ℝ) ≤ (P:ℝ)^2 * logM P 0 := by
  refine le_trans ?_ (avg_h hb)
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show tall B Z ⊆ B from filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
  exact sum_le_sum fun z hz => by exact_mod_cast (show Z^2 ≤ ht z from (mem_filter.mp hz).2)

lemma bad_le (s : Sample P N B m) (Z : ℕ) :
    (Z:ℝ)^2 * ((bad B P N Z).card : ℝ) ≤ (P:ℝ)^2 * badR P := by
  have h : (bad B P N Z).card ≤ (tall B Z).card + (rare B P N Z).card +
      (reach B N (middlePs P Z)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr h) (sq_nonneg (Z:ℝ))).trans ?_
  push_cast
  unfold badR
  rw [mul_add,mul_add,mul_add ((P:ℝ)^2),mul_add ((P:ℝ)^2)]
  exact add_le_add (add_le_add (tall_le s.box Z) (rare_le s Z)) (reach_middle s.box N Z)

def width (Z : ℕ) := 2*Z^4
def bulky (B : Finset Pt) (P N : ℕ) := reach B N (largePs P)

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

lemma ht_small (hz : z ∈ B) (he : z ∉ bad B P N Z) : ht z < Z^2 :=
  lt_of_not_ge fun h => he (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)))

lemma branch (s : Sample P N B m) (hd : Moduli P Z D) (hz : z ∈ B)
    (hZ : 1 ≤ Z) (hP : Z^16 ≤ P) (he : z ∉ bad B P N Z)
    {r g : ℕ} (hr : r ∣ m z) (hdg : r*g ∈ D) (hg : Squarefree g) :
    Z * g.gcd (ht z) ≤ g.gcd r ∨
    (z ∈ bulky B P N ∧ r ∈ pool P (width Z) (m z) ∧ g ≤ width Z) := by
  have hr0 := Nat.pos_of_dvd_of_pos hr (s.pos _ hz)
  have hg0 := Nat.pos_of_ne_zero hg.ne_zero
  obtain ⟨u,w,hv,hu,hw⟩ := split_square hg (kp_dvd (hd.pos _ hdg).ne')
  by_cases hl : Z^4 ≤ u
  · left
    have ha := Nat.gcd_le_right g (ht_pos s.box hz)
    have hb := ha.trans (ht_small hz he).le
    exact (Nat.mul_le_mul_left Z hb).trans ((show Z*Z^2 ≤ Z^4 from
      (le_of_eq (by ring : Z*Z^2 = Z^3)).trans (Nat.pow_le_pow_right hZ (by decide))).trans
      (hl.trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hg0) hu)))
  right
  have hwt : Z^4 ≤ w := by
    by_contra! hi
    have hh := hd.large _ hdg
    rw [hv,show Z^8 = Z^4*Z^4 by ring] at hh
    exact (Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge hl) hi).not_ge hh
  have hvp : (Z^4)^4 ≤ P := by rw [← pow_mul];exact hP
  rcases square_extract hr0 (Nat.one_le_pow _ _ hZ) hvp ⟨w,hw,hwt⟩ with h|h
  · obtain ⟨v,hv,hvl,hvp⟩ := h
    obtain ⟨hc,hh⟩ := s.mem hz (hv.trans hr)
    exact False.elim (he (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨v^2,modset_mem (Nat.pos_of_dvd_of_pos hv hr0) hvp hc ⟨v,dvd_refl _,hvl⟩,hh⟩))))
  obtain ⟨p,hp,hpr,hp2⟩ := h
  have hpm := hpr.trans hr
  obtain ⟨hc,hh⟩ := s.mem hz hpm
  have hpp : p ≤ 2*P := by
    have hle := (Nat.le_of_dvd hr0 hpr).trans
      ((Nat.le_mul_of_pos_right _ hg0).trans (hd.size _ hdg))
    nlinarith
  have hpS : p ∈ largePs P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hpp⟩,hp,
    hc.of_dvd_left (dvd_pow_self p (by decide : 2 ≠ 0)),hp2⟩
  have hnear : P/Z^2 < p := lt_of_not_ge fun h => he (mem_union_right _ (mem_biUnion.mpr
    ⟨p,mem_filter.mpr ⟨hpS,h⟩,hh⟩))
  obtain ⟨hs,hg'⟩ := close_bound hp.pos hZ hnear hpr hg0 hr0 (hd.size _ hdg)
  refine ⟨mem_biUnion.mpr ⟨p,hpS,hh⟩,mem_biUnion.mpr ⟨p,mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,(dvd_pow_self p (by decide : 2 ≠ 0)).trans hpm,
      (s.pos _ hz).ne'⟩,hp2⟩,mem_image.mpr ⟨r/p^2,mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hpr).trans hr,(s.pos _ hz).ne'⟩,hs⟩,
      Nat.mul_div_cancel' hpr⟩⟩,hg'⟩

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

lemma raw_coarse (s : Sample P N B m) (hd : Moduli P Z D) (hz : z ∈ B) :
    raw D N z ≤ tau (m z) * tau (ht z)^3 * logM (2*P^2) 2 := by
  refine (raw_le s hd hz (fun _ g => wt (ht z) g) (fun _ g => wt_nn _ _)
    (fun _ _ _ _ _ => le_rfl)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gcd_sum 2 (ht_pos s.box hz) _ (Subset.refl _))
    (tau_nonneg _)

lemma rect_main {n X : ℕ} (hn : 0 < n) (Z : ℕ) :
    ∑ r ∈ n.divisors, ∑ g ∈ Icc 1 X, wt r g / (Z:ℝ) ≤
      tau n^4 * logM X 2 / Z := by
  simp_rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ _r ∈ n.divisors, tau n^3 * logM X 2 := by
      refine sum_le_sum fun r hr => (gcd_sum 2 (Nat.pos_of_mem_divisors hr)
        _ (Subset.refl _)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (tau_nonneg _)
        (tau_mono hn.ne' (Nat.mem_divisors.mp hr).1) 3) (logM_nn _ _)
    _ = _ := by rw [sum_const,nsmul_eq_mul,← mul_assoc,show tau n^4 = tau n*tau n^3 by ring];rfl

def subwt (P Y n h r g : ℕ) : ℝ :=
  if r ∈ pool P Y n ∧ g ≤ Y then wt h g else 0

lemma subwt_nn (P Y n h r g : ℕ) : 0 ≤ subwt P Y n h r g := by
  unfold subwt;split
  · exact wt_nn _ _
  · exact le_rfl

lemma rect_pool {n h X Y : ℕ} (hP : 2 ≤ P) (hn : 0 < n) (hs : n ≤ 2*P^4)
    (hh : 0 < h) (hle : h ≤ Y) :
    ∑ r ∈ n.divisors, ∑ g ∈ Icc 1 X, subwt P Y n h r g ≤
      10 * cnt Y n * cnt Y h^3 * logM Y 2 := by
  have hb (r : ℕ) : ∑ g ∈ Icc 1 X, subwt P Y n h r g ≤
      if r ∈ pool P Y n then tau h^3 * logM Y 2 else 0 := by
    by_cases hr : r ∈ pool P Y n
    · simp only [subwt,hr,true_and,ite_true,← sum_filter]
      exact gcd_sum 2 hh _ (fun g hg => mem_Icc.mpr
        ⟨(mem_Icc.mp (mem_filter.mp hg).1).1,(mem_filter.mp hg).2⟩)
    simp [subwt,hr]
  refine (sum_le_sum fun r _ => hb r).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,cnt_eq hle,mul_assoc (10 * cnt Y n)]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card (show _ ⊆ pool P Y n from fun r hr =>
      (mem_filter.mp hr).2))).trans (pool_card hP hn hs))
    (mul_nonneg (pow_nonneg (tau_nonneg _) _) (logM_nn _ _))

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

def gated (S : Finset Pt) (z : Pt) (a : ℝ) := if z ∈ S then a else 0
lemma gate_nn {S : Finset Pt} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ gated S z a := by
  unfold gated;split <;> first | assumption | exact le_rfl

lemma gate_cut {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 < K)
    (S : Finset Pt) (z : Pt) (j : ℕ) :
    gated S z (a*b^3) ≤ gated S z K + (a^(2*(j+1)) + b^(6*(j+1))) / K^j := by
  have hn : 0 ≤ (a^(2*(j+1)) + b^(6*(j+1))) / K^j := by positivity
  unfold gated
  split
  · by_cases ht : a*b^3 ≤ K
    · exact ht.trans (le_add_of_nonneg_right hn)
    refine le_add_of_nonneg_of_le hk.le ((le_div_iff₀ (by positivity : 0<K^j)).mpr ?_)
    calc
      _ ≤ a*b^3 * (a*b^3)^j := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hk.le (le_of_not_ge ht) _) (by positivity)
      _ = a^(j+1) * b^(3*(j+1)) := by rw [← pow_succ',mul_pow,← pow_mul]
      _ ≤ _ := by
        rw [show 2*(j+1) = (j+1)*2 by ring,show 6*(j+1)=3*(j+1)*2 by ring,
          pow_mul a,pow_mul b (3*(j+1))]
        nlinarith [sq_nonneg (a^(j+1)-b^(3*(j+1)))]
  · simpa using hn

lemma gate_sum (B S : Finset Pt) (K : ℝ) (hk : 0 ≤ K) :
    ∑ z ∈ B, gated S z K ≤ (S.card:ℝ)*K := by
  simp only [gated,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card fun z hz => (mem_filter.mp hz).2)) hk

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

lemma raw_point (s : Sample P N B m) (hd : Moduli P Z D) (hz : z ∈ B)
    (hZ : 1 ≤ Z) (hP : Z^16 ≤ P) :
    raw D N z ≤
      gated (bad B P N Z) z (tau (m z)*tau (ht z)^3) * logM (2*P^2) 2 +
      tau (m z)^4 * logM (2*P^2) 2 / Z +
      gated (bulky B P N) z (cnt (width Z) (m z)*cnt (width Z) (ht z)^3) *
        (10*logM (width Z) 2) := by
  have h0 := mul_nonneg (pow_nonneg (tau_nonneg (m z)) 4) (logM_nn (2*P^2) 2)
  have h1 := div_nonneg h0 (Nat.cast_nonneg (α:=ℝ) Z)
  have h2 := mul_nonneg (gate_nn (S:=bulky B P N) (z:=z)
    (mul_nonneg (cnt_nn (width Z) (m z)) (pow_nonneg (cnt_nn (width Z) (ht z)) 3)))
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (logM_nn (width Z) 2))
  by_cases he : z ∈ bad B P N Z
  · refine (raw_coarse s hd hz).trans ?_
    rw [gated,ite_eq_left he]
    exact (le_add_of_nonneg_right h1).trans (le_add_of_nonneg_right h2)
  rw [gated,ite_eq_right he,zero_mul,zero_add]
  let Y := width Z
  let f := fun r g => wt r g / (Z:ℝ) +
    gated (bulky B P N) z (subwt P Y (m z) (ht z) r g)
  have hzf : (0:ℝ) < Z := by exact_mod_cast hZ
  have hnn : ∀ r g, 0 ≤ f r g := fun r g =>
    sum_nn_real (div_nonneg (wt_nn _ _) hzf.le) (gate_nn (subwt_nn _ _ _ _ _ _))
  refine (raw_le s hd hz f hnn ?_).trans ?_
  · intro r g hr hg hsf
    unfold f
    rcases branch s hd hz hZ hP he hr hg hsf with h|⟨hb,hr',hg'⟩
    · refine le_add_of_le_of_nonneg ((le_div_iff₀ hzf).mpr ?_) (gate_nn (subwt_nn _ _ _ _ _ _))
      rw [wt,wt,mul_assoc,mul_comm _ (Z:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (mass_nn _ _)
    exact le_add_of_nonneg_of_le (div_nonneg (wt_nn _ _) hzf.le)
      (by rw [gated,ite_eq_left hb,subwt,ite_eq_left ⟨hr',hg'⟩])
  · simp only [f,sum_add_distrib]
    refine add_le_add (rect_main (s.pos _ hz) Z) ?_
    by_cases hb : z ∈ bulky B P N
    · simp only [gated,hb,ite_true]
      have hle : ht z ≤ Y := (ht_small hz he).le.trans
        ((Nat.pow_le_pow_right hZ (by decide : 2 ≤ 4)).trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)))
      exact (rect_pool (X:=2*P^2) s.big (s.pos _ hz) (s.size _ hz) (ht_pos s.box hz)
        hle).trans (le_of_eq (by unfold Y;ring))
    simp [gated,hb]

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

lemma gate_total (B S : Finset Pt) (a b : Pt → ℝ) (ha : ∀ z, 0 ≤ a z) (hb : ∀ z, 0 ≤ b z)
    {K : ℝ} (hk : 0 < K) (j : ℕ) :
    ∑ z ∈ B, gated S z (a z*b z^3) ≤ (S.card:ℝ)*K +
      ((∑ z ∈ B, a z^(2*(j+1))) + ∑ z ∈ B, b z^(6*(j+1))) / K^j := by
  refine (sum_le_sum fun z _ => gate_cut (ha z) (hb z) hk S z j).trans ?_
  rw [sum_add_distrib,← sum_div,sum_add_distrib]
  exact add_le_add (gate_sum B S K hk.le) le_rfl

def roughR (P : ℕ) := (badR P + (fullR P 4 + logM (P^12) 12) + fullR P 4) * logM (2*P^2) 2
def fineR (Y j : ℕ) := 4 * budget (Y^(2*(j+1))) (2*(j+1)) +
  logM (Y^(6*(j+1))) (6*(j+1))

lemma gate_rough (s : Sample P N B m) (hZ : 1 ≤ Z) :
    ∑ z ∈ B, gated (bad B P N Z) z (tau (m z)*tau (ht z)^3) ≤
      (P:ℝ)^2 * (badR P + (fullR P 4 + logM (P^12) 12)) / Z := by
  have hz : (0:ℝ) < Z := by exact_mod_cast hZ
  refine (gate_total B (bad B P N Z) (fun z => tau (m z)) (fun z => tau (ht z))
    (fun _ => tau_nonneg _) (fun _ => tau_nonneg _) hz 1).trans ?_
  rw [pow_one,mul_add ((P:ℝ)^2)]
  conv_rhs => rw [add_div]
  refine add_le_add ((le_div_iff₀ hz).mpr ?_) (div_le_div_of_nonneg_right ?_ hz.le)
  · exact (le_of_eq (by ring : ((bad B P N Z).card:ℝ)*Z*Z =
      (Z:ℝ)^2 * ((bad B P N Z).card:ℝ))).trans (bad_le s Z)
  · rw [mul_add ((P:ℝ)^2)];exact add_le_add (full_m s 4) (full_h s.box 12)

lemma gate_fine (s : Sample P N B m) {K : ℝ} (hk : 0 < K) (j : ℕ)
    (hy : (width Z)^(2*(j+1)) ≤ P) (hl : 0 < Real.log P) (hj : Real.log P ≤ K^j) :
    ∑ z ∈ B, gated (bulky B P N) z (cnt (width Z) (m z)*cnt (width Z) (ht z)^3) ≤
      (P:ℝ)^2 * (64*Real.log 4*K + fineR (width Z) j) / Real.log P := by
  refine (gate_total B (bulky B P N) (fun z => cnt (width Z) (m z))
    (fun z => cnt (width Z) (ht z)) (fun _ => cnt_nn _ _) (fun _ => cnt_nn _ _) hk j).trans ?_
  rw [mul_add ((P:ℝ)^2)]
  conv_rhs => rw [add_div]
  refine add_le_add ((le_div_iff₀ hl).mpr ?_) ?_
  · rw [mul_right_comm,← mul_assoc ((P:ℝ)^2)]
    exact mul_le_mul_of_nonneg_right (reach_large s.box hl.le N) hk.le
  · refine (div_le_div_of_nonneg_right (add_le_add (short_m s _ _ hy)
      (short_h s.box (6*(j+1)) (width Z))) (pow_nonneg hk.le j)).trans ?_
    rw [← mul_add]
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sum_nn_real
      (mul_nonneg (by norm_num) (budget_nn _ _)) (logM_nn _ _))) hl hj

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

def topR (Y j : ℕ) (K : ℝ) := (64*Real.log 4*K + fineR Y j) * (10*logM Y 2)
lemma sum_raw (s : Sample P N B m) (hd : Moduli P Z D)
    (hZ : 1 ≤ Z) (hP : Z^16 ≤ P) {K : ℝ} (hk : 0 < K) (j : ℕ)
    (hy : (width Z)^(2*(j+1)) ≤ P) (hl : 0 < Real.log P) (hj : Real.log P ≤ K^j) :
    ∑ z ∈ B, raw D N z ≤ (P:ℝ)^2 * roughR P / Z +
      (P:ℝ)^2 * topR (width Z) j K / Real.log P := by
  refine (sum_le_sum fun z hz => raw_point s hd hz hZ hP).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_div,← sum_mul,← sum_mul]
  have h0 := logM_nn (2*P^2) 2
  refine add_le_add ?_ ?_
  · refine (add_le_add (mul_le_mul_of_nonneg_right (gate_rough s hZ) h0)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (full_m s 4) h0)
        (Nat.cast_nonneg Z))).trans ?_
    unfold roughR
    exact le_of_eq (by ring)
  · refine (mul_le_mul_of_nonneg_right (gate_fine s hk j hy hl hj)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) (logM_nn _ _))).trans ?_
    unfold topR
    exact le_of_eq (by ring)

end SunD
end

section
open Finset
namespace SunD

open Filter
def Poly (x f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, 0 ≤ f n ∧ f n ≤ x n ^ k

variable {x f g : ℕ → ℝ}

lemma poly_c (hx : Tendsto x atTop atTop) {c : ℝ} (hc : 0 ≤ c) : Poly x (fun _ => c) := by
  refine ⟨1,?_⟩
  filter_upwards [hx.eventually (eventually_ge_atTop c)] with n hn
  exact ⟨hc,by simpa using hn⟩

lemma poly_x (hx : Tendsto x atTop atTop) : Poly x x := by
  refine ⟨1,?_⟩
  filter_upwards [hx.eventually (eventually_ge_atTop 0)] with n hn
  exact ⟨hn,by simp⟩

lemma Poly.add (hf : Poly x f) (hg : Poly x g) (hx : Tendsto x atTop atTop) :
    Poly x (fun n => f n + g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j+1,?_⟩
  filter_upwards [hi,hj,hx.eventually (eventually_ge_atTop 2)] with n h k h2
  have h1 : 1 ≤ x n := by linarith
  refine ⟨sum_nn_real h.1 k.1,?_⟩
  rw [pow_succ]
  have ha := h.2.trans (pow_le_pow_right₀ h1 (Nat.le_add_right i j))
  have hb := k.2.trans (pow_le_pow_right₀ h1 (Nat.le_add_left j i))
  nlinarith

lemma Poly.mul (hf : Poly x f) (hg : Poly x g) : Poly x (fun n => f n * g n) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  refine ⟨i+j,?_⟩
  filter_upwards [hi,hj] with n h k
  rw [pow_add]
  exact ⟨mul_nonneg h.1 k.1,mul_le_mul h.2 k.2 k.1 (h.1.trans h.2)⟩

lemma Poly.pow (hf : Poly x f) (j : ℕ) : Poly x (fun n => f n ^ j) := by
  obtain ⟨i,hi⟩ := hf
  refine ⟨i*j,?_⟩
  filter_upwards [hi] with n h
  rw [pow_mul]
  exact ⟨pow_nonneg h.1 _,pow_le_pow_left₀ h.1 h.2 _⟩

lemma Poly.log (hf : Poly x f) (hx : Tendsto x atTop atTop)
    (h1 : ∀ᶠ n in atTop, 1 ≤ f n) : Poly (fun n => Real.log (x n)) (fun n => Real.log (f n)) := by
  obtain ⟨i,hi⟩ := hf
  refine ⟨2,?_⟩
  filter_upwards [hi,h1,(Real.tendsto_log_atTop.comp hx).eventually
    (eventually_ge_atTop (i:ℝ))] with n h hn hl
  change (i:ℝ) ≤ Real.log (x n) at hl
  have hu := Real.log_le_log (by linarith : 0 < f n) h.2
  rw [Real.log_pow] at hu
  exact ⟨Real.log_nonneg hn,hu.trans (by rw [sq];exact mul_le_mul_of_nonneg_right hl ((Nat.cast_nonneg i).trans hl))⟩

end SunD
end

section
open Finset
namespace SunD

open Filter
variable {x f : ℕ → ℝ} {Y : ℕ → ℕ}

lemma Poly.save (hf : Poly (fun n => Real.log (x n)) f) (hx : Tendsto x atTop atTop)
    {δ : ℝ} (hd : 0 < δ) : ∀ᶠ n in atTop, f n ≤ x n ^ δ := by
  obtain ⟨k,hk⟩ := hf
  have hh := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hd).bound (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hk,hx.eventually hh,hx.eventually (eventually_ge_atTop 0)] with n h hn hx0
  simp only [Real.rpow_natCast,Real.norm_eq_abs,one_mul,abs_of_nonneg (Real.rpow_nonneg hx0 δ)] at hn
  exact h.2.trans ((le_abs_self _).trans hn)

def NS (x : ℕ → ℝ) (Y : ℕ → ℕ) : Prop :=
  Poly x (fun n => (Y n:ℝ)) ∧ ∀ᶠ n in atTop, 1 ≤ (Y n:ℝ)

lemma NS.pow (h : NS x Y) (j : ℕ) : NS x (fun n => Y n ^ j) := by
  constructor
  · simpa only [Nat.cast_pow] using h.1.pow j
  · filter_upwards [h.2] with n hn
    rw [Nat.cast_pow];exact one_le_pow₀ hn

lemma NS.two (h : NS x Y) (hx : Tendsto x atTop atTop) : NS x (fun n => 2 * Y n) := by
  constructor
  · simpa only [Nat.cast_mul,Nat.cast_ofNat] using (poly_c hx (by norm_num : (0:ℝ) ≤ 2)).mul h.1
  · filter_upwards [h.2] with n hn
    push_cast;linarith

lemma NS.logM (h : NS x Y) (hx : Tendsto x atTop atTop) (k : ℕ) :
    Poly (fun n => Real.log (x n)) (fun n => SunD.logM (Y n) k) := by
  have ht : Tendsto (fun n => Real.log (x n)) atTop atTop := Real.tendsto_log_atTop.comp hx
  exact ((poly_c ht zero_le_one).add (h.1.log hx h.2) ht).pow (2^k)

lemma NS.budget (h : NS x Y) (hx : Tendsto x atTop atTop) (k : ℕ) :
    Poly (fun n => Real.log (x n)) (fun n => SunD.budget (Y n) k) :=
  ((h.logM hx (3*(k+3))).mul (h.logM hx (k+3))).add
    ((h.logM hx (2*(k+3))).mul (h.logM hx (k+3))) (Real.tendsto_log_atTop.comp hx)

def lg (n : ℕ) := Real.log n
lemma nat_top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
lemma lg_top : Tendsto lg atTop atTop := Real.tendsto_log_atTop.comp nat_top
lemma ns_id : NS (fun n : ℕ => (n:ℝ)) (fun n => n) :=
  ⟨poly_x nat_top,nat_top.eventually (eventually_ge_atTop _)⟩

end SunD
end

section
open Finset
namespace SunD

open Filter
def coarseR (P : ℕ) := roughR P + budget (2*P^2) 1
def cut (a P : ℕ) := ⌊lg P ^ a⌋₊

lemma poly_coarse : Poly lg coarseR := by
  have h4 := poly_c lg_top (by norm_num : (0:ℝ) ≤ 4)
  have hbad : Poly lg badR := ((ns_id.logM nat_top 0).add
    (h4.mul (ns_id.budget nat_top 0)) lg_top).add
      (poly_c lg_top (by norm_num : (0:ℝ) ≤ 16)) lg_top
  have hf (j : ℕ) : Poly lg (fun P => fullR P j) :=
    (poly_c lg_top (by positivity : (0:ℝ) ≤ 2^(10*j))).mul
      (h4.mul (ns_id.budget nat_top (10*j)))
  have hd := (ns_id.pow 2).two nat_top
  exact (((hbad.add ((hf 4).add ((ns_id.pow 12).logM nat_top 12) lg_top)
    lg_top).add (hf 4) lg_top).mul (hd.logM nat_top 2)).add (hd.budget nat_top 1) lg_top

lemma ns_cut (a : ℕ) : NS lg (cut a) := by
  have h := lg_top.eventually (eventually_ge_atTop 1)
  constructor
  · refine ⟨a,?_⟩
    filter_upwards [h] with n hn
    exact ⟨Nat.cast_nonneg _,Nat.floor_le (pow_nonneg (zero_le_one.trans hn) _)⟩
  · filter_upwards [h] with n hn
    exact_mod_cast (Nat.one_le_floor_iff _).mpr (one_le_pow₀ hn (n:=a))

lemma ns_width (a : ℕ) : NS lg (fun P => width (cut a P)) := ((ns_cut a).pow 4).two lg_top

lemma ns_small {Y : ℕ → ℕ} (h : NS lg Y) : ∀ᶠ n in atTop, Y n ≤ n := by
  filter_upwards [h.1.save nat_top (show (0:ℝ) < 1 by norm_num)] with n hn
  rw [Real.rpow_one] at hn
  exact_mod_cast hn

lemma poly_fine (a j : ℕ) :
    Poly (fun n => Real.log (lg n)) (fun n => fineR (width (cut a n)) j) := by
  have hx : Tendsto (fun n => Real.log (lg n)) atTop atTop := Real.tendsto_log_atTop.comp lg_top
  exact ((poly_c hx (by norm_num : (0:ℝ) ≤ 4)).mul
    (((ns_width a).pow (2*(j+1))).budget lg_top (2*(j+1)))).add
    (((ns_width a).pow (6*(j+1))).logM lg_top (6*(j+1))) hx

lemma coarse_cut : ∃ a : ℕ, 0 < a ∧ ∀ᶠ P in atTop, coarseR P * lg P ≤ cut a P := by
  obtain ⟨k,hk⟩ := poly_coarse
  refine ⟨k+1+1,by omega,?_⟩
  filter_upwards [hk,lg_top.eventually (eventually_ge_atTop 2)] with P h hl
  have h1 : 1 ≤ lg P := by linarith
  refine (mul_le_mul_of_nonneg_right h.2 (by linarith : 0 ≤ lg P)).trans ?_
  rw [← pow_succ]
  have he := Nat.lt_floor_add_one (lg P ^ (k+1+1))
  change lg P ^ (k+1+1) < (cut (k+1+1) P:ℝ) + 1 at he
  rw [pow_succ _ (k+1)] at he
  nlinarith [one_le_pow₀ h1 (n:=k+1)]

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

variable {w : Pt → ℝ} {M : ℝ}

lemma total_act (hw : ∀ z ∈ B, w z ≤ M) :
    ∑ d ∈ D, ∑ g ∈ factors d, act B N w d g ≤ M * ∑ z ∈ B, raw D N z := by
  unfold act raw
  simp_rw [sum_comm (s:=factors _) (t:=B)]
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun z hz => ?_
  simp_rw [mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hw z hz) (term_nn _ _ _ _)

lemma exp_sum (s : Sample P N B m) (hd : Moduli P Z D) (hz : 1 ≤ Z) :
    (Z:ℝ) * ∑ d ∈ D, ((factors d).card:ℝ) * density N d ≤ budget (2*P^2) 1 := by
  have hds : D ⊆ Icc 1 (2*P^2) := fun d h => mem_Icc.mpr ⟨hd.pos _ h,hd.size _ h⟩
  refine le_trans ?_ (density_saving s.free D hds hd.cop 1 Z (Nat.cast_nonneg _) ?_)
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) (Nat.cast_nonneg _)
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (by unfold density;positivity)
  · intro d h
    refine ⟨kp d,kp_dvd (hd.pos _ h).ne',?_⟩
    exact_mod_cast (Nat.pow_le_pow_right hz (by decide : 2 ≤ 8)).trans (hd.large _ h)

lemma total_le (s : Sample P N B m) (hd : Moduli P Z D) (hz : 1 ≤ Z)
    (hm : 0 ≤ M) (hw : ∀ z ∈ B, w z ≤ M) :
    total D B N w ≤ M * ((∑ z ∈ B, raw D N z) + (P:ℝ)^2 * budget (2*P^2) 1 / Z) := by
  have hz' : (0:ℝ) < Z := by exact_mod_cast hz
  have he : ∑ z ∈ B, w z ≤ M * (P:ℝ)^2 := by
    refine (sum_le_sum hw).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (inside_card s.box) hm
  unfold total
  simp only [sum_add_distrib]
  rw [mul_add]
  refine add_le_add (total_act hw) ?_
  let V := ∑ d ∈ D, ((factors d).card:ℝ)*density N d
  have h0 : 0 ≤ V := sum_nonneg fun _ _ => by unfold density;positivity
  have hv : V ≤ budget (2*P^2) 1 / Z :=
    (le_div_iff₀ hz').mpr (by rw [mul_comm]; exact exp_sum s hd hz)
  calc
    _ = V * ∑ z ∈ B, w z := by
      simp only [expct,sum_const,nsmul_eq_mul,← mul_assoc,V,sum_mul]
    _ ≤ budget (2*P^2) 1 / Z * (M * (P:ℝ)^2) :=
      (mul_le_mul_of_nonneg_left he h0).trans
        (mul_le_mul_of_nonneg_right hv (mul_nonneg hm (sq_nonneg _)))
    _ = _ := by ring

end SunD
end

section
open Finset
namespace SunD

open Filter
structure Ready (P Z j : ℕ) (ε : ℝ) : Prop where
  big : 10 ≤ P
  cutpos : 1 ≤ Z
  logbig : 1 ≤ lg P
  pow : Z^16 ≤ P
  wid : width Z ^ (2*(j+1)) ≤ P
  jp : lg P ≤ (lg P ^ (ε/2)) ^ j
  rough : coarseR P * lg P ≤ Z
  fine : fineR (width Z) j ≤ lg P ^ (ε/2)
  tiny : 10 * logM (width Z) 2 ≤ lg P ^ (ε/2)

lemma choose_cut {ε : ℝ} (he : 0 < ε) :
    ∃ a j : ℕ, 0 < a ∧ ∀ᶠ P in atTop, Ready P (cut a P) j ε := by
  obtain ⟨a,ha,hc⟩ := coarse_cut
  have hp : 0 < ε/2 := by positivity
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(ε/2))
  have hj' : 1 ≤ ε/2 * (j:ℝ) := by rw [mul_comm];exact ((div_lt_iff₀ hp).mp hj).le
  have hx : Tendsto (fun n => Real.log (lg n)) atTop atTop := Real.tendsto_log_atTop.comp lg_top
  have hm := (poly_c hx (by norm_num : (0:ℝ) ≤ 10)).mul ((ns_width a).logM lg_top 2)
  refine ⟨a,j,ha,?_⟩
  filter_upwards [eventually_ge_atTop 10,(ns_cut a).2,lg_top.eventually (eventually_ge_atTop 1),
    ns_small ((ns_cut a).pow 16),ns_small ((ns_width a).pow (2*(j+1))),hc,
    (poly_fine a j).save lg_top hp,hm.save lg_top hp] with P h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h1,by exact_mod_cast h2,h3,h4,h5,?_,h6,h7,h8⟩
  have h := Real.rpow_le_rpow_of_exponent_le h3 hj'
  rwa [Real.rpow_one,Real.rpow_mul_natCast (zero_le_one.trans h3)] at h

def constantR : ℝ := 1 + (64*Real.log 4 + 1)

lemma constantR_pos : 0 < constantR := by
  unfold constantR
  linarith [Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

lemma fine_bound {P Z j : ℕ} {ε : ℝ} (h : Ready P Z j ε) :
    topR (width Z) j (lg P ^ (ε/2)) ≤ (64*Real.log 4 + 1) * lg P ^ ε := by
  have h0 := zero_le_one.trans h.logbig
  have h1 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have h2 := Real.rpow_nonneg h0 (ε/2)
  have he : lg P ^ ε = lg P ^ (ε/2) * lg P ^ (ε/2) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le h.logbig),show ε/2+ε/2=ε by ring]
  rw [he,← mul_assoc]
  exact mul_le_mul (by rw [add_mul,one_mul];exact add_le_add le_rfl h.fine) h.tiny
    (mul_nonneg (by norm_num) (logM_nn _ _)) (by positivity)

end SunD
end

section
open Finset
namespace SunD

variable {P N : ℕ} {B : Finset Pt} {m : Pt → ℕ}
variable {D : Finset ℕ} {Z : ℕ} {z : Pt}

lemma total_end {ε M : ℝ} {j : ℕ} {w : Pt → ℝ} (he : 0 < ε)
    (h : Ready P Z j ε) (s : Sample P N B m) (hd : Moduli P Z D)
    (hm : 0 ≤ M) (hw : ∀ z ∈ B, w z ≤ M) :
    total D B N w ≤ M * constantR * (P:ℝ)^2 / lg P ^ (1-ε) := by
  have hl := zero_lt_one.trans_le h.logbig
  have hz : (0:ℝ) < Z := by exact_mod_cast h.cutpos
  have hk := Real.rpow_pos_of_pos hl (ε/2)
  have hh := sum_raw s hd h.cutpos h.pow hk j h.wid hl h.jp
  refine (total_le s hd h.cutpos hm hw).trans ?_
  refine le_trans ?_ (real_end (Nat.cast_nonneg P) hz h.logbig hm he h.rough (fine_bound h))
  refine mul_le_mul_of_nonneg_left ((add_le_add hh le_rfl).trans ?_) hm
  unfold coarseR lg
  exact le_of_eq (by ring)

lemma modulus_end {a : ℕ} (hp : 10 ≤ P) (hl : 1 ≤ lg P)
    (D : Finset ℕ) (hd : ∀ d ∈ D, d ∈ Icc (P^2/2) (2*P^2) ∧ d.Coprime L ∧
      lg P ^ ((a*8:ℕ):ℝ) ≤ (kp d:ℝ)) : Moduli P (cut a P) D := by
  refine ⟨?_,fun d h => (mem_Icc.mp (hd d h).1).2,fun d h => (hd d h).2.1,?_⟩
  · intro d h
    have hu := (mem_Icc.mp (hd d h).1).1
    have : 10^2 ≤ P^2 := Nat.pow_le_pow_left hp _
    omega
  · intro d h
    have hu := (hd d h).2.2
    rw [Real.rpow_natCast,pow_mul] at hu
    have hn : (cut a P:ℝ) ≤ lg P ^ a := Nat.floor_le (pow_nonneg (zero_le_one.trans hl) _)
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg _) hn 8).trans hu

def unpack (d r N : ℕ) (x : Pt) :=
  ((range d ×ˢ range d).filter
    (fun z => z.1 % r = x.1 % r ∧ z.2 % r = x.2 % r ∧ F z.1 z.2 % d = N % d)).card

lemma act_eq (B : Finset Pt) (w : Pt → ℝ) (d g N : ℕ) :
    (1/(g:ℝ)^2) * ∑ z ∈ B, w z * (unpack d (d/g) N z:ℝ) = act B N w d g := by
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hu : unpack d (d/g) N z = (fib d (d/g) N z).card := by
    unfold unpack fib sol
    rw [filter_filter]
    congr 1
    ext p
    simp only [mem_filter,red,Prod.mk.injEq]
    tauto
  rw [hu,term,mul_left_comm]

end SunD
end

end

open Finset SunD


theorem Conjectures.SunTwentyFour.FixedNLargeSquarePartElimination : (by
  classical
  let F0 : ℕ → ℕ → ℕ := fun a t => a ^ 4 + (t * (a + 6 * t)) ^ 2
  let L : ℕ := 16 * 3 * 577
  let FourthPowerFree : ℕ → Prop := fun N => 1 ≤ N ∧ ∀ p : ℕ, p.Prime → ¬ (p ^ 4 ∣ N)
  let rho : ℕ → ℕ → ℕ := fun d N =>
    ((Finset.range d ×ˢ Finset.range d).filter (fun z => F0 z.1 z.2 % d = N % d)).card
  let Rlift : ℕ → ℕ → ℕ → (ℕ × ℕ) → ℕ := fun d r N ξ =>
    ((Finset.range d ×ˢ Finset.range d).filter
      (fun z => z.1 % r = ξ.1 % r ∧ z.2 % r = ξ.2 % r ∧ F0 z.1 z.2 % d = N % d)).card
  let kappa : ℕ → ℕ := fun d =>
    ∏ p ∈ d.primeFactors, p ^ (d.factorization p / 2)
  exact
    ∀ W : ℝ × ℝ → ℝ,
      ContDiff ℝ ⊤ W →
      (∀ u, 0 ≤ W u) →
      (∀ u, W u ≠ 0 →
        (1 : ℝ) / 10 < u.1 ∧ u.1 < (1 : ℝ) / 5 ∧ (1 : ℝ) / 10 < u.2 ∧ u.2 < (1 : ℝ) / 5) →
      ∀ ε : ℝ, 0 < ε →
        ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ ∃ N0 : ℕ, 32 ≤ N0 ∧
          ∀ (P N a0 t0 v : ℕ),
            N0 ≤ N → P ^ 4 ≤ N → N ≤ 2 * P ^ 4 →
            FourthPowerFree N →
            a0 < L → t0 < L → v ≤ 2 →
            (∃ u : ℕ, u % 4 = 1 ∧ (F0 a0 t0 + 2 ^ v * u) % 16 = N % 16) →
            let Dset : Finset ℕ :=
              (Finset.Icc (P ^ 2 / 2) (2 * P ^ 2)).filter
                (fun d => Nat.Coprime d L ∧ (Real.log (P : ℝ)) ^ B ≤ (kappa d : ℝ))
            let box : Finset (ℕ × ℕ) :=
              (Finset.Icc (P / 10) (P / 5) ×ˢ Finset.Icc (P / 10) (P / 5)).filter
                (fun ξ => ξ.1 % L = a0 ∧ ξ.2 % L = t0)
            let Wsum : ℝ :=
              ∑ ξ ∈ box, W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
            let Ad : ℕ → ℝ := fun d =>
              ∑ ξ ∈ box,
                if F0 ξ.1 ξ.2 ≤ N ∧ d ∣ (N - F0 ξ.1 ξ.2) then
                  W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ))
                else 0
            let Adg : ℕ → ℕ → ℝ := fun d g =>
              (1 / ((g : ℝ) ^ 2)) *
                ∑ ξ ∈ box,
                  W ((ξ.1 : ℝ) / (P : ℝ), (ξ.2 : ℝ) / (P : ℝ)) * (Rlift d (d / g) N ξ : ℝ)
            let Zd : ℕ → ℝ := fun d => ((rho d N : ℝ) / ((d : ℝ) ^ 2)) * Wsum
            (∑ d ∈ Dset, |Ad d - Zd d|) ≤ C * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ (1 - ε) ∧
            (∑ d ∈ Dset, ∑ g ∈ d.divisors.filter Squarefree, |Adg d g - Zd d|) ≤
              C * (P : ℝ) ^ 2 / (Real.log (P : ℝ)) ^ (1 - ε)) := by
  classical
  dsimp only
  intro W hc hn hs ε he
  obtain ⟨M,hM,hW⟩ := uniform_W hc hn hs
  obtain ⟨a,j,ha,hj⟩ := choose_cut he
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.1 hj
  refine ⟨((a*8:ℕ):ℝ),M*constantR,by positivity,mul_pos hM constantR_pos,
    max 32 (2*T^4+1),le_max_left _ _,?_⟩
  intro P N a0 t0 v hN hl hu hf _ _ _ _
  have hPT : T ≤ P := by
    by_contra! hlt
    have := Nat.pow_le_pow_left hlt.le 4
    omega
  have h := hT P hPT
  let D := (Icc (P^2/2) (2*P^2)).filter
    (fun d => d.Coprime L ∧ lg P ^ ((a*8:ℕ):ℝ) ≤ (kp d:ℝ))
  let B := (Icc (P/10) (P/5) ×ˢ Icc (P/10) (P/5)).filter
    (fun z => z.1 % L = a0 ∧ z.2 % L = t0)
  let w : Pt → ℝ := fun z => W ((z.1:ℝ)/P,(z.2:ℝ)/P)
  have hi : Inner P B := fun z hz => mem_product.mp (mem_filter.mp hz).1
  obtain ⟨m,s⟩ := sample_exists h.big hl hu hf.2 hi
  have hd : Moduli P (cut a P) D :=
    modulus_end h.big h.logbig D (fun _ hd => mem_filter.mp hd)
  have hw : ∀ z, 0 ≤ w z := fun _ => hn _
  have ht := total_end (w:=w) he h s hd hM.le (fun _ _ => hW _)
  refine ⟨(unlift_le hd hw).trans ht,?_⟩
  change (∑ d ∈ D, ∑ g ∈ factors d,
    |(1/(g:ℝ)^2) * (∑ z ∈ B, w z * (unpack d (d/g) N z:ℝ)) - expct B N w d|) ≤ _
  simp_rw [act_eq]
  exact (lift_le hw).trans ht
