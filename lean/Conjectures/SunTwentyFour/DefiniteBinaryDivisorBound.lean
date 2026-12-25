import Mathlib

/-!
A uniform integral representation bound.

If a prime dividing the target divides all three coefficients, first divide
both the target and the form by that prime. Otherwise the reduction has at
most two projective root directions. Dividing out a prime along such a
direction preserves the discriminant. In the second branch the new leading
coefficient vanishes modulo the prime, the mixed coefficient is a unit and
the second coordinate is nonzero. That branch has a unique direction at
each further division by this prime. Divisors divisible by the prime pay
for the first branch, and the remaining divisors pay for the second.
-/
namespace BinaryRepresentations

open Finset
abbrev Pt := ℤ × ℤ

structure Form where
  a : ℤ
  b : ℤ
  c : ℤ

namespace Form

def val (q : Form) (x : Pt) := q.a*x.1^2 + q.b*x.1*x.2 + q.c*x.2^2

def disc (q : Form) := 4*q.a*q.c - q.b^2

def polar (q : Form) (x y : Pt) :=
  2*q.a*x.1*y.1 + q.b*(x.1*y.2 + x.2*y.1) + 2*q.c*x.2*y.2

def wedge (x y : Pt) := x.1*y.2 - x.2*y.1

variable {q : Form} {S : Finset Pt} {x y z : Pt}

lemma three_le (hq : 0 < q.disc) : 3 ≤ q.disc := by
  unfold disc at *
  rcases Int.even_or_odd q.b with ⟨t,ht⟩|⟨t,ht⟩
  · rw [ht,show (t+t)^2 = 4*(t^2) by ring, mul_assoc 4] at hq ⊢
    omega
  · rw [ht,show (2*t+1)^2 = 4*(t^2+t)+1 by ring, mul_assoc 4] at hq ⊢
    omega

lemma norm_identity (q : Form) (x y : Pt) :
    q.polar x y ^ 2 + q.disc * wedge x y ^ 2 = 4*q.val x*q.val y := by
  unfold polar disc wedge val
  ring

lemma determine (hx : q.val x = 1)
    (h₁ : wedge x y = wedge x z) (h₂ : q.polar x y = q.polar x z) : y = z := by
  have h (t : Pt) : 2*t.1 = x.1*q.polar x t - (q.b*x.1 + 2*q.c*x.2)*wedge x t ∧
      2*t.2 = x.2*q.polar x t + (2*q.a*x.1 + q.b*x.2)*wedge x t := by
    have ht : (2:ℤ) = 2*q.val x := by rw [hx, mul_one]
    constructor
    · nth_rw 1 [ht]
      unfold val polar wedge
      ring
    · nth_rw 1 [ht]
      unfold val polar wedge
      ring
  have hy := h y
  rw [h₁,h₂] at hy
  exact Prod.ext (by linarith [hy.1,(h z).1]) (by linarith [hy.2,(h z).2])

/-- The only freedom for a vector of norm one is a determinant of absolute
value at most one and the sign of its pairing with a fixed such vector. -/
lemma at_one (hq : 0 < q.disc) (he : ∀ x ∈ S, q.val x = 1) :
    S.card ≤ 6 := by
  obtain h|⟨x,hx⟩ := S.eq_empty_or_nonempty
  · simp [h]
  have hn (y) (hy : y ∈ S) :
      q.polar x y ^ 2 + q.disc * wedge x y ^ 2 = 4 := by
    simp only [norm_identity,he x hx,he y hy,mul_one]
  let key (y : Pt) := (wedge x y, decide (0 ≤ q.polar x y))
  let box := Icc (-1 : ℤ) 1 ×ˢ (univ : Finset Bool)
  suffices S.card ≤ box.card from this.trans (by decide)
  apply card_le_card_of_injOn key
  · intro y hy
    have h : 3*wedge x y ^ 2 ≤ 4 := by
      nlinarith [hn y hy,sq_nonneg (q.polar x y),
        mul_le_mul_of_nonneg_right (three_le hq) (sq_nonneg (wedge x y))]
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩,mem_univ _⟩
  intro y hy z hz h
  have hd : wedge x y = wedge x z := congrArg Prod.fst h
  have hp : (0 ≤ q.polar x y) ↔ (0 ≤ q.polar x z) := by
    simpa only [key,decide_eq_decide] using congrArg Prod.snd h
  have h' := hn y hy
  rw [hd] at h'
  apply determine (he x hx) hd
  have hsq : q.polar x y ^ 2 = q.polar x z ^ 2 := by linarith [hn z hz]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hsub|hsum
  · exact hsub
  · omega


def Reps (q : Form) (n : ℕ) (S : Finset Pt) : Prop :=
  0 < q.disc ∧ ∀ x ∈ S, q.val x = (n:ℤ)

variable {p n : ℕ}

lemma transport {n m : ℕ} {Q : Form} (_h : q.Reps n S)
    (f : Pt → Pt) (g : Pt → Pt) (hgf : ∀ x ∈ S, g (f x) = x)
    (hd : 0 < Q.disc) (hv : ∀ x ∈ S, Q.val (f x) = (m:ℤ)) :
    S.card = (S.image f).card ∧ Q.Reps m (S.image f) := by
  refine ⟨(card_image_iff.mpr ?_).symm, hd, ?_⟩
  · intro u hu v hv' he
    exact (hgf u hu).symm.trans ((congrArg g he).trans (hgf v hv'))
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hv x hx

def primed (p n : ℕ) := n.divisors.filter (fun d => ¬ p ∣ d)

lemma primed_mono (p : ℕ) {m n : ℕ} (hn : n ≠ 0) (hd : m ∣ n) :
    (primed p m).card ≤ (primed p n).card := by
  apply card_le_card
  intro d hd'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd'
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h₁).1.trans hd,hn⟩,h₂⟩

lemma two_budgets (hp : p.Prime) (hn : 0 < n) :
    n.divisors.card + (primed p (p*n)).card ≤ (p*n).divisors.card := by
  have ha : n.divisors.card ≤ ((p*n).divisors.filter (p ∣ ·)).card := by
    apply card_le_card_of_injOn (p * ·)
    · intro d hd
      have h := Nat.mem_divisors.mp hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ h.1,
        (Nat.mul_pos hp.pos hn).ne'⟩,dvd_mul_right _ _⟩
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  exact le_trans (Nat.add_le_add_right ha _) (card_filter_add_card_filter_not (p ∣ ·)).le

lemma mod_eq (h : q.Reps (p*n) S) (hx : x ∈ S) :
    (q.a : ZMod p)*(x.1 : ZMod p)^2 + q.b*x.1*x.2 + q.c*(x.2 : ZMod p)^2 = 0 := by
  have e := congrArg (fun t : ℤ => (t : ZMod p)) (h.2 x hx)
  simpa [val] using e

def turn (q : Form) (r : ℤ) : Form :=
  ⟨q.val (r,1),q.b + 2*q.a*r,q.a⟩

lemma turn_disc (q : Form) (r : ℤ) : (q.turn r).disc = q.disc := by
  simp only [disc,turn,val]
  ring

lemma turn_reps (h : q.Reps n S) (r : ℤ) :
    ∃ T, S.card = T.card ∧ (q.turn r).Reps n T := by
  refine ⟨_,transport h (fun z => (z.2,z.1-r*z.2)) (fun z => (z.2+r*z.1,z.1))
    (fun z _ => Prod.ext (sub_add_cancel _ _) rfl) (by rw [turn_disc]; exact h.1) ?_⟩
  intro t ht
  rw [← h.2 t ht]
  simp only [turn,val]
  ring

lemma find_root [Fact p.Prime] (h : q.Reps (p*n) S) (hx : x ∈ S)
    (hy : (x.2 : ZMod p) ≠ 0) :
    ∃ r : ℤ, (↑(q.val (r,1)) : ZMod p) = 0 ∧ (x.1 : ZMod p) = r * x.2 := by
  let r : ℤ := ((x.1 : ZMod p) / x.2).val
  have he : (x.1 : ZMod p) = r * x.2 := by
    simp only [r, Int.cast_natCast,ZMod.natCast_zmod_val,div_mul_cancel₀ _ hy]
  refine ⟨r, ?_, he⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 hy)
  rw [zero_mul,← mod_eq h hx,he]
  simp only [val,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one]
  ring


lemma divide_at_axis (hp : p.Prime) (h : q.Reps (p*n) S) (ha : (q.a : ZMod p) = 0)
    (hy : ∀ x ∈ S, (x.2 : ZMod p) = 0) :
    ∃ Q : Form, ∃ T, S.card = T.card ∧ Q.Reps n T := by
  let Q : Form := ⟨q.a / p, q.b, q.c*p⟩
  have h₁ := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha)
  have h₂ (x) (hx : x ∈ S) :=
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hy x hx))
  refine ⟨Q,_,transport h (fun z => (z.1,z.2/p)) (fun z => (z.1,p*z.2))
    (fun z hz => Prod.ext rfl (h₂ z hz)) ?_ ?_⟩
  · have ho : Q.disc = q.disc := by
      simp only [Q,disc]
      linear_combination (4*q.c)*h₁
    exact ho.symm ▸ h.1
  intro x hx
  apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
  rw [← Nat.cast_mul,← h.2 x hx]
  change (p:ℤ)*((q.a/p)*x.1^2+q.b*x.1*(x.2/p)+q.c*p*(x.2/p)^2) =
    q.a*x.1^2+q.b*x.1*x.2+q.c*x.2^2
  linear_combination x.1^2*h₁ + (q.b*x.1+q.c*(p*(x.2/p)+x.2))*h₂ x hx

lemma common_content (hp : p.Prime) (h : q.Reps (p*n) S) (ha : (q.a : ZMod p) = 0)
    (hb : (q.b : ZMod p) = 0) (hc : (q.c : ZMod p) = 0) :
    ∃ Q : Form, Q.Reps n S := by
  let Q : Form := ⟨q.a/p,q.b/p,q.c/p⟩
  have h₁ : p*Q.a = q.a := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp ha)
  have h₂ : p*Q.b = q.b := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hb)
  have h₃ : p*Q.c = q.c := Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hc)
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨Q,?_,fun x hx => ?_⟩
  · have he : (p:ℤ)^2*Q.disc = q.disc := by
      unfold disc
      rw [← h₁,← h₂,← h₃]
      ring
    exact pos_of_mul_pos_right (he.symm ▸ h.1) (sq_nonneg (p:ℤ))
  apply mul_left_cancel₀ hp'
  rw [← Nat.cast_mul,← h.2 x hx]
  unfold val
  rw [← h₁,← h₂,← h₃]
  ring

lemma both_divisible (hp : p.Prime) (h : q.Reps (p*n) S)
    (hx : ∀ x ∈ S, (x.1 : ZMod p) = 0) (hy : ∀ x ∈ S, (x.2 : ZMod p) = 0) :
    ∃ Q : Form, ∃ T, S.card = T.card ∧ Q.Reps n T := by
  let Q : Form := ⟨p*q.a,p*q.b,p*q.c⟩
  have h₁ (x) (hz : x ∈ S) :=
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hx x hz))
  have h₂ (x) (hz : x ∈ S) :=
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (hy x hz))
  have hp' : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨Q,_,transport h (fun z => (z.1/p,z.2/p)) (fun z => (p*z.1,p*z.2))
    (fun z hz => Prod.ext (h₁ z hz) (h₂ z hz)) ?_ ?_⟩
  · have he : Q.disc = (p:ℤ)^2*q.disc := by simp only [Q,disc]; ring
    rw [he]
    exact mul_pos (sq_pos_of_ne_zero hp') h.1
  intro x hz
  apply mul_left_cancel₀ hp'
  rw [← Nat.cast_mul,← h.2 x hz]
  calc
    _ = q.val (p*(x.1/p),p*(x.2/p)) := by simp only [Q,val]; ring
    _ = q.val x := by rw [h₁ x hz,h₂ x hz]


def Restricted (p : ℕ) (q : Form) (S : Finset Pt) : Prop :=
  (q.a : ZMod p) = 0 ∧ (q.b : ZMod p) ≠ 0 ∧ ∀ x ∈ S, (x.2 : ZMod p) ≠ 0

lemma unique_direction [Fact p.Prime] (h : q.Reps (p*n) S) (hr : Restricted p q S)
    (hs : S.Nonempty) :
    ∃ r : ℤ, (↑(q.val (r,1)) : ZMod p) = 0 ∧ ∀ x ∈ S, (x.1 : ZMod p) = r * x.2 := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨r,he,hz'⟩ := find_root h hz (hr.2.2 z hz)
  have heng : (q.b : ZMod p) * r + q.c = 0 := by
    simpa [val,hr.1] using he
  refine ⟨r,he,fun x hx => ?_⟩
  apply mul_left_cancel₀ hr.2.1
  apply mul_right_cancel₀ (hr.2.2 x hx)
  have h' := mod_eq h hx
  rw [hr.1] at h'
  linear_combination h' - (x.2 : ZMod p)^2*heng

lemma restricted_step [Fact p.Prime] (h : q.Reps (p*n) S) (hr : Restricted p q S)
    (hs : S.Nonempty) :
    ∃ Q : Form, ∃ T, S.card = T.card ∧ Q.Reps n T ∧ Restricted p Q T := by
  obtain ⟨r,he,hx⟩ := unique_direction h hr hs
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let Q : Form := ⟨p*q.a, q.b + 2*q.a*r, q.val (r,1)/p⟩
  let f (z : Pt) : Pt := ((z.1-r*z.2)/p,z.2)
  let g (z : Pt) : Pt := (p*z.1+r*z.2,z.2)
  have hg (z) (hz : z ∈ S) : g (f z) = z := by
    have hd : (p:ℤ) ∣ z.1 - r*z.2 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [Int.cast_sub,Int.cast_mul,hx z hz,sub_self])
    exact Prod.ext ((congrArg (· + r*z.2) (Int.mul_ediv_cancel' hd)).trans
      (sub_add_cancel _ _)) rfl
  have h₁ : p*Q.c = q.val (r,1) :=
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)
  have h₂ : Q.disc = (q.turn r).disc := by
    change 4*((p:ℤ)*q.a)*Q.c - (q.b+2*q.a*r)^2 =
      4*q.val (r,1)*q.a - (q.b+2*q.a*r)^2
    linear_combination 4*q.a*h₁
  have hs' : 0 < Q.disc := by rw [h₂,turn_disc]; exact h.1
  have hval (z) : (p:ℤ)*Q.val z = q.val (g z) := by
    change (p:ℤ)*(p*q.a*z.1^2+(q.b+2*q.a*r)*z.1*z.2+Q.c*z.2^2) = _
    unfold g val
    simp only [val] at h₁
    linear_combination z.2^2*h₁
  obtain ⟨hc,ht⟩ := transport (m := n) h f g hg hs' (by
    intro z hz
    apply mul_left_cancel₀ hp
    rw [hval,hg z hz,h.2 z hz,Nat.cast_mul])
  refine ⟨Q, S.image f,hc,ht,by simp [Q],by simpa [Q,hr.1] using hr.2.1,?_⟩
  intro t ht'
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ht'
  exact hr.2.2 z hz

def Count (n : ℕ) : Prop :=
  (∀ {Q : Form} {T}, Q.Reps n T → T.card ≤ 6*n.divisors.card) ∧
  ∀ (p : ℕ) [Fact p.Prime] {Q : Form} {T}, Q.Reps n T →
    Restricted p Q T → T.card ≤ 6*(primed p n).card

lemma constrained [Fact p.Prime] (hn : 0 < n) (ih : Count n) (h : q.Reps (p*n) S)
    (hr : Restricted p q S) : S.card ≤ 6*(primed p (p*n)).card := by
  obtain hs|hs := S.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨Q,T,hS,hT,hQ⟩ := restricted_step h hr hs
  rw [hS]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  apply (ih.2 p hT hQ).trans
  exact Nat.mul_le_mul_left _ (primed_mono p (Nat.mul_pos hp hn).ne' (dvd_mul_left ..))


lemma at_axis [Fact p.Prime] (hn : 0 < n) (ih : Count n)
    (h : q.Reps (p*n) S) (ha : (q.a : ZMod p) = 0) :
    S.card ≤ 6*(p*n).divisors.card := by
  have hp := (Fact.out : p.Prime)
  have budget := two_budgets hp hn
  by_cases hbc : (q.b : ZMod p) = 0 ∧ (q.c : ZMod p) = 0
  · obtain ⟨Q,hQ⟩ := common_content hp h ha hbc.1 hbc.2
    exact (ih.1 hQ).trans (by omega)
  let f (x : Pt) := (x.2 : ZMod p) = 0
  have h₁ : (S.filter f).card ≤ 6*n.divisors.card := by
    obtain ⟨Q,T,he,ht⟩ := divide_at_axis (S := S.filter f) hp
      ⟨h.1,fun x hx => h.2 x (mem_filter.mp hx).1⟩ ha (fun _ hx => (mem_filter.mp hx).2)
    exact he.le.trans (ih.1 ht)
  have h₂ : (S.filter (fun x => ¬ f x)).card ≤ 6*(primed p (p*n)).card := by
    by_cases hb : (q.b : ZMod p) = 0
    · suffices S.filter (fun x => ¬ f x) = ∅ by simp [this]
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hs,hu⟩ := mem_filter.mp hx
      have hc : (q.c : ZMod p) * (x.2 : ZMod p)^2 = 0 := by simpa [ha,hb] using mod_eq h hs
      exact hbc ⟨hb,(mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ hu)⟩
    exact constrained hn ih ⟨h.1, fun x hx => h.2 x (mem_filter.mp hx).1⟩
      ⟨ha,hb,fun _ hx => (mem_filter.mp hx).2⟩
  have he := card_filter_add_card_filter_not (s := S) f
  omega

lemma count_prime_step [Fact p.Prime] (hn : 0 < n) (ih : Count n)
    (h : q.Reps (p*n) S) : S.card ≤ 6*(p*n).divisors.card := by
  by_cases ha : (q.a : ZMod p) = 0
  · exact at_axis hn ih h ha
  by_cases hy : ∀ x ∈ S, (x.2 : ZMod p) = 0
  · have hx (x) (hx : x ∈ S) : (x.1 : ZMod p) = 0 := by
      simpa [hy x hx,ha] using mod_eq h hx
    have hp := (Fact.out : p.Prime)
    obtain ⟨Q,T,he,ht⟩ := both_divisible hp h hx hy
    exact he.le.trans ((ih.1 ht).trans (by have := two_budgets hp hn; omega))
  push Not at hy
  obtain ⟨x,hx,hy⟩ := hy
  obtain ⟨r,hr,_⟩ := find_root h hx hy
  obtain ⟨T,he,ht⟩ := turn_reps h r
  exact he.le.trans (at_axis hn ih ht hr)

lemma counting (n : ℕ) (hn : 0 < n) : Count n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have step {p m : ℕ} (hp : p.Prime) (e : n = p*m) : 0 < m ∧ Count m := by
      have hm : 0 < m := Nat.pos_of_mul_pos_left (e ▸ hn : 0 < p*m)
      exact ⟨hm,ih m (by rw [e]; exact lt_mul_of_one_lt_left hm hp.one_lt) hm⟩
    have main {Q : Form} {T} (h : Q.Reps n T) : T.card ≤ 6*n.divisors.card := by
      by_cases h1 : n = 1
      · subst n
        simpa using at_one h.1 (S := T) (fun x hx => by simpa using h.2 x hx)
      obtain ⟨p,hp,m,e⟩ := Nat.exists_prime_and_dvd h1
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨hm,sub⟩ := step hp e
      subst n
      exact count_prime_step hm sub h
    refine ⟨@main,?_⟩
    intro p hp Q T h hr
    by_cases hd : p ∣ n
    · obtain ⟨m,e⟩ := hd
      obtain ⟨hm,sub⟩ := step hp.out e
      subst n
      exact constrained hm sub h hr
    have hu : primed p n = n.divisors :=
      filter_true_of_mem fun d hx he => hd (he.trans (Nat.mem_divisors.mp hx).1)
    rw [hu]
    exact main h

/-- Every positive integer has at most six times its divisor count many
representations by any fixed integral definite binary quadratic form.
No primitivity, squarefreeness or coprimality condition is required. -/
theorem cardinal_bound {a b c : ℤ} (hd : 0 < 4*a*c - b^2) (hn : 0 < n)
    (he : ∀ x ∈ S, a*x.1^2 + b*x.1*x.2 + c*x.2^2 = (n:ℤ)) :
    S.card ≤ 6*n.divisors.card :=
  (counting n hn).1 (Q := ⟨a,b,c⟩) ⟨hd,he⟩

end Form
end BinaryRepresentations


theorem BinaryRepresentations.all_solutions {a b c : ℤ} {n : ℕ}
    (hd : 0 < 4*a*c - b^2) (hn : 0 < n) :
    let R := {x : ℤ × ℤ | a*x.1^2 + b*x.1*x.2 + c*x.2^2 = (n:ℤ)}
    R.Finite ∧ R.ncard ≤ 6*n.divisors.card := by
  intro R
  have hR : R.Finite := by
    by_contra hi
    obtain ⟨T,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hi (6*n.divisors.card + 1)
    exact (Nat.lt_irrefl _) (lt_of_lt_of_le (Nat.lt_succ_self _)
      (hc ▸ BinaryRepresentations.Form.cardinal_bound hd hn (S := T) (fun _ hx => ht hx)))
  refine ⟨hR,?_⟩
  rw [Set.ncard_eq_toFinset_card R hR]
  exact BinaryRepresentations.Form.cardinal_bound hd hn (fun _ hx => hR.mem_toFinset.mp hx)

theorem Conjectures.SunTwentyFour.DefiniteBinaryDivisorBound : (by
  classical
  exact ∀ (a b c : ℤ), 0 < 4*a*c - b^2 → ∀ (n : ℕ), 0 < n →
    let R := {z : ℤ × ℤ | a*z.1^2 + b*z.1*z.2 + c*z.2^2 = (n : ℤ)}
    R.Finite ∧ R.ncard ≤ 6*n.divisors.card) := by
  intro a b c hd n hn
  exact BinaryRepresentations.all_solutions hd hn
