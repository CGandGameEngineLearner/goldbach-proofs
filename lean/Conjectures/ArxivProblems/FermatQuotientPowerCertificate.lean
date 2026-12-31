import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

section
open Finset
namespace PowerDirection

variable {p b : ℕ}

def quotient (p b : ℕ) : ℕ := (b^(p-1)-1)/p

lemma binomial_tail (x n : ℕ) : ∃ y : ℕ, (x+1)^n = 1+n*x+x^2*y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, h⟩ := ih
    exact ⟨n+y*(x+1), by rw [pow_succ, h]; ring⟩

lemma geometric (hp : Odd p) (a : ℕ) :
    ∃ z : ℕ, ∑ i ∈ range p, (p*a+1)^i = p * (1+p*z) := by
  obtain ⟨m,hm⟩ := hp
  have sum : ∑ i ∈ range p, i = p*m := by
    have h := sum_range_id_mul_two p
    rw [show p-1 = 2*m by omega, ← mul_assoc, mul_comm p 2] at h
    nlinarith
  choose y h using (binomial_tail (p*a))
  refine ⟨m*a+a^2*∑ i ∈ range p, y i, ?_⟩
  simp_rw [h, sum_add_distrib, ← mul_sum, ← sum_mul, sum]
  rw [sum_const, card_range, smul_eq_mul]
  ring

lemma prime_lift (hp : Odd p) (e x : ℕ) :
    ∃ y : ℕ, (p*x+1)^(p^e) = p^(e+1)*y + 1 ∧ (y : ZMod p) = x := by
  induction e with
  | zero => exact ⟨x, by simp, rfl⟩
  | succ e ih =>
    obtain ⟨y,hy,eq⟩ := ih
    obtain ⟨z,hz⟩ := geometric hp (p^e*y)
    refine ⟨(1+p*z)*y, ?_, ?_⟩
    · rw [pow_succ p e, pow_mul, hy, show p^(e+1)*y = p*(p^e*y) by ring,
        ← geom_sum_mul_add, hz]
      ring
    · simp [Nat.cast_add, Nat.cast_mul, eq]

lemma fermat (hp : p.Prime) (hb : ¬p ∣ b) : b^(p-1) = p*quotient p b+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h : (b : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hb
  have lo : 1 ≤ b^(p-1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero
    (fun e => hb (by rw [e]; exact dvd_zero _)))
  have d : p ∣ b^(p-1) - 1 := by
    apply (Nat.modEq_iff_dvd' lo).mp
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, Nat.cast_pow,
      ZMod.pow_card_sub_one_eq_one h]
  rw [quotient, Nat.mul_div_cancel' d, Nat.sub_add_cancel lo]

theorem direction (hp : p.Prime) (odd : Odd p) {m : ℕ} (hm : 0 < m) :
    ∃ t u : ℕ, 0 < t ∧ (t : ZMod p) = 0 ∧ (u : ZMod p) ≠ 0 ∧
      ∀ b : ℕ, ¬p ∣ b → ∃ y : ℕ,
        b^((p-1)*m) = t*y+1 ∧ (y : ZMod p) = u * (quotient p b : ZMod p) := by
  obtain ⟨e,u,unit,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
  refine ⟨p^(e+1),u, pow_pos hp.pos _, by simp,
    mt (ZMod.natCast_eq_zero_iff _ _).mp unit, ?_⟩
  intro b hb
  obtain ⟨y,hy,eq⟩ := prime_lift odd e (quotient p b)
  obtain ⟨z,hz⟩ := binomial_tail (p^(e+1)*y) u
  refine ⟨u*y+p^(e+1)*y^2*z, ?_, ?_⟩
  · rw [pow_mul, fermat hp hb, pow_mul, hy, hz]
    ring
  · simp [Nat.cast_add, Nat.cast_mul, eq]

end PowerDirection
end

section
open Finset
namespace PowerDirection

variable {ι τ R : Type*} [CommRing R]
variable {p d : ℕ} {s : Finset τ} {w : τ → List ι} {c : τ → ℤ}

def word (l : List ι) (x : ι → R) : R := (l.map x).prod

lemma word_scale (l : List ι) (x : ι → R) (a : R) :
    word l (fun i => a * x i) = a^l.length * word l x := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change a*x i * word l (fun j => a*x j) = a^(l.length+1)*(x i * word l x)
    rw [ih, pow_succ]
    ring

lemma word_cast (l : List ι) (x : ι → ℤ) :
    (↑(word l x : ℤ) : R) = word l (fun i => (x i : R)) := by
  induction l with
  | nil => simp [word]
  | cons i l ih =>
    change (↑(x i * word l x) : R) = (x i:R) * word l (fun j => (x j:R))
    rw [Int.cast_mul, ih]

def eval (s : Finset τ) (w : τ → List ι) (c : τ → ℤ) (x : ι → R) : R :=
  ∑ j ∈ s, (c j:R) * word (w j) x

def leading (s : Finset τ) (w : τ → List ι) (c : τ → ℤ) (d : ℕ) (x : ι → R) : R :=
  ∑ j ∈ s, if (w j).length = d then (c j:R) * word (w j) x else 0

def divided (s : Finset τ) (w : τ → List ι) (c : τ → ℤ) (d : ℕ) (t : ℤ) (x : ι → ℤ) : ℤ :=
  ∑ j ∈ s, c j * t^((w j).length-d) * word (w j) x

lemma factor (low : ∀ i ∈ s, d ≤ (w i).length) (t : ℤ) (x : ι → ℤ) :
    eval s w c (fun i => t*x i) = t^d * divided s w c d t x := by
  rw [eval, divided, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [word_scale, Int.cast_id, show (w i).length = d + ((w i).length - d) by
    have := low i hi
    omega, pow_add]
  rw [Nat.add_sub_cancel_left]
  ring

lemma leading_mod (low : ∀ i ∈ s, d ≤ (w i).length) {t : ℤ} (ht : (t:ZMod p) = 0)
    (x : ι → ℤ) (v : ι → ZMod p) (u : ZMod p) (eq : ∀ i, (x i:ZMod p) = u*v i) :
    (divided s w c d t x : ZMod p) = u^d * leading s w c d v := by
  rw [divided, Int.cast_sum, leading, mul_sum]
  refine sum_congr rfl (fun i hi => ?_)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, word_cast, funext eq, word_scale]
  by_cases h : (w i).length = d
  · simp only [h, Nat.sub_self, pow_zero, mul_one, ↓reduceIte]
    ring
  · have pos : (w i).length - d ≠ 0 := by have := low i hi; omega
    simp only [h, ↓reduceIte, ht, zero_pow pos, mul_zero, zero_mul]

theorem scale_nonzero (hp : p.Prime) (low : ∀ i ∈ s, d ≤ (w i).length)
    {t : ℤ} (h : t ≠ 0) (ht : (t:ZMod p) = 0) {u : ZMod p} (hu : u ≠ 0)
    {x : ι → ℤ} {v : ι → ZMod p} (eq : ∀ i, (x i:ZMod p) = u*v i)
    (test : leading s w c d v ≠ 0) : eval s w c (fun i => t*x i) ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [factor low t x]
  apply mul_ne_zero (pow_ne_zero _ h)
  intro zero
  have out := leading_mod (c := c) low ht x v u eq
  rw [zero, Int.cast_zero] at out
  exact mul_ne_zero (pow_ne_zero _ hu) test out.symm

theorem nonzero_multiples (hp : p.Prime) (odd : Odd p) (base : ι → ℕ)
    (unit : ∀ i, ¬p ∣ base i) (low : ∀ i ∈ s, d ≤ (w i).length)
    (test : leading s w c d (fun i => (quotient p (base i) : ZMod p)) ≠ 0)
    {m : ℕ} (hm : 0 < m) :
    eval s w c (fun i => (base i:ℤ)^((p-1)*m) - 1) ≠ 0 := by
  obtain ⟨t,u,ht,tz,un,ok⟩ := direction hp odd hm
  choose y hy hv using (fun i => ok (base i) (unit i))
  have eq : (fun i => (base i:ℤ)^((p-1)*m) - 1) = (fun i => (t:ℤ)*(y i:ℤ)) := by
    funext i
    have h : (base i:ℤ)^((p-1)*m) = (t:ℤ)*(y i:ℤ)+1 := by exact_mod_cast hy i
    rw [h, add_sub_cancel_right]
  rw [eq]
  apply scale_nonzero hp low (by exact_mod_cast ht.ne') _ un _ test
  · simpa using tz
  · intro i
    simpa using hv i

end PowerDirection
end

section
open Finset
namespace PowerDirection

variable {ι τ : Type*} {p d : ℕ} {s : Finset τ} {w : τ → List ι} {c : τ → ℤ}

lemma quotient_congr (hp : p.Prime) {a b : ℕ} (h : a ≡ b [MOD p*p]) (hb : ¬p ∣ b) :
    (quotient p a:ZMod p) = quotient p b := by
  have ha : ¬p ∣ a := mt (h.dvd_iff (dvd_mul_right _ _)).mp hb
  have eq := h.pow (p-1)
  rw [fermat hp ha, fermat hp hb] at eq
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.mul_left_cancel' hp.ne_zero
    (Nat.ModEq.add_right_cancel' 1 eq))

lemma power_congr (hp : p.Prime) {a b : ℕ} (h : a ≡ b [MOD p*p]) (hb : ¬p ∣ b)
    (k : ℕ) : (a:ZMod p)^k = (b:ZMod p)^(k % (p-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have eq := (ZMod.natCast_eq_natCast_iff a b p).mpr (h.of_mul_left p)
  have nz : (b:ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hb
  calc
    _ = (b:ZMod p)^((p-1)*(k/(p-1)) + k % (p-1)) := by rw [Nat.div_add_mod, eq]
    _ = _ := by rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one nz, one_pow, one_mul]

lemma eval_cast (s : Finset τ) (w : τ → List ι) (c : τ → ℤ) (x : ι → ℤ) :
    (↑(eval s w c x:ℤ):ZMod p) = eval s w c (fun i => (x i:ZMod p)) := by
  simp only [eval, Int.cast_sum, Int.cast_id, Int.cast_mul, word_cast]

theorem all_powers (hp : p.Prime) (odd : Odd p) (ref base : ι → ℕ)
    (unit : ∀ i, ¬p ∣ ref i) (same : ∀ i, base i ≡ ref i [MOD p*p])
    (low : ∀ i ∈ s, d ≤ (w i).length)
    (test : leading s w c d (fun i => (quotient p (ref i) : ZMod p)) ≠ 0)
    (others : ∀ r : Fin (p-1), 0 < r.val →
      eval s w c (fun i => (ref i:ZMod p)^r.val - 1) ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    eval s w c (fun i => (base i:ℤ)^k - 1) ≠ 0 := by
  by_cases hz : k % (p-1) = 0
  · obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero hz
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; simp [e] at hk)
    have units : ∀ i, ¬p ∣ base i := fun i =>
      mt ((same i).dvd_iff (dvd_mul_right _ _)).mp (unit i)
    have e : (fun i => (quotient p (base i):ZMod p)) =
        (fun i => (quotient p (ref i):ZMod p)) :=
      funext (fun i => quotient_congr hp (same i) (unit i))
    apply nonzero_multiples hp odd base units low _ hm
    rw [e]
    exact test
  · let r : Fin (p-1) := ⟨k % (p-1), Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt)⟩
    intro h
    apply others r (Nat.pos_of_ne_zero hz)
    have eq : (fun i => (ref i:ZMod p)^r.val - 1) =
        (fun i => (↑((base i:ℤ)^k - 1) : ZMod p)) := by
      funext i
      rw [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one,
        power_congr hp (same i) (unit i)]
    rw [eq, ← eval_cast, h, Int.cast_zero]

end PowerDirection
end

theorem Conjectures.ArxivProblems.FermatQuotientPowerCertificate :
  (by
  classical
  exact ∀ (I T : Type) (s : Finset T) (w : T → List I) (c : T → ℤ)
    (p d : ℕ) (ref base : I → ℕ), p.Prime → Odd p →
    (∀ i, ¬p ∣ ref i) → (∀ i, Nat.ModEq (p*p) (base i) (ref i)) →
    (∀ j ∈ s, d ≤ (w j).length) →
    (∑ j ∈ s, if (w j).length = d then (c j : ZMod p) *
      ((w j).map (fun i => ((((ref i)^(p-1)-1)/p : ℕ) : ZMod p))).prod else 0) ≠ 0 →
    (∀ r : Fin (p-1), 0 < r.val →
      (∑ j ∈ s, (c j : ZMod p) *
        ((w j).map (fun i => (ref i : ZMod p)^r.val - 1)).prod) ≠ 0) →
    ∀ k : ℕ, 0 < k →
      (∑ j ∈ s, c j * ((w j).map (fun i => (base i : ℤ)^k - 1)).prod) ≠ 0) := by
  intro I T s w c p d ref base hp odd unit same low test others k hk
  exact PowerDirection.all_powers (s := s) (c := c) (d := d) (w := w)
    hp odd ref base unit same low test others hk
