import Mathlib
import Conjectures.Oeis.A240669

/-!
Joint recurrence for a factorial valuation and every finite chain of further Legendre transforms.
We use the public one-level prescription and translation lemmas of A240669.
The simultaneous carry construction below is independent of its parity argument.
-/

namespace FactorialWindows

open OdiousFactorial
open scoped BigOperators

/-- Legendre's quotient in an arbitrary base. -/
def carry (b n : ℕ) : ℕ := (n - (Nat.digits b n).sum) / (b - 1)

variable {b k x a : ℕ}

theorem carry_balance (b : ℕ) (n : ℕ) :
    (b-1) * carry b n + (b.digits n).sum = n := by
  have dvd : b-1 ∣ n - (b.digits n).sum :=
    ⟨_, (Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := b) n).symm⟩
  rw [carry, Nat.mul_div_cancel' dvd, Nat.sub_add_cancel (Nat.digit_sum_le b n)]

theorem carry_prime (hb : b.Prime) (n : ℕ) : carry b n = v b n := by
  rw [carry, ← Nat.sub_one_mul_factorization_factorial hb]
  exact Nat.mul_div_cancel_left _ (by have := hb.one_lt; omega)

theorem digits_split (hb : 1 < b) (ha : a < b^k) (t : ℕ) :
    (b.digits (a + b^k * t)).sum = (b.digits a).sum + (b.digits t).sum := by
  by_cases ht : t = 0
  · simp [ht]
  have len : (b.digits a).length ≤ k := by
    by_cases hz : a = 0
    · simp [hz]
    rw [Nat.length_digits _ _ hb hz]
    exact Nat.log_lt_of_lt_pow hz ha
  have cat := Nat.digits_append_zeroes_append_digits
    (n := a) (k := k - (b.digits a).length) hb (Nat.pos_of_ne_zero ht)
  rw [Nat.add_sub_of_le len] at cat
  rw [← cat]
  simp

theorem digit_single (ha : a < b) : (b.digits a).sum = a := by
  by_cases hz : a = 0
  · simp [hz]
  simp [Nat.digits_of_lt b a hz ha]

theorem digit_step (hb : 1 < b) (hu : 1 ≤ x) (hx : x < b) :
    (b.digits (x + (b-1))).sum = (b.digits x).sum := by
  rw [show x + (b-1) = (x-1) + b^1 * 1 by simp; omega,
    digits_split hb (by rw [pow_one]; omega),
    digit_single (show x-1 < b by omega), digit_single hb, digit_single hx]
  omega

/-- Make exactly e more carries at x than at any argument below its leading place.
The low arguments can all be translated by the same amount. -/
theorem raise_digit (hb : 1 < b) (e : ℕ) (lo : b^k ≤ x) (hi : x < b^(k+1)) :
    ∃ t : ℕ, (b.digits (x+t)).sum = (b.digits x).sum ∧
      ∀ y < b^k, (b.digits (y+t)).sum = (b.digits y).sum + (b-1)*e := by
  induction e generalizing x k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ e ih =>
    let t := b^k * (b-1)
    have hp : 0 < b^k := pow_pos (by omega) _
    have step : b^(k+1) = b^k + t := by
      dsimp [t]
      rw [pow_succ, Nat.mul_sub, mul_one]
      have : b^k ≤ b^k*b := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have lg : b^(k+1) ≤ x + t := by omega
    have sm : x+t < b^(k+1+1) := by
      rw [pow_succ _ (k+1)]
      exact lt_of_lt_of_le (show x+t < b^(k+1)*2 by omega)
        (Nat.mul_le_mul_left _ hb)
    obtain ⟨z,hz,hsmall⟩ := ih lg sm
    refine ⟨t+z, ?_, ?_⟩
    · rw [← add_assoc, hz]
      have hu : 1 ≤ x / b^k := (Nat.le_div_iff_mul_le hp).mpr (by simpa using lo)
      have hv : x / b^k < b := (Nat.div_lt_iff_lt_mul hp).mpr
        (by rwa [← pow_succ'] )
      have hr := Nat.mod_lt x hp
      have eq := Nat.mod_add_div x (b^k)
      have tr : x + t = x % b^k + b^k * (x / b^k + (b-1)) := by
        rw [mul_add, ← add_assoc, eq]
      rw [tr, digits_split hb hr, digit_step hb hu hv, ← digits_split hb hr, eq]
    · intro y hy
      rw [← add_assoc, hsmall _ (by omega)]
      dsimp [t]
      rw [digits_split hb hy, digit_single (show b-1 < b by omega)]
      ring

variable {q : ℕ}


theorem carry_div (hb : 1 < b) (x : ℕ) :
    carry b x = x/b + carry b (x/b) := by
  have eq : x % b + b^1*(x/b) = x := by simpa using Nat.mod_add_div x b
  have hx := Nat.mod_lt x (show 0 < b by omega)
  have dg := digits_split hb (show x % b < b^1 by simpa using hx) (x/b)
  rw [eq,digit_single hx] at dg
  apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
  rw [mul_add,Nat.sub_mul b 1 (x/b),one_mul]
  have := Nat.mod_add_div x b
  have := Nat.le_mul_of_pos_left (x/b) (show 0 < b by omega)
  have := carry_balance b x
  have := carry_balance b (x/b)
  omega

theorem carry_mono (hb : 1 < b) : Monotone (carry b) := by
  intro x y
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    intro h
    by_cases he : y = 0
    · rw [show x = y by omega]
    have le : x/b ≤ y/b := Nat.div_le_div_right h
    rw [carry_div hb x,carry_div hb y]
    exact Nat.add_le_add le (ih _ (Nat.div_lt_self (by omega) hb) le)

def gain (b a u : ℕ) := carry b (a+u) - carry b a

theorem gain_add (hb : 1 < b) (a u : ℕ) :
    carry b (a+u) = carry b a + gain b a u :=
  (Nat.add_sub_of_le (carry_mono hb (Nat.le_add_right a u))).symm

theorem gain_bound (hb : 1 < b) (a u : ℕ) : u/b ≤ gain b a u := by
  have h := carry_mono hb (show a/b ≤ (a+u)/b from Nat.div_le_div_right (Nat.le_add_right a u))
  have le : a/b + u/b ≤ (a+u)/b := Nat.div_add_div_le_add_div
  unfold gain
  rw [carry_div hb (a+u),carry_div hb a]
  omega

/-- Compute the change in a relative Legendre transform without division modulo q. -/
theorem gain_move (hb : 1 < b) {u t e : ℕ}
    (eq : (b.digits (a+t)).sum + (b.digits (a+u)).sum =
      (b.digits (a+u+t)).sum + (b.digits a).sum + (b-1)*e) :
    gain b (a+t) u = gain b a u + e := by
  have h : carry b (a+u+t) + carry b a = carry b (a+t) + carry b (a+u) + e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < b-1 by omega)
    simp only [mul_add]
    have := carry_balance b (a+u+t)
    have := carry_balance b (a+t)
    have := carry_balance b (a+u)
    have := carry_balance b a
    omega
  have hu := gain_add hb a u
  have hv := gain_add hb (a+t) u
  rw [show a+t+u = a+u+t by omega] at hv
  omega

theorem attach [NeZero q] (hb : 1 < b) {d u : ℕ} (ha : a ≤ d) (hu : d*b < u) (c : ZMod q) :
    ∃ y, (gain b y u : ZMod q) = c ∧
      ∀ w, a+w ≤ d → gain b y w = gain b a w := by
  let k := Nat.log b (a+u)
  let z := c - (gain b a u : ZMod q)
  have lo : b^k ≤ a+u := Nat.pow_log_le_self _ (by omega)
  have hi : a+u < b^(k+1) := Nat.lt_pow_succ_log_self hb _
  have bd : d < b^k := Nat.lt_of_mul_lt_mul_right (show d*b < b^k*b by rw [pow_succ] at hi; omega)
  obtain ⟨t, ht, small⟩ := raise_digit hb z.val lo hi
  refine ⟨a+t, ?_, ?_⟩
  · rw [gain_move hb (e := z.val) (by rw [ht, small a (by omega)]; omega),
      Nat.cast_add,ZMod.natCast_zmod_val]
    unfold z
    abel
  · intro w hw
    rw [gain_move hb (e := 0) (by rw [small (a+w) (by omega), small a (by omega)]; omega)]
    simp

theorem gain_low (hb : 1 < b) {u : ℕ} (hu : a+u < b^k)
    (he : x ≡ a [MOD b^k]) : gain b x u = gain b a u := by
  have h : x % b^k = a := Eq.trans he (Nat.mod_eq_of_lt (by omega))
  have eq := Nat.mod_add_div x (b^k)
  rw [h] at eq
  rw [← eq]
  rw [gain_move hb (e := 0) (by
    rw [digits_split hb (show a < b^k by omega), digits_split hb hu]
    omega)]
  simp

def trail (B a : ℕ → ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => u
  | j+1 => gain (B j) (a j) (trail B a u j)

def tail (f : ℕ → ℕ) (j : ℕ) := f (j+1)

theorem trail_tail (B a : ℕ → ℕ) (u j : ℕ) :
    trail B a u (j+1) = trail (tail B) (tail a) (gain (B 0) (a 0) u) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [trail, ih]
    rfl

def prepend (x : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => x
  | j+1 => g j

/-- Set all higher increments of one sufficiently large input. Earlier inputs
retain all of their increments exactly, even before taking residues. -/
theorem chain (q n d : ℕ) [NeZero q] {B a : ℕ → ℕ}
    (hb : ∀ j, 1 < B j) (ha : ∀ j < n, a j ≤ d) :
    ∃ K : ℕ, ∀ u > K, ∀ c : ℕ → ZMod q, ∃ z : ℕ → ℕ,
      (∀ j < n, (trail B z u (j+1) : ZMod q) = c (j+1)) ∧
      ∀ w, (∀ j < n, a j + trail B a w j ≤ d) →
        ∀ j ≤ n, trail B z w j = trail B a w j := by
  induction n generalizing B a with
  | zero => exact ⟨0,fun _ _ _ => ⟨a,by simp,fun _ _ _ _ => rfl⟩⟩
  | succ n ih =>
    obtain ⟨K,recStep⟩ := ih (B := tail B) (a := tail a)
      (fun j => hb (j+1)) (fun j hj => ha (j+1) (by omega))
    refine ⟨max (d*B 0) ((K+1)*B 0),fun u hu c => ?_⟩
    have hu' := (max_lt_iff.mp hu)
    obtain ⟨x,hx,old⟩ := attach (hb 0) (ha 0 (by omega)) hu'.1 (c 1)
    have large : K < gain (B 0) x u :=
      le_trans ((Nat.le_div_iff_mul_le (show 0 < B 0 by have := hb 0; omega)).mpr hu'.2.le)
        (gain_bound (hb 0) x u)
    obtain ⟨z,hz,keep⟩ := recStep _ large (fun j => c (j+1))
    refine ⟨prepend x z,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact hx
      | succ j =>
        rw [trail_tail]
        exact hz j (by omega)
    · intro w hw j hj
      cases j with
      | zero => rfl
      | succ j =>
        rw [trail_tail,trail_tail B a]
        have fix := old w (hw 0 (by omega))
        change trail (tail B) z (gain (B 0) x w) j = _
        rw [fix]
        apply keep _ _ j (by omega)
        intro i hi
        have h := hw (i+1) (by omega)
        rw [trail_tail] at h
        exact h

variable {M : ℕ} {P : Fin M → ℕ}

theorem v_mono (p : ℕ) : Monotone (v p) := by
  intro n m h
  exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero n)
    (Nat.factorial_ne_zero m)).mpr (Nat.factorial_dvd_factorial h) p

theorem v_large {p n d : ℕ} (hp : p.Prime) (h : p*(d+1) ≤ n) : d < v p n := by
  apply lt_of_lt_of_le _ (v_mono p h)
  unfold v
  rw [Nat.factorization_factorial_mul hp]
  omega

variable [NeZero q]

theorem multiple (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    {L : ℕ} (hl : 0 < L) (r : Fin M → ZMod q) :
    ∃ x, L ∣ x ∧ ∀ i, (v (P i) x : ZMod q) = r i := by
  obtain ⟨x,hx,eq⟩ := prescribe hp hin L hl q (fun i => (r i).val)
  exact ⟨x,hx,fun i => (eq i).trans (ZMod.natCast_zmod_val _)⟩

/-- Arbitrarily late prescribed first residues in any progression. -/
theorem at_offset (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    {L : ℕ} (hl : 0 < L) (r d : ℕ) (c : Fin M → ZMod q) :
    ∃ h, d < h ∧ h % L = r % L ∧ ∀ i, (v (P i) h : ZMod q) = c i := by
  let a := r + L*(d+1)
  obtain ⟨x,hx,eq⟩ := multiple hp hin (Nat.mul_pos hl (period_pos hp a))
    (fun i => c i - (v (P i) a : ZMod q))
  have xd := dvd_trans (dvd_mul_right L _) hx
  have xp := dvd_trans (dvd_mul_left (period P a) _) hx
  refine ⟨x+a, ?_, ?_, fun i => ?_⟩
  · have : d+1 ≤ L*(d+1) := Nat.le_mul_of_pos_left _ hl
    dsimp [a]
    omega
  · dsimp [a]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd xd, Nat.add_mul_mod_self_left, zero_add,
      Nat.mod_mod]
  · rw [period_forward hp xp, Nat.cast_add, eq, sub_add_cancel]

theorem v_translate (hp : ∀ i, (P i).Prime) {x d : ℕ}
    (hx : period P d ∣ x) {h : ℕ} (hh : h ≤ d) (i : Fin M) :
    v (P i) (x+h) = v (P i) x + v (P i) h :=
  forward (hp i) (fun j hj he => dvd_trans (period_dvd P d i j hj (he.trans hh)) hx)

/-- Bounded gaps for every first residue vector, uniformly in that vector. -/
theorem syndetic_multiple (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    {L : ℕ} (hl : 0 < L) (q : ℕ) [NeZero q] :
    ∃ H, ∀ s : ℕ, ∀ c : Fin M → ZMod q, ∃ n,
      s < n ∧ n ≤ s+H ∧ L ∣ n ∧ ∀ i, (v (P i) n : ZMod q) = c i := by
  classical
  choose f hf vf using fun c : Fin M → ZMod q => multiple hp hin hl c
  let T := Finset.univ.sup f
  let A := L * period P T
  have hA : 0 < A := Nat.mul_pos hl (period_pos hp T)
  refine ⟨A+T,fun s c => ?_⟩
  let z := A * (s/A+1)
  have rng : s < z ∧ z ≤ s + A := by
    dsimp [z]
    rw [mul_add,mul_one]
    have := Nat.mod_add_div s A
    have := Nat.mod_lt s hA
    omega
  have dz : A ∣ z := dvd_mul_right _ _
  let d := fun i => c i - (v (P i) z : ZMod q)
  have bd : f d ≤ T := Finset.le_sup (f := f) (Finset.mem_univ d)
  refine ⟨z + f d,by omega,by omega,dvd_add (dvd_trans (dvd_mul_right L _) dz) (hf d),
    fun i => ?_⟩
  rw [v_translate hp (dvd_trans (dvd_mul_left (period P T) _) dz) bd, Nat.cast_add, vf]
  dsimp [d]
  abel


variable {B : Fin M → ℕ → ℕ} {n : ℕ}
abbrev Pattern (M n q : ℕ) := Fin M → Fin (n+1) → ZMod q

def Encodes (P : Fin M → ℕ) (B : Fin M → ℕ → ℕ) (L r : ℕ)
    (s : Finset (Pattern M n q)) (a : Fin M → ℕ → ℕ) (d : ℕ) : Prop :=
  (∀ i j, j ≤ n → a i j ≤ d) ∧ ∀ c ∈ s, ∃ h,
    0 < h ∧ h ≤ d ∧ h % L = r % L ∧ ∀ i j (hj : j ≤ n),
      a i j + trail (B i) (a i) (v (P i) h) j ≤ d ∧
        (trail (B i) (a i) (v (P i) h) j : ZMod q) = c i ⟨j,Nat.lt_succ_of_le hj⟩

theorem table (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    (hb : ∀ i j, 1 < B i j) {L : ℕ} (hl : 0 < L) (r : ℕ)
    (s : Finset (Pattern M n q)) :
    ∃ a d, Encodes P B L r s a d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0,0,fun _ _ _ => le_rfl,by simp⟩
  | @insert c s _ ih =>
    obtain ⟨a,d,ha,old⟩ := ih
    choose K create using fun i => chain q n d (hb i) (a := a i)
      (fun j hj => ha i j hj.le)
    let limit := fun i => P i * (K i + 1)
    obtain ⟨h,hh,hr,hc⟩ := at_offset hp hin hl r (Finset.univ.sup limit)
      (fun i => c i 0)
    have big (i) : K i < v (P i) h :=
      v_large (hp i) (le_trans (Finset.le_sup (f := limit) (Finset.mem_univ i)) hh.le)
    let goal := fun i (j : ℕ) => if hj : j ≤ n then c i ⟨j,Nat.lt_succ_of_le hj⟩ else 0
    choose z new keep using fun i => create i _ (big i) (goal i)
    let size := fun w : Fin M × Fin (n+1) =>
      z w.1 w.2 + trail (B w.1) (z w.1) (v (P w.1) h) w.2
    let D := d + h + Finset.univ.sup size
    have large (i j) (hj : j ≤ n) :
        z i j + trail (B i) (z i) (v (P i) h) j ≤ Finset.univ.sup size :=
      Finset.le_sup (f := size) (Finset.mem_univ (i,⟨j,Nat.lt_succ_of_le hj⟩))
    refine ⟨z,D,fun i j hj => ?_,?_⟩
    · have := large i j hj
      unfold D
      omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · refine ⟨h,by omega,by unfold D; omega,hr,fun i j hj =>
          ⟨le_trans (large i j hj) (Nat.le_add_left _ _),?_⟩⟩
        cases j with
        | zero => exact hc i
        | succ j =>
          rw [new i j (by omega)]
          simp [goal,hj]
      obtain ⟨u,up,ud,ur,hu⟩ := old y hy
      refine ⟨u,up,by unfold D; omega,ur,fun i j hj => ?_⟩
      have en := keep i (v (P i) u) (fun k hk => (hu i k hk.le).1) j hj
      rw [en]
      obtain ⟨bound,eq⟩ := hu i j hj
      refine ⟨?_,eq⟩
      have := large i j hj
      unfold D
      omega

def path (B : ℕ → ℕ) (x : ℕ) (j : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) x (fun k y => carry (B k) y) j

theorem transfer {B a : ℕ → ℕ} (hb : ∀ j, 1 < B j) {x u d : ℕ}
    (small : ∀ j < n, a j + trail B a u j ≤ d)
    (low : ∀ j < n, path B x j ≡ a j [MOD B j ^ d]) (j : ℕ) (hj : j ≤ n) :
    path B (x+u) j = path B x j + trail B a u j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have lt : j < n := hj
    change carry (B j) (path B (x+u) j) = carry (B j) (path B x j) + _
    rw [ih lt.le,gain_add (hb j),
      gain_low (hb j) ((small j lt).trans_lt (Nat.lt_pow_self (hb j))) (low j lt)]
    rfl

/-- No continuity of the iterated maps is needed. We freeze just the low
digits at every input level and then transfer all the increments. -/
theorem read_table (hp : ∀ i, (P i).Prime) (hb : ∀ i j, 1 < B i j)
    {L d r : ℕ} {a : Fin M → ℕ → ℕ}
    (tab : Encodes (n := n) (q := q) P B L r Finset.univ a d)
    {z : ℕ} (hz : L * period P d ∣ z)
    (low : ∀ i j, j < n → path (B i) (v (P i) z) j ≡ a i j [MOD B i j ^ d])
    (u : Fin M → ℕ → ZMod q) :
    ∃ h, 0 < h ∧ h ≤ d ∧ (z+h) % L = r % L ∧
      ∀ i j, j ≤ n → (path (B i) (v (P i) (z+h)) j : ZMod q) = u i j := by
  let c : Pattern M n q := fun i j =>
    u i j - (path (B i) (v (P i) z) j : ZMod q)
  obtain ⟨h,hp0,hd,hr,hc⟩ := tab.2 c (Finset.mem_univ _)
  refine ⟨h,hp0,hd,?_,fun i j hj => ?_⟩
  · have zl : L ∣ z := dvd_trans (dvd_mul_right L _) hz
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd zl, zero_add, Nat.mod_mod, hr]
  have xp : period P d ∣ z := dvd_trans (dvd_mul_left _ _) hz
  have small : ∀ j < n, a i j + trail (B i) (a i) (v (P i) h) j ≤ d :=
    fun k hk => (hc i k hk.le).1
  rw [v_translate hp xp hd, transfer (hb i) small (low i) j hj, Nat.cast_add, (hc i j hj).2]
  dsimp [c]
  abel

theorem fixed_class (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    (hb : ∀ i j, 1 < B i j) (n q L : ℕ) [NeZero q] (hl : 0 < L) (r : ℕ) :
    ∃ H : ℕ, ∀ s : ℕ, ∀ u : Fin M → ℕ → ZMod q,
      ∃ z : ℕ, s < z ∧ z ≤ s+H ∧ z % L = r % L ∧
        ∀ i j, j ≤ n → (path (B i) (v (P i) z) j : ZMod q) = u i j := by
  induction n generalizing q L r with
  | zero =>
    obtain ⟨A,ha⟩ := syndetic_multiple hp hin (Nat.mul_pos hl (period_pos hp r)) q
    refine ⟨A+r,fun s u => ?_⟩
    obtain ⟨z,hz,bz,dz,eq⟩ := ha s (fun i => u i 0 - (v (P i) r : ZMod q))
    have zl : L ∣ z := dvd_trans (dvd_mul_right L _) dz
    have zp : period P r ∣ z := dvd_trans (dvd_mul_left _ _) dz
    refine ⟨z+r,by omega,by omega,?_,?_⟩
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd zl, zero_add, Nat.mod_mod]
    · intro i j hj
      obtain rfl : j = 0 := by omega
      change (v (P i) (z+r) : ZMod q) = _
      rw [period_forward hp zp, Nat.cast_add, eq, sub_add_cancel]
  | succ n ih =>
    obtain ⟨a,d,tab⟩ := table hp hin hb hl r (Finset.univ : Finset (Pattern M (n+1) q))
    let R := ∏ i, ∏ j : Fin (n+1), B i j ^ d
    have hr : 0 < R := Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ =>
      pow_pos (lt_trans Nat.zero_lt_one (hb i j)) _))
    let : NeZero R := ⟨hr.ne'⟩
    obtain ⟨A,ha⟩ := ih R _ (Nat.mul_pos hl (period_pos hp d)) 0
    refine ⟨A+d,fun s u => ?_⟩
    obtain ⟨z,hz,bz,rz,eq⟩ := ha s (fun i j => (a i j : ZMod R))
    have dz : L * period P d ∣ z := Nat.dvd_of_mod_eq_zero (rz.trans (Nat.zero_mod _))
    have low (i j) (hj : j < n+1) :
        path (B i) (v (P i) z) j ≡ a i j [MOD B i j ^ d] := by
      have part : B i j ^ d ∣ R :=
        dvd_trans (Finset.dvd_prod_of_mem (fun j : Fin (n+1) => B i j ^ d)
          (Finset.mem_univ ⟨j,hj⟩))
          (Finset.dvd_prod_of_mem (fun i => ∏ j : Fin (n+1), B i j ^ d) (Finset.mem_univ i))
      exact Nat.ModEq.of_dvd part ((ZMod.natCast_eq_natCast_iff ..).mp
        (eq i j (Nat.le_of_lt_succ hj)))
    obtain ⟨h,ph,dh,hg,hw⟩ := read_table hp hb tab dz low u
    exact ⟨z+h,by omega,by omega,hg,hw⟩

theorem uniform (hp : ∀ i, (P i).Prime) (hin : Function.Injective P)
    (hb : ∀ i j, 1 < B i j) (n q L : ℕ) [NeZero q] (hl : 0 < L) :
    ∃ H : ℕ, ∀ s r : ℕ, ∀ u : Fin M → ℕ → ZMod q,
      ∃ z : ℕ, s < z ∧ z ≤ s+H ∧ z % L = r % L ∧
        ∀ i j, j ≤ n → (path (B i) (v (P i) z) j : ZMod q) = u i j := by
  choose f hf using fun r : Fin L => fixed_class hp hin hb n q L hl r
  refine ⟨Finset.univ.sup f,fun s r u => ?_⟩
  let j : Fin L := ⟨r % L,Nat.mod_lt _ hl⟩
  obtain ⟨z,hz,bz,rz,cz⟩ := hf j s u
  have ub : f j ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ _)
  exact ⟨z,hz,by omega,rz.trans (Nat.mod_mod r L),cz⟩

end FactorialWindows

theorem Conjectures.Oeis.A240669LegendreWindows : (by
  classical
  exact ∀ (M : ℕ) (p : Fin M → ℕ) (b : Fin M → ℕ → ℕ),
    (∀ i, (p i).Prime) → Function.Injective p → (∀ i j, 1 < b i j) →
    ∀ D q L : ℕ, 0 < q → 0 < L → ∃ H : ℕ,
    ∀ s r : ℕ, ∀ u : Fin M → ℕ → ZMod q, ∃ n : ℕ,
      s < n ∧ n ≤ s + H ∧ n % L = r % L ∧
      ∀ i j, j ≤ D →
        let x : ℕ := Nat.rec (motive := fun _ => ℕ) (n.factorial.factorization (p i))
          (fun k y => (y - (Nat.digits (b i k) y).sum) / (b i k - 1)) j
        (Nat.cast x : ZMod q) = u i j) := by
  intro M p b hp hin hb D q L hq hl
  let : NeZero q := ⟨hq.ne'⟩
  exact FactorialWindows.uniform hp hin hb D q L hl
