import Mathlib

/-! # Crossing sequences and a time lower bound for successful pair merges -/

/-! ## Ray -/

/-! The dynamics on a right-infinite block of ones are forced by finite input rules.
    The preliminary lemmas below are used by the pasting argument. -/
namespace GoldbachRay

abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)
abbrev Move (k : ℕ) := Bool × Bool × Fin k
abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
abbrev Machine (k : ℕ) := Fin k → Row k

variable {k : ℕ}

def step (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

def run (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k) :=
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

def blank (start : Fin k) : Config k := (start, fun _ => false)

def pair (entry : Fin k) (p q : ℕ) : Config k :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

def output (stop : Fin k) (n : ℕ) : Config k :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

def reaches (M : Machine k) (c d : Config k) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

def pairRules (M : Machine k) (entry : Fin k) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))

structure Spec (M : Machine k) (start entry stop : Fin k) : Prop where
  sep : entry ≠ stop
  boot : reaches M (blank start) (pair entry 2 2)
  rules : pairRules M entry
  boundary : ∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))
  halt : ∀ n : ℕ, step M (output stop n) = none

variable {M : Machine k} {start e z : Fin k} {c d f : Config k} {p q r a b : ℕ}

theorem run_add (M : Machine k) (c : Config k) (a b : ℕ) :
    run M c (a + b) = (run M c a).bind (fun x => run M x b) := by
  induction b with
  | zero =>
    change run M c a = (run M c a).bind (fun x => some x)
    cases run M c a <;> rfl
  | succ b ih =>
    change (run M c (a + b)).bind (step M) =
      (run M c a).bind (fun x => (run M x b).bind (step M))
    rw [ih]
    cases run M c a <;> rfl

theorem reaches.trans (h : reaches M c d) (g : reaches M d f) : reaches M c f := by
  obtain ⟨a, ha, had⟩ := h
  obtain ⟨b, _, hbf⟩ := g
  refine ⟨a + b, by omega, ?_⟩
  rw [run_add, had]
  exact hbf

theorem run_tail (hd : run M c a = some d) (hf : run M c b = some f) (h : a ≤ b) :
    run M d (b - a) = some f := by
  rw [← Nat.add_sub_of_le h, run_add, hd] at hf
  exact hf

theorem before_halt (hd : run M c a = some d) (hf : run M c b = some f)
    (ht : step M f = none) : a ≤ b := by
  by_contra! lt
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show b + 1 ≤ a from lt)
  have hn : run M c (b + 1) = none := by
    change (run M c b).bind (step M) = none
    rw [hf]
    exact ht
  rw [run_add, hn] at hd
  contradiction

theorem unique_halt (hd : run M c a = some d) (hf : run M c b = some f)
    (ht : step M d = none) (hu : step M f = none) : a = b ∧ d = f := by
  have eq := le_antisymm (before_halt hd hf hu) (before_halt hf hd ht)
  subst b
  exact ⟨rfl, Option.some.inj (hd.symm.trans hf)⟩

theorem no_return_if_halts (hd : run M c a = some d) (ht : step M d = none) :
    ¬ reaches M c c := by
  rintro ⟨b, hb, h⟩
  have hd' : run M c (b + a) = some d := by rw [run_add, h]; exact hd
  have := before_halt hd' hd ht
  omega

theorem output_injective (z : Fin k) : Function.Injective (output z) := by
  intro m n h
  have le (u v : ℕ) (hu : output z u = output z v) : u ≤ v := by
    by_contra! lt
    have eq := congrArg (fun x : Config k => x.2 (u : ℤ)) hu
    simp only [output, decide_eq_decide] at eq
    omega
  exact le_antisymm (le m n h) (le n m h.symm)

theorem Spec.stop_zero (S : Spec M start e z) : (M z).1 = none := by
  have h := S.halt 0
  simpa [step, output] using h

theorem Spec.stop_at_zero (S : Spec M start e z) (hs : c.1 = z) (hb : c.2 0 = false) :
    step M c = none := by
  simp [step, hs, hb, S.stop_zero]

theorem Spec.advance (S : Spec M start e z) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ u v j : ℕ, 1 ≤ u ∧ 2 ≤ v ∧ u + v = p + q + 2 * j ∧
      (p + q < u + v ∨ u < p) ∧ reaches M (pair e p q) (pair e u v) := by
  by_cases h : Nat.Prime p ∧ Nat.Prime q
  · exact ⟨p + q, 2, 1, by omega, by omega, by omega, .inl (by omega),
      (S.rules p q hp hq).1 h⟩
  · exact ⟨p - 1, q + 1, 0, by omega, by omega, by omega, .inr (by omega),
      (S.rules p q hp hq).2 h⟩

theorem Spec.pair_live (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    step M (pair e p q) ≠ none := by
  intro h
  have ex : ∃ d, reaches M (pair e p q) d := by
    by_cases eq : p = 1
    · subst p
      exact ⟨_, S.boundary q hq⟩
    · obtain ⟨u, v, _, _, _, _, _, g⟩ := S.advance (show 2 ≤ p by omega) hq
      exact ⟨_, g⟩
  obtain ⟨d, t, ht, hd⟩ := ex
  have := before_halt hd (show run M (pair e p q) 0 = some (pair e p q) from rfl) h
  omega

/- Every finite terminating run has a mandatory boundary on its prescribed chain. -/
theorem Spec.terminal (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hd : run M (pair e p q) a = some d) (ht : step M d = none) :
    ∃ s i t : ℕ, 2 ≤ s ∧ s + 1 = p + q + 2 * i ∧
      run M (pair e p q) t = some (pair e 1 s) ∧ d = output z (s + 1) := by
  induction a using Nat.strong_induction_on generalizing p q with
  | ind a ih =>
    by_cases eq : p = 1
    · subst p
      obtain ⟨t, _, h⟩ := S.boundary q hq
      exact ⟨q, 0, 0, hq, by omega, rfl, (unique_halt hd h ht (S.halt _)).2⟩
    obtain ⟨u, v, j, hu, hv, huv, _, b, hb, h⟩ := S.advance (show 2 ≤ p by omega) hq
    have le := before_halt h hd ht
    obtain ⟨s, i, t, hs, hi, g, hdz⟩ :=
      ih (a - b) (by omega) hu hv (run_tail h hd le)
    refine ⟨s, j + i, b + t, hs, by omega, ?_, hdz⟩
    rw [run_add, h]
    exact g

/- A repeated configuration forces a finite orbit and excludes termination. -/
theorem loop_finite (ha : run M c a = some d) (hb : run M c b = some d) (lt : a < b)
    (t : ℕ) : ∃ u < b, run M c t = run M c u := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t < b
    · exact ⟨t, h, rfl⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ t by omega)
    obtain ⟨u, hu, g⟩ := ih (a + r) (by omega)
    refine ⟨u, hu, ?_⟩
    rw [← g, run_add, run_add M c a, ha, hb]

theorem loop_live (ha : run M c a = some d) (hb : run M c b = some d) (lt : a < b)
    {t : ℕ} (hf : run M c t = some f) : step M f ≠ none := by
  intro ht
  have le := before_halt hb hf ht
  have h := run_tail hb hf le
  have g : run M c (a + (t - b)) = some f := by
    rw [run_add, ha]
    exact h
  have := (unique_halt hf g ht ht).1
  omega

/- In t steps a tape initially blank to the right of L is blank to the right of L+t. -/
theorem right_bound {L t : ℕ} (hc : ∀ i : ℤ, (L : ℤ) < i → c.2 i = false)
    (hd : run M c t = some d) : ∀ i : ℤ, (L : ℤ) + t < i → d.2 i = false := by
  induction t generalizing d with
  | zero =>
    change some c = some d at hd
    cases hd
    simpa using hc
  | succ t ih =>
    change (run M c t).bind (step M) = some d at hd
    cases h : run M c t with
    | none => rw [h] at hd; contradiction
    | some x =>
      rw [h] at hd
      change step M x = some d at hd
      unfold step at hd
      cases hm : (if x.2 0 then (M x.1).2 else (M x.1).1) with
      | none => simp [hm] at hd
      | some m =>
        obtain ⟨bit, dir, state⟩ := m
        simp only [hm, Option.map_some, Option.some.injEq] at hd
        subst d
        intro i hi
        have big : (L : ℤ) + t < i + (if dir then (1 : ℤ) else -1) := by
          split <;> omega
        exact (ite_eq_right (show i + (if dir then (1 : ℤ) else -1) ≠ 0 by omega)).trans
          (ih h _ big)

theorem pair_size_bound {L t : ℕ} (hc : ∀ i : ℤ, (L : ℤ) < i → c.2 i = false)
    (h : run M c t = some (pair e p q)) : p + q + 2 ≤ L + t := by
  by_contra! lt
  have bad := right_bound hc h ((p : ℤ) + q + 2) (by omega)
  simp only [pair, decide_eq_false_iff_not] at bad
  omega

def legalVisit (M : Machine k) (e : Fin k) (c : Config k) (n : ℕ) : Prop :=
  ∃ p q t : ℕ, 1 ≤ p ∧ 2 ≤ q ∧ run M c t = some (pair e p q) ∧ n ≤ (p + q)^2 + q

/- The numeric rank rises under either prescribed branch. -/
theorem Spec.unbounded (S : Spec M start e z) (h0 : legalVisit M e c 0)
    (live : ∀ t d, run M c t = some d → step M d ≠ none) (n : ℕ) : legalVisit M e c n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨p, q, t, hp, hq, h, hn⟩ := ih
    have hp2 : 2 ≤ p := by
      by_contra! lt
      have eq : p = 1 := by omega
      subst p
      obtain ⟨b, _, hb⟩ := S.boundary q hq
      have g : run M c (t + b) = some (output z (q + 1)) := by
        rw [run_add, h]
        exact hb
      exact live _ _ g (S.halt _)
    obtain ⟨u, v, j, hu, hv, eq, order, a, _, g⟩ := S.advance hp2 hq
    refine ⟨u, v, t + a, hu, hv, ?_, ?_⟩
    · rw [run_add, h]
      exact g
    · rcases order with lt | lt
      · have hs := Nat.pow_le_pow_left (show p + q + 1 ≤ u + v from lt) 2
        nlinarith
      · have hs := Nat.pow_le_pow_left (show p + q ≤ u + v by omega) 2
        omega

theorem Spec.no_repeat (S : Spec M start e z)
    (init : c = blank start ∨ ∃ p q : ℕ, 1 ≤ p ∧ 2 ≤ q ∧ c = pair e p q)
    (ha : run M c a = some d) (hb : run M c b = some d) : a = b := by
  have base : ∃ L : ℕ, (∀ i : ℤ, (L : ℤ) < i → c.2 i = false) ∧ legalVisit M e c 0 := by
    rcases init with eq | ⟨p, q, hp, hq, eq⟩ <;> subst c
    · obtain ⟨t, _, h⟩ := S.boot
      exact ⟨0, fun _ _ => rfl, 2, 2, t, by omega, by omega, h, Nat.zero_le _⟩
    · refine ⟨p + q + 2, ?_, p, q, 0, hp, hq, rfl, Nat.zero_le _⟩
      intro i hi
      simp only [pair, decide_eq_false_iff_not]
      omega
  obtain ⟨L, hc, h0⟩ := base
  have impossible {x y : ℕ} (hx : run M c x = some d) (hy : run M c y = some d)
      (lt : x < y) : False := by
    obtain ⟨p, q, t, _, _, h, hn⟩ := S.unbounded h0
      (fun _ _ ht => loop_live hx hy lt ht) ((L + y)^2 + (L + y) + 1)
    obtain ⟨u, hu, eq⟩ := loop_finite hx hy lt t
    have lim := pair_size_bound hc (eq.symm.trans h)
    have hs := Nat.pow_le_pow_left (show p + q ≤ L + y by omega) 2
    omega
  exact le_antisymm (le_of_not_gt (impossible hb ha)) (le_of_not_gt (impossible ha hb))

def hasSplit (p q : ℕ) : Prop :=
  ∃ l r : ℕ, l ≤ p ∧ l + r = p + q ∧ Nat.Prime l ∧ Nat.Prime r

theorem terminal_transfer (h : run M c a = some d) (hf : step M f = none) :
    (∃ t, run M c t = some f) ↔ ∃ t, run M d t = some f := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨_, run_tail h ht (before_halt h ht hf)⟩
  · rintro ⟨t, ht⟩
    refine ⟨a + t, ?_⟩
    rw [run_add, h]
    exact ht

theorem Spec.flat_iff (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬ hasSplit p q ↔ ∃ t, run M (pair e p q) t = some (output z (p + q)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases eq : p = 1
    · subst p
      apply iff_of_true
      · rintro ⟨l, _, hl, _, prime, _⟩
        have := prime.two_le
        omega
      · obtain ⟨t, _, h⟩ := S.boundary q hq
        exact ⟨t, by rwa [Nat.add_comm]⟩
    have hp2 : 2 ≤ p := by omega
    by_cases both : Nat.Prime p ∧ Nat.Prime q
    · apply iff_of_false
      · exact fun h => h ⟨p, q, le_rfl, rfl, both⟩
      · intro halt
        obtain ⟨_, _, h⟩ := (S.rules p q hp2 hq).1 both
        obtain ⟨_, tail⟩ := (terminal_transfer h (S.halt _)).mp halt
        obtain ⟨_, _, _, _, hi, _, hz⟩ :=
          S.terminal (by omega : 1 ≤ p + q) le_rfl tail (S.halt _)
        have := output_injective z hz
        omega
    have same : hasSplit p q ↔ hasSplit (p - 1) (q + 1) := by
      constructor
      · rintro ⟨l, r, hl, hs, pl, pr⟩
        have ne : l ≠ p := by
          intro eq
          have eqr : r = q := by omega
          subst l r
          exact both ⟨pl, pr⟩
        exact ⟨l, r, by omega, by omega, pl, pr⟩
      · rintro ⟨l, r, hl, hs, h⟩
        exact ⟨l, r, by omega, by omega, h⟩
    obtain ⟨_, _, h⟩ := (S.rules p q hp2 hq).2 both
    have g := ih (p - 1) (by omega) (q := q + 1) (by omega) (by omega)
    rw [show p - 1 + (q + 1) = p + q by omega] at g
    exact (not_congr same).trans (g.trans (terminal_transfer h (S.halt _)).symm)

theorem Spec.flat_extension (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ∃ n t, run M (pair e p (q + n)) t = some (output z (p + (q + n))) := by
  let n := 5 * (p + q) + 5
  have ho : (p + (q + n)) % 2 = 1 := by unfold n; omega
  have hn : ¬ Nat.Prime (p + (q + n) - 2) := by
    rw [show p + (q + n) - 2 = 3 * (2 * (p + q) + 1) by unfold n; omega]
    exact Nat.not_prime_mul (by omega) (by omega)
  refine ⟨n, (S.flat_iff hp (by omega : 2 ≤ q + n)).mp ?_⟩
  rintro ⟨l, r, _, hs, pl, pr⟩
  have := pl.eq_two_or_odd
  have := pr.eq_two_or_odd
  by_cases eq : l = 2
  · exact hn (by rwa [show p + (q + n) - 2 = r by omega])
  · exact hn (by rwa [show p + (q + n) - 2 = l by omega])

/- Take the last prime up to N!+1. The next D integers after that prime are
   nonprime by maximality or by the divisors 2,...,D+1 of N!. -/
theorem prime_before_gap (B D : ℕ) :
    ∃ r ≥ B, Nat.Prime r ∧ ∀ x : ℕ, r < x → x ≤ r + D → ¬ Nat.Prime x := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes B
  let N := p + D + 1
  have big := Nat.self_le_factorial N
  have bound : p ≤ N.factorial + 1 := by unfold N at *; omega
  let r := Nat.findGreatest Nat.Prime (N.factorial + 1)
  have hr : p ≤ r := Nat.le_findGreatest bound prime
  have upper : r ≤ N.factorial + 1 := Nat.findGreatest_le _
  refine ⟨r, hp.trans hr, Nat.findGreatest_spec bound prime, ?_⟩
  intro x hx hx' px
  have lower : N.factorial + 1 < x := by
    by_contra! h
    have : x ≤ r := Nat.le_findGreatest h px
    omega
  let d := x - N.factorial
  have hd : 2 ≤ d := by unfold d; omega
  have hdN : d ≤ N := by
    have : D + 1 ≤ N := by unfold N; omega
    unfold d
    omega
  have div : d ∣ x := by
    have hdiv := Nat.dvd_factorial (show 0 < d by omega) hdN
    exact (show N.factorial + d = x by unfold d; omega) ▸ dvd_add hdiv (dvd_refl d)
  have := (Nat.dvd_prime px).mp div
  have : 0 < N.factorial := Nat.factorial_pos N
  unfold d at *
  omega

theorem no_crossing_prime {u v : ℕ} (sum : p + q = u + v)
    (same : ∀ n : ℕ, ¬ hasSplit p (q + n) ↔ ¬ hasSplit u (v + n)) :
    ∀ l : ℕ, u < l → l ≤ p → ¬ Nat.Prime l := by
  intro l hl hl' pl
  obtain ⟨r, hr, pr, gap⟩ := prime_before_gap (p + q) l
  let n := r + l - (p + q)
  have heq : p + (q + n) = r + l := by unfold n; omega
  have has : hasSplit p (q + n) := ⟨l, r, hl', by omega, pl, pr⟩
  have none : ¬ hasSplit u (v + n) := by
    rintro ⟨a, b, ha, hab, _, pb⟩
    exact gap b (by omega) (by omega) pb
  exact (same n).mpr none has

/- New results. Allow the collision times and the common configuration to
   depend on the length of the appended suffix. -/
theorem Spec.extensible_collision (S : Spec M start e z) {u v : ℕ}
    (hp : 1 ≤ p) (hq : 2 ≤ q) (hu : 1 ≤ u) (hv : 2 ≤ v)
    (meet : ∀ n : ℕ, ∃ a b d, run M (pair e p (q + n)) a = some d ∧
      run M (pair e u (v + n)) b = some d) :
    p + q = u + v ∧ ∀ l : ℕ, min p u < l → l ≤ max p u → ¬ Nat.Prime l := by
  have same (n s : ℕ) :
      (∃ t, run M (pair e p (q + n)) t = some (output z s)) ↔
      (∃ t, run M (pair e u (v + n)) t = some (output z s)) := by
    obtain ⟨_, _, _, h, g⟩ := meet n
    exact (terminal_transfer h (S.halt _)).trans (terminal_transfer g (S.halt _)).symm
  have sum : p + q = u + v := by
    obtain ⟨n, g⟩ := S.flat_extension hp hq
    obtain ⟨m, f⟩ := S.flat_extension hu hv
    obtain ⟨_, g'⟩ := (same n _).mp g
    obtain ⟨_, f'⟩ := (same m _).mpr f
    obtain ⟨_, _, _, _, hi, _, hz⟩ := S.terminal hu (by omega : 2 ≤ v + n) g' (S.halt _)
    obtain ⟨_, _, _, _, hj, _, hw⟩ := S.terminal hp (by omega : 2 ≤ q + m) f' (S.halt _)
    have := output_injective z hz
    have := output_injective z hw
    omega
  have splits (n : ℕ) : ¬ hasSplit p (q + n) ↔ ¬ hasSplit u (v + n) := by
    rw [S.flat_iff hp (by omega : 2 ≤ q + n), S.flat_iff hu (by omega : 2 ≤ v + n),
      show p + (q + n) = u + (v + n) by omega]
    exact same n _
  refine ⟨sum, ?_⟩
  intro l hl hl'
  by_cases le : u ≤ p
  · exact no_crossing_prime sum splits l (by omega) (by omega)
  · exact no_crossing_prime sum.symm (fun n => (splits n).symm) l (by omega) (by omega)

/- A ray has a finite left block and a right block extending forever. -/
def ray (e : Fin k) (p : ℕ) : Config k :=
  (e, fun i => decide (0 ≤ i ∧ i ≠ (p : ℤ) + 1))

def cut (c : Config k) (R : ℤ) : Config k :=
  (c.1, fun i => if i ≤ R then c.2 i else false)

theorem cut_ray (e : Fin k) (p q : ℕ) :
    cut (ray e p) ((p : ℤ) + q + 2) = pair e p q := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [cut, ray, pair]
    split
    · rw [decide_eq_decide]
      omega
    · symm
      apply decide_eq_false
      omega

def offset (M : Machine k) (c : Config k) : ℤ :=
  match if c.2 0 then (M c.1).2 else (M c.1).1 with
  | none => 0
  | some (_,r,_) => if r then 1 else -1

theorem offset_le (M : Machine k) (c : Config k) : offset M c ≤ 1 := by
  unfold offset
  split
  · decide
  · split <;> decide

theorem cut_stop {R : ℤ} (hR : 0 ≤ R) (h : step M c = none) :
    step M (cut c R) = none := by
  simp only [step, Option.map_eq_none_iff] at h
  simp [step, cut, hR, h]

theorem cut_step {R : ℤ} (hR : 0 ≤ R) (h : step M c = some d) :
    step M (cut c R) = some (cut d (R - offset M c)) ∧
    offset M (cut c R) = offset M c := by
  have read : (cut c R).2 0 = c.2 0 := by simp [cut, hR]
  constructor
  · unfold step at h ⊢
    obtain ⟨⟨bit,dir,s⟩, hm, eq⟩ := Option.map_eq_some_iff.mp h
    subst d
    apply Option.map_eq_some_iff.mpr
    refine ⟨(bit,dir,s), ?_, ?_⟩
    · rw [read]
      exact hm
    apply Prod.ext
    · rfl
    funext i
    simp only [offset, hm, cut]
    split_ifs <;> first | rfl | omega
  · unfold offset
    rw [read]
    rfl

/- h records net displacement from the original head. -/
inductive Walk (M : Machine k) (c : Config k) : ℕ → ℤ → Config k → Prop where
  | zero : Walk M c 0 0 c
  | next {t : ℕ} {h : ℤ} {x y : Config k} :
    Walk M c t h x → step M x = some y → Walk M c (t+1) (h + offset M x) y

variable {h j R : ℤ}

theorem Walk.eval (w : Walk M c a h d) : run M c a = some d := by
  induction w with
  | zero => rfl
  | @next t h x y w g ih =>
    change (run M c t).bind (step M) = some y
    rw [ih]
    exact g

theorem Walk.bound (w : Walk M c a h d) : h ≤ (a : ℤ) := by
  induction w with
  | zero => simp
  | @next t h x y w g ih =>
    have := offset_le M x
    omega

theorem Walk.cut_of_bounds (w : Walk M c a h d)
    (hb : ∀ t i x, t < a → Walk M c t i x → Walk M (cut c R) t i (cut x (R-i)) → i ≤ R) :
    Walk M (cut c R) a h (cut d (R-h)) := by
  induction w with
  | zero =>
    rw [sub_zero]
    exact .zero
  | @next t h x y w g ih =>
    have prev := ih (fun b i f lt => hb b i f (by omega))
    have le := hb t h x (by omega) w prev
    obtain ⟨hs, ho⟩ := cut_step (show 0 ≤ R - h by omega) g
    have next := prev.next hs
    rw [ho, show R - h - offset M x = R - (h + offset M x) by omega] at next
    exact next

theorem Walk.specialize (w : Walk M (ray e p) a h d)
    (ha : a ≤ p + q + 2) :
    run M (pair e p q) a = some (cut d ((p : ℤ) + q + 2 - h)) := by
  have g := w.cut_of_bounds (R := (p : ℤ) + q + 2) (by
    intro t i x lt w' _
    have := w'.bound
    omega)
  rw [cut_ray] at g
  exact g.eval

/- Ray snapshots can coincide only at the same absolute displacement,
   and only if there is no prime between their initial left parameters. -/
theorem Spec.ray_collision (S : Spec M start e z) {u : ℕ} (hp : 1 ≤ p) (hu : 1 ≤ u)
    (w : Walk M (ray e p) a h d) (g : Walk M (ray e u) b j d) :
    h = j ∧ (p = u → a = b) ∧
      ∀ l : ℕ, min p u < l → l ≤ max p u → ¬ Nat.Prime l := by
  let L : ℤ := a + (b : ℤ) + p + u + 6 - min h j
  let q := (L + h - p - 2).toNat
  let v := (L + j - u - 2).toNat
  have hq : 2 ≤ q ∧ a ≤ p + q + 2 ∧ (p : ℤ) + q + 2 - h = L := by
    unfold q L
    omega
  have hv : 2 ≤ v ∧ b ≤ u + v + 2 ∧ (u : ℤ) + v + 2 - j = L := by
    unfold v L
    omega
  have w' (n : ℕ) : run M (pair e p (q+n)) a = some (cut d (L+n)) := by
    rw [w.specialize (by omega : a ≤ p + (q+n) + 2)]
    rw [show (p : ℤ) + (↑(q+n) : ℤ) + 2 - h = L + n by omega]
  have g' (n : ℕ) : run M (pair e u (v+n)) b = some (cut d (L+n)) := by
    rw [g.specialize (by omega : b ≤ u + (v+n) + 2)]
    rw [show (u : ℤ) + (↑(v+n) : ℤ) + 2 - j = L + n by omega]
  obtain ⟨sum, gap⟩ := S.extensible_collision hp hq.1 hu hv.1 (fun n => ⟨a,b,_,w' n,g' n⟩)
  refine ⟨by omega, ?_, gap⟩
  intro eq
  have eq' : q = v := by omega
  subst u
  have gf := g' 0
  rw [← eq'] at gf
  exact S.no_repeat (.inr ⟨p,q,hp,hq.1,rfl⟩) (w' 0) gf

theorem cut_output_bound {s : ℕ} (hs : 1 ≤ s) (eq : cut d R = output z s) :
    (s : ℤ) ≤ R := by
  by_contra! lt
  have h1 : (cut d R).2 s = true := by
    rw [eq]
    apply decide_eq_true
    omega
  simp [cut, lt.not_ge] at h1

/- A terminal step on an infinite ray would impose a compatible family
   of terminal tapes on every sufficiently long finite right block. -/
theorem Spec.ray_live (S : Spec M start e z) (hp : 2 ≤ p)
    (w : Walk M (ray e p) a h d) : step M d ≠ none := by
  intro dead
  obtain ⟨n, flat⟩ := S.flat_extension (show 1 ≤ p by omega) (show 2 ≤ a + 2 by omega)
  let q := a + 2 + n
  have hq : 2 ≤ q ∧ a ≤ q := by unfold q; omega
  let R := (p : ℤ) + q + 2 - h
  have bound := w.bound
  have hR : 0 ≤ R := by unfold R; omega
  have cutrun (m : ℕ) : run M (pair e p (q + m)) a = some (cut d (R + m)) := by
    rw [w.specialize (show a ≤ p + (q + m) + 2 by omega)]
    rw [show (p : ℤ) + (↑(q + m) : ℤ) + 2 - h = R + m by unfold R; omega]
  have base : cut d R = output z (p+q) := by
    obtain ⟨t,ht⟩ := flat
    exact (unique_halt (w.specialize (show a ≤ p+q+2 by omega)) ht
      (cut_stop hR dead) (S.halt _)).2
  obtain ⟨r, hr, prime⟩ := Nat.exists_infinite_primes (p + q + R.toNat + 1)
  let m := r + 2 - (p + q)
  have large : p + (q + m) = r + 2 ∧ R < (p : ℤ) + (↑(q + m) : ℤ) := by
    unfold m
    omega
  obtain ⟨s, _, _, _, hs, _, hz⟩ := S.terminal (show 1 ≤ p by omega)
    (show 2 ≤ q + m by omega) (cutrun m) (cut_stop (by omega) dead)
  have lim := cut_output_bound (by omega : 1 ≤ s + 1) hz
  have top : R ≤ (p : ℤ) + q := by
    by_contra! lt
    have h0 : (cut d R).2 R = false := by
      rw [base]
      apply decide_eq_false
      omega
    have h1 : (cut d (R + m)).2 R = true := by
      rw [hz]
      apply decide_eq_true
      omega
    simp [cut] at h0
    simp [cut, (show R ≤ R + (m : ℤ) by omega), h0] at h1
  have eq : s + 1 = p + (q + m) := by omega
  have hv : ∃ t, run M (pair e p (q + m)) t = some (output z (p + (q + m))) := by
    refine ⟨a, ?_⟩
    rw [cutrun, hz, eq]
  exact (S.flat_iff (show 1 ≤ p by omega) (show 2 ≤ q + m by omega)).mpr hv
    ⟨2, r, hp, by omega, Nat.prime_two, prime⟩

theorem Spec.ray_total (S : Spec M start e z) (hp : 2 ≤ p) (t : ℕ) :
    ∃ i x, Walk M (ray e p) t i x := by
  induction t with
  | zero => exact ⟨_, _, .zero⟩
  | succ t ih =>
    obtain ⟨i, x, w⟩ := ih
    cases g : step M x with
    | none => exact (S.ray_live hp w g).elim
    | some y => exact ⟨_, _, w.next g⟩

def outputRay (stop : Fin k) : Config k :=
  (stop, fun i => decide (i = -1 ∨ 1 ≤ i))

/- The exceptional ray p=1 may already halt. Its exact configuration and
   absolute displacement are then both determined by the boundary rule. -/
theorem Spec.ray_boundary (S : Spec M start e z)
    (w : Walk M (ray e 1) a h d) (dead : step M d = none) :
    h = 2 ∧ d = outputRay z := by
  have bound := w.bound
  have agrees (q : ℕ) (ha : a ≤ q) (hq : 2 ≤ q) :
      cut d ((1 : ℤ) + q + 2 - h) = output z (q+1) := by
    obtain ⟨_, _, out⟩ := S.boundary q hq
    have g := w.specialize (by omega : a ≤ 1 + q + 2)
    exact (unique_halt g out (cut_stop (by omega) dead) (S.halt _)).2
  have eq : h = 2 := by
    let q := a + 2
    have g := agrees q (by unfold q; omega) (by unfold q; omega)
    have g' := agrees (q+1) (by unfold q; omega) (by unfold q; omega)
    have le := cut_output_bound (by omega : 1 ≤ q+1) g
    by_contra ne
    have same : (cut d (1 + (q : ℤ) + 2 - h)).2 ((q : ℤ) + 2) =
        (cut d (1 + ↑(q+1) + 2 - h)).2 ((q : ℤ) + 2) := by
      simp only [cut]
      split_ifs <;> first | rfl | omega
    rw [g, g'] at same
    simp only [output, decide_eq_decide] at same
    omega
  refine ⟨eq, ?_⟩
  apply Prod.ext
  · have fst := congrArg Prod.fst (agrees (a+2) (by omega) (by omega))
    exact fst
  · funext i
    let q := a + 2 + i.toNat
    have g := congrArg (fun x : Config k => x.2 i)
      (agrees q (by unfold q; omega) (by unfold q; omega))
    have hi : i ≤ 1 + (q : ℤ) + 2 - h := by unfold q; omega
    simp only [cut, hi, ↓reduceIte] at g
    rw [g]
    simp only [output, outputRay, decide_eq_decide]
    omega

theorem Walk.cross (w : Walk M c a h d) (hr : 0 ≤ R) (lt : R < h) :
    ∃ t x, t ≤ a ∧ Walk M c t (R + 1) x := by
  induction w with
  | zero => omega
  | @next t i x y w g ih =>
    by_cases past : R < i
    · obtain ⟨b, f, le, wb⟩ := ih past
      exact ⟨b, f, by omega, wb⟩
    have h1 := offset_le M x
    rw [show R + 1 = i + offset M x by omega]
    exact ⟨_, _, le_rfl, w.next g⟩

/- Every terminating finite run from p,q ≥ 2 must visit the first zero
   strictly beyond the right block. No conjecture about even sums is used. -/
theorem Spec.read_beyond_end (S : Spec M start e z) (hp : 2 ≤ p)
    (live : run M (pair e p q) a = some d) (dead : step M d = none) :
    ∃ t x, t ≤ a ∧ Walk M (pair e p q) t ((p : ℤ) + q + 3) x := by
  obtain ⟨h, y, w⟩ := S.ray_total hp (a + 1)
  by_contra! no
  have g := w.cut_of_bounds (R := (p : ℤ) + q + 2) (by
    intro t i x lt _ prefixWalk
    rw [cut_ray] at prefixWalk
    by_contra! past
    obtain ⟨b, f, le, wf⟩ := prefixWalk.cross (by omega) past
    rw [show (p : ℤ) + q + 2 + 1 = (p : ℤ) + q + 3 by omega] at wf
    exact no b f (by omega) wf)
  rw [cut_ray] at g
  have := before_halt g.eval live dead
  omega

theorem Spec.ray_unbounded (S : Spec M start e z) (hp : 2 ≤ p) (B : ℤ) :
    ∃ a h d, Walk M (ray e p) a h d ∧ B < h := by
  by_contra! bounded
  obtain ⟨n, a, ha⟩ := S.flat_extension (show 1 ≤ p by omega)
    (show 2 ≤ B.toNat + 2 by omega)
  obtain ⟨h, y, w⟩ := S.ray_total hp (a + 1)
  have g := w.cut_of_bounds (R := (p : ℤ) + ↑(B.toNat + 2 + n) + 2) (by
    intro t i x _ wt _
    have := bounded t i x wt
    omega)
  rw [cut_ray] at g
  have := before_halt g.eval ha (S.halt _)
  omega

/- A sweep through unmarked ones that forgets the left block is impossible.
   This forbids entry/1 = 0Rentry for any number of states. -/
theorem Spec.no_entry_erase_loop (S : Spec M start e z) :
    (M e).2 ≠ some (false, true, e) := by
  intro he
  have step2 : step M (ray e 2) = some (ray e 1) := by
    have read : (ray e 2).2 0 = true := by rfl
    unfold step
    rw [read]
    change (M e).2.map _ = _
    rw [he]
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    change (if i + 1 = 0 then false else (ray e 2).2 (i+1)) = (ray e 1).2 i
    simp only [ray]
    split
    · symm
      apply decide_eq_false
      omega
    · rw [decide_eq_decide]
      omega
  have g := (Walk.zero (M := M) (c := ray e 2)).next step2
  have bad := (S.ray_collision (show 1 ≤ 2 by omega) le_rfl g .zero).2.2
  exact bad 2 (by decide) (by decide) Nat.prime_two

/- The text between the two markers is the exact frozen statement, SHA-256
   cc7582eb931341ebb0646ff4eae47217e23c850d330dc96aa3d97f8628ad215c. -/
def Frozen18 : Prop := (
-- BEGIN FROZEN
let Config := fun k : ℕ => Fin k × (ℤ → Bool)
let Move := fun k : ℕ => Bool × Bool × Fin k
let Row := fun k : ℕ => Option (Move k) × Option (Move k)
let Machine := fun k : ℕ => Fin k → Row k
let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)
let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t
let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
  ∃ t : ℕ, 0 < t ∧ run M c t = some d
let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
∃ (M : Machine 18) (entry stop : Fin 18),
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none
-- END FROZEN
)

def FrozenWitness (M : Machine 18) (entry stop : Fin 18) : Prop :=
  entry ≠ stop ∧
  reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
  pairRules M entry ∧
  (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
  ∀ n : ℕ, step M (output stop n) = none

/- Kernel definitional equality checks the complete local machine semantics. -/
theorem frozen_by_witness :
    Frozen18 = (∃ (M : Machine 18) (entry stop : Fin 18), FrozenWitness M entry stop) := rfl

theorem witness_spec (M : Machine 18) (entry stop : Fin 18) :
    FrozenWitness M entry stop ↔ Spec M 0 entry stop := by
  constructor
  · rintro ⟨a, b, c, d, f⟩
    exact ⟨a, b, c, d, f⟩
  · intro S
    exact ⟨S.sep, S.boot, S.rules, S.boundary, S.halt⟩

theorem frozen_spec :
    Frozen18 ↔ ∃ (M : Machine 18) (entry stop : Fin 18), Spec M 0 entry stop := by
  rw [frozen_by_witness]
  simp only [witness_spec]

theorem frozen_ray (M : Machine 18) (entry stop : Fin 18)
    (w : FrozenWitness M entry stop) {p : ℕ} (hp : 2 ≤ p) :
    (∀ t, ∃ h d, Walk M (ray entry p) t h d) ∧
    (∀ B : ℤ, ∃ t h d, Walk M (ray entry p) t h d ∧ B < h) ∧
    (∀ a b h j d, Walk M (ray entry p) a h d → Walk M (ray entry p) b j d → a = b) := by
  have S := (witness_spec M entry stop).mp w
  refine ⟨S.ray_total hp, S.ray_unbounded hp, ?_⟩
  intro a b h j d w₁ w₂
  exact (S.ray_collision (by omega : 1 ≤ p) (by omega : 1 ≤ p) w₁ w₂).2.1 rfl

#print axioms Spec.extensible_collision
#print axioms Spec.ray_collision
#print axioms Spec.ray_live
#print axioms Spec.ray_total
#print axioms Spec.ray_boundary
#print axioms Spec.read_beyond_end
#print axioms Spec.ray_unbounded
#print axioms Spec.no_entry_erase_loop
#print axioms frozen_spec
#print axioms frozen_ray

end GoldbachRay

/-! Complete criterion for intersection of trajectories starting at the same sum.
No lower bound on the number of states is assumed. -/
namespace GoldbachRay
variable {k : ℕ} {M : Machine k} {start e z : Fin k} {p q u v : ℕ}

def intersectAt (M : Machine k) (c d : Config k) : Prop :=
  ∃ a b w, run M c a = some w ∧ run M d b = some w

theorem Spec.lift_sum (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hs : hasSplit p q) : reaches M (pair e p q) (pair e (p + q) 2) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    obtain ⟨l,r,hl,he,pl,pr⟩ := hs
    have := pl.two_le
    have hp2 : 2 ≤ p := by omega
    by_cases both : Nat.Prime p ∧ Nat.Prime q
    · exact (S.rules p q hp2 hq).1 both
    have hne : l ≠ p := by
      intro g
      have h : r = q := by omega
      subst l r
      exact both ⟨pl,pr⟩
    have sub : hasSplit (p - 1) (q + 1) := ⟨l, r, by omega, by omega, pl, pr⟩
    have path := ih (p-1) (by omega) (q := q+1) (by omega) (by omega) sub
    rw [show p-1+(q+1) = p+q by omega] at path
    exact ((S.rules p q hp2 hq).2 both).trans path

theorem Spec.same_sum_iff (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hs : p + q = u + v) :
    intersectAt M (pair e p q) (pair e u v) ↔ (hasSplit p q ↔ hasSplit u v) := by
  classical
  constructor
  · rintro ⟨a, b, w, ha, hb⟩
    have g := S.flat_iff hp hq
    have f := S.flat_iff hu hv
    rw [hs] at g
    have h := g.trans (((terminal_transfer ha (S.halt (u+v))).trans
      (terminal_transfer hb (S.halt (u+v))).symm).trans f.symm)
    exact ⟨fun h₁ => Classical.byContradiction (fun h₂ => (h.mpr h₂) h₁),
           fun h₂ => Classical.byContradiction (fun h₁ => (h.mp h₁) h₂)⟩
  · intro equiv
    by_cases split : hasSplit p q
    · obtain ⟨a, _, ha⟩ := S.lift_sum hp hq split
      obtain ⟨b, _, hb⟩ := S.lift_sum hu hv (equiv.mp split)
      rw [hs] at ha
      exact ⟨a,b,_,ha,hb⟩
    · obtain ⟨a,ha⟩ := (S.flat_iff hp hq).mp split
      obtain ⟨b,hb⟩ := (S.flat_iff hu hv).mp (mt equiv.mpr split)
      rw [hs] at ha
      exact ⟨a,b,_,ha,hb⟩

#print axioms Spec.lift_sum
#print axioms Spec.same_sum_iff
end GoldbachRay


namespace GoldbachRay
variable {k : ℕ} {M : Machine k} {start e z : Fin k} {p q u v : ℕ}
variable {c d f : Config k}

theorem Spec.odd_round (S : Spec M start e z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ho : (p + q) % 2 = 1) :
    reaches M (pair e p q)
      (if Nat.Prime (p + q - 2) then pair e (p + q) 2 else pair e 1 (p + q - 1)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases h : Nat.Prime p ∧ Nat.Prime q
    · have hx : p = 2 ∨ q = 2 := by
        have := h.1.eq_two_or_odd
        have := h.2.eq_two_or_odd
        omega
      have prime : Nat.Prime (p + q - 2) := by
        rcases hx with eq | eq
        · rw [show p + q - 2 = q by omega]
          exact h.2
        · rw [show p + q - 2 = p by omega]
          exact h.1
      rw [ite_eq_left prime]
      exact (S.rules p q hp hq).1 h
    have shift := (S.rules p q hp hq).2 h
    by_cases eq : p = 2
    · have hn : ¬ Nat.Prime (p + q - 2) := by
        rw [show p + q - 2 = q by omega]
        exact fun hq' => h ⟨eq.symm ▸ Nat.prime_two, hq'⟩
      rw [ite_eq_right hn, show p + q - 1 = q + 1 by omega]
      rwa [show p - 1 = 1 by omega] at shift
    have heq : p - 1 + (q + 1) = p + q := by omega
    have g := ih (p - 1) (by omega) (q := q + 1) (by omega) (by omega) (by omega)
    rw [heq] at g
    exact shift.trans g

theorem nonprime_within_three {n : ℕ} (hn : 5 ≤ n) :
    ∃ j : ℕ, j ≤ 3 ∧ ¬ Nat.Prime (n + 2 * j - 2) := by
  by_contra! hall
  have h3 (x : ℕ) (hx : 5 ≤ x) (prime : Nat.Prime x) : ¬ 3 ∣ x := by
    intro h
    have := (Nat.dvd_prime prime).mp h
    omega
  have p1 := h3 _ (by omega : 5 ≤ n + 2 * 1 - 2) (hall 1 (by omega))
  have p2 := h3 _ (by omega : 5 ≤ n + 2 * 2 - 2) (hall 2 (by omega))
  have p3 := h3 _ (by omega : 5 ≤ n + 2 * 3 - 2) (hall 3 (by omega))
  omega

theorem Spec.odd_terminate_by (S : Spec M start e z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ho : (p + q) % 2 = 1) {j : ℕ} (hj : ¬ Nat.Prime (p + q + 2 * j - 2)) :
    ∃ i ≤ j, ¬ Nat.Prime (p + q + 2 * i - 2) ∧
      (∀ r < i, Nat.Prime (p + q + 2 * r - 2)) ∧
      reaches M (pair e p q) (output z (p + q + 2 * i)) := by
  induction j using Nat.strong_induction_on generalizing p q with
  | ind j ih =>
    have h := S.odd_round hp hq ho
    by_cases prime : Nat.Prime (p + q - 2)
    · rw [ite_eq_left prime] at h
      have pos : 0 < j := by
        by_contra! small
        apply hj
        rwa [show p + q + 2 * j - 2 = p + q - 2 by omega]
      have hn : ¬ Nat.Prime (p + q + 2 + 2 * (j - 1) - 2) := by
        rwa [show p + q + 2 + 2 * (j - 1) - 2 = p + q + 2 * j - 2 by omega]
      obtain ⟨i, hi, stop, prev, g⟩ :=
        ih (j - 1) (by omega) (p := p + q) (q := 2) (by omega) le_rfl (by omega) hn
      refine ⟨i + 1, by omega, ?_, ?_, ?_⟩
      · rwa [show p + q + 2 * (i + 1) = p + q + 2 + 2 * i by omega]
      · intro r hr
        by_cases eq : r = 0
        · rwa [show p + q + 2 * r - 2 = p + q - 2 by omega]
        rw [show p + q + 2 * r = p + q + 2 + 2 * (r - 1) by omega]
        exact prev (r - 1) (by omega)
      · rw [show p + q + 2 * (i + 1) = p + q + 2 + 2 * i by omega]
        exact h.trans g
    · rw [ite_eq_right prime] at h
      refine ⟨0, Nat.zero_le _, by simpa using prime, fun r hr => by omega, ?_⟩
      rw [show p + q + 2 * 0 = p + q - 1 + 1 by omega]
      exact h.trans (S.boundary _ (by omega))

/- Exact odd-sum output, with at most three successful merges. -/
theorem Spec.odd_terminal (S : Spec M start e z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ho : (p + q) % 2 = 1) :
    ∃ i ≤ 3, ¬ Nat.Prime (p + q + 2 * i - 2) ∧
      (∀ r < i, Nat.Prime (p + q + 2 * r - 2)) ∧
      reaches M (pair e p q) (output z (p + q + 2 * i)) := by
  obtain ⟨j, hj, hn⟩ := nonprime_within_three (show 5 ≤ p + q by omega)
  obtain ⟨i, hi, rest⟩ := S.odd_terminate_by hp hq ho hn
  exact ⟨i, hi.trans hj, rest⟩



theorem intersectAt.swap (hi : intersectAt M c d) : intersectAt M d c := by
  obtain ⟨a,b,w,h,g⟩ := hi
  exact ⟨b,a,w,g,h⟩

theorem Spec.if_odd (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (hi : intersectAt M (pair e p q) (pair e u v))
    (ho : (p+q)%2 = 1) : (u+v)%2 = 1 := by
  have exit : ∃ i, reaches M (pair e p q) (output z (p+q+2*i)) := by
    by_cases h : p = 1
    · subst p
      exact ⟨0, by simpa only [Nat.mul_zero, Nat.add_zero, Nat.add_comm 1 q] using S.boundary q hq⟩
    obtain ⟨i,_,_,_,g⟩ := S.odd_terminal (by omega : 2 ≤ p) hq ho
    exact ⟨i,g⟩
  obtain ⟨i,j,_,hj⟩ := exit
  obtain ⟨a,b,w,ha,hb⟩ := hi
  have hw := (terminal_transfer ha (S.halt (p+q+2*i))).mp ⟨j,hj⟩
  obtain ⟨t,ht⟩ := (terminal_transfer hb (S.halt (p+q+2*i))).mpr hw
  obtain ⟨_,_,_,_,he,_,hz⟩ := S.terminal hu hv ht (S.halt _)
  have := output_injective z hz
  omega

theorem along_run (move : reaches M c f) :
    intersectAt M c d ↔ intersectAt M f d := by
  obtain ⟨t,_,ht⟩ := move
  constructor
  · rintro ⟨a,b,w,ha,hb⟩
    rcases le_total t a with h | h
    · exact ⟨_,_,_,run_tail ht ha h,hb⟩
    refine ⟨0, b+(t-a), f, rfl, ?_⟩
    rw [run_add, hb]
    exact run_tail ha ht h
  · rintro ⟨a,b,w,ha,hb⟩
    refine ⟨t+a,b,w,?_,hb⟩
    rw [run_add,ht]
    exact ha

/-- When the sums differ by 2r, climb r successful rounds on the smaller
input, then compare whether a split is available at the common sum. -/
def compatible : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | 0, p,q,u,v => (hasSplit p q ↔ hasSplit u v)
  | r+1, p,q,u,v => hasSplit p q ∧ compatible r (p+q) 2 u v

theorem Spec.by_gap (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hu : 1 ≤ u) (hv : 2 ≤ v) {r : ℕ} (h : p+q+2*r=u+v) :
    intersectAt M (pair e p q) (pair e u v) ↔ compatible r p q u v := by
  induction r generalizing p q with
  | zero => exact S.same_sum_iff hp hq hu hv (by omega)
  | succ r ih =>
    rw [compatible]
    have tail := ih (p := p+q) (q := 2) (by omega) le_rfl (by omega)
    constructor
    · intro meet
      have split : hasSplit p q := by
        by_contra no
        obtain ⟨a,b,w,ha,hb⟩ := meet
        have hw := (terminal_transfer ha (S.halt _)).mp ((S.flat_iff hp hq).mp no)
        obtain ⟨t,ht⟩ := (terminal_transfer hb (S.halt _)).mpr hw
        obtain ⟨_,_,_,_,he,_,hz⟩ := S.terminal hu hv ht (S.halt _)
        have := output_injective z hz
        omega
      exact ⟨split, tail.mp ((along_run (S.lift_sum hp hq split)).mp meet)⟩
    · rintro ⟨split,next⟩
      exact (along_run (S.lift_sum hp hq split)).mpr (tail.mpr next)

theorem Spec.intersection_iff (S : Spec M start e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hu : 1 ≤ u) (hv : 2 ≤ v) (h : p+q ≤ u+v) :
    intersectAt M (pair e p q) (pair e u v) ↔
      ((p+q)%2=(u+v)%2 ∧ compatible ((u+v-(p+q))/2) p q u v) := by
  constructor
  · intro meet
    have a := S.if_odd hp hq hu hv meet
    have b := S.if_odd hu hv hp hq meet.swap
    have same : (p+q)%2=(u+v)%2 := by omega
    exact ⟨same,(S.by_gap hp hq hu hv (r := (u+v-(p+q))/2) (by omega)).mp meet⟩
  · rintro ⟨same,ok⟩
    exact (S.by_gap hp hq hu hv (r := (u+v-(p+q))/2) (by omega)).mpr ok

#print axioms Spec.intersection_iff
end GoldbachRay

/-! ## PrimeStretch -/

/-!
Arithmetic and counting parts of the crossing-sequence obstruction.
The Glue section below proves the pasting argument for actual runs.
-/
namespace GoldbachRay.Pump
variable {k p q d t : ℕ} {M : Machine k} {s e z : Fin k}

/-- Adding any positive multiple of (p+q)! to q prevents all
admissible prime decompositions with left summand at most p. -/
theorem block (hq : 2 ≤ q) (ht : 0 < t) :
    ¬ hasSplit p (q + (p+q).factorial * t) := by
  rintro ⟨l,r,hl,eq,_,hr⟩
  let m := p+q-l
  have hm : 2 ≤ m := by unfold m; omega
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (show 0 < m by omega) (show m ≤ p+q by unfold m; omega)
  have pos := Nat.factorial_pos (p+q)
  have pa : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega, Nat.mul_zero] at ha
    omega
  have he : r = m*(1+a*t) := by
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←ha]
    unfold m
    omega
  rw [he] at hr
  exact Nat.not_prime_mul (by omega) (by have := Nat.mul_pos pa ht; omega) hr

def visit (M : Machine k) (c g : Config k) : Prop := ∃ a, run M c a = some g

theorem forced (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q) (ht : 0 < t)
    {c : Config k} (h : visit M (pair e p (q+(p+q).factorial*t)) c) :
    visit M c (output z (p+(q+(p+q).factorial*t))) := by
  obtain ⟨a,ha⟩ := h
  exact (terminal_transfer ha (S.halt _)).mp
    ((S.flat_iff hp (by omega : 2 ≤ q+(p+q).factorial*t)).mp (block hq ht))

/-- A repeated piece lying outside the output cannot survive two pump lengths. -/
theorem no_constant (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q) (hd : 0 < d)
    (goal : Config k) :
    ¬ ∀ n : ℕ, visit M (pair e p (q+n*d)) goal := by
  intro h
  have f := forced S hp hq hd (h (p+q).factorial)
  have g := forced S hp hq (show 0 < 2*d by omega) (by
    rw [← Nat.mul_assoc]; exact h ((p+q).factorial*2) : visit M _ goal)
  obtain ⟨a,ha⟩ := f
  obtain ⟨b,hb⟩ := g
  have := output_injective z (unique_halt ha hb (S.halt _) (S.halt _)).2
  have : (p+q).factorial * d < (p+q).factorial * (2*d) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (Nat.factorial_pos _)
  omega

/-- A repeated piece within either block of the desired output increases
its sum at the same rate as the input sum. The difference of two is impossible. -/
theorem no_growth (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q) (hd : 0 < d) :
    ¬ ∀ n : ℕ, ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧ a+b = p+(q+n*d)+2 ∧
      visit M (pair e p (q+n*d)) (pair e a b) := by
  intro h
  obtain ⟨a,b,ha,hb,g,hv⟩ := h (p+q).factorial
  obtain ⟨m,hm⟩ := forced S hp hq hd hv
  obtain ⟨r,i,_,_,eq,_,out⟩ := S.terminal ha hb hm (S.halt _)
  have := output_injective z out
  omega

/-- For fixed region and short word the pair must uniquely identify a cut.
The second hypothesis is the counting identity that each step crosses one edge. -/
theorem lower {n K : ℕ} (words : Fin q → List (Fin k)) (zone : Fin q → Fin 4)
    (inject : Function.Injective (fun i => (zone i,words i)))
    (time : ∑ i, (words i).length ≤ n) :
    K * (q - 4 * ∑ j ∈ Finset.range K, k^j) ≤ n := by
  classical
  let F := (Finset.univ : Finset (Fin q)).filter fun i => (words i).length < K
  let enc : (i : ↥F) → Fin 4 × (Σ j : Fin K, Fin j.val → Fin k) :=
    fun i => (zone i.val, ⟨⟨(words i.val).length,(Finset.mem_filter.mp i.property).2⟩,
      (words i.val).get⟩)
  have hi : Function.Injective enc := by
    intro i j e
    have dec := congrArg (fun z : Fin 4 × (Σ j : Fin K, Fin j.val → Fin k) =>
      (z.1,List.ofFn z.2.2)) e
    apply Subtype.ext
    apply inject
    simpa only [enc,List.ofFn_get] using dec
  have bound := Fintype.card_le_of_injective enc hi
  simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fun,
    Fintype.card_fin] at bound
  rw [← Fin.sum_univ_eq_sum_range (fun i => k^i) K]
  have num : q - 4 * ∑ i : Fin K, k^i.val ≤
      ((Finset.univ : Finset (Fin q)) \ F).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    exact Nat.sub_le_sub_left bound _
  refine le_trans (Nat.mul_le_mul_left K num) (le_trans ?_ time)
  rw [Nat.mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.univ \ F))
    (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro i h
  exact le_of_not_gt (fun lt => (Finset.mem_sdiff.mp h).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩))
#print axioms block
#print axioms no_constant
#print axioms no_growth
#print axioms lower
/-- This explicit interface states what cutting and pasting needs to supply.
Each repeated word gives a positive period and one of two effects on the target. -/
def Glue (M : Machine k) (e : Fin k) (p q : ℕ)
    (words : Fin q → List (Fin k)) (zone : Fin q → Fin 4) : Prop :=
  ∀ i j, i ≠ j → zone i = zone j → words i = words j →
  ∃ d : ℕ, 0 < d ∧
    ((∀ n : ℕ, visit M (pair e p (q+n*d)) (pair e (p+q) 2)) ∨
     (∀ n : ℕ, ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧ a+b = p+(q+n*d)+2 ∧
       visit M (pair e p (q+n*d)) (pair e a b)))

theorem via_glue {n K : ℕ} (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (words : Fin q → List (Fin k)) (zone : Fin q → Fin 4)
    (glue : Glue M e p q words zone)
    (time : ∑ i, (words i).length ≤ n) :
    K * (q - 4 * ∑ j ∈ Finset.range K, k^j) ≤ n := by
  apply lower words zone _ time
  intro i j he
  by_contra hn
  obtain ⟨d,hd,g | g⟩ := glue i j hn (congrArg Prod.fst he) (congrArg Prod.snd he)
  · exact no_constant S hp hq hd _ g
  · exact no_growth S hp hq hd g

#print axioms via_glue
end GoldbachRay.Pump

/-! ## Glue -/

/-!
Finite crossing sequences and the lower bound for prime updates.
The proof uses the preceding PrimeStretch and Ray sections. The argument permits a finite hit at any displacement.

A frame uses absolute positions. The edge labelled j is between j and j+1.
The path prefix operator records the state *after* crossing. When the two
source heads are on the same side, their crossing directions are determined
by that side. No durations or directions need to be added to the alphabet.
-/

namespace GoldbachRay.Pump.Paste

variable {k : ℕ} {M : Machine k} {i j : ℤ}

structure F (k : ℕ) where
  q : Fin k
  h : ℤ
  t : ℤ → Bool

def F.rel (x : F k) : Config k := (x.q, fun a => x.t (a+x.h))
def frame (c : Config k) (h : ℤ) : F k := ⟨c.1,h,fun a => c.2 (a-h)⟩

@[simp] theorem rel_frame (c : Config k) (h : ℤ) : (frame c h).rel = c := by
  simp [frame,F.rel]

variable {x y u v X Y : F k}
def Tick (M : Machine k) (x u : F k) : Prop :=
  ∃ (b r : Bool),
    (if x.t x.h then (M x.q).2 else (M x.q).1) = some (b,r,u.q) ∧
    u.h = x.h + (if r then 1 else -1) ∧
    ∀ a, u.t a = if a = x.h then b else x.t a

theorem Tick.unit (s : Tick M x u) : u.h=x.h+1 ∨ u.h=x.h-1 := by
  obtain ⟨_,r,_,hr,_⟩ := s
  cases r <;> simp at hr <;> omega

theorem Tick.away (s : Tick M x u) (a : ℤ) (ha : a ≠ x.h) : u.t a = x.t a := by
  obtain ⟨_,_,_,_,ht⟩ := s
  exact (ht a).trans (ite_eq_right ha)

theorem Tick.eval (s : Tick M x u) : step M x.rel = some u.rel := by
  obtain ⟨b,r,act,hh,ht⟩ := s
  apply Option.map_eq_some_iff.mpr
  refine ⟨(b,r,u.q), by simpa [F.rel] using act, Prod.ext rfl ?_⟩
  funext a
  change (if a + (if r then 1 else -1 : ℤ) = 0 then b
    else x.t (a + (if r then 1 else -1 : ℤ) + x.h)) = u.t (a + u.h)
  rw [ht,hh]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem to_tick {c d : Config k} (s : step M c = some d) (h : ℤ) :
    ∃ j, Tick M (frame c h) (frame d j) := by
  obtain ⟨⟨b,r,q⟩,act,g⟩ := Option.map_eq_some_iff.mp s
  subst d
  refine ⟨h + (if r then 1 else -1), b,r,by simpa [frame] using act,rfl,?_⟩
  intro a
  simp only [frame]
  simp only [show a - (h + (if r then 1 else -1 : ℤ)) + (if r then 1 else -1 : ℤ) = a-h by omega,
    sub_eq_zero]; rfl

abbrev W (k : ℕ) := ℤ → List (Fin k)
variable {w z : W k}

def add (x u : F k) (w : W k) : W k :=
  fun a => if (x.h ≤ a ↔ u.h ≤ a) then w a else u.q :: w a

inductive Path (M : Machine k) : F k → F k → W k → Prop
  | nil (x : F k) : Path M x x (fun _ => [])
  | cons {x u X : F k} {w : W k} : Tick M x u → Path M u X w → Path M x X (add x u w)

theorem Path.eval (s : Path M x X w) : visit M x.rel X.rel := by
  induction s with
  | nil => exact ⟨0,rfl⟩
  | cons t _ ih =>
    obtain ⟨n,g⟩ := ih
    refine ⟨1+n,?_⟩
    rw [run_add,show run _ _ 1 = _ from t.eval]
    exact g

def mix (j i : ℤ) (x y : F k) : F k :=
  ⟨if x.h ≤ j then x.q else y.q,
   if x.h ≤ j then x.h else y.h+j-i,
   fun a => if a ≤ j then x.t a else y.t (a-j+i)⟩

def Joined (M : Machine k) (j : ℤ) (w : W k) (x X : F k) : Prop :=
  ∃ z, Path M x X z ∧ ∀ a, a ≤ j → z a = w a

theorem left (s : Tick M x u) (hl : x.h ≤ j)
    (free : ∀ a, i < a → v.t a = y.t a)
    (post : j < u.h → v.q = u.q ∧ v.h+j-i=u.h)
    (tail : Joined M j w (mix j i u v) X) :
    Joined M j (add x u w) (mix j i x y) X := by
  have pq : (mix j i u v).q = u.q := by
    simp only [mix]; split <;> [rfl; exact (post (by omega)).1]
  have ph : (mix j i u v).h = u.h := by
    simp only [mix]; split <;> [rfl; exact (post (by omega)).2]
  have tick : Tick M (mix j i x y) (mix j i u v) := by
    obtain ⟨b,r,act,hh,ht⟩ := s
    refine ⟨b,r,?_,?_,?_⟩
    · rw [pq]; simpa [mix,hl] using act
    · rw [ph]; simpa [mix,hl] using hh
    · intro a
      simp only [mix,ite_eq_left hl]
      by_cases ha : a ≤ j
      · simp [ha,ht]
      · simp [ha,show a ≠ x.h by omega,free (a-j+i) (by omega)]
  obtain ⟨z,p,g⟩ := tail
  refine ⟨_,.cons tick p,?_⟩
  intro a ha
  unfold add
  rw [g a ha,ph,pq,show (mix j i x y).h=x.h by simp [mix,hl]]

theorem right (s : Tick M y v) (hl : j < x.h) (hr : i < y.h)
    (free : ∀ a, a ≤ j → u.t a = x.t a)
    (post : u.h ≤ j → v.q = u.q ∧ v.h+j-i=u.h)
    (same : u.h ≤ j ↔ v.h ≤ i)
    (tail : Joined M j w (mix j i u v) X) :
    Joined M j (add x u w) (mix j i x y) X := by
  have pq : (mix j i u v).q = v.q := by
    simp only [mix]; split <;> [exact (post (by omega)).1.symm; rfl]
  have ph : (mix j i u v).h = v.h+j-i := by
    simp only [mix]; split <;> [exact (post (by omega)).2.symm; rfl]
  have tick : Tick M (mix j i x y) (mix j i u v) := by
    obtain ⟨b,r,act,hh,ht⟩ := s
    refine ⟨b,r,?_,?_,?_⟩
    · rw [pq]; simpa [mix,hl.not_ge,show ¬ y.h+j-i ≤ j by omega,show y.h+j-i-j+i = y.h by omega] using act
    · rw [ph]; simp only [mix,ite_eq_right hl.not_ge]; omega
    · intro a
      simp only [mix,ite_eq_right hl.not_ge]
      by_cases ha : a ≤ j
      · simp [ha,show a ≠ y.h+j-i by omega,free a ha]
      · simp only [ite_eq_right ha,ht]; split_ifs <;> first | rfl | omega
  obtain ⟨z,p,g⟩ := tail
  refine ⟨_,.cons tick p,?_⟩
  intro a ha
  unfold add
  rw [g a ha,ph,pq,show (mix j i x y).h=y.h+j-i by simp [mix,hl.not_ge]]
  by_cases hu : u.h ≤ j
  · have := post hu
    rw [this.1,this.2]
    split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

theorem lonly (s : Tick M x u) (same : x.h ≤ j ↔ u.h ≤ j)
    (tail : Joined M j w (mix j i u y) X) :
    Joined M j (add x u w) (mix j i x y) X := by
  by_cases hx : x.h ≤ j
  · exact left s hx (fun _ _ => rfl) (fun _ => by omega) tail
  have hu := mt same.mpr hx
  have eq : mix j i x y = mix j i u y := by
    simp only [mix,ite_eq_right hx,ite_eq_right hu]
    congr 1
    funext a
    split
    · exact (s.away a (by omega)).symm
    · rfl
  rw [eq]
  obtain ⟨z,p,g⟩ := tail
  refine ⟨z,p,fun a ha => ?_⟩
  rw [g a ha,add,ite_eq_left (by omega)]

theorem ronly (s : Tick M y v) (same : y.h ≤ i ↔ v.h ≤ i)
    (pos : x.h ≤ j ↔ y.h ≤ i) (tail : Joined M j w (mix j i x v) X) :
    Joined M j w (mix j i x y) X := by
  by_cases hx : x.h ≤ j
  · have eq : mix j i x y = mix j i x v := by
      simp only [mix,ite_eq_left hx]
      congr 1
      funext a
      split
      · rfl
      · exact (s.away _ (by omega)).symm
    rwa [eq]
  · have g := right s (by omega : j < x.h) (by omega : i < y.h)
      (fun _ _ => rfl) (fun _ => by omega) (by omega) tail
    simpa only [show add x x w = w by funext a; simp [add]] using g

/-- The two clocks need only agree in order and arrival state at crossings.
    The new execution preserves every crossing word up to and including j. -/
theorem splice (p : Path M x X w) (r : Path M y Y z)
    (side : x.h ≤ j ↔ y.h ≤ i) (word : w j = z i) :
    Joined M j w (mix j i x y) (mix j i X Y) := by
  induction p generalizing y Y z with
  | nil x =>
    induction r with
    | nil => exact ⟨_,.nil _,fun _ _ => rfl⟩
    | @cons y v Y z b _ ih =>
      by_cases hb : y.h ≤ i ↔ v.h ≤ i
      · exact ronly b hb side (ih (by omega) (by simpa only [add,ite_eq_left hb] using word))
      · simp [add,hb] at word
  | @cons x u X w a p ih =>
    induction r with
    | nil y =>
      by_cases ha : x.h ≤ j ↔ u.h ≤ j
      · exact lonly a ha (ih (.nil y) (by omega) (by simpa only [add,ite_eq_left ha] using word))
      · simp [add,ha] at word
    | @cons y v Y z b r ir =>
      by_cases ha : x.h ≤ j ↔ u.h ≤ j
      · exact lonly a ha (ih (.cons b r) (by omega) (by rw [add,ite_eq_left ha] at word; exact word))
      by_cases hb : y.h ≤ i ↔ v.h ≤ i
      · exact ronly b hb side (ir (by omega) (by simpa only [add,ite_eq_left hb] using word))
      simp only [add,ite_eq_right ha,ite_eq_right hb,List.cons.injEq] at word
      have tail := ih r (by omega) word.2
      have := a.unit
      have := b.unit
      by_cases hx : x.h ≤ j
      · exact left a hx (fun _ _ => b.away _ (by omega)) (fun _ => ⟨word.1.symm,by omega⟩) tail
      · exact right b (by omega) (by omega) (fun _ _ => a.away _ (by omega))
          (fun _ => ⟨word.1.symm,by omega⟩) (by omega) tail

/-- Make n extra copies. No terminal or minimal-time hypothesis. -/
def repeatF (j i : ℤ) (x : F k) : ℕ → F k
  | 0 => x
  | n+1 => mix j i x (repeatF j i x n)

theorem repeat_path (p : Path M x X w) (ij : i ≤ j)
    (hx : x.h ≤ i) (word : w j = w i) (n : ℕ) :
    Joined M j w (repeatF j i x n) (repeatF j i X n) := by
  induction n with
  | zero => exact ⟨_,p,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨z,r,hz⟩ := ih
    have he : (repeatF j i x n).h = x.h := by
      cases n <;> simp [repeatF,mix,hx.trans ij]
    exact splice p r (by omega) (word.trans (hz i ij).symm)

#print axioms splice
#print axioms repeat_path

variable {p q n : ℕ} {e : Fin k}

theorem of_run {c d : Config k} (s : run M c n = some d)
    (h : ℤ) (edges : Fin q → ℤ) (inj : Function.Injective edges) :
    ∃ H w, Path M (frame c h) (frame d H) w ∧
      (∑ a, (w (edges a)).length) ≤ n := by
  induction n generalizing c h with
  | zero =>
    have hd : c = d := Option.some.inj s
    subst d
    exact ⟨h,_,.nil _,by simp⟩
  | succ n ih =>
    rw [Nat.add_comm,run_add] at s
    obtain ⟨f,st,sr⟩ := Option.bind_eq_some_iff.mp s
    obtain ⟨j,t⟩ := to_tick (c := c) (d := f) st h
    obtain ⟨H,w,path,tm⟩ := ih sr j
    refine ⟨H,_,.cons t path,?_⟩
    have one : ∑ a, (if edges a = min h j then 1 else 0 : ℕ) ≤ 1 := by
      rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
      exact Finset.card_le_one.mpr (fun a ha b hb =>
        inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    apply le_trans _ (Nat.add_le_add tm one)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    have g := t.unit
    simp only [frame] at g
    change (if (h ≤ edges a ↔ j ≤ edges a) then w (edges a) else f.1 :: w (edges a)).length ≤
      (w (edges a)).length + (if edges a = min h j then 1 else 0)
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- Four regions of an output starting at h, with first parameter m. -/
def region (h : ℤ) (m : ℕ) (i : ℤ) : Fin 4 :=
  if i < h then 0 else if i < h + m + 1 then 1 else if i < h + m + 4 then 2 else 3

variable {h : ℤ} {d : ℕ}

theorem repeat_before (hij : j = i+d) (hu : j < h) (n : ℕ) :
    repeatF j i (frame (pair e p q) h) n = frame (pair e p q) (h + ↑(n*d)) := by
  induction n with
  | zero => simp [repeatF]
  | succ n ih =>
    rw [repeatF,ih,Nat.succ_mul]
    simp only [mix,frame,pair,Nat.cast_add]
    congr 1
    · change (if h ≤ j then e else e) = e
      split <;> rfl
    · change (if h ≤ j then h else h + ↑(n*d) + j - i) = h + (↑(n*d) + ↑d)
      split <;> omega
    · funext a
      split <;> simp only [decide_eq_decide] <;> omega

theorem repeat_after (hij : j = i+d) (hu : h+p+q+2 ≤ i) (n : ℕ) :
    repeatF j i (frame (pair e p q) h) n = frame (pair e p q) h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatF,ih]
    simp only [mix,frame,pair]
    congr 1
    · change (if h ≤ j then e else e) = e
      split <;> rfl
    · change (if h ≤ j then h else h + j - i) = h
      split <;> omega
    · funext a
      split <;> simp only [decide_eq_decide]; omega

theorem repeat_first (hij : j = i+d) (hl : h ≤ i) (hu : j ≤ h+p) (n : ℕ) :
    repeatF j i (frame (pair e p q) h) n = frame (pair e (p+n*d) q) h := by
  induction n with
  | zero => simp [repeatF]
  | succ n ih =>
    rw [repeatF,ih,Nat.succ_mul]
    simp only [mix,frame,pair,Nat.cast_add]
    congr 1
    · split <;> rfl

    · split <;> omega

    · funext a
      split <;> simp only [decide_eq_decide] <;> omega

theorem repeat_second (hij : j = i+d) (hl : h+p+1 ≤ i) (hu : j ≤ h+p+q+2) (n : ℕ) :
    repeatF j i (frame (pair e p q) h) n = frame (pair e p (q+n*d)) h := by
  induction n with
  | zero => simp [repeatF]
  | succ n ih =>
    rw [repeatF,ih,Nat.succ_mul]
    simp only [mix,frame,pair,Nat.cast_add]
    congr 1
    · split <;> rfl

    · split <;> omega

    · funext a
      split <;> simp only [decide_eq_decide] <;> omega

theorem use_repetition (hp : 1 ≤ p)
    (s : Path M (frame (pair e p q) 0) (frame (pair e (p+q) 2) h) w)
    (hi : (p:ℤ)+2 ≤ i) (hj : j ≤ (p:ℤ)+q+1) (lt : i < j)
    (zone : region h (p+q) i = region h (p+q) j) (word : w i = w j) :
    ∃ d : ℕ, 0 < d ∧
      ((∀ n : ℕ, visit M (pair e p (q+n*d)) (pair e (p+q) 2)) ∨
       (∀ n : ℕ, ∃ a b : ℕ, 1 ≤ a ∧ 2 ≤ b ∧ a+b = p+(q+n*d)+2 ∧
         visit M (pair e p (q+n*d)) (pair e a b))) := by
  let d := (j-i).toNat
  have hij : j = i + d := by unfold d; omega
  refine ⟨d, by unfold d; omega, ?_⟩
  have get (n : ℕ) : visit M (pair e p (q+n*d))
      (repeatF j i (frame (pair e (p+q) 2) h) n).rel := by
    obtain ⟨_,r,_⟩ := repeat_path s lt.le (by simp only [frame]; omega) word.symm n
    rw [repeat_second hij (by omega) (by omega)] at r
    simpa only [rel_frame] using r.eval
  have cases4 :
      j < h ∨ (h ≤ i ∧ j ≤ h+(p+q : ℕ)) ∨
      (h+(p+q : ℕ)+1 ≤ i ∧ j ≤ h+(p+q : ℕ)+3) ∨ h+(p+q : ℕ)+4 ≤ i := by
    unfold region at zone
    split_ifs at zone <;> omega
  rcases cases4 with a | ⟨a,b⟩ | ⟨a,b⟩ | a
  · left
    intro n
    simpa only [repeat_before hij a,rel_frame] using get n
  · right
    intro n
    refine ⟨p+q+n*d,2,by omega,le_rfl,by omega,?_⟩
    simpa only [repeat_first hij a b,rel_frame] using get n
  · right
    intro n
    refine ⟨p+q,2+n*d,by omega,by omega,by omega,?_⟩
    have b' : j ≤ h + (p+q : ℕ) + (↑(2:ℕ):ℤ) + 2 := by omega
    simpa only [repeat_second hij a b',rel_frame] using get n
  · left
    intro n
    have a' : h + (p+q : ℕ) + (↑(2:ℕ):ℤ) + 2 ≤ i := by omega
    simpa only [repeat_after hij a',rel_frame] using get n

def edge (p : ℕ) (a : Fin q) : ℤ := (p:ℤ)+2+a.val

theorem from_run (hp : 1 ≤ p)
    (s : run M (pair e p q) n = some (pair e (p+q) 2)) :
    ∃ words zone, Glue M e p q words zone ∧ (∑ i, (words i).length) ≤ n := by
  have inj : Function.Injective (edge (q := q) p) := by
    intro a b eq
    apply Fin.ext
    unfold edge at eq
    omega
  obtain ⟨h,w,r,tm⟩ := of_run s 0 _ inj
  refine ⟨fun a => w (edge p a), fun a => region h (p+q) (edge p a),?_,tm⟩
  intro a b ne zone word
  rcases lt_or_gt_of_ne (show edge p a ≠ edge p b from fun g => ne (inj g)) with lt | lt
  · exact use_repetition hp r (by unfold edge; omega) (by unfold edge; omega) lt zone word
  · exact use_repetition hp r (by unfold edge; omega) (by unfold edge; omega) lt zone.symm word.symm

theorem bound {start stop : Fin k} (S : Spec M start e stop) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (s : run M (pair e p q) n = some (pair e (p+q) 2)) (K : ℕ) :
    K * (q - 4 * ∑ j ∈ Finset.range K, k^j) ≤ n := by
  obtain ⟨words,zone,g,t⟩ := from_run hp s
  exact via_glue S hp hq words zone g t

/-- On prime inputs the update required by the specification exists, and
    the very same hitting time satisfies the inequality for every K. -/
theorem primes {start stop : Fin k} (S : Spec M start e stop)
    (hp : p.Prime) (hq : q.Prime) :
    ∃ n, 0 < n ∧ run M (pair e p q) n = some (pair e (p+q) 2) ∧
      ∀ K : ℕ, K * (q - 4 * ∑ j ∈ Finset.range K, k^j) ≤ n := by
  obtain ⟨n,pos,s⟩ := (S.rules p q hp.two_le hq.two_le).1 ⟨hp,hq⟩
  exact ⟨n,pos,s,bound S hp.pos hq.two_le s⟩

#print axioms primes
#print axioms of_run
#print axioms from_run
#print axioms bound
end GoldbachRay.Pump.Paste

/-! ## StrongGlue -/

/-!
Quantitative consequences of the cut-and-paste theorem.
The edge interval is too short to meet both exterior regions. Three
exceptional coordinates cover the entire right block of the output.
-/
namespace GoldbachRay.Pump.Paste
variable {k p q n K : ℕ} {M : Machine k} {s e z : Fin k}

/-- The relevant output region, paired with the crossing word, distinguishes
    all q input edges. The head coordinate h is existential and unrestricted. -/
theorem distinguished (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runh : run M (pair e p q) n = some (pair e (p+q) 2)) :
    ∃ (h : ℤ) (w : Fin q → List (Fin k)),
      Function.Injective (fun a => (region h (p+q) (edge p a),w a)) ∧
      ∑ a, (w a).length ≤ n := by
  have inj : Function.Injective (edge (q := q) p) := by
    intro a b eq
    apply Fin.ext
    unfold edge at eq
    omega
  obtain ⟨h,w,r,tm⟩ := of_run runh 0 _ inj
  refine ⟨h,fun a => w (edge p a),?_,tm⟩
  have no (a b : Fin q) (lt : edge p a < edge p b)
      (zone : region h (p+q) (edge p a) = region h (p+q) (edge p b))
      (word : w (edge p a) = w (edge p b)) : False := by
    obtain ⟨d,hd,g | g⟩ := use_repetition hp r (by unfold edge; omega)
      (by unfold edge; omega) lt zone word
    · exact no_constant S hp hq hd _ g
    · exact no_growth S hp hq hd g
  intro a b eq
  obtain ⟨zone,word⟩ := Prod.mk.inj eq
  rcases lt_trichotomy (edge p a) (edge p b) with lt | he | gt
  · exact (no a b lt zone word).elim
  · exact inj he
  · exact (no b a gt zone.symm word.symm).elim

def cap (k K : ℕ) := 2 * (∑ j ∈ Finset.range K, k^j) + 3

private theorem region_eq {h : ℤ} {a b : Fin q}
    (ha : ¬(h+(p+q : ℕ)+1 ≤ edge p a ∧ edge p a < h+(p+q : ℕ)+4))
    (hb : ¬(h+(p+q : ℕ)+1 ≤ edge p b ∧ edge p b < h+(p+q : ℕ)+4))
    (same : (h ≤ edge p a ∧ edge p a < h+(p+q : ℕ)+1) ↔
            (h ≤ edge p b ∧ edge p b < h+(p+q : ℕ)+1)) :
    region h (p+q) (edge p a) = region h (p+q) (edge p b) := by
  unfold region
  unfold edge at *
  split_ifs <;> omega

theorem short_count {h : ℤ} {w : Fin q → List (Fin k)}
    (inj : Function.Injective (fun a => (region h (p+q) (edge p a),w a))) (K : ℕ) :
    ((Finset.univ : Finset (Fin q)).filter fun a => (w a).length < K).card ≤ cap k K := by
  classical
  let F := (Finset.univ : Finset (Fin q)).filter fun a => (w a).length < K
  let g := h + (p+q : ℕ) + 1
  let encode : ↥F → (Bool × (Σ j : Fin K, Fin j.val → Fin k)) ⊕ Fin 3 :=
    fun a =>
      if h₁ : g ≤ edge p a.val ∧ edge p a.val < g+3 then
        .inr ⟨(edge p a.val - g).toNat,by omega⟩
      else
        .inl (decide (h ≤ edge p a.val ∧ edge p a.val < g),
          ⟨⟨(w a.val).length,(Finset.mem_filter.mp a.property).2⟩,(w a.val).get⟩)
  have hi : Function.Injective encode := by
    intro a b eq
    apply Subtype.ext
    unfold encode at eq
    split_ifs at eq with ha hb
    · have val := congrArg Fin.val (Sum.inr.inj eq)
      apply Fin.ext
      simp only [edge] at val ha hb
      omega

    · rename_i hb
      have dec := congrArg (fun u : Bool × (Σ j : Fin K, Fin j.val → Fin k) =>
        (u.1,List.ofFn u.2.2)) (Sum.inl.inj eq)
      simp only [Prod.mk.injEq,List.ofFn_get,decide_eq_decide] at dec
      apply inj
      refine Prod.ext (region_eq ?_ ?_ dec.1) dec.2
      · unfold g at ha; omega
      · unfold g at hb; omega
  have t := Fintype.card_le_of_injective encode hi
  simp only [Fintype.card_coe,Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,
    Fintype.card_bool,Fintype.card_fun,Fintype.card_fin] at t
  unfold cap
  rw [← Fin.sum_univ_eq_sum_range (fun i => k^i) K]
  exact t

#print axioms distinguished
#print axioms short_count

/-- Sum the bounds at all word lengths. Every crossed edge contributes once
    for each level below its crossing count, truncated at K. -/
theorem layers (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runh : run M (pair e p q) n = some (pair e (p+q) 2)) (K : ℕ) :
    (∑ j ∈ Finset.range K, (q - cap k (j+1))) ≤ n := by
  classical
  obtain ⟨h,w,inj,tm⟩ := distinguished S hp hq runh
  let term (j : ℕ) (a : Fin q) := if j+1 ≤ (w a).length then 1 else 0
  have level (j : ℕ) : q - cap k (j+1) ≤ ∑ a, term j a := by
    have cnt := short_count inj (j+1)
    unfold term
    rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
    have split := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : Fin q => (w a).length < j+1)
    simp only [not_lt,Finset.card_univ,Fintype.card_fin] at split
    omega
  refine le_trans (Finset.sum_le_sum (fun j _ => level j)) ?_
  rw [Finset.sum_comm]
  refine le_trans (Finset.sum_le_sum ?_) tm
  intro a _
  unfold term
  rw [←Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  apply le_trans _ (Finset.card_range (w a).length).le
  apply Finset.card_le_card
  intro j hj
  exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2

theorem sharper (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runh : run M (pair e p q) n = some (pair e (p+q) 2)) (K : ℕ) :
    K * (q - (2 * (∑ j ∈ Finset.range K, k^j) + 3)) ≤ n := by
  have rev : ∑ _ ∈ Finset.range K, (q - cap k K) = K * (q - cap k K) := by simp
  change K * (q - cap k K) ≤ n
  rw [← rev]
  apply le_trans _ (layers S hp hq runh K)
  apply Finset.sum_le_sum
  intro j hj
  apply Nat.sub_le_sub_left
  unfold cap
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Finset.mem_range.mp hj : j+1 ≤ K)) (fun _ _ _ => Nat.zero_le _)

/-- A uniform, explicit threshold for strict growth faster than B*q.
    It depends only on the state count k and the requested factor B. -/
def threshold (k B : ℕ) : ℕ := 1 + ∑ j ∈ Finset.range (B+1), cap k (j+1)

/-- The loss from counting the first K levels instead of K*q. -/
theorem cumulative (S : Spec M s e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runh : run M (pair e p q) n = some (pair e (p+q) 2)) (K : ℕ) :
    K*q ≤ n + ∑ j ∈ Finset.range K, cap k (j+1) := by
  apply le_trans _ (Nat.add_le_add_right (layers S hp hq runh K) _)
  rw [← Finset.sum_add_distrib]
  have rev : ∑ _ ∈ Finset.range K, q = K*q := by simp
  rw [←rev]
  exact Finset.sum_le_sum (fun _ _ => by omega)

theorem superlinear (S : Spec M s e z) (B : ℕ) (hp : 1 ≤ p) (hq : threshold k B ≤ q)
    (runh : run M (pair e p q) n = some (pair e (p+q) 2)) :
    B*q < n := by
  have hq' : 2 ≤ q := by
    unfold threshold at hq
    rw [Finset.sum_range_succ] at hq
    unfold cap at hq
    omega
  have all := cumulative S hp hq' runh (B+1)
  rw [Nat.succ_mul] at all
  unfold threshold at hq
  omega

theorem prime_superlinear (S : Spec M s e z) (B : ℕ) (hp : p.Prime) (hq : q.Prime)
    (large : threshold k B ≤ q) :
    ∃ n, B*q < n ∧ run M (pair e p q) n = some (pair e (p+q) 2) := by
  obtain ⟨n,_,runh⟩ := (S.rules p q hp.two_le hq.two_le).1 ⟨hp,hq⟩
  exact ⟨n,superlinear S B hp.pos large runh,runh⟩

theorem cap_succ (k j : ℕ) : cap k (j+1) = cap k j + 2*k^j := by
  unfold cap
  rw [Finset.sum_range_succ,Nat.mul_add]
  omega

theorem cap_pow (hk : 2 ≤ k) (j : ℕ) : cap k (j+1) ≤ 5*k^j := by
  induction j with
  | zero => simp [cap]
  | succ j ih =>
    rw [cap_succ k (j+1),pow_succ]
    have h := Nat.mul_le_mul_left (k^j) hk
    omega

theorem cost_pow (hk : 2 ≤ k) (K : ℕ) :
    (∑ j ∈ Finset.range K, cap k (j+1)) < 5*k^K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,pow_succ]
    have h := Nat.mul_le_mul_left (k^K) hk
    have c := cap_pow hk K
    omega

/-- An explicit logarithmic estimate uniform in the machine and p. -/
theorem log_bound (S : Spec M s e z) (hk : 2 ≤ k) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runh : run M (pair e p q) n = some (pair e (p+q) 2)) :
    Nat.log k q * q < n + 5*q := by
  have a := cumulative S hp hq runh (Nat.log k q)
  have b := cost_pow hk (Nat.log k q)
  have c := Nat.pow_log_le_self k (by omega : q ≠ 0)
  omega

/-- For positive B the sufficient input size for eighteen states is at
    most 3*18^B. This follows directly from the cumulative bound. -/
theorem threshold18 {B : ℕ} (hb : 1 ≤ B) : threshold 18 B ≤ 3 * 18^B := by
  induction B,hb using Nat.le_induction with
  | base => decide
  | succ B _ ih =>
    unfold threshold at ih ⊢
    rw [Finset.sum_range_succ _ (B+1),cap_succ 18 (B+1),pow_succ]
    have c := cap_pow (by decide : 2 ≤ 18) B
    omega

variable {N : Machine 18} {u v t : Fin 18}

theorem superlinear18 (S : Spec N u v t) {B : ℕ} (hb : 1 ≤ B) (hp : 1 ≤ p)
    (large : 3*18^B ≤ q)
    (runh : run N (pair v p q) n = some (pair v (p+q) 2)) :
    B*q < n :=
  superlinear S B hp ((threshold18 hb).trans large) runh

/-- For q at least 18 squared, every update takes strictly more than
    q times (floor(log_18 q) minus one sixth) steps. -/
theorem log_bound18 (S : Spec N u v t) (hp : 1 ≤ p) (large : 324 ≤ q)
    (runh : run N (pair v p q) n = some (pair v (p+q) 2)) :
    6 * (Nat.log 18 q * q) < 6*n + q := by
  have hl : 2 ≤ Nat.log 18 q :=
    Nat.le_log_of_pow_le (by decide : 1 < 18) (by norm_num; omega)
  have a := cumulative S hp (by omega) runh (Nat.log 18 q)
  have b := threshold18 (B := Nat.log 18 q - 1) (by omega)
  have c := Nat.pow_log_le_self 18 (by omega : q ≠ 0)
  have eq : Nat.log 18 q - 1 + 1 = Nat.log 18 q := by omega
  unfold threshold at b
  rw [eq] at b
  have d : 18^(Nat.log 18 q - 1) * 18 = 18^Nat.log 18 q := by rw [← pow_succ,eq]
  omega

/-- Closed form for the full loss in eighteen states, without division. -/
theorem cost18 (K : ℕ) :
    289 * (∑ j ∈ Finset.range K, cap 18 (j+1)) + 36 = 36*18^K + 833*K := by
  have cap18 (j : ℕ) : 17 * cap 18 j = 2*18^j + 49 := by
    induction j with
    | zero => simp [cap]
    | succ j ih =>
      rw [cap_succ,pow_succ]
      omega
  induction K with
  | zero => simp
  | succ K ih =>
    have step := cap18 (K+1)
    rw [Finset.sum_range_succ,pow_succ]
    rw [pow_succ] at step
    omega

theorem exact_bound18 (S : Spec N u v t) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (runh : run N (pair v p q) n = some (pair v (p+q) 2)) (K : ℕ) :
    289 * (K*q) + 36 ≤ 289*n + 36*18^K + 833*K := by
  have := cumulative S hp hq runh K
  have := cost18 K
  omega

#print axioms cost18
#print axioms exact_bound18
#print axioms layers
#print axioms sharper
#print axioms cumulative
#print axioms superlinear
#print axioms prime_superlinear
#print axioms log_bound
#print axioms threshold18
#print axioms superlinear18
#print axioms log_bound18
end GoldbachRay.Pump.Paste
