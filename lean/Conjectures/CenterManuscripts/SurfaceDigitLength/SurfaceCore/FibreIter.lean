import Mathlib

/-!
# Fibre, iteration lemma (p-power periods)

Used for the periodicity step in the proof of densefibres24
(the matrix of the pinning word `h` is the identity modulo `p`, hence its
`p ^ a`-th power is the identity modulo `p ^ (a + 1)`).

We work with an additive map `g` of an abelian group `A` such that
`g x - x` is divisible by `p ^ c` for every `x` (`c` at least one).
Then `g^[p ^ a] x - x` is divisible by `p ^ (c + a)`, and iterates with
exponents congruent modulo `p ^ a` agree modulo `p ^ (c + a)`.

The ring form (`pow_congr_of_sub_one`) covers integer matrices: if
`M = 1 + p ^ c Y` then `M ^ n` and `M ^ n'` agree modulo `p ^ (c + a)`
when `n` and `n'` agree modulo `p ^ a`.
-/

namespace SurfaceCore

section Iter

variable {A : Type*} [AddCommGroup A]

/-- `x` is divisible by `p ^ k` in `A`. -/
def PDvd (p k : ℕ) (x : A) : Prop := ∃ y : A, x = (p ^ k) • y

theorem pdvd_zero (p k : ℕ) : PDvd p k (0 : A) := ⟨0, by simp⟩

theorem pdvd_add {p k : ℕ} {x y : A} (hx : PDvd p k x) (hy : PDvd p k y) :
    PDvd p k (x + y) := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u + v, by rw [smul_add]⟩

theorem pdvd_neg {p k : ℕ} {x : A} (hx : PDvd p k x) : PDvd p k (-x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨-u, by rw [smul_neg]⟩

theorem pdvd_sub {p k : ℕ} {x y : A} (hx : PDvd p k x) (hy : PDvd p k y) :
    PDvd p k (x - y) := by
  rw [sub_eq_add_neg]; exact pdvd_add hx (pdvd_neg hy)

theorem pdvd_mono {p k l : ℕ} (hkl : k ≤ l) {x : A} (hx : PDvd p l x) : PDvd p k x := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨p ^ (l - k) • u, ?_⟩
  rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' hkl]

theorem pdvd_smul_pow (p k : ℕ) (u : A) : PDvd p k ((p ^ k) • u) := ⟨u, rfl⟩

theorem pdvd_map {p k : ℕ} (g : A →+ A) {x : A} (hx : PDvd p k x) : PDvd p k (g x) := by
  obtain ⟨u, rfl⟩ := hx
  exact ⟨g u, by rw [map_nsmul]⟩

/-- The iterates of an additive map, as additive maps. -/
def iterHom (g : A →+ A) : ℕ → (A →+ A)
  | 0 => AddMonoidHom.id A
  | n + 1 => g.comp (iterHom g n)

theorem iterHom_apply (g : A →+ A) (n : ℕ) (x : A) : iterHom g n x = (⇑g)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show g (iterHom g n x) = _
    rw [ih]

/-- Telescoping: if `g y - y` is divisible for all `y`, so is `g^[n] x - x`. -/
theorem pdvd_iter_of {p k : ℕ} (g : A → A) (h : ∀ y, PDvd p k (g y - y)) (n : ℕ) (x : A) :
    PDvd p k ((g)^[n] x - x) := by
  induction n with
  | zero => simpa using pdvd_zero (A := A) p k
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := pdvd_add (h ((g)^[n] x)) ih
    simpa [sub_add_sub_cancel] using this

/-- The basic expansion: `g^[k] x - x = k (g x - x) + q^2 s`. -/
theorem iter_expand {q : ℕ} (g : A →+ A) (d : A → A) (hd : ∀ y, g y - y = q • d y)
    (x : A) (k : ℕ) : ∃ s : A, (⇑g)^[k] x - x = k • (g x - x) + (q * q) • s := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih
    set z := (⇑g)^[k] x with hz
    have hzx : z - x = q • (k • d x + q • s) := by
      rw [hs, hd x, smul_add, mul_smul, smul_comm k q (d x)]
    have hgz : g z - z = (g x - x) + (q * q) • d (k • d x + q • s) := by
      have e1 : g z - z = (g x - x) + (g (z - x) - (z - x)) := by
        rw [map_sub]; abel
      rw [e1, hzx, map_nsmul, ← smul_sub, hd (k • d x + q • s), mul_smul]
    refine ⟨s + d (k • d x + q • s), ?_⟩
    rw [Function.iterate_succ_apply', ← hz]
    have e2 : g z - x = (g z - z) + (z - x) := by abel
    rw [e2, hgz, hs, smul_add, add_smul, one_smul]
    abel

/-- One step: from `p ^ c` to `p ^ (c + 1)` after `p` iterations (`c ≥ 1`). -/
theorem iter_step {p c : ℕ} (hc : 1 ≤ c) (g : A →+ A) (h : ∀ y, PDvd p c (g y - y)) (x : A) :
    PDvd p (c + 1) ((⇑g)^[p] x - x) := by
  choose d hd using h
  obtain ⟨s, hs⟩ := iter_expand (q := p ^ c) g d hd x p
  rw [hs]
  apply pdvd_add
  · rw [hd x, ← mul_smul, ← pow_succ']
    exact pdvd_smul_pow p (c + 1) (d x)
  · rw [← pow_add]
    exact pdvd_mono (by omega) (pdvd_smul_pow p (c + c) s)

/-- `g^[p ^ a] x - x` is divisible by `p ^ (c + a)`. -/
theorem iter_pow {p c : ℕ} (hc : 1 ≤ c) (g : A →+ A) (h : ∀ y, PDvd p c (g y - y)) :
    ∀ (a : ℕ) (x : A), PDvd p (c + a) ((⇑g)^[p ^ a] x - x) := by
  intro a
  induction a with
  | zero => intro x; simpa using h x
  | succ a ih =>
    intro x
    have key := iter_step (p := p) (c := c + a) (by omega) (iterHom g (p ^ a))
      (fun y => by rw [iterHom_apply]; exact ih y) x
    have e : (⇑(iterHom g (p ^ a)))^[p] x = (⇑g)^[p ^ (a + 1)] x := by
      have : (⇑(iterHom g (p ^ a))) = (⇑g)^[p ^ a] := funext (iterHom_apply g (p ^ a))
      rw [this, ← Function.iterate_mul, pow_succ]
    rw [e] at key
    simpa [Nat.add_assoc] using key

/-- Iterates with exponents congruent modulo `p ^ a` agree modulo `p ^ (c + a)`. -/
theorem iter_congr {p c : ℕ} (hc : 1 ≤ c) (g : A →+ A) (h : ∀ y, PDvd p c (g y - y))
    (a : ℕ) {n n' : ℕ} (hn : n ≡ n' [MOD p ^ a]) (x : A) :
    PDvd p (c + a) ((⇑g)^[n] x - (⇑g)^[n'] x) := by
  have hm : ∀ (m : ℕ) (y : A), PDvd p (c + a) ((⇑g)^[m % p ^ a + p ^ a * (m / p ^ a)] y
      - (⇑g)^[m % p ^ a] y) := by
    intro m y
    rw [Function.iterate_add_apply, ← iterHom_apply g (m % p ^ a),
      ← iterHom_apply g (m % p ^ a), ← map_sub]
    apply pdvd_map
    rw [Function.iterate_mul]
    exact pdvd_iter_of _ (iter_pow hc g h a) _ y
  have h1 := hm n x
  have h2 := hm n' x
  rw [Nat.mod_add_div] at h1 h2
  have e : n % p ^ a = n' % p ^ a := hn
  rw [e] at h1
  have := pdvd_sub h1 h2
  simpa using this

end Iter

section RingForm

variable {R : Type*} [Ring R]

/-- Ring form: if `M = 1 + p ^ c Y` (`c ≥ 1`) and `n ≡ n' (mod p ^ a)`, then
`M ^ n - M ^ n' = p ^ (c + a) Z` for some `Z`. Applies to integer matrices. -/
theorem pow_congr_of_sub_one {p c : ℕ} (hc : 1 ≤ c) {M Y : R} (hM : M = 1 + (p ^ c) • Y)
    (a : ℕ) {n n' : ℕ} (hn : n ≡ n' [MOD p ^ a]) :
    ∃ Z : R, M ^ n - M ^ n' = (p ^ (c + a)) • Z := by
  let g : R →+ R := AddMonoidHom.mulLeft M
  have hg : ∀ y, PDvd p c (g y - y) := by
    intro y
    refine ⟨Y * y, ?_⟩
    show M * y - y = _
    rw [hM, add_mul, one_mul, add_sub_cancel_left, smul_mul_assoc]
  have hit : ∀ m : ℕ, (⇑g)^[m] 1 = M ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ']
      rfl
  have := iter_congr hc g hg a hn 1
  rw [hit, hit] at this
  exact this

end RingForm

end SurfaceCore
