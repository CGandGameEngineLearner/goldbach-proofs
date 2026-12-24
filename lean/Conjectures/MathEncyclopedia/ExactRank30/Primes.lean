import Mathlib
import Conjectures.MathEncyclopedia.ExactRank30.Defs
import Conjectures.MathEncyclopedia.ExactRank30.Engine

namespace Elkies30.PTable

def IsRootMod (A C p r : ℕ) : Prop := (r ^ 3 + r ^ 2 + C) % p = (A * r) % p

def ZRoot (A C : ℕ) {p : ℕ} (s : ZMod p) : Prop := s ^ 3 = -(s ^ 2) + A * s - C

theorem isRootMod_iff (A C : ℕ) {p : ℕ} (r : ℕ) :
    IsRootMod A C p r ↔ ZRoot A C (r : ZMod p) := by
  unfold IsRootMod ZRoot
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

theorem cast_sub_mod {p : ℕ} [Fact p.Prime] (a : ℕ) : ((p - a % p : ℕ) : ZMod p) = -(a : ZMod p) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.cast_sub (Nat.mod_lt a hp).le, ZMod.natCast_self, ZMod.natCast_mod, zero_sub]

theorem cast_inj_of_lt {p a b : ℕ} (ha : a < p) (hb : b < p) : (a : ZMod p) = b ↔ a = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eq_of_nbeq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem lt_of_blt {a b : ℕ} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h

theorem not_beq_true {a b : ℕ} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  intro hab
  subst hab
  rw [Nat.beq_refl] at h
  exact absurd h (by decide)

theorem coprimeB_iff {n Q : ℕ} : coprimeB n Q = true ↔ Nat.gcd n Q = 1 := by
  unfold coprimeB
  rw [Nat.beq_eq]

theorem check3_sound (A C : ℕ) {p : ℕ} [Fact p.Prime] {r1 r2 r3 : ℕ}
    (h : check3 A C p r1 r2 r3 = true) (s : ZMod p) :
    ZRoot A C s ↔ s = r1 ∨ s = r2 ∨ s = r3 := by
  unfold check3 at h
  obtain ⟨h1, h23⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h23
  replace h1 := eq_of_nbeq h1
  replace h2 := eq_of_nbeq h2
  replace h3 := eq_of_nbeq h3
  have e1 : ((r1 : ZMod p) + r2 + r3 + 1) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r1 + r2 + r3 + 1) p).2 (Nat.dvd_of_mod_eq_zero h1)
    push_cast at this
    exact this
  have e2 : ((r1 : ZMod p) * r2 + r1 * r3 + r2 * r3 + A) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r1 * r2 + r1 * r3 + r2 * r3 + A) p).2 (Nat.dvd_of_mod_eq_zero h2)
    push_cast at this
    exact this
  have e3 : ((r1 : ZMod p) * r2 * r3 + C) = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r1 * r2 * r3 + C) p).2 (Nat.dvd_of_mod_eq_zero h3)
    push_cast at this
    exact this
  have key : (s - r1) * (s - r2) * (s - r3) = s ^ 3 - (-(s ^ 2) + A * s - C) := by
    linear_combination (-s ^ 2) * e1 + s * e2 - e3
  constructor
  · intro hs
    have hs' : s ^ 3 = -(s ^ 2) + A * s - C := hs
    have h0 : (s - r1) * (s - r2) * (s - r3) = 0 := by rw [key, hs', sub_self]
    rcases mul_eq_zero.1 h0 with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  · intro hs
    have h0 : (s - r1) * (s - r2) * (s - r3) = 0 := by
      rcases hs with h | h | h <;> rw [h] <;> ring
    rw [key] at h0
    exact sub_eq_zero.1 h0

private theorem powModAux_eq (m : ℕ) : ∀ fuel b e acc : ℕ, e < 2 ^ fuel → acc < m →
    powModAux fuel b e m acc = (acc * b ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he ha
    have he0 : e = 0 := by rw [pow_zero] at he; omega
    subst he0
    simp [powModAux, Nat.mod_eq_of_lt ha]
  | succ n ih =>
    intro b e acc he ha
    rw [powModAux]
    by_cases h0 : e = 0
    · subst h0
      simp [Nat.mod_eq_of_lt ha]
    · have hb0 : Nat.beq e 0 = false := by
        cases hh : Nat.beq e 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hh) h0
      rw [hb0, Bool.cond_false]
      have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) ha
      have hlt : e / 2 < 2 ^ n := by rw [pow_succ] at he; omega
      rcases Nat.mod_two_eq_zero_or_one e with h1 | h1
      · have hb1 : Nat.beq (Nat.mod e 2) 1 = false := by
          change Nat.beq (e % 2) 1 = false; rw [h1]; rfl
        rw [hb1, Bool.cond_false]
        change powModAux n ((b * b) % m) (e / 2) m acc = acc * b ^ e % m
        rw [ih _ _ _ hlt ha]
        have hpow : b ^ e = (b * b) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul]; congr 1; omega
        rw [hpow]
        exact (Nat.ModEq.mul_left acc ((Nat.mod_modEq (b * b) m).pow (e / 2)))
      · have hb1 : Nat.beq (Nat.mod e 2) 1 = true := by
          change Nat.beq (e % 2) 1 = true; rw [h1]; rfl
        rw [hb1, Bool.cond_true]
        change powModAux n ((b * b) % m) (e / 2) m ((acc * b) % m) = acc * b ^ e % m
        rw [ih _ _ _ hlt (Nat.mod_lt _ hm)]
        have hpow : b ^ e = (b * b) ^ (e / 2) * b := by
          rw [← pow_two, ← pow_mul, ← pow_succ]; congr 1; omega
        rw [hpow, ← mul_assoc, mul_right_comm]
        exact (Nat.mod_modEq (acc * b) m).mul ((Nat.mod_modEq (b * b) m).pow (e / 2))

theorem powMod_eq {D e p : ℕ} (he : e < 2 ^ 20) (hp : 0 < p) : powMod D e p = D ^ e % p := by
  change powModAux 20 (D % p) e p (1 % p) = D ^ e % p
  rw [powModAux_eq p 20 (D % p) e (1 % p) he (Nat.mod_lt _ hp)]
  have h1 : (1 % p) * (D % p) ^ e ≡ 1 * D ^ e [MOD p] :=
    (Nat.mod_modEq 1 p).mul ((Nat.mod_modEq D p).pow e)
  rw [one_mul] at h1
  exact h1

theorem qb_cast {p : ℕ} [Fact p.Prime] (r : ℕ) : ((qb p r : ℕ) : ZMod p) = r + 1 := by
  unfold qb
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]

theorem qc_cast (A : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ((qc A p r : ℕ) : ZMod p) = r * (r + 1) - A := by
  unfold qc
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, qb_cast, cast_sub_mod]
  ring

theorem qD_cast (A : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ((qD A p r : ℕ) : ZMod p) = ((r : ZMod p) + 1) ^ 2 - 4 * (r * (r + 1) - A) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : qc A p r ≤ p := by unfold qc; exact (Nat.mod_lt _ hp).le
  unfold qD
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self,
    qb_cast, qc_cast, Nat.cast_ofNat]
  ring

theorem check1_sound (A C : ℕ) {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {r : ℕ}
    (h : check1 A C p r = true) (s : ZMod p) : ZRoot A C s ↔ s = r := by
  have hpp : p.Prime := Fact.out
  have : Fact (2 < p) := ⟨hp2⟩
  unfold check1 at h
  obtain ⟨hlt, hrest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hroot, heuler⟩ := Bool.and_eq_true_iff.mp hrest
  have hlt' : p < 1048576 := lt_of_blt hlt
  replace hroot := eq_of_nbeq hroot
  replace heuler := eq_of_nbeq heuler
  rw [powMod_eq (by omega) hpp.pos] at heuler
  have hr0 : (r : ZMod p) * (r * (r + 1) - A) + C = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r * qc A p r + C) p).2 (Nat.dvd_of_mod_eq_zero hroot)
    rw [Nat.cast_add, Nat.cast_mul, qc_cast] at this
    exact this
  have hr : (r : ZMod p) ^ 3 = -((r : ZMod p) ^ 2) + A * r - C := by linear_combination hr0
  have he : ((qD A p r : ℕ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) heuler
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub hpp.one_lt.le, ZMod.natCast_self, Nat.cast_one,
      zero_sub] at this
    exact this
  constructor
  · intro hs
    have hs' : s ^ 3 = -(s ^ 2) + A * s - C := hs
    have hfac : (s - r) * (s ^ 2 + ((r : ZMod p) + 1) * s + (r * (r + 1) - A)) = 0 := by
      linear_combination hs' - hr
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have hsq : (2 * s + ((r : ZMod p) + 1)) ^ 2 = ((qD A p r : ℕ) : ZMod p) := by
        rw [qD_cast]
        linear_combination 4 * h
      have hodd : 2 * ((p - 1) / 2) = p - 1 := by
        have := hpp.eq_two_or_odd
        omega
      have hpow : ((qD A p r : ℕ) : ZMod p) ^ ((p - 1) / 2) = (2 * s + ((r : ZMod p) + 1)) ^ (p - 1) := by
        rw [← hsq, ← pow_mul, hodd]
      rw [he] at hpow
      by_cases hz : 2 * s + ((r : ZMod p) + 1) = 0
      · rw [hz, zero_pow (by omega : p - 1 ≠ 0)] at hpow
        exact one_ne_zero (neg_eq_zero.1 hpow)
      · rw [ZMod.pow_card_sub_one_eq_one hz] at hpow
        exact ZMod.neg_one_ne_one hpow
  · intro hs
    rw [hs]
    exact hr

def ev {p : ℕ} (s : ZMod p) (c : ℕ × ℕ × ℕ) : ZMod p := c.1 + c.2.1 * s + c.2.2 * s ^ 2

theorem mulX_def (p t0 t1 t2 : ℕ) (c : ℕ × ℕ × ℕ) :
    mulX p t0 t1 t2 c = ((c.2.2 * t0) % p, (c.1 + c.2.2 * t1) % p, (c.2.1 + c.2.2 * t2) % p) := rfl

theorem sqr_def (p t0 t1 t2 : ℕ) (c : ℕ × ℕ × ℕ) :
    sqr p t0 t1 t2 c =
      ((c.1 * c.1 + 2 * c.2.1 * c.2.2 * t0 + c.2.2 * c.2.2 * t2 * t0) % p,
       (2 * c.1 * c.2.1 + 2 * c.2.1 * c.2.2 * t1 + c.2.2 * c.2.2 * t0 + c.2.2 * c.2.2 * t2 * t1) % p,
       (2 * c.1 * c.2.2 + c.2.1 * c.2.1 + 2 * c.2.1 * c.2.2 * t2 + c.2.2 * c.2.2 * t1
          + c.2.2 * c.2.2 * t2 * t2) % p) := rfl

theorem mulX_ev {p : ℕ} {t0 t1 t2 : ℕ} {s : ZMod p}
    (ht : s ^ 3 = (t0 : ZMod p) + t1 * s + t2 * s ^ 2) (c : ℕ × ℕ × ℕ) :
    ev s (mulX p t0 t1 t2 c) = s * ev s c := by
  rw [mulX_def]
  obtain ⟨c0, c1, c2⟩ := c
  simp only [ev, ZMod.natCast_mod]
  push_cast
  linear_combination (-(c2 : ZMod p)) * ht

theorem sqr_ev {p : ℕ} {t0 t1 t2 : ℕ} {s : ZMod p}
    (ht : s ^ 3 = (t0 : ZMod p) + t1 * s + t2 * s ^ 2) (c : ℕ × ℕ × ℕ) :
    ev s (sqr p t0 t1 t2 c) = ev s c ^ 2 := by
  rw [sqr_def]
  obtain ⟨c0, c1, c2⟩ := c
  simp only [ev, ZMod.natCast_mod]
  push_cast
  linear_combination (-(2 * (c1 : ZMod p) * c2 + c2 * c2 * s + c2 * c2 * t2)) * ht

theorem powX_step (p t0 t1 t2 k e : ℕ) :
    powX p t0 t1 t2 (k + 1) e =
      (bif Nat.beq (e % 2) 1 then mulX p t0 t1 t2 (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2)))
       else sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2))) := rfl

theorem powX_ev {p : ℕ} {t0 t1 t2 : ℕ} {s : ZMod p}
    (ht : s ^ 3 = (t0 : ZMod p) + t1 * s + t2 * s ^ 2) :
    ∀ k e : ℕ, e < 2 ^ k → ev s (powX p t0 t1 t2 k e) = s ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by
      rw [pow_zero] at he
      omega
    subst he0
    show ev s ((1 : ℕ), (0 : ℕ), (0 : ℕ)) = s ^ 0
    simp [ev]
  | succ k ih =>
    intro e he
    have h2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he
      omega
    have ih' := ih (e / 2) h2
    rw [powX_step]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [h]
      show ev s (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2))) = s ^ e
      rw [sqr_ev ht, ih', ← pow_mul]
      congr 1
      omega
    · rw [h]
      show ev s (mulX p t0 t1 t2 (sqr p t0 t1 t2 (powX p t0 t1 t2 k (e / 2)))) = s ^ e
      rw [mulX_ev ht, sqr_ev ht, ih', ← pow_mul, ← pow_succ']
      congr 1
      omega

theorem hsubx_ev {p : ℕ} [Fact p.Prime] (s : ZMod p) (h : ℕ × ℕ × ℕ) :
    ev s (hsubx p h) = ev s h - s := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨h0, h1, h2⟩ := h
  simp only [ev, hsubx, ZMod.natCast_mod]
  rw [Nat.cast_add, Nat.cast_sub hp, ZMod.natCast_self, Nat.cast_one]
  ring

theorem detNZ_aux {p : ℕ} {a b c d e f g h i : ℕ}
    (hd : detNZ p (a, b, c) (d, e, f) (g, h, i) = true) (s : ZMod p)
    (e0 : (a : ZMod p) + b * s + c * s ^ 2 = 0) (e1 : (d : ZMod p) + e * s + f * s ^ 2 = 0)
    (e2 : (g : ZMod p) + h * s + i * s ^ 2 = 0) : False := by
  have hne : (a * e * i + b * f * g + c * d * h) % p ≠ (c * e * g + b * d * i + a * f * h) % p :=
    not_beq_true hd
  apply hne
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  linear_combination ((e : ZMod p) * i - f * h) * e0 + ((c : ZMod p) * h - b * i) * e1
    + ((b : ZMod p) * f - c * e) * e2

theorem detNZ_sound {p : ℕ} {q q1 q2 : ℕ × ℕ × ℕ} (hd : detNZ p q q1 q2 = true) (s : ZMod p)
    (e0 : ev s q = 0) (e1 : ev s q1 = 0) (e2 : ev s q2 = 0) : False := by
  obtain ⟨a, b, c⟩ := q
  obtain ⟨d, e, f⟩ := q1
  obtain ⟨g, h, i⟩ := q2
  exact detNZ_aux hd s e0 e1 e2

theorem check0_sound (A C : ℕ) {p : ℕ} [Fact p.Prime] (h : check0 A C p = true) (s : ZMod p) :
    ¬ ZRoot A C s := by
  intro hs
  have hs' : s ^ 3 = -(s ^ 2) + A * s - C := hs
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  unfold check0 at h
  obtain ⟨hlt, hdet⟩ := Bool.and_eq_true_iff.mp h
  have hlt' : p < 1048576 := lt_of_blt hlt
  have h20 : p < 2 ^ 20 := lt_of_lt_of_eq hlt' (by norm_num)
  have ht : s ^ 3 = (((p - C % p) % p : ℕ) : ZMod p) + ((A % p : ℕ) : ZMod p) * s
      + ((p - 1 : ℕ) : ZMod p) * s ^ 2 := by
    simp only [ZMod.natCast_mod, cast_sub_mod, Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one]
    linear_combination hs'
  have hH : ev s (powX p ((p - C % p) % p) (A % p) (p - 1) 20 p) = s := by
    rw [powX_ev ht 20 p h20, ZMod.pow_card]
  have e0 : ev s (hsubx p (powX p ((p - C % p) % p) (A % p) (p - 1) 20 p)) = 0 := by
    rw [hsubx_ev, hH, sub_self]
  have e1 : ev s (mulX p ((p - C % p) % p) (A % p) (p - 1)
      (hsubx p (powX p ((p - C % p) % p) (A % p) (p - 1) 20 p))) = 0 := by
    rw [mulX_ev ht, e0, mul_zero]
  have e2 : ev s (mulX p ((p - C % p) % p) (A % p) (p - 1) (mulX p ((p - C % p) % p) (A % p) (p - 1)
      (hsubx p (powX p ((p - C % p) % p) (A % p) (p - 1) 20 p)))) = 0 := by
    rw [mulX_ev ht, e1, mul_zero]
  exact detNZ_sound hdet s e0 e1 e2

def RootsSpec (A C p : ℕ) (rs : List ℕ) : Prop :=
  rs.Pairwise (· < ·) ∧ ∀ r, r ∈ rs ↔ r < p ∧ IsRootMod A C p r

theorem spec_of_zroot (A C : ℕ) {p : ℕ} {rs : List ℕ} (hpw : rs.Pairwise (· < ·))
    (hlt : ∀ r ∈ rs, r < p)
    (hz : ∀ s : ZMod p, ZRoot A C s ↔ ∃ r ∈ rs, s = (r : ZMod p)) : RootsSpec A C p rs := by
  refine ⟨hpw, fun r => ⟨fun hr => ⟨hlt r hr, (isRootMod_iff A C r).2 ((hz _).2 ⟨r, hr, rfl⟩)⟩, ?_⟩⟩
  rintro ⟨hrp, hr⟩
  obtain ⟨r', hr', he⟩ := (hz _).1 ((isRootMod_iff A C r).1 hr)
  rw [(cast_inj_of_lt hrp (hlt r' hr')).1 he]
  exact hr'

theorem pw2 {a b : ℕ} (h1 : a < b) : [a, b].Pairwise (· < ·) := by
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
  · intro x hx
    simp at hx
    subst hx
    exact h1
  · intro x hx
    simp at hx

theorem pw3 {a b c : ℕ} (h1 : a < b) (h2 : b < c) : [a, b, c].Pairwise (· < ·) := by
  refine List.Pairwise.cons ?_ (pw2 h2)
  intro x hx
  simp at hx
  rcases hx with rfl | rfl
  · exact h1
  · exact lt_trans h1 h2

theorem rootsCheck_sound (A C : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {rs : List ℕ}
    (h : rootsCheck A C p rs = true) : RootsSpec A C p rs := by
  have : Fact p.Prime := ⟨hp⟩
  match rs, h with
  | [], h =>
    have h' : check0 A C p = true := h
    refine ⟨List.Pairwise.nil, fun r => ⟨fun hr => by simp at hr, ?_⟩⟩
    rintro ⟨_, hr⟩
    exact absurd ((isRootMod_iff A C r).1 hr) (check0_sound A C h' _)
  | [r1], h =>
    have h' : (Nat.blt r1 p && check1 A C p r1) = true := h
    obtain ⟨hlt, hc⟩ := Bool.and_eq_true_iff.mp h'
    have hlt' : r1 < p := lt_of_blt hlt
    refine spec_of_zroot A C (List.pairwise_singleton _ _) ?_ ?_
    · intro r hr
      simp at hr
      subst hr
      exact hlt'
    · intro s
      rw [check1_sound A C hp2 hc s]
      constructor
      · intro hs
        exact ⟨r1, by simp, hs⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        subst hr
        exact hs
  | [r1, r2], h =>
    have h' : (Nat.blt r1 r2 && (Nat.blt r2 p &&
      (check3 A C p r1 r1 r2 || check3 A C p r1 r2 r2))) = true := h
    obtain ⟨h12, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h2p, hc⟩ := Bool.and_eq_true_iff.mp h'
    have h12' : r1 < r2 := lt_of_blt h12
    have h2p' : r2 < p := lt_of_blt h2p
    refine spec_of_zroot A C (pw2 h12') ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · exact lt_trans h12' h2p'
      · exact h2p'
    · intro s
      have hiff : ZRoot A C s ↔ s = (r1 : ZMod p) ∨ s = (r2 : ZMod p) := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · rw [check3_sound A C hc s]
          constructor
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · rw [check3_sound A C hc s]
          constructor
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
      rw [hiff]
      constructor
      · rintro (h | h)
        · exact ⟨r1, by simp, h⟩
        · exact ⟨r2, by simp, h⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        rcases hr with rfl | rfl
        · exact Or.inl hs
        · exact Or.inr hs
  | [r1, r2, r3], h =>
    have h' : (Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p && check3 A C p r1 r2 r3))) = true := h
    obtain ⟨h12, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h23, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h3p, hc⟩ := Bool.and_eq_true_iff.mp h'
    have h12' : r1 < r2 := lt_of_blt h12
    have h23' : r2 < r3 := lt_of_blt h23
    have h3p' : r3 < p := lt_of_blt h3p
    refine spec_of_zroot A C (pw3 h12' h23') ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl | rfl
      · exact lt_trans h12' (lt_trans h23' h3p')
      · exact lt_trans h23' h3p'
      · exact h3p'
    · intro s
      rw [check3_sound A C hc s]
      constructor
      · rintro (h | h | h)
        · exact ⟨r1, by simp, h⟩
        · exact ⟨r2, by simp, h⟩
        · exact ⟨r3, by simp, h⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        rcases hr with rfl | rfl | rfl
        · exact Or.inl hs
        · exact Or.inr (Or.inl hs)
        · exact Or.inr (Or.inr hs)
  | _ :: _ :: _ :: _ :: _, h => exact absurd (show false = true from h) (by decide)

def LexLt (a b : ℕ × ℕ) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

def TableSpec (A C a b : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Pairwise LexLt ∧
    ∀ e : ℕ × ℕ, e ∈ es ↔
      (a ≤ e.1 ∧ e.1 < b ∧ e.1.Prime ∧ e.1 ∉ Rel.badPrimes ∧ e.2 < e.1 ∧ IsRootMod A C e.1 e.2)

theorem tableSpec_empty (A C a b : ℕ) (h : ∀ x, a ≤ x → x < b → ¬ (x.Prime ∧ x ∉ Rel.badPrimes)) :
    TableSpec A C a b [] := by
  refine ⟨List.Pairwise.nil, fun e => ⟨fun he => by simp at he, ?_⟩⟩
  rintro ⟨h1, h2, h3, h4, _⟩
  exact absurd ⟨h3, h4⟩ (h _ h1 h2)

theorem tableSpec_append {A C a b c : ℕ} {l1 l2 : List (ℕ × ℕ)} (h1 : TableSpec A C a b l1)
    (h2 : TableSpec A C b c l2) (hab : a ≤ b) (hbc : b ≤ c) : TableSpec A C a c (l1 ++ l2) := by
  refine ⟨List.pairwise_append.2 ⟨h1.1, h2.1, fun x hx y hy => ?_⟩, fun e => ?_⟩
  · have hx' := (h1.2 x).1 hx
    have hy' := (h2.2 y).1 hy
    exact Or.inl (lt_of_lt_of_le hx'.2.1 hy'.1)
  · rw [List.mem_append, h1.2 e, h2.2 e]
    constructor
    · rintro (⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩)
      · exact ⟨e1, lt_of_lt_of_le e2 hbc, e3⟩
      · exact ⟨le_trans hab e1, e2, e3⟩
    · rintro ⟨e1, e2, e3⟩
      by_cases hb : e.1 < b
      · exact Or.inl ⟨e1, hb, e3⟩
      · exact Or.inr ⟨not_lt.1 hb, e2, e3⟩

theorem tableSpec_prime {A C n : ℕ} (hn : n.Prime) (hnb : n ∉ Rel.badPrimes)
    {tw : List (ℕ × ℕ)} (htw : ∀ e ∈ tw, e.1 = n)
    (hrs : RootsSpec A C n (tw.map Prod.snd)) : TableSpec A C n (n + 1) tw := by
  refine ⟨?_, ?_⟩
  · have hp := List.pairwise_map.1 hrs.1
    refine List.Pairwise.imp_of_mem ?_ hp
    intro x y hx hy hxy
    exact Or.inr ⟨(htw x hx).trans (htw y hy).symm, hxy⟩
  · intro e
    constructor
    · intro he
      have h1 := htw e he
      have h2 := (hrs.2 e.2).1 (List.mem_map.2 ⟨e, he, rfl⟩)
      rw [h1]
      exact ⟨le_rfl, Nat.lt_succ_self n, hn, hnb, h2.1, h2.2⟩
    · rintro ⟨e1, e2, _, _, e4, e5⟩
      have h1 : e.1 = n := by omega
      rw [h1] at e4 e5
      obtain ⟨e', he', hs⟩ := List.mem_map.1 ((hrs.2 e.2).2 ⟨e4, e5⟩)
      have : e' = e := Prod.ext ((htw e' he').trans h1.symm) hs
      rw [← this]
      exact he'

theorem walk_succ (A C Q fuel n : ℕ) (es : List (ℕ × ℕ)) :
    walk A C Q (fuel + 1) n es =
      (bif coprimeB n Q then
        (rootsCheck A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
          walk A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n)))
      else walk A C Q fuel (n + 2) es) := rfl

theorem walk_sound (A C Q : ℕ) (fuel : ℕ) : ∀ (n : ℕ) (es : List (ℕ × ℕ)), n % 2 = 1 → 2 < n →
    (∀ x, n ≤ x → x < n + 2 * fuel → ((x.Prime ∧ x ∉ Rel.badPrimes) ↔ Nat.gcd x Q = 1)) →
    walk A C Q fuel n es = true → TableSpec A C n (n + 2 * fuel) es := by
  induction fuel with
  | zero =>
    intro n es _ _ _ h
    have hes : es = [] := by
      cases es with
      | nil => rfl
      | cons a l => exact absurd (show false = true from h) (by decide)
    subst hes
    exact tableSpec_empty A C _ _ (fun x h1 h2 => by omega)
  | succ fuel ih =>
    intro n es hodd hn hpr h
    rw [walk_succ] at h
    have hpr' : ∀ x, n + 2 ≤ x → x < n + 2 + 2 * fuel →
        ((x.Prime ∧ x ∉ Rel.badPrimes) ↔ Nat.gcd x Q = 1) :=
      fun x h1 h2 => hpr x (by omega) (by omega)
    have hn1 : ¬ ((n + 1).Prime ∧ n + 1 ∉ Rel.badPrimes) := by
      rintro ⟨hp, _⟩
      have := hp.eq_two_or_odd
      omega
    have hmid : TableSpec A C (n + 1) (n + 2) [] :=
      tableSpec_empty A C _ _ (fun x h1 h2 => by
        have : x = n + 1 := by omega
        rw [this]
        exact hn1)
    have hend : n + 2 * (fuel + 1) = n + 2 + 2 * fuel := by omega
    rw [hend]
    cases hcb : coprimeB n Q with
    | true =>
      rw [hcb] at h
      have h' : (rootsCheck A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
          walk A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n))) = true := h
      obtain ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp h'
      obtain ⟨hprime, hnb⟩ := (hpr n le_rfl (by omega)).2 (coprimeB_iff.1 hcb)
      have hrs := rootsCheck_sound A C hprime hn hr
      have hrest := ih (n + 2) _ (by omega) (by omega) hpr' hw
      have htw : ∀ e ∈ es.takeWhile (fun e => Nat.beq e.1 n), e.1 = n := by
        intro e he
        have hb := List.mem_takeWhile_imp he
        exact eq_of_nbeq hb
      have h1 := tableSpec_prime hprime hnb htw hrs
      have h2 := tableSpec_append hmid hrest (by omega) (by omega)
      have h3 := tableSpec_append h1 h2 (by omega) (by omega)
      rw [List.nil_append, List.takeWhile_append_dropWhile] at h3
      exact h3
    | false =>
      rw [hcb] at h
      have h' : walk A C Q fuel (n + 2) es = true := h
      have hnp : ¬ (n.Prime ∧ n ∉ Rel.badPrimes) := by
        intro hp
        have := coprimeB_iff.2 ((hpr n le_rfl (by omega)).1 hp)
        rw [hcb] at this
        exact absurd this (by decide)
      have hrest := ih (n + 2) es (by omega) (by omega) hpr' h'
      have h0 : TableSpec A C n (n + 1) [] :=
        tableSpec_empty A C _ _ (fun x h1 h2 => by
          have : x = n := by omega
          rw [this]
          exact hnp)
      have h2 := tableSpec_append hmid hrest (by omega) (by omega)
      have h3 := tableSpec_append h0 h2 (by omega) (by omega)
      exact h3

theorem prime_iff_gcd {Q m m' : ℕ} (hm : ∀ q, q.Prime → q < m → q ∣ Q)
    (hQ : ∀ q, q.Prime → q ∣ Q → q < m') {x : ℕ} (h1 : m' ≤ x) (h2 : x < m * m) (hx : 2 ≤ x) :
    x.Prime ↔ Nat.gcd x Q = 1 := by
  constructor
  · intro hp
    by_contra hg
    have hdvd : x ∣ Q := by
      rcases Nat.coprime_or_dvd_of_prime hp Q with h | h
      · exact absurd h hg
      · exact h
    have := hQ x hp hdvd
    omega
  · intro hg
    by_contra hnp
    have hq := Nat.minFac_prime (by omega : x ≠ 1)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
    have hlt : x.minFac < m := by
      by_contra hge
      have hge' : m ≤ x.minFac := not_lt.1 hge
      have : m * m ≤ x.minFac ^ 2 := by
        rw [sq]
        exact Nat.mul_le_mul hge' hge'
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans this hsq) h2)
    have hd1 := hm _ hq hlt
    have hd2 := Nat.minFac_dvd x
    have hd := Nat.dvd_gcd hd2 hd1
    rw [hg] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.1 hd)

theorem tier_aux (L : List ℕ) (Q m m' b : ℕ) (hQ : Q = L.prod) (hL : ∀ a ∈ L, 0 < a ∧ a < m')
    (hall : ∀ q < m, 2 ≤ q → Q % q = 0 ∨ ∃ d < b, 2 ≤ d ∧ d < q ∧ q % d = 0) :
    (∀ q, q.Prime → q < m → q ∣ Q) ∧ (∀ q, q.Prime → q ∣ Q → q < m') := by
  constructor
  · intro q hq hqm
    rcases hall q hqm hq.two_le with h | ⟨d, _, hd2, hdq, hd⟩
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso
      rcases (Nat.dvd_prime hq).1 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · intro q hq hqQ
    rw [hQ] at hqQ
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hqQ
    have := hL a ha
    exact lt_of_le_of_lt (Nat.le_of_dvd this.1 hqa) this.2

theorem badPrimes_prime : ∀ p ∈ Rel.badPrimes, p.Prime := by
  intro p hp
  simp only [Rel.badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem badPrimes_le : ∀ p ∈ Rel.badPrimes, p ≤ 379 := by
  intro p hp
  simp only [Rel.badPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  omega

theorem badPrimes_eq_379_of_ge {x : ℕ} (hx : 68 ≤ x) (h : x ∈ Rel.badPrimes) : x = 379 := by
  simp only [Rel.badPrimes, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem Qbad_eq_prod : Qbad = Rel.badPrimes.prod := by decide +kernel

theorem prime_lt_11_mem_badPrimes {q : ℕ} (hq : q.Prime) (hlt : q < 11) : q ∈ Rel.badPrimes := by
  interval_cases q <;> first | decide | exact absurd hq (by norm_num)

theorem tierBad_iff {x : ℕ} (h1 : 11 ≤ x) (h2 : x < 121) :
    (x.Prime ∧ x ∉ Rel.badPrimes) ↔ Nat.gcd x Qbad = 1 := by
  constructor
  · rintro ⟨hp, hnb⟩
    by_contra hg
    have hdvd : x ∣ Qbad := by
      rcases Nat.coprime_or_dvd_of_prime hp Qbad with h | h
      · exact absurd h hg
      · exact h
    rw [Qbad_eq_prod] at hdvd
    obtain ⟨a, ha, hxa⟩ := (Prime.dvd_prod_iff hp.prime).1 hdvd
    have heq : x = a := (Nat.prime_dvd_prime_iff_eq hp (badPrimes_prime a ha)).1 hxa
    exact hnb (heq ▸ ha)
  · intro hg
    refine ⟨?_, ?_⟩
    · by_contra hnp
      have hq := Nat.minFac_prime (by omega : x ≠ 1)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
      have hlt : x.minFac < 11 := by
        by_contra hge
        have hge' : 11 ≤ x.minFac := not_lt.1 hge
        have : 11 * 11 ≤ x.minFac ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hge' hge'
        omega
      have hmem := prime_lt_11_mem_badPrimes hq hlt
      have hd1 : x.minFac ∣ Qbad := by
        rw [Qbad_eq_prod]
        exact List.dvd_prod hmem
      have hd := Nat.dvd_gcd (Nat.minFac_dvd x) hd1
      rw [hg] at hd
      exact hq.one_lt.ne' (Nat.dvd_one.1 hd)
    · intro hmem
      have hd1 : x ∣ Qbad := by
        rw [Qbad_eq_prod]
        exact List.dvd_prod hmem
      have hd := Nat.dvd_gcd (dvd_refl x) hd1
      rw [hg] at hd
      have := Nat.dvd_one.1 hd
      omega

theorem prime_iff_gcd_bad379 {Q m m' : ℕ} (hm : ∀ q, q.Prime → q < m → q ∣ Q)
    (h379 : 379 ∣ Q) (hQ : ∀ q, q.Prime → q ∣ Q → q < m' ∨ q = 379)
    {x : ℕ} (h1 : m' ≤ x) (h68 : 68 ≤ x) (h2 : x < m * m) :
    (x.Prime ∧ x ∉ Rel.badPrimes) ↔ Nat.gcd x Q = 1 := by
  constructor
  · rintro ⟨hp, hnb⟩
    by_contra hg
    have hdvd : x ∣ Q := by
      rcases Nat.coprime_or_dvd_of_prime hp Q with h | h
      · exact absurd h hg
      · exact h
    rcases hQ x hp hdvd with hlt | rfl
    · omega
    · exact hnb (by decide)
  · intro hg
    refine ⟨?_, ?_⟩
    · by_contra hnp
      have hq := Nat.minFac_prime (by omega : x ≠ 1)
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hnp
      have hlt : x.minFac < m := by
        by_contra hge
        have hge' : m ≤ x.minFac := not_lt.1 hge
        have : m * m ≤ x.minFac ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul hge' hge'
        exact lt_irrefl _ (lt_of_le_of_lt (le_trans this hsq) h2)
      have hd := Nat.dvd_gcd (Nat.minFac_dvd x) (hm _ hq hlt)
      rw [hg] at hd
      exact hq.one_lt.ne' (Nat.dvd_one.1 hd)
    · intro hmem
      have hx379 : x = 379 := badPrimes_eq_379_of_ge h68 hmem
      subst hx379
      have hd := Nat.dvd_gcd (dvd_refl 379) h379
      rw [hg] at hd
      have := Nat.dvd_one.1 hd
      omega

theorem tier_aux_bad379 (L : List ℕ) (Q m m' b : ℕ) (hQ : Q = L.prod)
    (h379 : 379 ∈ L) (hL : ∀ a ∈ L, a = 379 ∨ (0 < a ∧ a < m'))
    (hall : ∀ q < m, 2 ≤ q → Q % q = 0 ∨ ∃ d < b, 2 ≤ d ∧ d < q ∧ q % d = 0) :
    (∀ q, q.Prime → q < m → q ∣ Q) ∧ 379 ∣ Q ∧ (∀ q, q.Prime → q ∣ Q → q < m' ∨ q = 379) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq hqm
    rcases hall q hqm hq.two_le with h | ⟨d, _, hd2, hdq, hd⟩
    · exact Nat.dvd_of_mod_eq_zero h
    · exfalso
      rcases (Nat.dvd_prime hq).1 (Nat.dvd_of_mod_eq_zero hd) with h | h <;> omega
  · rw [hQ]
    exact List.dvd_prod h379
  · intro q hq hqQ
    rw [hQ] at hqQ
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).1 hqQ
    rcases hL a ha with rfl | ⟨ha0, ham⟩
    · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 hqa)
    · exact Or.inl (lt_of_le_of_lt (Nat.le_of_dvd ha0 hqa) ham)

def smallPrimes727 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]

theorem tier19b :
    (∀ q, q.Prime → q < 23 → q ∣ Q19b) ∧ 379 ∣ Q19b ∧ (∀ q, q.Prime → q ∣ Q19b → q < 20 ∨ q = 379) :=
  tier_aux_bad379 [2, 3, 5, 7, 11, 13, 17, 19, 379] Q19b 23 20 23
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem tier23b :
    (∀ q, q.Prime → q < 29 → q ∣ Q23b) ∧ 379 ∣ Q23b ∧ (∀ q, q.Prime → q ∣ Q23b → q < 24 ∨ q = 379) :=
  tier_aux_bad379 [2, 3, 5, 7, 11, 13, 17, 19, 23, 379] Q23b 29 24 29
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

theorem tier727 : (∀ q, q.Prime → q < 733 → q ∣ Q727) ∧ (∀ q, q.Prime → q ∣ Q727 → q < 728) :=
  tier_aux smallPrimes727 Q727 733 728 29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def TierOK (c : Chunk) : Prop :=
  (c.Q = Qbad ∧ 11 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 121) ∨
  (c.Q = Q19b ∧ 68 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 529) ∨
  (c.Q = Q23b ∧ 68 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 841) ∨
  (c.Q = Q727 ∧ 728 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 537289)

instance : DecidablePred TierOK := fun c => by
  unfold TierOK
  infer_instance

theorem not_mem_badPrimes_of_gt {x : ℕ} (hx : 380 ≤ x) : x ∉ Rel.badPrimes :=
  fun h => by have := badPrimes_le x h; omega

theorem tier_prime_iff {c : Chunk} (ht : TierOK c) {x : ℕ} (h1 : c.lo + 1 ≤ x)
    (h2 : x ≤ c.lo + 2 * c.len) : (x.Prime ∧ x ∉ Rel.badPrimes) ↔ Nat.gcd x c.Q = 1 := by
  rcases ht with ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩
  · rw [hQ]
    exact tierBad_iff (by omega) (by omega)
  · rw [hQ]
    exact prime_iff_gcd_bad379 tier19b.1 tier19b.2.1 tier19b.2.2 (by omega) (by omega) (by omega)
  · rw [hQ]
    exact prime_iff_gcd_bad379 tier23b.1 tier23b.2.1 tier23b.2.2 (by omega) (by omega) (by omega)
  · rw [hQ]
    have hnb : x ∉ Rel.badPrimes := not_mem_badPrimes_of_gt (by omega)
    rw [and_iff_left hnb]
    exact prime_iff_gcd tier727.1 tier727.2 (by omega) (by omega) (by omega)

def chainB : ℕ → ℕ → List Chunk → Bool
  | _, _, [] => true
  | lo, s, c :: cs =>
    decide (c.lo = lo ∧ c.s = s ∧ c.lo % 2 = 0 ∧ 2 < c.lo ∧ TierOK c) &&
      chainB (c.lo + 2 * c.len) (c.s + c.k) cs

def endLo : ℕ → List Chunk → ℕ
  | lo, [] => lo
  | _, c :: cs => endLo (c.lo + 2 * c.len) cs

def endS : ℕ → List Chunk → ℕ
  | s, [] => s
  | _, c :: cs => endS (c.s + c.k) cs

theorem chain_sound (A C : ℕ) (entry : ℕ → ℕ × ℕ) : ∀ (cs : List Chunk) (lo s : ℕ),
    chainB lo s cs = true → (∀ c ∈ cs, chunkCheck A C entry c = true) →
    TableSpec A C (lo + 1) (endLo lo cs + 1) ((List.range' s (endS s cs - s)).map entry) ∧
      lo ≤ endLo lo cs ∧ s ≤ endS s cs := by
  intro cs
  induction cs with
  | nil =>
    intro lo s _ _
    refine ⟨?_, le_rfl, le_rfl⟩
    show TableSpec A C (lo + 1) (lo + 1) ((List.range' s (s - s)).map entry)
    rw [Nat.sub_self]
    exact tableSpec_empty A C _ _ (fun x h1 h2 => by omega)
  | cons c cs ih =>
    intro lo s h hall
    have h' : (decide (c.lo = lo ∧ c.s = s ∧ c.lo % 2 = 0 ∧ 2 < c.lo ∧ TierOK c) &&
      chainB (c.lo + 2 * c.len) (c.s + c.k) cs) = true := h
    obtain ⟨hd, hrest⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨hlo, hs, hev, h2, ht⟩ := of_decide_eq_true hd
    subst hlo
    subst hs
    have hc : walk A C c.Q c.len (c.lo + 1) ((List.range' c.s c.k).map entry) = true :=
      hall c (by simp)
    have hw := walk_sound A C c.Q c.len (c.lo + 1) _ (by omega) (by omega)
      (fun x h1 h2 => tier_prime_iff ht h1 (by omega)) hc
    obtain ⟨ih1, ih2, ih3⟩ := ih (c.lo + 2 * c.len) (c.s + c.k) hrest
      (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
    have e1 : c.lo + 1 + 2 * c.len = c.lo + 2 * c.len + 1 := by omega
    rw [e1] at hw
    refine ⟨?_, ?_, ?_⟩
    · show TableSpec A C (c.lo + 1) (endLo (c.lo + 2 * c.len) cs + 1)
        ((List.range' c.s (endS (c.s + c.k) cs - c.s)).map entry)
      have hk : endS (c.s + c.k) cs - c.s = c.k + (endS (c.s + c.k) cs - (c.s + c.k)) := by omega
      rw [hk, ← List.range'_append_1, List.map_append]
      exact tableSpec_append hw ih1 (by omega) (by omega)
    · show c.lo ≤ endLo (c.lo + 2 * c.len) cs
      omega
    · show c.s ≤ endS (c.s + c.k) cs
      omega

theorem gZ_eval_eq (x : ℤ) :
    Conjectures.MathEncyclopedia.ExactRank30.gZ.eval x =
      x ^ 3 + x ^ 2 - (A4 : ℤ) * x + (A6 : ℤ) := by
  simp [Conjectures.MathEncyclopedia.ExactRank30.gZ, A4, A6]

theorem isRootMod_gZ (p r : ℕ) :
    IsRootMod A4 A6 p r ↔
      (p : ℤ) ∣ Conjectures.MathEncyclopedia.ExactRank30.gZ.eval (r : ℤ) := by
  have h : ((r ^ 3 + r ^ 2 + A6 : ℕ) : ℤ) - ((A4 * r : ℕ) : ℤ)
      = (r : ℤ) ^ 3 + (r : ℤ) ^ 2 - (A4 : ℤ) * (r : ℤ) + (A6 : ℤ) := by
    push_cast
    ring
  unfold IsRootMod
  rw [gZ_eval_eq, ← h]
  exact ⟨fun hr => Nat.modEq_iff_dvd.1 (Eq.symm hr), fun hd => Eq.symm (Nat.modEq_iff_dvd.2 hd)⟩

theorem mem_entries_iff_entry (entry : ℕ → ℕ × ℕ) (numEntries : ℕ) (e : ℕ × ℕ) :
    e ∈ (List.range' 0 numEntries).map entry ↔ ∃ i < numEntries, entry i = e := by
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.mem_range'_1] at hi
    exact ⟨i, by omega, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩, he⟩

theorem tableSpec_of_chunks (entry : ℕ → ℕ × ℕ) (numEntries : ℕ) (chunks : List Chunk)
    (hchain : chainB 10 0 chunks = true)
    (hendLo : endLo 10 chunks = 523540)
    (hendS : endS 0 chunks = numEntries)
    (hchunks : ∀ c ∈ chunks, chunkCheck A4 A6 entry c = true) :
    TableSpec A4 A6 11 523541 ((List.range' 0 numEntries).map entry) := by
  have h := (chain_sound A4 A6 entry chunks 10 0 hchain hchunks).1
  rw [hendLo, hendS, Nat.sub_zero] at h
  exact h

theorem ge_11_of_prime_not_mem_badPrimes {p : ℕ} (hp : p.Prime) (hnb : p ∉ Rel.badPrimes) :
    11 ≤ p := by
  by_contra hlt
  exact hnb (prime_lt_11_mem_badPrimes hp (not_le.1 hlt))

theorem entry_complete_of_chunks (entry : ℕ → ℕ × ℕ) (numEntries : ℕ) (chunks : List Chunk)
    (hchain : chainB 10 0 chunks = true)
    (hendLo : endLo 10 chunks = 523540)
    (hendS : endS 0 chunks = numEntries)
    (hchunks : ∀ c ∈ chunks, chunkCheck A4 A6 entry c = true) :
    ∀ p : ℕ, p.Prime → p ∉ Rel.badPrimes → p ≤ 523539 → ∀ r : ℕ, r < p →
      (p : ℤ) ∣ Conjectures.MathEncyclopedia.ExactRank30.gZ.eval (r : ℤ) →
      ∃ i < numEntries, entry i = (p, r) := by
  intro p hp hnb hle r hr hd
  have hts := tableSpec_of_chunks entry numEntries chunks hchain hendLo hendS hchunks
  have hmem : (p, r) ∈ (List.range' 0 numEntries).map entry :=
    (hts.2 (p, r)).2 ⟨ge_11_of_prime_not_mem_badPrimes hp hnb, by omega, hp, hnb, hr,
      (isRootMod_gZ p r).2 hd⟩
  exact (mem_entries_iff_entry entry numEntries (p, r)).1 hmem

theorem entry_sound_of_chunks (entry : ℕ → ℕ × ℕ) (numEntries : ℕ) (chunks : List Chunk)
    (hchain : chainB 10 0 chunks = true)
    (hendLo : endLo 10 chunks = 523540)
    (hendS : endS 0 chunks = numEntries)
    (hchunks : ∀ c ∈ chunks, chunkCheck A4 A6 entry c = true)
    (i : ℕ) (hi : i < numEntries) :
    (entry i).1.Prime ∧ (entry i).1 ∉ Rel.badPrimes ∧ (entry i).1 ≤ 523539 ∧
      (entry i).2 < (entry i).1 ∧
      ((entry i).1 : ℤ) ∣ Conjectures.MathEncyclopedia.ExactRank30.gZ.eval ((entry i).2 : ℤ) := by
  have hts := tableSpec_of_chunks entry numEntries chunks hchain hendLo hendS hchunks
  have hm : entry i ∈ (List.range' 0 numEntries).map entry :=
    (mem_entries_iff_entry entry numEntries (entry i)).2 ⟨i, hi, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (hts.2 (entry i)).1 hm
  have hodd := h3.eq_two_or_odd
  exact ⟨h3, h4, by omega, h5, (isRootMod_gZ _ _).1 h6⟩

theorem entry_strictMono_of_chunks (entry : ℕ → ℕ × ℕ) (numEntries : ℕ) (chunks : List Chunk)
    (hchain : chainB 10 0 chunks = true)
    (hendLo : endLo 10 chunks = 523540)
    (hendS : endS 0 chunks = numEntries)
    (hchunks : ∀ c ∈ chunks, chunkCheck A4 A6 entry c = true)
    {i j : ℕ} (hij : i < j) (hj : j < numEntries) : LexLt (entry i) (entry j) := by
  have hp := (tableSpec_of_chunks entry numEntries chunks hchain hendLo hendS hchunks).1
  rw [List.pairwise_map] at hp
  have h := List.pairwise_iff_getElem.1 hp i j (by rw [List.length_range']; omega)
    (by rw [List.length_range']; omega) hij
  simpa [List.getElem_range'] using h

theorem rootsCheck_11 : rootsCheck A4 A6 11 [1] = true := by decide +kernel
theorem rootsCheck_23 : rootsCheck A4 A6 23 [] = true := by decide +kernel
theorem rootsCheck_43 : rootsCheck A4 A6 43 [22, 25, 38] = true := by decide +kernel
theorem rootsCheck_4349 : rootsCheck A4 A6 4349 [2670, 3357] = true := by decide +kernel

end Elkies30.PTable
