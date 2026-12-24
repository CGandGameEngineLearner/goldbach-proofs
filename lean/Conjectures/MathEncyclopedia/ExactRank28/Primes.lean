import Mathlib
import Conjectures.MathEncyclopedia.ExactRank28.Engine
import Conjectures.MathEncyclopedia.ExactRank28.Upper
import Conjectures.MathEncyclopedia.ExactRank28.PrimeTable
import Conjectures.MathEncyclopedia.ExactRank28.Lower

/-
SPDX-License-Identifier: Apache-2.0
Port for Lean4 v4.36.0. Changes include module layout, explicit types and replacement proofs.
Copyright 2026 Touko Ursin and upstream contributors.
Source ToukoUrsin/elkies-rank-28 735c85d71cfe76cd33e8e3d6c03b0d310c110da8,
including MichaelStollBayreuth/EllipticCurves and the Bach class group library.
AxiomMath/DedekindZetaZeroFree 15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4.
Project reference lsernau/abc-lean 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Distributed AS IS without warranties or conditions of any kind.
See the entry file for notices and license.
-/

-- Elkies28.PTable.Soundness
section
namespace Elkies28.PTable

def IsRootMod (S A C p r : ℕ) : Prop := (r ^ 3 + C) % p = (S * r ^ 2 + A * r) % p

def ZRoot (S A C : ℕ) {p : ℕ} (s : ZMod p) : Prop := s ^ 3 = S * s ^ 2 + A * s - C

theorem isRootMod_iff (S A C : ℕ) {p : ℕ} (r : ℕ) :
    IsRootMod S A C p r ↔ ZRoot S A C (r : ZMod p) := by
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

theorem check3_sound (S A C : ℕ) {p : ℕ} [Fact p.Prime] {r1 r2 r3 : ℕ}
    (h : check3 S A C p r1 r2 r3 = true) (s : ZMod p) :
    ZRoot S A C s ↔ s = r1 ∨ s = r2 ∨ s = r3 := by
  unfold check3 at h
  obtain ⟨h1, h23⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h23
  replace h1 := eq_of_nbeq h1
  replace h2 := eq_of_nbeq h2
  replace h3 := eq_of_nbeq h3
  have e1 : ((r1 : ZMod p) + r2 + r3) = S := by
    have := (ZMod.natCast_eq_natCast_iff' (r1 + r2 + r3) S p).2 h1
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
  have key : (s - r1) * (s - r2) * (s - r3) = s ^ 3 - (S * s ^ 2 + A * s - C) := by
    linear_combination (-s ^ 2) * e1 + s * e2 - e3
  constructor
  · intro hs
    have hs' : s ^ 3 = S * s ^ 2 + A * s - C := hs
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

theorem powMod_eq (D e p : ℕ) : powMod D e p = D ^ e % p := by
  have h : D ^ e = (D ^ (e / 1024)) ^ 1024 * D ^ (e % 1024) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod']
  unfold powMod
  rw [h, Nat.mul_mod ((D ^ (e / 1024)) ^ 1024) (D ^ (e % 1024)) p, Nat.pow_mod (D ^ (e / 1024)) 1024 p]

theorem qb_cast (S : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) : ((qb S p r : ℕ) : ZMod p) = r - S := by
  unfold qb
  rw [ZMod.natCast_mod, Nat.cast_add, cast_sub_mod]
  ring

theorem qc_cast (S A : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ((qc S A p r : ℕ) : ZMod p) = r * (r - S) - A := by
  unfold qc
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, qb_cast, cast_sub_mod]
  ring

theorem qD_cast (S A : ℕ) {p : ℕ} [Fact p.Prime] (r : ℕ) :
    ((qD S A p r : ℕ) : ZMod p) = ((r : ZMod p) - S) ^ 2 - 4 * (r * (r - S) - A) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hle : qc S A p r ≤ p := by unfold qc; exact (Nat.mod_lt _ hp).le
  unfold qD
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self,
    qb_cast, qc_cast, Nat.cast_ofNat]
  ring

theorem check1_sound (S A C : ℕ) {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) {r : ℕ}
    (h : check1 S A C p r = true) (s : ZMod p) : ZRoot S A C s ↔ s = r := by
  have hpp : p.Prime := Fact.out
  have : Fact (2 < p) := ⟨hp2⟩
  unfold check1 at h
  obtain ⟨hroot, heuler⟩ := Bool.and_eq_true_iff.mp h
  replace hroot := eq_of_nbeq hroot
  replace heuler := eq_of_nbeq heuler
  rw [powMod_eq] at heuler
  have hr0 : (r : ZMod p) * (r * (r - S) - A) + C = 0 := by
    have := (ZMod.natCast_eq_zero_iff (r * qc S A p r + C) p).2 (Nat.dvd_of_mod_eq_zero hroot)
    rw [Nat.cast_add, Nat.cast_mul, qc_cast] at this
    exact this
  have hr : (r : ZMod p) ^ 3 = S * (r : ZMod p) ^ 2 + A * r - C := by linear_combination hr0
  have he : ((qD S A p r : ℕ) : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have := congrArg (Nat.cast : ℕ → ZMod p) heuler
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub hpp.one_lt.le, ZMod.natCast_self, Nat.cast_one,
      zero_sub] at this
    exact this
  constructor
  · intro hs
    have hs' : s ^ 3 = S * s ^ 2 + A * s - C := hs
    have hfac : (s - r) * (s ^ 2 + ((r : ZMod p) - S) * s + (r * (r - S) - A)) = 0 := by
      linear_combination hs' - hr
    rcases mul_eq_zero.1 hfac with h | h
    · exact sub_eq_zero.1 h
    · exfalso
      have hsq : (2 * s + ((r : ZMod p) - S)) ^ 2 = ((qD S A p r : ℕ) : ZMod p) := by
        rw [qD_cast]
        linear_combination 4 * h
      have hodd : 2 * ((p - 1) / 2) = p - 1 := by
        have := hpp.eq_two_or_odd
        omega
      have hpow : ((qD S A p r : ℕ) : ZMod p) ^ ((p - 1) / 2) = (2 * s + ((r : ZMod p) - S)) ^ (p - 1) := by
        rw [← hsq, ← pow_mul, hodd]
      rw [he] at hpow
      by_cases hz : 2 * s + ((r : ZMod p) - S) = 0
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

theorem check0_sound (S A C : ℕ) {p : ℕ} [Fact p.Prime] (h : check0 S A C p = true) (s : ZMod p) :
    ¬ ZRoot S A C s := by
  intro hs
  have hs' : s ^ 3 = S * s ^ 2 + A * s - C := hs
  unfold check0 at h
  obtain ⟨hlt, hdet⟩ := Bool.and_eq_true_iff.mp h
  have hlt' : p < 1048576 := lt_of_blt hlt
  have h20 : p < 2 ^ 20 := lt_of_lt_of_eq hlt' (by norm_num)
  have ht : s ^ 3 = (((p - C % p) % p : ℕ) : ZMod p) + ((A % p : ℕ) : ZMod p) * s
      + ((S % p : ℕ) : ZMod p) * s ^ 2 := by
    simp only [ZMod.natCast_mod, cast_sub_mod]
    linear_combination hs'
  have hH : ev s (powX p ((p - C % p) % p) (A % p) (S % p) 20 p) = s := by
    rw [powX_ev ht 20 p h20, ZMod.pow_card]
  have e0 : ev s (hsubx p (powX p ((p - C % p) % p) (A % p) (S % p) 20 p)) = 0 := by
    rw [hsubx_ev, hH, sub_self]
  have e1 : ev s (mulX p ((p - C % p) % p) (A % p) (S % p)
      (hsubx p (powX p ((p - C % p) % p) (A % p) (S % p) 20 p))) = 0 := by
    rw [mulX_ev ht, e0, mul_zero]
  have e2 : ev s (mulX p ((p - C % p) % p) (A % p) (S % p) (mulX p ((p - C % p) % p) (A % p) (S % p)
      (hsubx p (powX p ((p - C % p) % p) (A % p) (S % p) 20 p)))) = 0 := by
    rw [mulX_ev ht, e1, mul_zero]
  exact detNZ_sound hdet s e0 e1 e2

def RootsSpec (S A C p : ℕ) (rs : List ℕ) : Prop :=
  rs.Pairwise (· < ·) ∧ ∀ r, r ∈ rs ↔ r < p ∧ IsRootMod S A C p r

theorem spec_of_zroot (S A C : ℕ) {p : ℕ} {rs : List ℕ} (hpw : rs.Pairwise (· < ·))
    (hlt : ∀ r ∈ rs, r < p)
    (hz : ∀ s : ZMod p, ZRoot S A C s ↔ ∃ r ∈ rs, s = (r : ZMod p)) : RootsSpec S A C p rs := by
  refine ⟨hpw, fun r => ⟨fun hr => ⟨hlt r hr, (isRootMod_iff S A C r).2 ((hz _).2 ⟨r, hr, rfl⟩)⟩, ?_⟩⟩
  rintro ⟨hrp, hr⟩
  obtain ⟨r', hr', he⟩ := (hz _).1 ((isRootMod_iff S A C r).1 hr)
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

theorem rootsCheck_sound (S A C : ℕ) {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {rs : List ℕ}
    (h : rootsCheck S A C p rs = true) : RootsSpec S A C p rs := by
  have : Fact p.Prime := ⟨hp⟩
  match rs, h with
  | [], h =>
    have h' : check0 S A C p = true := h
    refine ⟨List.Pairwise.nil, fun r => ⟨fun hr => by simp at hr, ?_⟩⟩
    rintro ⟨_, hr⟩
    exact absurd ((isRootMod_iff S A C r).1 hr) (check0_sound S A C h' _)
  | [r1], h =>
    have h' : (Nat.blt r1 p && check1 S A C p r1) = true := h
    obtain ⟨hlt, hc⟩ := Bool.and_eq_true_iff.mp h'
    have hlt' : r1 < p := lt_of_blt hlt
    refine spec_of_zroot S A C (List.pairwise_singleton _ _) ?_ ?_
    · intro r hr
      simp at hr
      subst hr
      exact hlt'
    · intro s
      rw [check1_sound S A C hp2 hc s]
      constructor
      · intro hs
        exact ⟨r1, by simp, hs⟩
      · rintro ⟨r, hr, hs⟩
        simp at hr
        subst hr
        exact hs
  | [r1, r2], h =>
    have h' : (Nat.blt r1 r2 && (Nat.blt r2 p &&
      (check3 S A C p r1 r1 r2 || check3 S A C p r1 r2 r2))) = true := h
    obtain ⟨h12, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h2p, hc⟩ := Bool.and_eq_true_iff.mp h'
    have h12' : r1 < r2 := lt_of_blt h12
    have h2p' : r2 < p := lt_of_blt h2p
    refine spec_of_zroot S A C (pw2 h12') ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl
      · exact lt_trans h12' h2p'
      · exact h2p'
    · intro s
      have hiff : ZRoot S A C s ↔ s = (r1 : ZMod p) ∨ s = (r2 : ZMod p) := by
        rcases Bool.or_eq_true_iff.mp hc with hc | hc
        · rw [check3_sound S A C hc s]
          constructor
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inl h
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        · rw [check3_sound S A C hc s]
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
    have h' : (Nat.blt r1 r2 && (Nat.blt r2 r3 && (Nat.blt r3 p && check3 S A C p r1 r2 r3))) = true := h
    obtain ⟨h12, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h23, h'⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨h3p, hc⟩ := Bool.and_eq_true_iff.mp h'
    have h12' : r1 < r2 := lt_of_blt h12
    have h23' : r2 < r3 := lt_of_blt h23
    have h3p' : r3 < p := lt_of_blt h3p
    refine spec_of_zroot S A C (pw3 h12' h23') ?_ ?_
    · intro r hr
      simp at hr
      rcases hr with rfl | rfl | rfl
      · exact lt_trans h12' (lt_trans h23' h3p')
      · exact lt_trans h23' h3p'
      · exact h3p'
    · intro s
      rw [check3_sound S A C hc s]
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

def TableSpec (S A C a b : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Pairwise LexLt ∧
    ∀ e : ℕ × ℕ, e ∈ es ↔ (a ≤ e.1 ∧ e.1 < b ∧ e.1.Prime ∧ e.2 < e.1 ∧ IsRootMod S A C e.1 e.2)

theorem tableSpec_empty (S A C a b : ℕ) (h : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    TableSpec S A C a b [] := by
  refine ⟨List.Pairwise.nil, fun e => ⟨fun he => by simp at he, ?_⟩⟩
  rintro ⟨h1, h2, h3, _⟩
  exact absurd h3 (h _ h1 h2)

theorem tableSpec_append {S A C a b c : ℕ} {l1 l2 : List (ℕ × ℕ)} (h1 : TableSpec S A C a b l1)
    (h2 : TableSpec S A C b c l2) (hab : a ≤ b) (hbc : b ≤ c) : TableSpec S A C a c (l1 ++ l2) := by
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

theorem tableSpec_prime {S A C n : ℕ} (hn : n.Prime) {tw : List (ℕ × ℕ)} (htw : ∀ e ∈ tw, e.1 = n)
    (hrs : RootsSpec S A C n (tw.map Prod.snd)) : TableSpec S A C n (n + 1) tw := by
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
      exact ⟨le_rfl, Nat.lt_succ_self n, hn, h2.1, h2.2⟩
    · rintro ⟨e1, e2, _, e4, e5⟩
      have h1 : e.1 = n := by omega
      rw [h1] at e4 e5
      obtain ⟨e', he', hs⟩ := List.mem_map.1 ((hrs.2 e.2).2 ⟨e4, e5⟩)
      have : e' = e := Prod.ext ((htw e' he').trans h1.symm) hs
      rw [← this]
      exact he'

theorem walk_succ (S A C Q fuel n : ℕ) (es : List (ℕ × ℕ)) :
    walk S A C Q (fuel + 1) n es =
      (bif coprimeB n Q then
        (rootsCheck S A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
          walk S A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n)))
      else walk S A C Q fuel (n + 2) es) := rfl

theorem walk_sound (S A C Q : ℕ) (fuel : ℕ) : ∀ (n : ℕ) (es : List (ℕ × ℕ)), n % 2 = 1 → 2 < n →
    (∀ x, n ≤ x → x < n + 2 * fuel → (x.Prime ↔ Nat.gcd x Q = 1)) →
    walk S A C Q fuel n es = true → TableSpec S A C n (n + 2 * fuel) es := by
  induction fuel with
  | zero =>
    intro n es _ _ _ h
    have hes : es = [] := by
      cases es with
      | nil => rfl
      | cons a l => exact absurd (show false = true from h) (by decide)
    subst hes
    exact tableSpec_empty S A C _ _ (fun x h1 h2 => by omega)
  | succ fuel ih =>
    intro n es hodd hn hpr h
    rw [walk_succ] at h
    have hpr' : ∀ x, n + 2 ≤ x → x < n + 2 + 2 * fuel → (x.Prime ↔ Nat.gcd x Q = 1) :=
      fun x h1 h2 => hpr x (by omega) (by omega)
    have hn1 : ¬ (n + 1).Prime := by
      intro hp
      have := hp.eq_two_or_odd
      omega
    have hmid : TableSpec S A C (n + 1) (n + 2) [] :=
      tableSpec_empty S A C _ _ (fun x h1 h2 => by
        have : x = n + 1 := by omega
        rw [this]
        exact hn1)
    have hend : n + 2 * (fuel + 1) = n + 2 + 2 * fuel := by omega
    rw [hend]
    cases hcb : coprimeB n Q with
    | true =>
      rw [hcb] at h
      have h' : (rootsCheck S A C n ((es.takeWhile (fun e => Nat.beq e.1 n)).map Prod.snd) &&
          walk S A C Q fuel (n + 2) (es.dropWhile (fun e => Nat.beq e.1 n))) = true := h
      obtain ⟨hr, hw⟩ := Bool.and_eq_true_iff.mp h'
      have hprime : n.Prime := (hpr n le_rfl (by omega)).2 (coprimeB_iff.1 hcb)
      have hrs := rootsCheck_sound S A C hprime hn hr
      have hrest := ih (n + 2) _ (by omega) (by omega) hpr' hw
      have htw : ∀ e ∈ es.takeWhile (fun e => Nat.beq e.1 n), e.1 = n := by
        intro e he
        have hb := List.mem_takeWhile_imp he
        exact eq_of_nbeq hb
      have h1 := tableSpec_prime hprime htw hrs
      have h2 := tableSpec_append hmid hrest (by omega) (by omega)
      have h3 := tableSpec_append h1 h2 (by omega) (by omega)
      rw [List.nil_append, List.takeWhile_append_dropWhile] at h3
      exact h3
    | false =>
      rw [hcb] at h
      have h' : walk S A C Q fuel (n + 2) es = true := h
      have hnp : ¬ n.Prime := by
        intro hp
        have := coprimeB_iff.2 ((hpr n le_rfl (by omega)).1 hp)
        rw [hcb] at this
        exact absurd this (by decide)
      have hrest := ih (n + 2) es (by omega) (by omega) hpr' h'
      have h0 : TableSpec S A C n (n + 1) [] :=
        tableSpec_empty S A C _ _ (fun x h1 h2 => by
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

def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773]

theorem tier19 : (∀ q, q.Prime → q < 23 → q ∣ Q19) ∧ (∀ q, q.Prime → q ∣ Q19 → q < 20) :=
  tier_aux [2, 3, 5, 7, 11, 13, 17, 19] Q19 23 20 23 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem tier23 : (∀ q, q.Prime → q < 29 → q ∣ Q23) ∧ (∀ q, q.Prime → q ∣ Q23 → q < 24) :=
  tier_aux [2, 3, 5, 7, 11, 13, 17, 19, 23] Q23 29 24 29 (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem tier773 : (∀ q, q.Prime → q < 787 → q ∣ Q773) ∧ (∀ q, q.Prime → q ∣ Q773 → q < 774) :=
  tier_aux smallPrimes Q773 787 774 29 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def TierOK (c : Chunk) : Prop :=
  (c.Q = Q19 ∧ 20 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 529) ∨
  (c.Q = Q23 ∧ 24 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 841) ∨
  (c.Q = Q773 ∧ 774 ≤ c.lo + 1 ∧ c.lo + 2 * c.len < 619369)

instance : DecidablePred TierOK := fun c => by
  unfold TierOK
  infer_instance

theorem tier_prime_iff {c : Chunk} (ht : TierOK c) {x : ℕ} (h1 : c.lo + 1 ≤ x)
    (h2 : x ≤ c.lo + 2 * c.len) : x.Prime ↔ Nat.gcd x c.Q = 1 := by
  rcases ht with ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩ | ⟨hQ, ha, hb⟩
  · rw [hQ]
    exact prime_iff_gcd tier19.1 tier19.2 (by omega) (by omega) (by omega)
  · rw [hQ]
    exact prime_iff_gcd tier23.1 tier23.2 (by omega) (by omega) (by omega)
  · rw [hQ]
    exact prime_iff_gcd tier773.1 tier773.2 (by omega) (by omega) (by omega)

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

theorem chain_sound (S A C : ℕ) (entry : ℕ → ℕ × ℕ) : ∀ (cs : List Chunk) (lo s : ℕ),
    chainB lo s cs = true → (∀ c ∈ cs, chunkCheck S A C entry c = true) →
    TableSpec S A C (lo + 1) (endLo lo cs + 1) ((List.range' s (endS s cs - s)).map entry) ∧
      lo ≤ endLo lo cs ∧ s ≤ endS s cs := by
  intro cs
  induction cs with
  | nil =>
    intro lo s _ _
    refine ⟨?_, le_rfl, le_rfl⟩
    show TableSpec S A C (lo + 1) (lo + 1) ((List.range' s (s - s)).map entry)
    rw [Nat.sub_self]
    exact tableSpec_empty S A C _ _ (fun x h1 h2 => by omega)
  | cons c cs ih =>
    intro lo s h hall
    have h' : (decide (c.lo = lo ∧ c.s = s ∧ c.lo % 2 = 0 ∧ 2 < c.lo ∧ TierOK c) &&
      chainB (c.lo + 2 * c.len) (c.s + c.k) cs) = true := h
    obtain ⟨hd, hrest⟩ := Bool.and_eq_true_iff.mp h'
    obtain ⟨hlo, hs, hev, h2, ht⟩ := of_decide_eq_true hd
    subst hlo
    subst hs
    have hc : walk S A C c.Q c.len (c.lo + 1) ((List.range' c.s c.k).map entry) = true :=
      hall c (by simp)
    have hw := walk_sound S A C c.Q c.len (c.lo + 1) _ (by omega) (by omega)
      (fun x h1 h2 => tier_prime_iff ht h1 (by omega)) hc
    obtain ⟨ih1, ih2, ih3⟩ := ih (c.lo + 2 * c.len) (c.s + c.k) hrest
      (fun c' hc' => hall c' (List.mem_cons_of_mem _ hc'))
    have e1 : c.lo + 1 + 2 * c.len = c.lo + 2 * c.len + 1 := by omega
    rw [e1] at hw
    refine ⟨?_, ?_, ?_⟩
    · show TableSpec S A C (c.lo + 1) (endLo (c.lo + 2 * c.len) cs + 1)
        ((List.range' c.s (endS (c.s + c.k) cs - c.s)).map entry)
      have hk : endS (c.s + c.k) cs - c.s = c.k + (endS (c.s + c.k) cs - (c.s + c.k)) := by omega
      rw [hk, ← List.range'_append_1, List.map_append]
      exact tableSpec_append hw ih1 (by omega) (by omega)
    · show c.lo ≤ endLo (c.lo + 2 * c.len) cs
      omega
    · show c.s ≤ endS (c.s + c.k) cs
      omega

end Elkies28.PTable
end

-- Elkies28.PTable.Table
section
namespace Elkies28.PTable

def entries : List (ℕ × ℕ) := (List.range' 0 numEntries).map entry

theorem entries_length : entries.length = numEntries := by
  unfold entries
  rw [List.length_map, List.length_range']

theorem chain_ok : chainB 20 0 chunks = true := by decide +kernel
theorem endLo_chunks : endLo 20 chunks = 601320 := by decide +kernel
theorem endS_chunks : endS 0 chunks = numEntries := by decide +kernel

theorem tableSpec_entries : TableSpec 3 A4 A6 21 601321 entries := by
  have h := (chain_sound 3 A4 A6 entry chunks 20 0 chain_ok chunks_ok).1
  rw [endLo_chunks, endS_chunks, Nat.sub_zero] at h
  exact h

theorem gZ_eval (x : ℤ) : gZ.eval x = x ^ 3 - 3 * x ^ 2 - (A4 : ℤ) * x + (A6 : ℤ) := by
  simp [gZ, A4, A6]

theorem isRootMod_gZ (p r : ℕ) : IsRootMod 3 A4 A6 p r ↔ (p : ℤ) ∣ gZ.eval (r : ℤ) := by
  have h : ((r ^ 3 + A6 : ℕ) : ℤ) - ((3 * r ^ 2 + A4 * r : ℕ) : ℤ)
      = (r : ℤ) ^ 3 - 3 * (r : ℤ) ^ 2 - (A4 : ℤ) * (r : ℤ) + (A6 : ℤ) := by
    push_cast
    ring
  unfold IsRootMod
  rw [gZ_eval, ← h]
  exact ⟨fun hr => Nat.modEq_iff_dvd.1 (Eq.symm hr), fun hd => Eq.symm (Nat.modEq_iff_dvd.2 hd)⟩

theorem mem_entries_iff (p r : ℕ) :
    (p, r) ∈ entries ↔ 19 < p ∧ p ≤ 601319 ∧ p.Prime ∧ r < p ∧ (p : ℤ) ∣ gZ.eval (r : ℤ) := by
  have h := tableSpec_entries.2 (p, r)
  dsimp only at h
  rw [h, isRootMod_gZ]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hodd := h3.eq_two_or_odd
    exact ⟨by omega, by omega, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hodd := h3.eq_two_or_odd
    exact ⟨by omega, by omega, h3, h4, h5⟩

theorem mem_entries_iff_entry (e : ℕ × ℕ) : e ∈ entries ↔ ∃ i < numEntries, entry i = e := by
  unfold entries
  rw [List.mem_map]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.mem_range'_1] at hi
    exact ⟨i, by omega, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, List.mem_range'_1.2 ⟨Nat.zero_le i, by omega⟩, he⟩

theorem table_complete : ∀ p : ℕ, p.Prime → 19 < p → p ≤ 601319 → ∀ r : ℕ, r < p →
    (p : ℤ) ∣ gZ.eval (r : ℤ) → (p, r) ∈ entries :=
  fun p hp h1 h2 r hr hd => (mem_entries_iff p r).2 ⟨h1, h2, hp, hr, hd⟩

theorem entry_complete : ∀ p : ℕ, p.Prime → 19 < p → p ≤ 601319 → ∀ r : ℕ, r < p →
    (p : ℤ) ∣ gZ.eval (r : ℤ) → ∃ i < numEntries, entry i = (p, r) :=
  fun p hp h1 h2 r hr hd => (mem_entries_iff_entry _).1 (table_complete p hp h1 h2 r hr hd)

theorem entry_sound (i : ℕ) (hi : i < numEntries) :
    (entry i).1.Prime ∧ 19 < (entry i).1 ∧ (entry i).1 ≤ 601319 ∧ (entry i).2 < (entry i).1 ∧
      ((entry i).1 : ℤ) ∣ gZ.eval ((entry i).2 : ℤ) := by
  have hm : entry i ∈ entries := (mem_entries_iff_entry _).2 ⟨i, hi, rfl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := (tableSpec_entries.2 (entry i)).1 hm
  have hodd := h3.eq_two_or_odd
  exact ⟨h3, by omega, by omega, h4, (isRootMod_gZ _ _).1 h5⟩

theorem entry_strictMono {i j : ℕ} (hij : i < j) (hj : j < numEntries) : LexLt (entry i) (entry j) := by
  have hp := tableSpec_entries.1
  unfold entries at hp
  rw [List.pairwise_map] at hp
  have h := List.pairwise_iff_getElem.1 hp i j (by rw [List.length_range']; omega)
    (by rw [List.length_range']; omega) hij
  simpa [List.getElem_range'] using h

theorem no_root_of_not_mem {p : ℕ} (hp : p.Prime) (h1 : 19 < p) (h2 : p ≤ 601319)
    (h : ∀ i < numEntries, (entry i).1 ≠ p) (r : ℕ) (hr : r < p) : ¬ (p : ℤ) ∣ gZ.eval (r : ℤ) := by
  intro hd
  obtain ⟨i, hi, he⟩ := entry_complete p hp h1 h2 r hr hd
  exact h i hi (by rw [he])

theorem numEntries_eq : numEntries = 49110 := rfl
theorem entry_first : entry 0 = (29, 3) := by decide +kernel
theorem entry_last : entry 49109 = (601319, 230215) := by decide +kernel

theorem entry_48463 : entry 4884 = (48463, 30596) ∧ entry 4885 = (48463, 35737) ∧ entry 4886 = (48473, 4021) := by
  decide +kernel
theorem rootsCheck_23 : rootsCheck 3 A4 A6 23 [] = true := by decide +kernel
theorem rootsCheck_29 : rootsCheck 3 A4 A6 29 [3] = true := by decide +kernel
theorem rootsCheck_29_bad : rootsCheck 3 A4 A6 29 [] = false := by decide +kernel
theorem rootsCheck_41_bad : rootsCheck 3 A4 A6 41 [1] = false := by decide +kernel

end Elkies28.PTable
end

-- Elkies28.PTable
section

end

-- Elkies28.BadKD.Generic
section
open NumberField UniqueFactorizationMonoid

namespace Elkies28.BadKD

variable {K : Type*} [Field K] [NumberField K]

theorem eq_and_eq_of_dvd_of_mul_dvd {a b A B : ℕ} (hA : 0 < A) (hB : 0 < B) (ha : a ∣ A)
    (hb : b ∣ B) (h : A * B ∣ a * b) : a = A ∧ b = B := by
  have ha' : a ≤ A := Nat.le_of_dvd hA ha
  have hb' : b ≤ B := Nat.le_of_dvd hB hb
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos ha hA
  have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hb hB
  have hab : A * B ≤ a * b := Nat.le_of_dvd (Nat.mul_pos ha0 hb0) h
  constructor
  · by_contra hne
    have hlt : a < A := lt_of_le_of_ne ha' hne
    have h1 : a * b < A * b := mul_lt_mul_of_pos_right hlt hb0
    have h2 : A * b ≤ A * B := Nat.mul_le_mul_left A hb'
    exact absurd hab (not_le.mpr (lt_of_lt_of_le h1 h2))
  · by_contra hne
    have hlt : b < B := lt_of_le_of_ne hb' hne
    have h1 : a * b < a * B := mul_lt_mul_of_pos_left hlt ha0
    have h2 : a * B ≤ A * B := Nat.mul_le_mul_right B ha'
    exact absurd hab (not_le.mpr (lt_of_lt_of_le h1 h2))

theorem ne_zero_of_ne_bot {I : Ideal (𝓞 K)} (h : I ≠ ⊥) : I ≠ 0 := by
  rw [Ideal.zero_eq_bot]; exact h

theorem span_singleton_ne_bot {x : 𝓞 K} (hx : x ≠ 0) : Ideal.span {x} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]; exact hx

theorem left_mem_span_pair (a b : 𝓞 K) : a ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert _ _)

theorem right_mem_span_pair (a b : 𝓞 K) : b ∈ Ideal.span {a, b} :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

theorem span_pair_mul_span_pair_le (c a b : 𝓞 K) :
    Ideal.span {c, a} * Ideal.span {c, b} ≤ Ideal.span {c, a * b} := by
  have hc := left_mem_span_pair c (a * b)
  have hab := right_mem_span_pair c (a * b)
  rw [Ideal.span_pair_mul_span_pair, Ideal.span_le]
  rintro x (rfl | rfl | rfl | rfl)
  · exact (Ideal.span {c, a * b}).mul_mem_left _ hc
  · exact (Ideal.span {c, a * b}).mul_mem_right _ hc
  · exact (Ideal.span {c, a * b}).mul_mem_left _ hc
  · exact hab

theorem span_pair_le_span_of_dvd {c x : 𝓞 K} (h : c ∣ x) :
    Ideal.span {c, x} ≤ Ideal.span {c} := by
  rw [Ideal.span_le]
  rintro y (hy | hy)
  · rw [hy]; exact Ideal.mem_span_singleton_self _
  · rw [Set.mem_singleton_iff.mp hy]; exact Ideal.mem_span_singleton.mpr h

theorem eq_of_le_of_absNorm_dvd {I J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) (h : I ≤ J)
    (hd : Ideal.absNorm I ∣ Ideal.absNorm J) : I = J := by
  obtain ⟨L, rfl⟩ := Ideal.dvd_iff_le.mpr h
  have hJ0 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [map_mul] at hd
  have hL : Ideal.absNorm L = 1 := by
    have h' : Ideal.absNorm J * Ideal.absNorm L ∣ Ideal.absNorm J * 1 := by rwa [mul_one]
    exact Nat.dvd_one.mp ((mul_dvd_mul_iff_left hJ0).mp h')
  rw [Ideal.absNorm_eq_one_iff.mp hL, Ideal.mul_top]

theorem eq_of_isPrime_of_le {P Q : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hP : P.IsPrime)
    (h : Q ≤ P) : P = Q :=
  ((hQ.isMaximal hQ0).eq_of_le hP.ne_top h).symm

theorem le_of_pow_le {I P : Ideal (𝓞 K)} (hP : P.IsPrime) {n : ℕ} (h : I ^ n ≤ P) : I ≤ P :=
  fun _ hx => hP.mem_of_pow_mem n (h (Ideal.pow_mem_pow hx n))

theorem mem_pow_of_mul_mem {Q : Ideal (𝓞 K)} (hQ : Prime Q) {a b : 𝓞 K} {k : ℕ}
    (h : a * b ∈ Q ^ k) (hb : b ∉ Q) : a ∈ Q ^ k := by
  rw [← Ideal.dvd_span_singleton] at h ⊢
  rw [← Ideal.span_singleton_mul_span_singleton] at h
  exact hQ.pow_dvd_of_dvd_mul_right k (fun hd => hb (Ideal.dvd_span_singleton.mp hd)) h

theorem count_normalizedFactors_eq_multiplicity [DecidableEq (Ideal (𝓞 K))] {Q I : Ideal (𝓞 K)}
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hI : I ≠ ⊥) :
    (normalizedFactors I).count Q = multiplicity Q I := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  have h := emultiplicity_eq_count_normalizedFactors hP.irreducible (ne_zero_of_ne_bot hI)
  rw [normalize_eq,
    (FiniteMultiplicity.of_prime_left hP (ne_zero_of_ne_bot hI)).emultiplicity_eq_multiplicity] at h
  exact_mod_cast h.symm

theorem exists_eq_pow_mul {Q I : Ideal (𝓞 K)} (hQ : Prime Q) (hI : I ≠ ⊥) :
    ∃ (a : ℕ) (J : Ideal (𝓞 K)), I = Q ^ a * J ∧ ¬ Q ∣ J ∧ multiplicity Q I = a := by
  obtain ⟨J, hJ, hJ'⟩ :=
    (FiniteMultiplicity.of_prime_left hQ (ne_zero_of_ne_bot hI)).exists_eq_pow_mul_and_not_dvd
  exact ⟨_, J, hJ, hJ', rfl⟩

theorem multiplicity_pow_mul_of_ne {Q Q' J : Ideal (𝓞 K)} (hQ' : Q'.IsPrime) (hQ'0 : Q' ≠ ⊥)
    (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) (hne : Q' ≠ Q) (a : ℕ) (hJ : J ≠ ⊥) :
    multiplicity Q' (Q ^ a * J) = multiplicity Q' J := by
  have hP' : Prime Q' := Ideal.prime_of_isPrime hQ'0 hQ'
  have hnd : ¬ Q' ∣ Q ^ a := fun h =>
    hne ((hQ.isMaximal hQ0).eq_of_le hQ'.ne_top (Ideal.dvd_iff_le.mp (hP'.dvd_of_dvd_pow h))).symm
  have hne0 : Q ^ a * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero a (ne_zero_of_ne_bot hQ0)) (ne_zero_of_ne_bot hJ)
  rw [multiplicity_mul hP' (FiniteMultiplicity.of_prime_left hP' hne0),
    multiplicity_eq_zero_of_not_dvd hnd, zero_add]

section Prime

variable {p : ℕ} [hp : Fact p.Prime]

theorem le_exp_of_natAbs {s n m : ℕ} {N : ℤ} (hN : N.natAbs = p ^ s * m) (hm : ¬ p ∣ m)
    (h1 : (p : ℤ) ^ n ∣ N) : n ≤ s := by
  have h1' : p ^ n ∣ N.natAbs := Int.natCast_dvd.mp (by exact_mod_cast h1)
  rw [hN] at h1'
  have hcop : Nat.Coprime (p ^ n) m :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hm)
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp (hcop.dvd_of_dvd_mul_right h1')

theorem exp_le_of_natAbs {s n m : ℕ} {N : ℤ} (hN : N.natAbs = p ^ s * m)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ N) : s ≤ n := by
  by_contra hlt
  rw [not_le] at hlt
  apply h2
  have h : p ^ (n + 1) ∣ N.natAbs := by
    rw [hN]; exact Dvd.dvd.mul_right (pow_dvd_pow p (Nat.succ_le_of_lt hlt)) m
  exact_mod_cast Int.natCast_dvd.mpr h

theorem not_dvd_of_mul_eq {q D N M : ℤ} {m f : ℕ} (h : D * N = M) (hD : q ^ m ∣ D)
    (hM : ¬ q ^ (m + f) ∣ M) : ¬ q ^ f ∣ N := by
  intro hN
  apply hM
  rw [← h, pow_add]
  exact mul_dvd_mul hD hN

theorem ne_bot_of_absNorm_eq_pow {Q : Ideal (𝓞 K)} {f : ℕ} (hQ : Ideal.absNorm Q = p ^ f) :
    Q ≠ ⊥ := by
  rintro rfl
  rw [Ideal.absNorm_bot] at hQ
  exact (pow_ne_zero f hp.out.ne_zero) hQ.symm

theorem ne_top_of_absNorm_eq_pow {Q : Ideal (𝓞 K)} {f : ℕ} (hf : f ≠ 0)
    (hQ : Ideal.absNorm Q = p ^ f) : Q ≠ ⊤ := by
  rintro rfl
  rw [Ideal.absNorm_top] at hQ
  have h1 : 1 < p ^ f := Nat.one_lt_pow hf hp.out.one_lt
  omega

theorem ne_bot_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : Q ≠ ⊥ :=
  ne_bot_of_absNorm_eq_pow (f := 1) (by rw [hQ, pow_one])

theorem ne_top_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : Q ≠ ⊤ :=
  ne_top_of_absNorm_eq_pow (f := 1) one_ne_zero (by rw [hQ, pow_one])

theorem isPrime_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : Q.IsPrime :=
  Ideal.isPrime_of_irreducible_absNorm (by rw [hQ]; exact hp.out.prime.irreducible)

theorem natCast_mem_of_absNorm {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) : (p : 𝓞 K) ∈ Q := by
  have h := Ideal.absNorm_mem Q
  rwa [hQ] at h

theorem natCast_mem_of_absNorm_eq_pow {Q : Ideal (𝓞 K)} {f : ℕ} (hQ : Q.IsPrime)
    (hN : Ideal.absNorm Q = p ^ f) : (p : 𝓞 K) ∈ Q := by
  have h := Ideal.absNorm_mem Q
  rw [hN, Nat.cast_pow] at h
  exact hQ.mem_of_pow_mem f h

theorem intCast_mem_iff {Q : Ideal (𝓞 K)} (hpQ : (p : 𝓞 K) ∈ Q) (hQ : Q ≠ ⊤) (n : ℤ) :
    (n : 𝓞 K) ∈ Q ↔ (p : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hnd
    have hcop : IsCoprime (p : ℤ) n :=
      (Nat.prime_iff_prime_int.mp hp.out).irreducible.coprime_iff_not_dvd.mpr hnd
    obtain ⟨a, b, hab⟩ := hcop
    apply hQ
    rw [Ideal.eq_top_iff_one]
    have h1 : ((a * p + b * n : ℤ) : 𝓞 K) = 1 := by rw [hab, Int.cast_one]
    rw [← h1, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hn)
  · rintro ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_natCast]
    exact Q.mul_mem_right _ hpQ

theorem exists_int_sub_mem {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p) (x : 𝓞 K) :
    ∃ n : ℤ, x - (n : 𝓞 K) ∈ Q := by
  have hcard : Nat.card (𝓞 K ⧸ Q) = p := by rw [← Ideal.absNorm_eq_natCard]; exact hQ
  have h1 : (Ideal.Quotient.mk Q) 1 ≠ 0 := by
    rw [Ne, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.eq_top_iff_one]
    exact ne_top_of_absNorm hQ
  have hmem : (Ideal.Quotient.mk Q) x ∈ AddSubgroup.zmultiples ((Ideal.Quotient.mk Q) 1) :=
    mem_zmultiples_of_prime_card hcard h1
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  refine ⟨n, ?_⟩
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← hn]
  simp

theorem exists_maximal_of_dvd_absNorm {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥)
    (h : p ∣ Ideal.absNorm J) :
    ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ J ≤ P ∧ (p : 𝓞 K) ∈ P := by
  by_contra hcon
  have htop : J ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
    by_contra hne
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal _ hne
    exact hcon ⟨P, hP, le_sup_left.trans hle,
      hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))⟩
  have hfin : Finite (𝓞 K ⧸ J) :=
    (Ideal.absNorm_ne_zero_iff J).mp (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  rw [Ideal.absNorm_eq_natCard] at h
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p h
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpy : (p : 𝓞 K) * y ∈ J := by
    have h0 := addOrderOf_nsmul_eq_zero ((Ideal.Quotient.mk J) y)
    rw [hx] at h0
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul]
    exact h0
  have hy : y ∉ J := by
    intro hy
    have h0 : (Ideal.Quotient.mk J) y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    rw [h0, addOrderOf_zero] at hx
    exact hp.out.ne_one hx.symm
  have h1 : (1 : 𝓞 K) ∈ J ⊔ Ideal.span {(p : 𝓞 K)} := by rw [htop]; trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  apply hy
  have e : y = a * y + c * ((p : 𝓞 K) * y) := by linear_combination (-y) * hab
  rw [e]
  exact J.add_mem (J.mul_mem_right _ ha) (J.mul_mem_left _ hpy)

theorem absNorm_span_pair_dvd (h3 : Module.finrank ℚ K = 3) {π : 𝓞 K} (f : ℕ)
    (hN : ¬ (p : ℤ) ^ (f + 1) ∣ Algebra.norm ℤ π) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π}) ∣ p ^ f := by
  have h1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π}) ∣ p ^ 3 := by
    have h := Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (left_mem_span_pair (p : 𝓞 K) π)))
    rwa [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h3] at h
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp.out).mp h1
  rw [hk]
  apply pow_dvd_pow
  by_contra hlt
  rw [not_le] at hlt
  apply hN
  have h2 : (Ideal.absNorm (Ideal.span {(p : 𝓞 K), π}) : ℤ) ∣ Algebra.norm ℤ π :=
    Ideal.absNorm_dvd_norm_of_mem (right_mem_span_pair _ _)
  rw [hk] at h2
  push_cast at h2
  exact (pow_dvd_pow (p : ℤ) (Nat.succ_le_of_lt hlt)).trans h2

theorem eq_of_mul_le_span (h3 : Module.finrank ℚ K = 3) {I1 I2 : Ideal (𝓞 K)} {a b : ℕ}
    (hab : a + b = 3) (h1 : Ideal.absNorm I1 ∣ p ^ a) (h2 : Ideal.absNorm I2 ∣ p ^ b)
    (hle : I1 * I2 ≤ Ideal.span {(p : 𝓞 K)}) :
    Ideal.absNorm I1 = p ^ a ∧ Ideal.absNorm I2 = p ^ b ∧
      Ideal.span {(p : 𝓞 K)} = I1 * I2 := by
  have hpos : 0 < p := hp.out.pos
  have hN : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ a * p ^ b := by
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, h3, ← pow_add, hab]
  have hd : p ^ a * p ^ b ∣ Ideal.absNorm I1 * Ideal.absNorm I2 := by
    rw [← hN, ← map_mul]; exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨e1, e2⟩ := eq_and_eq_of_dvd_of_mul_dvd (pow_pos hpos a) (pow_pos hpos b) h1 h2 hd
  have hbot : Ideal.span {(p : 𝓞 K)} ≠ ⊥ :=
    span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have hdvd : Ideal.absNorm (I1 * I2) ∣ Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) :=
    Eq.dvd (by rw [map_mul, e1, e2, hN])
  exact ⟨e1, e2, (eq_of_le_of_absNorm_dvd hbot hle hdvd).symm⟩

theorem shapeT (h3 : Module.finrank ℚ K = 3) {π1 π2 π3 w : 𝓞 K}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π2)
    (h3' : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π3) (hid : π1 * π2 * π3 = (p : 𝓞 K) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π3}) = p ∧
    Ideal.span {(p : 𝓞 K)} =
      Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} * Ideal.span {(p : 𝓞 K), π3} := by
  have d1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h1
  have d2 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h2
  have d3 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π3}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h3'
  rw [pow_one] at d2 d3
  have d23 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2} * Ideal.span {(p : 𝓞 K), π3}) ∣ p ^ 2 := by
    rw [map_mul, pow_two]; exact mul_dvd_mul d2 d3
  have hle : Ideal.span {(p : 𝓞 K), π1} *
      (Ideal.span {(p : 𝓞 K), π2} * Ideal.span {(p : 𝓞 K), π3}) ≤ Ideal.span {(p : 𝓞 K)} :=
    ((Ideal.mul_mono le_rfl (span_pair_mul_span_pair_le _ π2 π3)).trans
      (span_pair_mul_span_pair_le _ π1 (π2 * π3))).trans
      (span_pair_le_span_of_dvd ⟨w, by rw [← hid]; ring⟩)
  obtain ⟨e1, e23, hs⟩ := eq_of_mul_le_span h3 (a := 1) (b := 2) rfl d1 d23 hle
  rw [pow_one] at e1
  rw [map_mul] at e23
  obtain ⟨e2, e3⟩ := eq_and_eq_of_dvd_of_mul_dvd hp.out.pos hp.out.pos d2 d3
    (Eq.dvd (by rw [e23, pow_two]))
  exact ⟨e1, e2, e3, by rw [mul_assoc]; exact hs⟩

theorem shapeR (h3 : Module.finrank ℚ K = 3) {π1 π2 w : 𝓞 K}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π2)
    (hid : π1 * π2 ^ 2 = (p : 𝓞 K) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) = p ∧
    Ideal.span {(p : 𝓞 K)} = Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} ^ 2 := by
  obtain ⟨e1, e2, -, hs⟩ := shapeT h3 h1 h2 h2 (w := w) (by rw [← hid]; ring)
  exact ⟨e1, e2, by rw [pow_two, ← mul_assoc]; exact hs⟩

theorem shapeA (h3 : Module.finrank ℚ K = 3) {π1 π2 w : 𝓞 K}
    (h1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π1) (h2 : ¬ (p : ℤ) ^ 3 ∣ Algebra.norm ℤ π2)
    (hid : π1 * π2 = (p : 𝓞 K) * w) :
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) = p ∧
    Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) = p ^ 2 ∧
    Ideal.span {(p : 𝓞 K)} = Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} := by
  have d1 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π1}) ∣ p ^ 1 := absNorm_span_pair_dvd h3 1 h1
  have d2 : Ideal.absNorm (Ideal.span {(p : 𝓞 K), π2}) ∣ p ^ 2 := absNorm_span_pair_dvd h3 2 h2
  have hle : Ideal.span {(p : 𝓞 K), π1} * Ideal.span {(p : 𝓞 K), π2} ≤ Ideal.span {(p : 𝓞 K)} :=
    (span_pair_mul_span_pair_le _ π1 π2).trans (span_pair_le_span_of_dvd ⟨w, hid⟩)
  obtain ⟨e1, e2, hs⟩ := eq_of_mul_le_span h3 (a := 1) (b := 2) rfl d1 d2 hle
  rw [pow_one] at e1
  exact ⟨e1, e2, hs⟩

theorem isPrime_of_absNorm_sq {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p ^ 2)
    (x : 𝓞 K) (s t : ℤ) (hx : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) ∈ Q)
    (hirr : ∀ n : ZMod p, n ^ 2 + (s : ZMod p) * n + (t : ZMod p) ≠ 0) : Q.IsPrime := by
  have hQtop : Q ≠ ⊤ := ne_top_of_absNorm_eq_pow two_ne_zero hQ
  have hQbot : Q ≠ ⊥ := ne_bot_of_absNorm_eq_pow hQ
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal Q hQtop
  have hMd : Ideal.absNorm M ∣ p ^ 2 := by
    rw [← hQ]; exact Ideal.absNorm_dvd_absNorm_of_le hle
  obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow hp.out).mp hMd
  have hk2 : k = 2 := by
    by_contra hne
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [pow_zero] at hk'
      exact hM.ne_top (Ideal.absNorm_eq_one_iff.mp hk')
    · rw [pow_one] at hk'
      obtain ⟨n, hn⟩ := exists_int_sub_mem hk' x
      have hmem : ((n ^ 2 + s * n + t : ℤ) : 𝓞 K) ∈ M := by
        have e : ((n ^ 2 + s * n + t : ℤ) : 𝓞 K) =
            (x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K)) - (x - (n : 𝓞 K)) * (x + (n : 𝓞 K) + (s : 𝓞 K)) := by
          push_cast; ring
        rw [e]
        exact M.sub_mem (hle hx) (M.mul_mem_right _ hn)
      have hdvd := (intCast_mem_iff (natCast_mem_of_absNorm hk') hM.ne_top _).mp hmem
      have h0 := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hdvd
      push_cast at h0
      exact hirr (n : ZMod p) h0
  subst hk2
  have hMbot : M ≠ ⊥ := fun h0 => hQbot (le_bot_iff.mp (h0 ▸ hle))
  have hQM : Q = M := eq_of_le_of_absNorm_dvd hMbot hle (Eq.dvd (by rw [hQ, hk']))
  rw [hQM]
  exact hM.isPrime

theorem multiplicity_span_natCast {Q J : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) {e : ℕ}
    (hspan : Ideal.span {(p : 𝓞 K)} = Q ^ e * J) (hJ : ¬ J ≤ Q) :
    multiplicity Q (Ideal.span {(p : 𝓞 K)}) = e := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  rw [hspan]
  refine multiplicity_eq_of_dvd_of_not_dvd (Dvd.intro _ rfl) (fun h => hJ ?_)
  rw [pow_succ] at h
  exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left (pow_ne_zero e hP.ne_zero)).mp h)

theorem multiplicity_intCast {Q : Ideal (𝓞 K)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥)
    (hpQ : (p : 𝓞 K) ∈ Q) {e : ℕ} (he : multiplicity Q (Ideal.span {(p : 𝓞 K)}) = e) {n : ℤ}
    {v : ℕ} (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q (Ideal.span {(n : 𝓞 K)}) = e * v := by
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  obtain ⟨m, rfl⟩ := h1
  have hm : ¬ (p : ℤ) ∣ m := fun ⟨c, hc⟩ => h2 ⟨c, by rw [hc]; ring⟩
  have hmQ : ¬ Q ∣ Ideal.span {(m : 𝓞 K)} := fun h =>
    hm ((intCast_mem_iff hpQ hQ.ne_top m).mp (Ideal.dvd_span_singleton.mp h))
  have hm0 : (m : 𝓞 K) ≠ 0 := by
    intro h0
    have hm' : m = 0 := by exact_mod_cast h0
    exact hm (hm' ▸ dvd_zero _)
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have e0 : (((p : ℤ) ^ v * m : ℤ) : 𝓞 K) = (p : 𝓞 K) ^ v * (m : 𝓞 K) := by
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  have hne : Ideal.span {(p : 𝓞 K)} ^ v * Ideal.span {(m : 𝓞 K)} ≠ 0 :=
    mul_ne_zero (pow_ne_zero v (ne_zero_of_ne_bot (span_singleton_ne_bot hp0)))
      (ne_zero_of_ne_bot (span_singleton_ne_bot hm0))
  rw [e0, ← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_pow,
    multiplicity_mul hP (FiniteMultiplicity.of_prime_left hP hne), multiplicity_pow hP, he,
    multiplicity_eq_zero_of_not_dvd hmQ, add_zero, Nat.mul_comm v e]

theorem intCast_mem_pow_iff {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p)
    (hp2 : (p : 𝓞 K) ∉ Q ^ 2) (j : ℕ) (n : ℤ) :
    (n : 𝓞 K) ∈ Q ^ j ↔ (p : ℤ) ^ j ∣ n := by
  have hQp : Prime Q := Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  have hpQ : (p : 𝓞 K) ∈ Q := natCast_mem_of_absNorm hQ
  have hQtop : Q ≠ ⊤ := ne_top_of_absNorm hQ
  constructor
  · induction j generalizing n with
    | zero => intro _; simp
    | succ j ih =>
      intro hn
      have hnQ : (n : 𝓞 K) ∈ Q := Ideal.pow_le_self (Nat.succ_ne_zero j) hn
      obtain ⟨m, rfl⟩ := (intCast_mem_iff hpQ hQtop n).mp hnQ
      have hm : (m : 𝓞 K) ∈ Q ^ j := by
        rw [Int.cast_mul, Int.cast_natCast] at hn
        obtain ⟨J, hJ⟩ : Q ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_span_singleton.mpr hpQ
        have hJQ : ¬ Q ∣ J := by
          rintro ⟨L, rfl⟩
          apply hp2
          rw [← Ideal.dvd_span_singleton, hJ, pow_two, ← mul_assoc]
          exact Dvd.intro _ rfl
        rw [← Ideal.dvd_span_singleton, ← Ideal.span_singleton_mul_span_singleton, hJ,
          pow_succ', mul_assoc] at hn
        have h' := (mul_dvd_mul_iff_left hQp.ne_zero).mp hn
        exact Ideal.dvd_span_singleton.mp (hQp.pow_dvd_of_dvd_mul_left j hJQ h')
      rw [pow_succ']
      exact mul_dvd_mul_left _ (ih m hm)
  · rintro ⟨m, rfl⟩
    rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact (Q ^ j).mul_mem_right _ (Ideal.pow_mem_pow hpQ j)

theorem multiplicity_linear {Q : Ideal (𝓞 K)} (hQ : Ideal.absNorm Q = p)
    (hp2 : (p : 𝓞 K) ∉ Q ^ 2) {t : 𝓞 K} {R : ℤ} {k : ℕ} (ht : t - (R : 𝓞 K) ∈ Q ^ k)
    (A B : ℤ) {j : ℕ} (hj : j < k) (h1 : (p : ℤ) ^ j ∣ A + B * R)
    (h2 : ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R) :
    multiplicity Q (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * t}) = j := by
  have e : (A : 𝓞 K) + (B : 𝓞 K) * t = ((A + B * R : ℤ) : 𝓞 K) + (B : 𝓞 K) * (t - (R : 𝓞 K)) := by
    push_cast; ring
  have ht1 : t - (R : 𝓞 K) ∈ Q ^ (j + 1) := Ideal.pow_le_pow_right (Nat.succ_le_of_lt hj) ht
  have ht0 : t - (R : 𝓞 K) ∈ Q ^ j := Ideal.pow_le_pow_right (Nat.le_succ j) ht1
  have hmem : (A : 𝓞 K) + (B : 𝓞 K) * t ∈ Q ^ j := by
    rw [e]
    exact (Q ^ j).add_mem ((intCast_mem_pow_iff hQ hp2 j _).mpr h1) ((Q ^ j).mul_mem_left _ ht0)
  have hnot : (A : 𝓞 K) + (B : 𝓞 K) * t ∉ Q ^ (j + 1) := by
    intro hm
    apply h2
    rw [← intCast_mem_pow_iff hQ hp2 (j + 1)]
    have e' : ((A + B * R : ℤ) : 𝓞 K) =
        ((A : 𝓞 K) + (B : 𝓞 K) * t) - (B : 𝓞 K) * (t - (R : 𝓞 K)) := by
      push_cast; ring
    rw [e']
    exact (Q ^ (j + 1)).sub_mem hm ((Q ^ (j + 1)).mul_mem_left _ ht1)
  exact multiplicity_eq_of_dvd_of_not_dvd (Ideal.dvd_span_singleton.mpr hmem)
    (fun h => hnot (Ideal.dvd_span_singleton.mp h))

theorem ne_of_sub_eq_intCast {Q Q' : Ideal (𝓞 K)} (hpQ : (p : 𝓞 K) ∈ Q) (hQ : Q ≠ ⊤)
    {x y : 𝓞 K} (hx : x ∈ Q) (hy : y ∈ Q') {c : ℤ} (h : x - y = (c : 𝓞 K))
    (hc : ¬ (p : ℤ) ∣ c) : Q ≠ Q' := by
  rintro rfl
  apply hc
  rw [← intCast_mem_iff hpQ hQ, ← h]
  exact Q.sub_mem hx hy

theorem peel {Q I : Ideal (𝓞 K)} {f : ℕ} (hQ : Q.IsPrime) (hN : Ideal.absNorm Q = p ^ f)
    (hI : I ≠ ⊥) :
    ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧ ¬ J ≤ Q ∧ J ∣ I ∧
      Ideal.absNorm I = p ^ (f * multiplicity Q I) * Ideal.absNorm J ∧
      ∀ Q' : Ideal (𝓞 K), Q'.IsPrime → Q' ≠ ⊥ → Q' ≠ Q →
        multiplicity Q' J = multiplicity Q' I := by
  have hQ0 : Q ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN
  have hP : Prime Q := Ideal.prime_of_isPrime hQ0 hQ
  obtain ⟨a, J, rfl, hJ', ha⟩ := exists_eq_pow_mul hP hI
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact hI (Ideal.mul_bot _)
  refine ⟨J, hJ0, fun h => hJ' (Ideal.dvd_iff_le.mpr h), Dvd.intro_left _ rfl, ?_, ?_⟩
  · rw [ha, map_mul, map_pow, hN, ← pow_mul]
  · intro Q' hQ' hQ'0 hne
    exact (multiplicity_pow_mul_of_ne hQ' hQ'0 hQ hQ0 hne a hJ0).symm

theorem absNorm_eq_two {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 : ℕ} (hQ1 : Q1.IsPrime) (hQ2 : Q2.IsPrime)
    (hN1 : Ideal.absNorm Q1 = p ^ f1) (hN2 : Ideal.absNorm Q2 = p ^ f2) (hne : Q1 ≠ Q2)
    (hall : ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → P = Q1 ∨ P = Q2)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, ¬ p ∣ m ∧
      Ideal.absNorm I = p ^ (f1 * multiplicity Q1 I + f2 * multiplicity Q2 I) * m := by
  have hb2 : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN2
  obtain ⟨J1, hJ1, hJ1Q, hJ1I, hn1, hm1⟩ := peel hQ1 hN1 hI
  obtain ⟨J2, hJ2, hJ2Q, hJ2I, hn2, hm2⟩ := peel hQ2 hN2 hJ1
  refine ⟨Ideal.absNorm J2, ?_, ?_⟩
  · intro hdvd
    obtain ⟨P, hP, hle, hpP⟩ := exists_maximal_of_dvd_absNorm hJ2 hdvd
    have h21 : J1 ≤ J2 := Ideal.dvd_iff_le.mp hJ2I
    rcases hall P hP.isPrime hpP with h | h
    · exact hJ1Q (h ▸ (h21.trans hle))
    · exact hJ2Q (h ▸ hle)
  · rw [hn1, hn2, hm1 Q2 hQ2 hb2 (Ne.symm hne)]
    ring

theorem absNorm_eq_three {Q1 Q2 Q3 : Ideal (𝓞 K)} {f1 f2 f3 : ℕ} (hQ1 : Q1.IsPrime)
    (hQ2 : Q2.IsPrime) (hQ3 : Q3.IsPrime) (hN1 : Ideal.absNorm Q1 = p ^ f1)
    (hN2 : Ideal.absNorm Q2 = p ^ f2) (hN3 : Ideal.absNorm Q3 = p ^ f3) (h12 : Q1 ≠ Q2)
    (h13 : Q1 ≠ Q3) (h23 : Q2 ≠ Q3)
    (hall : ∀ P : Ideal (𝓞 K), P.IsPrime → (p : 𝓞 K) ∈ P → P = Q1 ∨ P = Q2 ∨ P = Q3)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Ideal.absNorm I =
      p ^ (f1 * multiplicity Q1 I + f2 * multiplicity Q2 I + f3 * multiplicity Q3 I) * m := by
  have hb2 : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN2
  have hb3 : Q3 ≠ ⊥ := ne_bot_of_absNorm_eq_pow hN3
  obtain ⟨J1, hJ1, hJ1Q, hJ1I, hn1, hm1⟩ := peel hQ1 hN1 hI
  obtain ⟨J2, hJ2, hJ2Q, hJ2I, hn2, hm2⟩ := peel hQ2 hN2 hJ1
  obtain ⟨J3, hJ3, hJ3Q, hJ3I, hn3, hm3⟩ := peel hQ3 hN3 hJ2
  refine ⟨Ideal.absNorm J3, ?_, ?_⟩
  · intro hdvd
    obtain ⟨P, hP, hle, hpP⟩ := exists_maximal_of_dvd_absNorm hJ3 hdvd
    have h32 : J2 ≤ J3 := Ideal.dvd_iff_le.mp hJ3I
    have h21 : J1 ≤ J2 := Ideal.dvd_iff_le.mp hJ2I
    rcases hall P hP.isPrime hpP with h | h | h
    · exact hJ1Q (h ▸ (h21.trans (h32.trans hle)))
    · exact hJ2Q (h ▸ (h32.trans hle))
    · exact hJ3Q (h ▸ hle)
  · rw [hn1, hn2, hn3, hm2 Q3 hQ3 hb3 (Ne.symm h23), hm1 Q3 hQ3 hb3 (Ne.symm h13),
      hm1 Q2 hQ2 hb2 (Ne.symm h12)]
    ring

structure TwoPrimes (p : ℕ) (Q1 Q2 : Ideal (𝓞 K)) (f1 f2 e1 e2 : ℕ) : Prop where
  prime1 : Q1.IsPrime
  prime2 : Q2.IsPrime
  norm1 : Ideal.absNorm Q1 = p ^ f1
  norm2 : Ideal.absNorm Q2 = p ^ f2
  ne : Q1 ≠ Q2
  span_eq : Ideal.span {(p : 𝓞 K)} = Q1 ^ e1 * Q2 ^ e2

namespace TwoPrimes

variable {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 e1 e2 : ℕ}

theorem ne_bot1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : Q1 ≠ ⊥ := ne_bot_of_absNorm_eq_pow h.norm1

theorem ne_bot2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : Q2 ≠ ⊥ := ne_bot_of_absNorm_eq_pow h.norm2

theorem natCast_mem1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : (p : 𝓞 K) ∈ Q1 :=
  natCast_mem_of_absNorm_eq_pow h.prime1 h.norm1

theorem natCast_mem2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) : (p : 𝓞 K) ∈ Q2 :=
  natCast_mem_of_absNorm_eq_pow h.prime2 h.norm2

theorem eq_of_mem (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hpP : (p : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 := by
  have hle : Q1 ^ e1 * Q2 ^ e2 ≤ P := by
    rw [← h.span_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  rcases hP.mul_le.mp hle with h' | h'
  · exact Or.inl (eq_of_isPrime_of_le h.prime1 h.ne_bot1 hP (le_of_pow_le hP h'))
  · exact Or.inr (eq_of_isPrime_of_le h.prime2 h.ne_bot2 hP (le_of_pow_le hP h'))

theorem multiplicity_p1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) :
    multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) = e1 :=
  multiplicity_span_natCast h.prime1 h.ne_bot1 h.span_eq (fun hle =>
    h.ne (eq_of_isPrime_of_le h.prime2 h.ne_bot2 h.prime1 (le_of_pow_le h.prime1 hle)))

theorem multiplicity_p2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) :
    multiplicity Q2 (Ideal.span {(p : 𝓞 K)}) = e2 :=
  multiplicity_span_natCast h.prime2 h.ne_bot2 (h.span_eq.trans (mul_comm _ _)) (fun hle =>
    h.ne (eq_of_isPrime_of_le h.prime1 h.ne_bot1 h.prime2 (le_of_pow_le h.prime2 hle)).symm)

theorem multiplicity_intCast1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {n : ℤ} {v : ℕ}
    (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = e1 * v :=
  multiplicity_intCast h.prime1 h.ne_bot1 h.natCast_mem1 h.multiplicity_p1 h1 h2

theorem multiplicity_intCast2 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {n : ℤ} {v : ℕ}
    (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q2 (Ideal.span {(n : 𝓞 K)}) = e2 * v :=
  multiplicity_intCast h.prime2 h.ne_bot2 h.natCast_mem2 h.multiplicity_p2 h1 h2

theorem natCast_notMem_sq1 (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) (he : e1 = 1) :
    (p : 𝓞 K) ∉ Q1 ^ 2 := by
  intro hmem
  have h1 := h.multiplicity_p1
  have hP : Prime Q1 := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have hle : 2 ≤ multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) :=
    (FiniteMultiplicity.of_prime_left hP (ne_zero_of_ne_bot
      (span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)))).le_multiplicity_of_pow_dvd
      (Ideal.dvd_span_singleton.mpr hmem)
  omega

theorem sum (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) {x : 𝓞 K} {n : ℕ}
    (h1 : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Algebra.norm ℤ x) :
    f1 * multiplicity Q1 (Ideal.span {x}) + f2 * multiplicity Q2 (Ideal.span {x}) = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h2 (by rw [Algebra.norm_zero]; exact dvd_zero _)
  obtain ⟨m, hm, hI⟩ := absNorm_eq_two h.prime1 h.prime2 h.norm1 h.norm2 h.ne
    (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  exact le_antisymm (exp_le_of_natAbs hI h2) (le_exp_of_natAbs hI hm h1)

end TwoPrimes

structure ThreePrimes (p : ℕ) (Q1 Q2 Q3 : Ideal (𝓞 K)) : Prop where
  norm1 : Ideal.absNorm Q1 = p
  norm2 : Ideal.absNorm Q2 = p
  norm3 : Ideal.absNorm Q3 = p
  ne12 : Q1 ≠ Q2
  ne13 : Q1 ≠ Q3
  ne23 : Q2 ≠ Q3
  span_eq : Ideal.span {(p : 𝓞 K)} = Q1 * Q2 * Q3

namespace ThreePrimes

variable {Q1 Q2 Q3 : Ideal (𝓞 K)}

theorem rot (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q2 Q3 Q1 :=
  ⟨h.norm2, h.norm3, h.norm1, h.ne23, h.ne12.symm, h.ne13.symm,
    by rw [h.span_eq, mul_assoc, mul_comm Q1 (Q2 * Q3)]⟩

theorem swap23 (h : ThreePrimes p Q1 Q2 Q3) : ThreePrimes p Q1 Q3 Q2 :=
  ⟨h.norm1, h.norm3, h.norm2, h.ne13, h.ne12, h.ne23.symm,
    by rw [h.span_eq, mul_assoc, mul_comm Q2 Q3, ← mul_assoc]⟩

theorem prime1 (h : ThreePrimes p Q1 Q2 Q3) : Q1.IsPrime := isPrime_of_absNorm h.norm1
theorem prime2 (h : ThreePrimes p Q1 Q2 Q3) : Q2.IsPrime := isPrime_of_absNorm h.norm2
theorem prime3 (h : ThreePrimes p Q1 Q2 Q3) : Q3.IsPrime := isPrime_of_absNorm h.norm3
theorem ne_bot1 (h : ThreePrimes p Q1 Q2 Q3) : Q1 ≠ ⊥ := ne_bot_of_absNorm h.norm1
theorem ne_bot2 (h : ThreePrimes p Q1 Q2 Q3) : Q2 ≠ ⊥ := ne_bot_of_absNorm h.norm2
theorem ne_bot3 (h : ThreePrimes p Q1 Q2 Q3) : Q3 ≠ ⊥ := ne_bot_of_absNorm h.norm3

theorem eq_of_mem (h : ThreePrimes p Q1 Q2 Q3) {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    (hpP : (p : 𝓞 K) ∈ P) : P = Q1 ∨ P = Q2 ∨ P = Q3 := by
  have hle : Q1 * Q2 * Q3 ≤ P := by
    rw [← h.span_eq]; exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpP)
  rcases hP.mul_le.mp hle with h' | h'
  · rcases hP.mul_le.mp h' with h'' | h''
    · exact Or.inl (eq_of_isPrime_of_le h.prime1 h.ne_bot1 hP h'')
    · exact Or.inr (Or.inl (eq_of_isPrime_of_le h.prime2 h.ne_bot2 hP h''))
  · exact Or.inr (Or.inr (eq_of_isPrime_of_le h.prime3 h.ne_bot3 hP h'))

theorem multiplicity_p1 (h : ThreePrimes p Q1 Q2 Q3) :
    multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) = 1 := by
  refine multiplicity_span_natCast (J := Q2 * Q3) h.prime1 h.ne_bot1
    (by rw [h.span_eq, pow_one, mul_assoc]) (fun hle => ?_)
  rcases h.prime1.mul_le.mp hle with h' | h'
  · exact h.ne12 (eq_of_isPrime_of_le h.prime2 h.ne_bot2 h.prime1 h')
  · exact h.ne13 (eq_of_isPrime_of_le h.prime3 h.ne_bot3 h.prime1 h')

theorem natCast_notMem_sq1 (h : ThreePrimes p Q1 Q2 Q3) : (p : 𝓞 K) ∉ Q1 ^ 2 := by
  intro hmem
  have h1 := h.multiplicity_p1
  have hP : Prime Q1 := Ideal.prime_of_isPrime h.ne_bot1 h.prime1
  have hle : 2 ≤ multiplicity Q1 (Ideal.span {(p : 𝓞 K)}) :=
    (FiniteMultiplicity.of_prime_left hP (ne_zero_of_ne_bot
      (span_singleton_ne_bot (Nat.cast_ne_zero.mpr hp.out.ne_zero)))).le_multiplicity_of_pow_dvd
      (Ideal.dvd_span_singleton.mpr hmem)
  omega

theorem multiplicity_intCast1 (h : ThreePrimes p Q1 Q2 Q3) {n : ℤ} {v : ℕ}
    (h1 : (p : ℤ) ^ v ∣ n) (h2 : ¬ (p : ℤ) ^ (v + 1) ∣ n) :
    multiplicity Q1 (Ideal.span {(n : 𝓞 K)}) = v := by
  have h' := multiplicity_intCast h.prime1 h.ne_bot1 (natCast_mem_of_absNorm h.norm1)
    h.multiplicity_p1 h1 h2
  rwa [one_mul] at h'

theorem sum (h : ThreePrimes p Q1 Q2 Q3) {x : 𝓞 K} {n : ℕ}
    (h1 : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Algebra.norm ℤ x) :
    multiplicity Q1 (Ideal.span {x}) + multiplicity Q2 (Ideal.span {x}) +
      multiplicity Q3 (Ideal.span {x}) = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact h2 (by rw [Algebra.norm_zero]; exact dvd_zero _)
  obtain ⟨m, hm, hI⟩ := absNorm_eq_three (f1 := 1) (f2 := 1) (f3 := 1) h.prime1 h.prime2 h.prime3
    (by rw [h.norm1, pow_one]) (by rw [h.norm2, pow_one]) (by rw [h.norm3, pow_one])
    h.ne12 h.ne13 h.ne23 (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  have ha := exp_le_of_natAbs hI h2
  have hb := le_exp_of_natAbs hI hm h1
  omega

theorem mem_pow1 (h : ThreePrimes p Q1 Q2 Q3) {x : 𝓞 K} (hx : x ≠ 0) {n c2 c3 k : ℕ}
    (hn : (p : ℤ) ^ n ∣ Algebra.norm ℤ x) (h2 : x ∉ Q2 ^ (c2 + 1)) (h3 : x ∉ Q3 ^ (c3 + 1))
    (hk : k + c2 + c3 ≤ n) : x ∈ Q1 ^ k := by
  obtain ⟨m, hm, hI⟩ := absNorm_eq_three (f1 := 1) (f2 := 1) (f3 := 1) h.prime1 h.prime2 h.prime3
    (by rw [h.norm1, pow_one]) (by rw [h.norm2, pow_one]) (by rw [h.norm3, pow_one])
    h.ne12 h.ne13 h.ne23 (fun P hP hpP => h.eq_of_mem hP hpP) (span_singleton_ne_bot hx)
  rw [Ideal.absNorm_span_singleton] at hI
  have hle := le_exp_of_natAbs hI hm hn
  have hm2 : multiplicity Q2 (Ideal.span {x}) ≤ c2 := by
    by_contra hlt
    rw [not_le] at hlt
    exact h2 (Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (Nat.succ_le_of_lt hlt)))
  have hm3 : multiplicity Q3 (Ideal.span {x}) ≤ c3 := by
    by_contra hlt
    rw [not_le] at hlt
    exact h3 (Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity (Nat.succ_le_of_lt hlt)))
  have hk1 : k ≤ multiplicity Q1 (Ideal.span {x}) := by omega
  exact Ideal.dvd_span_singleton.mp (pow_dvd_of_le_multiplicity hk1)

end ThreePrimes

end Prime

end Elkies28.BadKD
end

-- Elkies28.BadKD.Basic
section
open NumberField

namespace Elkies28.BadKD

noncomputable section

def ω₂' : 𝓞 K := ⟨ω₂, isIntegral_ω₂⟩

def ω₃' : 𝓞 K := ⟨ω₃, isIntegral_ω₃⟩

@[simp] theorem algebraMap_ω₂' : algebraMap (𝓞 K) K ω₂' = ω₂ := rfl

@[simp] theorem algebraMap_ω₃' : algebraMap (𝓞 K) K ω₃' = ω₃ := rfl

def el (a b c : ℤ) : 𝓞 K := (a : 𝓞 K) + (b : 𝓞 K) * ω₂' + (c : 𝓞 K) * ω₃'

def gI (R : ℤ) : ℤ := R ^ 3 - 3 * R ^ 2 - 321084198649208425360531331349416684014883684994863304024 * R + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472

def gI' (R : ℤ) : ℤ := 3 * R ^ 2 - 6 * R - 321084198649208425360531331349416684014883684994863304024

def Nlin (A B : ℤ) : ℤ := A ^ 3 + 3 * A ^ 2 * B - 321084198649208425360531331349416684014883684994863304024 * A * B ^ 2 - 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 * B ^ 3

def hθ (R : ℤ) : 𝓞 K :=
  θ' ^ 2 + ((R : 𝓞 K) - 3) * θ' + ((R : 𝓞 K) ^ 2 - 3 * (R : 𝓞 K) - 321084198649208425360531331349416684014883684994863304024)

theorem θ'_rel : θ' ^ 3 - 3 * θ' ^ 2 - 321084198649208425360531331349416684014883684994863304024 * θ' + 2206823154881955613890111084185006103990780438996427543121024530962684124718863579472 = 0 := by
  apply RingOfIntegers.coe_injective
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, algebraMap_θ']
  exact θ_rel


theorem three_mul_ω₂' : ((3 : ℤ) : 𝓞 K) * ω₂' = θ' - ((1 : ℤ) : 𝓞 K) := by
  apply RingOfIntegers.coe_injective
  simp only [el, hθ, map_add, map_sub, map_mul, map_pow, map_neg, map_intCast, map_natCast,
    map_ofNat, map_one, map_zero, algebraMap_θ', algebraMap_ω₂', algebraMap_ω₃', ω₂, ω₃]
  push_cast
  ring

theorem sub_mul_hθ (R : ℤ) : (θ' - (R : 𝓞 K)) * hθ R = -((gI R : ℤ) : 𝓞 K) := by
  rw [hθ, gI]
  push_cast
  linear_combination θ'_rel

theorem hθ_eq (R : ℤ) :
    hθ R = ((gI' R : ℤ) : 𝓞 K) + (θ' - (R : 𝓞 K)) * (θ' + 2 * (R : 𝓞 K) - 3) := by
  rw [hθ, gI']
  push_cast
  ring

theorem norm_sub (R : ℤ) : Algebra.norm ℤ (θ' - (R : 𝓞 K)) = -gI R := by
  have h := norm_θ' (-R) 1
  have e : ((-R : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ' = θ' - (R : 𝓞 K) := by push_cast; ring
  rw [e] at h
  rw [h, gI]
  ring

theorem norm_linear (A B : ℤ) : Algebra.norm ℤ ((A : 𝓞 K) + (B : 𝓞 K) * θ') = Nlin A B := by
  rw [norm_θ', Nlin]

theorem norm_intCast (d : ℤ) : Algebra.norm ℤ ((d : ℤ) : 𝓞 K) = d ^ 3 := by
  rw [← eq_intCast (algebraMap ℤ (𝓞 K)) d, Algebra.norm_algebraMap, RingOfIntegers.rank, finrank_K]

theorem norm_of_mul_eq {d : ℤ} {π x : 𝓞 K} (h : (d : 𝓞 K) * π = x) :
    d ^ 3 * Algebra.norm ℤ π = Algebra.norm ℤ x := by
  rw [← h, map_mul, norm_intCast]

theorem not_sq_dvd_norm_of_mul {p : ℕ} {d a b : ℤ} {π : 𝓞 K} (m : ℕ)
    (h : (d : 𝓞 K) * π = (θ' - (a : 𝓞 K)) * (θ' - (b : 𝓞 K))) (hd : (p : ℤ) ^ m ∣ d ^ 3)
    (hM : ¬ (p : ℤ) ^ (m + 2) ∣ gI a * gI b) : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π := by
  have h' := norm_of_mul_eq h
  rw [map_mul, norm_sub, norm_sub, neg_mul_neg] at h'
  exact not_dvd_of_mul_eq h' hd hM

theorem norm_hθ {R : ℤ} (hR : gI R ≠ 0) : Algebra.norm ℤ (hθ R) = gI R ^ 2 := by
  have h := congrArg (Algebra.norm ℤ) (sub_mul_hθ R)
  rw [map_mul, norm_sub, ← Int.cast_neg, norm_intCast] at h
  have hne : -gI R ≠ 0 := neg_ne_zero.mpr hR
  apply mul_left_cancel₀ hne
  rw [h]
  ring

def P1 (p : ℕ) (R : ℤ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), θ' - (R : 𝓞 K)}

def P2A (p : ℕ) (R : ℤ) : Ideal (𝓞 K) := Ideal.span {(p : 𝓞 K), hθ R}

theorem natCast_mem_P1 (p : ℕ) (R : ℤ) : (p : 𝓞 K) ∈ P1 p R := left_mem_span_pair _ _

theorem self_mem_P1 (p : ℕ) (R : ℤ) : θ' - (R : 𝓞 K) ∈ P1 p R := right_mem_span_pair _ _

theorem natCast_mem_P2A (p : ℕ) (R : ℤ) : (p : 𝓞 K) ∈ P2A p R := left_mem_span_pair _ _

theorem hθ_mem_P2A (p : ℕ) (R : ℤ) : hθ R ∈ P2A p R := right_mem_span_pair _ _

theorem sub_mem_P1 {p : ℕ} {R0 R : ℤ} (hR : (p : ℤ) ∣ R - R0) : θ' - (R : 𝓞 K) ∈ P1 p R0 := by
  obtain ⟨c, hc⟩ := hR
  have h2 : R = R0 + p * c := by linarith
  subst h2
  have e : θ' - ((R0 + (p : ℤ) * c : ℤ) : 𝓞 K) =
      (θ' - (R0 : 𝓞 K)) - (p : 𝓞 K) * (c : 𝓞 K) := by
    push_cast; ring
  rw [e]
  exact (P1 p R0).sub_mem (self_mem_P1 p R0) ((P1 p R0).mul_mem_right _ (natCast_mem_P1 p R0))

section SimpleRoot

variable {p : ℕ} [hp : Fact p.Prime] {R0 : ℤ}

theorem hθ_notMem_P1 (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0) {R : ℤ}
    (hR : (p : ℤ) ∣ R - R0) : hθ R ∉ P1 p R0 := by
  intro hmem
  have h1 : ((gI' R : ℤ) : 𝓞 K) ∈ P1 p R0 := by
    have e : ((gI' R : ℤ) : 𝓞 K) = hθ R - (θ' - (R : 𝓞 K)) * (θ' + 2 * (R : 𝓞 K) - 3) := by
      rw [hθ_eq R]; ring
    rw [e]
    exact (P1 p R0).sub_mem hmem ((P1 p R0).mul_mem_right _ (sub_mem_P1 hR))
  have h2 : (p : ℤ) ∣ gI' R :=
    (intCast_mem_iff (natCast_mem_P1 p R0) (ne_top_of_absNorm hQ) _).mp h1
  apply hd
  obtain ⟨c, hc⟩ := hR
  have e : gI' R0 = gI' R - (p : ℤ) * (c * (3 * (R + R0) - 6)) := by
    simp only [gI']
    linear_combination (-(3 * (R + R0) - 6)) * hc
  rw [e]
  exact dvd_sub h2 (Dvd.intro _ rfl)

theorem sub_mem_P1_pow (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0) {R : ℤ}
    (hR : (p : ℤ) ∣ R - R0) {k : ℕ} (hk : (p : ℤ) ^ k ∣ gI R) :
    θ' - (R : 𝓞 K) ∈ P1 p R0 ^ k := by
  have hP : Prime (P1 p R0) :=
    Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  refine mem_pow_of_mul_mem hP (b := hθ R) ?_ (hθ_notMem_P1 hQ hd hR)
  rw [sub_mul_hθ]
  obtain ⟨c, hc⟩ := hk
  rw [hc, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  exact neg_mem ((P1 p R0 ^ k).mul_mem_right _ (Ideal.pow_mem_pow (natCast_mem_P1 p R0) k))

theorem natCast_notMem_P1_sq (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) : (p : 𝓞 K) ∉ P1 p R0 ^ 2 := by
  intro hmem
  have hP : Prime (P1 p R0) :=
    Ideal.prime_of_isPrime (ne_bot_of_absNorm hQ) (isPrime_of_absNorm hQ)
  have h1 : (p : ℤ) ∣ gI R0 := by
    have h := Ideal.absNorm_dvd_norm_of_mem (self_mem_P1 p R0)
    rw [hQ, norm_sub, dvd_neg] at h
    exact h
  obtain ⟨c, hc⟩ := h1
  have hmem2 : θ' - (R0 : 𝓞 K) ∈ P1 p R0 ^ 2 := by
    refine mem_pow_of_mul_mem hP (b := hθ R0) ?_ (hθ_notMem_P1 hQ hd (by rw [sub_self]; exact dvd_zero _))
    rw [sub_mul_hθ, hc, Int.cast_mul, Int.cast_natCast]
    exact neg_mem ((P1 p R0 ^ 2).mul_mem_right _ hmem)
  have h := Ideal.absNorm_dvd_norm_of_mem hmem2
  rw [map_pow, hQ, norm_sub, dvd_neg] at h
  exact h2 (by exact_mod_cast h)

theorem multiplicity_P1 (hQ : Ideal.absNorm (P1 p R0) = p) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) {R : ℤ} {k : ℕ} (hR : (p : ℤ) ∣ R - R0)
    (hk : (p : ℤ) ^ k ∣ gI R) (A B : ℤ) {j : ℕ} (hj : j < k) (h1 : (p : ℤ) ^ j ∣ A + B * R)
    (h2' : ¬ (p : ℤ) ^ (j + 1) ∣ A + B * R) :
    multiplicity (P1 p R0) (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = j :=
  multiplicity_linear hQ (natCast_notMem_P1_sq hQ hd h2) (sub_mem_P1_pow hQ hd hR hk) A B hj h1 h2'

theorem twoPrimes_A (h1 : (p : ℤ) ∣ gI R0) (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) {x u v : 𝓞 K} {s t : ℤ}
    (hx : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) = (p : 𝓞 K) * u + hθ R0 * v)
    (hirr : ∀ n : ZMod p, n ^ 2 + (s : ZMod p) * n + (t : ZMod p) ≠ 0) :
    TwoPrimes p (P1 p R0) (P2A p R0) 1 2 1 1 := by
  have hg0 : gI R0 ≠ 0 := fun h0 => h2 (by rw [h0]; exact dvd_zero _)
  obtain ⟨c, hc⟩ := h1
  have hpc : ¬ (p : ℤ) ∣ c := fun ⟨e, he⟩ => h2 ⟨e, by rw [hc, he]; ring⟩
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hN2 : ¬ (p : ℤ) ^ 3 ∣ Algebra.norm ℤ (hθ R0) := by
    rw [norm_hθ hg0, hc]
    intro h
    have h' : (p : ℤ) ^ 2 * (p : ℤ) ∣ (p : ℤ) ^ 2 * c ^ 2 := by
      have e : ((p : ℤ) * c) ^ 2 = (p : ℤ) ^ 2 * c ^ 2 := by ring
      rw [← e, ← pow_succ]
      exact h
    have h'' := (mul_dvd_mul_iff_left (pow_ne_zero 2 hpi.ne_zero)).mp h'
    exact hpc (hpi.dvd_of_dvd_pow h'')
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by
    rw [norm_sub, dvd_neg]; exact h2
  have hid : (θ' - (R0 : 𝓞 K)) * hθ R0 = (p : 𝓞 K) * (-(c : 𝓞 K)) := by
    rw [sub_mul_hθ, hc, Int.cast_mul, Int.cast_natCast]; ring
  obtain ⟨e1, e2, hs⟩ := shapeA finrank_K hN1 hN2 hid
  have e1' : Ideal.absNorm (P1 p R0) = p := e1
  have e2' : Ideal.absNorm (P2A p R0) = p ^ 2 := e2
  have hs' : Ideal.span {(p : 𝓞 K)} = P1 p R0 * P2A p R0 := hs
  have hmem : x ^ 2 + (s : 𝓞 K) * x + (t : 𝓞 K) ∈ P2A p R0 := by
    rw [hx]
    exact (P2A p R0).add_mem ((P2A p R0).mul_mem_right _ (natCast_mem_P2A p R0))
      ((P2A p R0).mul_mem_right _ (hθ_mem_P2A p R0))
  refine
    { prime1 := isPrime_of_absNorm e1'
      prime2 := isPrime_of_absNorm_sq e2' x s t hmem hirr
      norm1 := by rw [pow_one]; exact e1'
      norm2 := e2'
      ne := ?_
      span_eq := by rw [pow_one, pow_one]; exact hs' }
  intro heq
  have h := congrArg Ideal.absNorm heq
  rw [e1', e2'] at h
  have h2le := hp.out.two_le
  nlinarith

theorem twoPrimes_R {π w : 𝓞 K} (h2 : ¬ (p : ℤ) ^ 2 ∣ gI R0) (hd : ¬ (p : ℤ) ∣ gI' R0)
    (hπ : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ π)
    (hid : (θ' - (R0 : 𝓞 K)) * π ^ 2 = (p : 𝓞 K) * w) :
    TwoPrimes p (P1 p R0) (Ideal.span {(p : 𝓞 K), π}) 1 1 1 2 := by
  have hN1 : ¬ (p : ℤ) ^ 2 ∣ Algebra.norm ℤ (θ' - (R0 : 𝓞 K)) := by
    rw [norm_sub, dvd_neg]; exact h2
  obtain ⟨e1, e2, hs⟩ := shapeR finrank_K hN1 hπ hid
  have e1' : Ideal.absNorm (P1 p R0) = p := e1
  have hs' : Ideal.span {(p : 𝓞 K)} = P1 p R0 * Ideal.span {(p : 𝓞 K), π} ^ 2 := hs
  have hsq := natCast_notMem_P1_sq e1' hd h2
  refine
    { prime1 := isPrime_of_absNorm e1'
      prime2 := isPrime_of_absNorm e2
      norm1 := by rw [pow_one]; exact e1'
      norm2 := by rw [pow_one]; exact e2
      ne := ?_
      span_eq := by rw [pow_one]; exact hs' }
  intro heq
  apply hsq
  have hle : Ideal.span {(p : 𝓞 K)} ≤ P1 p R0 ^ 2 := by
    rw [hs', ← heq]
    exact Ideal.mul_le_right
  exact hle (Ideal.mem_span_singleton_self _)

end SimpleRoot

theorem TwoPrimes.sum_linear {p : ℕ} [Fact p.Prime] {Q1 Q2 : Ideal (𝓞 K)} {f1 f2 e1 e2 : ℕ}
    (h : TwoPrimes p Q1 Q2 f1 f2 e1 e2) (A B : ℤ) {n : ℕ} (h1 : (p : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Nlin A B) :
    f1 * multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      f2 * multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  h.sum (by rw [norm_linear]; exact h1) (by rw [norm_linear]; exact h2)

theorem ThreePrimes.sum_linear {p : ℕ} [Fact p.Prime] {Q1 Q2 Q3 : Ideal (𝓞 K)}
    (h : ThreePrimes p Q1 Q2 Q3) (A B : ℤ) {n : ℕ} (h1 : (p : ℤ) ^ n ∣ Nlin A B)
    (h2 : ¬ (p : ℤ) ^ (n + 1) ∣ Nlin A B) :
    multiplicity Q1 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q2 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) +
      multiplicity Q3 (Ideal.span {(A : 𝓞 K) + (B : 𝓞 K) * θ'}) = n :=
  h.sum (by rw [norm_linear]; exact h1) (by rw [norm_linear]; exact h2)

end

end Elkies28.BadKD
end

-- Elkies28.ClassGroupTools
section
open UniqueFactorizationMonoid
open scoped nonZeroDivisors Pointwise

namespace Elkies28

section IdealClass

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

lemma mem_nonZeroDivisors_of_ne_bot {I : Ideal R} (h : I ≠ ⊥) : I ∈ (Ideal R)⁰ :=
  mem_nonZeroDivisors_of_ne_zero h

open Classical in

noncomputable def idealClass (I : Ideal R) : ClassGroup R :=
  if h : I = ⊥ then 1 else ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_bot h⟩

theorem idealClass_of_ne_bot {I : Ideal R} (h : I ≠ ⊥) :
    idealClass I = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_of_ne_bot h⟩ := by
  simp [idealClass, h]

theorem idealClass_bot : idealClass (⊥ : Ideal R) = 1 := by
  simp [idealClass]

theorem idealClass_mk0 (I : (Ideal R)⁰) : idealClass (I : Ideal R) = ClassGroup.mk0 I := by
  have h : (I : Ideal R) ≠ ⊥ := nonZeroDivisors.coe_ne_zero I
  rw [idealClass_of_ne_bot h]

theorem idealClass_eq_one_iff {I : Ideal R} (hI : I ≠ ⊥) : idealClass I = 1 ↔ I.IsPrincipal := by
  rw [idealClass_of_ne_bot hI]
  exact ClassGroup.mk0_eq_one_iff _

theorem idealClass_span_singleton (x : R) : idealClass (Ideal.span {x}) = 1 := by
  by_cases h : Ideal.span {x} = (⊥ : Ideal R)
  · rw [h, idealClass_bot]
  · exact (idealClass_eq_one_iff h).mpr ⟨⟨x, rfl⟩⟩

theorem idealClass_eq_one_of_isPrincipal {I : Ideal R} (hI : I.IsPrincipal) : idealClass I = 1 := by
  obtain ⟨⟨x, rfl⟩⟩ := hI
  exact idealClass_span_singleton x

theorem idealClass_top : idealClass (⊤ : Ideal R) = 1 := by
  rw [← Ideal.span_singleton_one]
  exact idealClass_span_singleton 1

theorem idealClass_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    idealClass (I * J) = idealClass I * idealClass J := by
  have hIJ : I * J ≠ ⊥ := mul_ne_zero hI hJ
  have e : (⟨I * J, mem_nonZeroDivisors_of_ne_bot hIJ⟩ : (Ideal R)⁰) =
      ⟨I, mem_nonZeroDivisors_of_ne_bot hI⟩ * ⟨J, mem_nonZeroDivisors_of_ne_bot hJ⟩ :=
    Subtype.ext rfl
  rw [idealClass_of_ne_bot hI, idealClass_of_ne_bot hJ, idealClass_of_ne_bot hIJ, e, map_mul]

theorem idealClass_pow {I : Ideal R} (hI : I ≠ ⊥) (n : ℕ) :
    idealClass (I ^ n) = idealClass I ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, idealClass_top]
  | succ n ih => rw [pow_succ, pow_succ, idealClass_mul (pow_ne_zero n hI) hI, ih]

theorem idealClass_multiset_prod (s : Multiset (Ideal R)) (hs : ∀ I ∈ s, I ≠ ⊥) :
    idealClass s.prod = (s.map idealClass).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top, idealClass_top]
  | cons a s ih =>
    have ha : a ≠ ⊥ := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ I ∈ s, I ≠ ⊥ := fun I hI => hs I (Multiset.mem_cons_of_mem hI)
    have hprod : s.prod ≠ ⊥ := Multiset.prod_ne_zero (fun h => hs' _ h rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, idealClass_mul ha hprod, ih hs']

theorem prod_idealClass_normalizedFactors {I : Ideal R} (hI : I ≠ ⊥) :
    ((normalizedFactors I).map idealClass).prod = idealClass I := by
  rw [← idealClass_multiset_prod _ (fun P hP => (prime_of_normalized_factor P hP).ne_zero),
    Ideal.prod_normalizedFactors_eq_self hI]

theorem prod_idealClass_pow_count_of_ne_bot [DecidableEq (Ideal R)] {I : Ideal R} (hI : I ≠ ⊥)
    (s : Finset (Ideal R)) (hs : ∀ P ∈ normalizedFactors I, P ∈ s) :
    ∏ P ∈ s, idealClass P ^ (normalizedFactors I).count P = idealClass I := by
  rw [← prod_idealClass_normalizedFactors hI, Finset.prod_multiset_map_count]
  refine (Finset.prod_subset (fun P hP => hs P (Multiset.mem_toFinset.mp hP)) fun P _ hP => ?_).symm
  rw [Multiset.count_eq_zero_of_notMem (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero]

theorem prod_idealClass_pow_count [DecidableEq (Ideal R)] {β : R} (hβ : β ≠ 0)
    (s : Finset (Ideal R)) (hs : ∀ P ∈ normalizedFactors (Ideal.span {β}), P ∈ s) :
    ∏ P ∈ s, idealClass P ^ (normalizedFactors (Ideal.span {β})).count P = 1 := by
  rw [prod_idealClass_pow_count_of_ne_bot (mt Ideal.span_singleton_eq_bot.mp hβ) s hs,
    idealClass_span_singleton]

lemma pow_mod_two_of_sq_eq_one {V : Type*} [Monoid V] {x : V} (hx : x ^ 2 = 1) (n : ℕ) :
    x ^ (n % 2) = x ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, hx, one_pow, one_mul]

theorem prod_map_idealClass_pow_count_mod_two [DecidableEq (Ideal R)] {V : Type*} [CommGroup V]
    (φ : ClassGroup R →* V) (hφ : ∀ c, φ c ^ 2 = 1) {β : R} (hβ : β ≠ 0)
    (s : Finset (Ideal R)) (hs : ∀ P ∈ normalizedFactors (Ideal.span {β}), P ∈ s) :
    ∏ P ∈ s, φ (idealClass P) ^ ((normalizedFactors (Ideal.span {β})).count P % 2) = 1 := by
  have h := congrArg φ (prod_idealClass_pow_count hβ s hs)
  rw [map_prod, map_one] at h
  rw [← h]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [map_pow, pow_mod_two_of_sq_eq_one (hφ _)]

theorem idealClass_mem_of_odd_count [DecidableEq (Ideal R)] (H : Subgroup (ClassGroup R))
    (hH : ∀ c, c ^ 2 ∈ H) {β : R} (hβ : β ≠ 0) (P0 : Ideal R)
    (hodd : Odd ((normalizedFactors (Ideal.span {β})).count P0))
    (hothers : ∀ P ∈ normalizedFactors (Ideal.span {β}), P ≠ P0 →
      Even ((normalizedFactors (Ideal.span {β})).count P) ∨ idealClass P ∈ H) :
    idealClass P0 ∈ H := by
  have hP0 : P0 ∈ (normalizedFactors (Ideal.span {β})).toFinset :=
    Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hodd.pos)
  have key := prod_idealClass_pow_count hβ (normalizedFactors (Ideal.span {β})).toFinset
    (fun P hP => Multiset.mem_toFinset.mpr hP)
  rw [← Finset.mul_prod_erase _ _ hP0] at key
  have hrest : ∏ P ∈ (normalizedFactors (Ideal.span {β})).toFinset.erase P0,
      idealClass P ^ (normalizedFactors (Ideal.span {β})).count P ∈ H := by
    refine Subgroup.prod_mem H fun P hP => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hP
    rcases hothers P (Multiset.mem_toFinset.mp hmem) hne with ⟨k, hk⟩ | h
    · rw [hk, ← two_mul, pow_mul]
      exact H.pow_mem (hH _) k
    · exact H.pow_mem h _
  have hpow : idealClass P0 ^ (normalizedFactors (Ideal.span {β})).count P0 ∈ H := by
    rw [eq_inv_of_mul_eq_one_left key]
    exact H.inv_mem hrest
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_succ, pow_mul] at hpow
  exact (H.mul_mem_cancel_left (H.pow_mem (hH _) k)).mp hpow

theorem count_normalizedFactors_span_mul [DecidableEq (Ideal R)] {a b : R} (ha : a ≠ 0)
    (hb : b ≠ 0) (P : Ideal R) :
    (normalizedFactors (Ideal.span {a * b})).count P =
      (normalizedFactors (Ideal.span {a})).count P + (normalizedFactors (Ideal.span {b})).count P := by
  have ha' : Ideal.span {a} ≠ (0 : Ideal R) := mt Ideal.span_singleton_eq_bot.mp ha
  have hb' : Ideal.span {b} ≠ (0 : Ideal R) := mt Ideal.span_singleton_eq_bot.mp hb
  rw [← Ideal.span_singleton_mul_span_singleton, normalizedFactors_mul ha' hb', Multiset.count_add]

theorem count_normalizedFactors_span_multiset_prod [DecidableEq (Ideal R)] (s : Multiset R)
    (hs : ∀ b ∈ s, b ≠ 0) (P : Ideal R) :
    (normalizedFactors (Ideal.span {s.prod})).count P =
      (s.map fun b => (normalizedFactors (Ideal.span {b})).count P).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.prod_zero, Ideal.span_singleton_one, ← Ideal.one_eq_top, normalizedFactors_one]
    simp
  | cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ b ∈ s, b ≠ 0 := fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hs' _ h rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      count_normalizedFactors_span_mul ha hprod, ih hs']

theorem idealClass_mem_of_odd_count_prod [DecidableEq (Ideal R)] (H : Subgroup (ClassGroup R))
    (hH : ∀ c, c ^ 2 ∈ H) (s : Multiset R) (hs : ∀ b ∈ s, b ≠ 0) (P0 : Ideal R)
    (hodd : Odd (s.map fun b => (normalizedFactors (Ideal.span {b})).count P0).sum)
    (hothers : ∀ P : Ideal R, P.IsPrime → P ≠ ⊥ → P ≠ P0 →
      Even (s.map fun b => (normalizedFactors (Ideal.span {b})).count P).sum ∨ idealClass P ∈ H) :
    idealClass P0 ∈ H := by
  have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h => hs _ h rfl)
  refine idealClass_mem_of_odd_count H hH hprod P0 ?_ fun P hP hne => ?_
  · rwa [count_normalizedFactors_span_multiset_prod s hs]
  · rw [count_normalizedFactors_span_multiset_prod s hs]
    have hprime := prime_of_normalized_factor P hP
    exact hothers P (Ideal.isPrime_of_prime hprime) hprime.ne_zero hne

end IdealClass

section TwoTorsion

theorem quotient_sq_eq_one {G : Type*} [CommGroup G] (H : Subgroup G) (hH : ∀ c : G, c ^ 2 ∈ H)
    (x : G ⧸ H) : x * x = 1 := by
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  rw [← QuotientGroup.mk_mul, ← pow_two, QuotientGroup.eq_one_iff]
  exact hH c

theorem card_closure_le_two_pow {Q : Type*} [CommGroup Q] (hQ : ∀ x : Q, x ^ 2 = 1)
    (T : Finset Q) : Nat.card (Subgroup.closure (T : Set Q)) ≤ 2 ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert t T ht ih =>
    have h1 : Nat.card (Subgroup.zpowers t) ≤ 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one two_pos (hQ t)
    have h2 : Nat.card ((Subgroup.zpowers t : Set Q) * (Subgroup.closure (T : Set Q) : Set Q))
        ≤ 2 * 2 ^ T.card :=
      Set.natCard_mul_le.trans (Nat.mul_le_mul h1 ih)
    have h3 : Subgroup.closure ((insert t T : Finset Q) : Set Q) =
        Subgroup.zpowers t ⊔ Subgroup.closure (T : Set Q) := by
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure]
    rw [Finset.card_insert_of_notMem ht, pow_succ, mul_comm, h3]
    rw [← Subgroup.normal_mul] at h2
    exact h2

theorem card_two_torsion_le {G : Type*} [CommGroup G] [Finite G] (S : Set G)
    (hS : Subgroup.closure S = ⊤) (T : Finset G)
    (hST : S ⊆ Subgroup.closure ({c : G | ∃ x, c = x ^ 2} ∪ (T : Set G))) :
    Nat.card {c : G // c ^ 2 = 1} ≤ 2 ^ T.card := by
  classical
  have hker : Nat.card {c : G // c ^ 2 = 1} = Nat.card (powMonoidHom 2 : G →* G).ker :=
    Nat.card_congr (Equiv.subtypeEquivRight fun c => by
      rw [MonoidHom.mem_ker, powMonoidHom_apply])
  have h1 : Nat.card (powMonoidHom 2 : G →* G).ker * Nat.card (powMonoidHom 2 : G →* G).range
      = Nat.card G := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have h2 : Nat.card (powMonoidHom 2 : G →* G).range * (powMonoidHom 2 : G →* G).range.index
      = Nat.card G := Subgroup.card_mul_index _
  have hpos : 0 < Nat.card (powMonoidHom 2 : G →* G).range := Nat.card_pos
  have h3 : Nat.card (powMonoidHom 2 : G →* G).ker = (powMonoidHom 2 : G →* G).range.index := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [h1, mul_comm, h2]
  have hQ : ∀ x : G ⧸ (powMonoidHom 2 : G →* G).range, x ^ 2 = 1 := by
    intro x
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨c, rfl⟩
  have htop : Subgroup.closure ({c : G | ∃ x, c = x ^ 2} ∪ (T : Set G)) = ⊤ := by
    rw [eq_top_iff, ← hS]
    exact (Subgroup.closure_le _).mpr hST
  have hgen : Subgroup.closure ((T.image (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) :
      Finset (G ⧸ (powMonoidHom 2 : G →* G).range)) :
        Set (G ⧸ (powMonoidHom 2 : G →* G).range)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
    have hc : c ∈ Subgroup.closure ({c : G | ∃ x, c = x ^ 2} ∪ (T : Set G)) :=
      htop ▸ Subgroup.mem_top c
    have hc' := Subgroup.mem_map_of_mem (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) hc
    rw [MonoidHom.map_closure] at hc'
    refine (Subgroup.closure_le _).mpr ?_ hc'
    rintro _ ⟨y, hy | hy, rfl⟩
    · obtain ⟨x, rfl⟩ := hy
      have hx1 : (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) (x ^ 2) = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact ⟨x, rfl⟩
      rw [hx1]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
  calc Nat.card {c : G // c ^ 2 = 1} = (powMonoidHom 2 : G →* G).range.index := hker.trans h3
    _ = Nat.card (G ⧸ (powMonoidHom 2 : G →* G).range) := Subgroup.index_eq_card _
    _ = Nat.card (⊤ : Subgroup (G ⧸ (powMonoidHom 2 : G →* G).range)) := Subgroup.card_top.symm
    _ = Nat.card (Subgroup.closure ((T.image (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range) :
          Finset (G ⧸ (powMonoidHom 2 : G →* G).range)) :
            Set (G ⧸ (powMonoidHom 2 : G →* G).range))) := by rw [hgen]
    _ ≤ 2 ^ (T.image (QuotientGroup.mk' (powMonoidHom 2 : G →* G).range)).card :=
        card_closure_le_two_pow hQ _
    _ ≤ 2 ^ T.card := Nat.pow_le_pow_right two_pos Finset.card_image_le

end TwoTorsion

end Elkies28
end
