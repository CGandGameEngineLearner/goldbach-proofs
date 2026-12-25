import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Units
import Conjectures.CenterManuscripts.CuspDegreeBoundary.QuadConst
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Const

/-! Parabolas (manuscript Lemma parabola63): if quadratic integer polynomials take values in
M B at some u in B, they have a common integer root modulo M. -/

open Polynomial

namespace CDB
noncomputable section

def qv {R : Type*} [CommRing R] (t : ℤ × ℤ × ℤ) (x : R) : R := t.1 * x ^ 2 + t.2.1 * x + t.2.2

theorem qv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : ℤ × ℤ × ℤ) (x : R) :
    f (qv t x) = qv t (f x) := by
  simp [qv]

theorem qv_int {R : Type*} [CommRing R] (t : ℤ × ℤ × ℤ) (a : ℤ) : qv t (a : R) = ((qv t a : ℤ) : R) := by
  simp [qv]

theorem qv_sub {R : Type*} [CommRing R] (t : ℤ × ℤ × ℤ) (x y : R) :
    qv t x - qv t y = (x - y) * (t.1 * (x + y) + t.2.1) := by
  simp only [qv]; ring

theorem qv_div (t : ℤ × ℤ × ℤ) (l : ℤ) (hl : l ≠ 0) (h1 : l ∣ t.1) (h2 : l ∣ t.2.1)
    (h3 : l ∣ t.2.2) {R : Type*} [CommRing R] (x : R) :
    qv t x = (l : R) * qv (t.1 / l, t.2.1 / l, t.2.2 / l) x := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  obtain ⟨c, hc⟩ := h3
  simp only [qv, ha, hb, hc, Int.mul_ediv_cancel_left _ hl]
  push_cast; ring

theorem qv_shift (t : ℤ × ℤ × ℤ) (l a0 : ℤ) (hQ : l ∣ qv t a0) {R : Type*} [CommRing R]
    (x : R) : qv t ((a0 : R) + l * x) =
      (l : R) * qv (l * t.1, 2 * t.1 * a0 + t.2.1, qv t a0 / l) x := by
  have e := Int.mul_ediv_cancel' hQ
  have e' : (l : R) * ((qv t a0 / l : ℤ) : R) = ((qv t a0 : ℤ) : R) := by rw [← Int.cast_mul, e]
  rw [← qv_int] at e'
  simp only [qv] at e' ⊢
  push_cast at e' ⊢
  linear_combination -e'

def psi (l : ℕ) : ℤ[X] →+* (ZMod l)[X] := mapRingHom (Int.castRingHom (ZMod l))

theorem psi_C (l : ℕ) (z : ℤ) : psi l (C z) = C (z : ZMod l) := by simp [psi]

theorem quad_lin {K : Type*} [Field K] (P R : K[X]) (hR : R ≠ 0) (c2 c1 c0 : K)
    (hne : c2 ≠ 0 ∨ c1 ≠ 0 ∨ c0 ≠ 0) (h : C c2 * P ^ 2 + C c1 * P * R + C c0 * R ^ 2 = 0) :
    ∃ a : K, P = C a * R := by
  have hRφ : algebraMap K[X] (RatFunc K) R ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hR
  obtain ⟨a, ha⟩ := ratfunc_quad_const (algebraMap K[X] (RatFunc K) P /
      algebraMap K[X] (RatFunc K) R) c2 c1 c0 hne (by
    have := congrArg (algebraMap K[X] (RatFunc K)) h
    simp only [map_add, map_mul, map_pow, alg_C, map_zero] at this
    rw [div_pow]
    field_simp
    linear_combination this)
  refine ⟨a, ?_⟩
  apply RatFunc.algebraMap_injective K
  rw [map_mul, alg_C, ← ha]
  field_simp

variable (m : ℕ)

theorem int_of_dvd (l n : ℤ) (hl : l ≠ 0) (h : (l : BB m) ∣ (n : BB m)) : l ∣ n := by
  obtain ⟨w, hw⟩ := h
  have hlQ : (l : ℚ) ≠ 0 := by exact_mod_cast hl
  have hlR : (l : RatFunc ℚ) ≠ 0 := by exact_mod_cast hl
  have h1 := congrArg (iota m) hw
  rw [map_mul, map_intCast, map_intCast] at h1
  obtain ⟨k, hk⟩ := const_int m w ((n : ℚ) / l) (by
    rw [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, eq_div_iff hlR, h1]; ring)
  refine ⟨k, ?_⟩
  have : (n : ℚ) = l * k := by rw [← hk]; field_simp
  exact_mod_cast this

theorem zmod_dvd (l : ℕ) (s : ℤ[X]) (h : psi l s = 0) :
    C (l : ℤ) ∣ s := by
  unfold psi at h
  rw [coe_mapRingHom] at h
  rw [C_dvd_iff_dvd_coeff]
  intro n
  have := congrArg (fun q => q.coeff n) h
  simp only [coeff_map, coeff_zero, eq_intCast] at this
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this

theorem red (l : ℕ) (hl : l.Prime) (t : ℤ × ℤ × ℤ)
    (ht : ¬ ((l : ℤ) ∣ t.1 ∧ (l : ℤ) ∣ t.2.1 ∧ (l : ℤ) ∣ t.2.2)) (u : BB m)
    (hu : (l : BB m) ∣ qv t u) : ∃ a0 : ℤ, (l : BB m) ∣ u - a0 := by
  haveI := Fact.mk hl
  obtain ⟨w, hw⟩ := hu
  obtain ⟨N, p, ep⟩ := IsLocalization.Away.surj (FF m) u
  obtain ⟨K, q, eq⟩ := IsLocalization.Away.surj (FF m) w
  set Fa := algebraMap ℤ[X] (BB m) (FF m)
  set r : ℤ[X] := C t.1 * p ^ 2 + C t.2.1 * p * FF m ^ N + C t.2.2 * FF m ^ (2 * N)
  have hrZ : r * FF m ^ K = C (l : ℤ) * q * FF m ^ (2 * N) := by
    apply inj m
    have e1 : algebraMap ℤ[X] (BB m) r = qv t u * Fa ^ (2 * N) := by
      simp only [r, map_add, map_mul, map_pow, ← ep, algC, qv]; ring
    rw [map_mul, e1, map_mul, map_mul, algC, ← eq, map_pow, map_pow, hw]
    push_cast; ring
  have hψF : psi l (FF m) ≠ 0 := by
    intro h0
    have := zmod_dvd l (FF m) h0
    have hu := FF_prim m (l : ℤ) this
    rw [Int.isUnit_iff] at hu
    have := hl.two_le
    omega
  have hψl : psi l (C (l : ℤ)) = 0 := by rw [psi_C]; simp
  have hr : psi l r = 0 := by
    have := congrArg (psi l) hrZ
    rw [map_mul, map_mul, map_mul, hψl, zero_mul, zero_mul, map_pow] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hψF)
  have hrel : C (t.1 : ZMod l) * psi l p ^ 2 + C (t.2.1 : ZMod l) * psi l p * psi l (FF m) ^ N +
      C (t.2.2 : ZMod l) * (psi l (FF m) ^ N) ^ 2 = 0 := by
    rw [← hr]
    simp only [r, map_add, map_mul, map_pow, psi_C]
    ring
  have hne : (t.1 : ZMod l) ≠ 0 ∨ (t.2.1 : ZMod l) ≠ 0 ∨ (t.2.2 : ZMod l) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply ht
    refine ⟨?_, ?_, ?_⟩
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc.1
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc.2.1
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc.2.2
  obtain ⟨a, hPa⟩ := quad_lin _ _ (pow_ne_zero N hψF) _ _ _ hne hrel
  refine ⟨(a.val : ℤ), ?_⟩
  have hCa : psi l (C (a.val : ℤ)) = C a := by
    rw [psi_C, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hs : psi l (p - C (a.val : ℤ) * FF m ^ N) = 0 := by
    rw [map_sub, map_mul, map_pow, hCa, ← hPa, sub_self]
  obtain ⟨s', hs'⟩ := zmod_dvd l _ hs
  refine ⟨algebraMap ℤ[X] (BB m) s' * Finv m ^ N, ?_⟩
  have hFi := Finv_mul m
  have hk := congrArg (algebraMap ℤ[X] (BB m)) hs'
  rw [map_sub, map_mul, map_mul, map_pow, ← ep, algC, algC] at hk
  calc u - ((a.val : ℤ) : BB m) = (u - ((a.val : ℤ) : BB m)) * (Fa * Finv m) ^ N := by
        rw [hFi, one_pow, mul_one]
    _ = (u * Fa ^ N - ((a.val : ℤ) : BB m) * Fa ^ N) * Finv m ^ N := by ring
    _ = _ := by rw [hk]; push_cast; ring

theorem para_pp (l : ℕ) (hl : l.Prime) : ∀ (b : ℕ) (L : List (ℤ × ℤ × ℤ)) (u : BB m),
    (∀ t ∈ L, ((l ^ b : ℕ) : BB m) ∣ qv t u) →
    ∃ a : ℤ, ∀ t ∈ L, ((l ^ b : ℕ) : ℤ) ∣ qv t a := by
  have hl0 : (l : BB m) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hlZ : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  intro b
  induction b with
  | zero => intro L u _; exact ⟨0, fun t _ => by simp⟩
  | succ b ih =>
    intro L u hL
    have hsplit : ∀ (x : BB m), ((l ^ (b + 1) : ℕ) : BB m) ∣ (l : BB m) * x →
        ((l ^ b : ℕ) : BB m) ∣ x := by
      intro x hx
      rw [pow_succ', Nat.cast_mul] at hx
      exact (mul_dvd_mul_iff_left hl0).mp hx
    have hlift : ∀ (z : ℤ), ((l ^ b : ℕ) : ℤ) ∣ z → ((l ^ (b + 1) : ℕ) : ℤ) ∣ (l : ℤ) * z := by
      intro z hz
      rw [pow_succ', Nat.cast_mul]
      exact mul_dvd_mul_left _ hz
    by_cases hall : ∀ t ∈ L, (l : ℤ) ∣ t.1 ∧ (l : ℤ) ∣ t.2.1 ∧ (l : ℤ) ∣ t.2.2
    · let g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ := fun t => (t.1 / l, t.2.1 / l, t.2.2 / l)
      obtain ⟨a, ha⟩ := ih (L.map g) u (by
        intro t' ht'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        obtain ⟨h1, h2, h3⟩ := hall t ht
        apply hsplit
        have e := qv_div t (l : ℤ) hlZ h1 h2 h3 u
        rw [Int.cast_natCast] at e
        rw [← e]; exact hL t ht)
      refine ⟨a, fun t ht => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hall t ht
      have e := qv_div t (l : ℤ) hlZ h1 h2 h3 a
      simp only [Int.cast_id] at e
      rw [e]
      exact hlift _ (ha _ (List.mem_map.mpr ⟨t, ht, rfl⟩))
    · push Not at hall
      obtain ⟨t0, ht0, hbad⟩ := hall
      have hl1 : ∀ t ∈ L, (l : BB m) ∣ qv t u := by
        intro t ht
        refine dvd_trans ?_ (hL t ht)
        rw [Nat.cast_pow]; exact dvd_pow_self _ (Nat.succ_ne_zero b)
      obtain ⟨a0, v, hv⟩ := red m l hl t0 (by
        intro h; obtain ⟨h1, h2, h3⟩ := h; exact hbad h1 h2 h3) u (hl1 t0 ht0)
      have hQ : ∀ t ∈ L, (l : ℤ) ∣ qv t a0 := by
        intro t ht
        apply int_of_dvd m _ _ hlZ
        rw [← qv_int]
        have e := qv_sub t u ((a0 : ℤ) : BB m)
        rw [hv] at e
        have : qv t ((a0 : ℤ) : BB m) = qv t u - (l : BB m) * (v * (t.1 * (u + a0) + t.2.1)) := by
          rw [← mul_assoc, ← e]; ring
        rw [this]
        exact dvd_sub (by exact_mod_cast hl1 t ht) (dvd_mul_right _ _)
      let g : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ :=
        fun t => ((l : ℤ) * t.1, 2 * t.1 * a0 + t.2.1, qv t a0 / l)
      have hu' : u = ((a0 : ℤ) : BB m) + ((l : ℤ) : BB m) * v := by
        rw [Int.cast_natCast, ← hv]; ring
      obtain ⟨a1, ha1⟩ := ih (L.map g) v (by
        intro t' ht'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        apply hsplit
        have e := qv_shift t (l : ℤ) a0 (hQ t ht) v
        rw [← hu', Int.cast_natCast] at e
        rw [← e]; exact hL t ht)
      refine ⟨a0 + l * a1, fun t ht => ?_⟩
      have e := qv_shift t (l : ℤ) a0 (hQ t ht) a1
      simp only [Int.cast_id] at e
      rw [e]
      exact hlift _ (ha1 _ (List.mem_map.mpr ⟨t, ht, rfl⟩))

theorem para_all : ∀ (M : ℕ), 0 < M → ∀ (L : List (ℤ × ℤ × ℤ)) (u : BB m),
    (∀ t ∈ L, (M : BB m) ∣ qv t u) → ∃ a : ℤ, ∀ t ∈ L, (M : ℤ) ∣ qv t a := by
  intro M
  induction M using Nat.recOnPrimeCoprime with
  | zero => intro h; omega
  | prime_pow p n hp => intro _ L u hL; exact para_pp m p hp n L u hL
  | coprime a b ha hb hab iha ihb =>
    intro _ L u hL
    obtain ⟨a1, h1⟩ := iha (by omega) L u (fun t ht =>
      dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_right _ _) (hL t ht))
    obtain ⟨a2, h2⟩ := ihb (by omega) L u (fun t ht =>
      dvd_trans (by rw [Nat.cast_mul]; exact dvd_mul_left _ _) (hL t ht))
    obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.mpr hab
    refine ⟨a1 * y * b + a2 * x * a, fun t ht => ?_⟩
    rw [Nat.cast_mul]
    apply IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hab)
    · have e : a1 * y * b + a2 * x * a - a1 = (a : ℤ) * ((a2 - a1) * x) := by
        linear_combination a1 * hxy
      have := qv_sub t (a1 * y * b + a2 * x * a) a1
      rw [e] at this
      simp only [Int.cast_id] at this
      have h3 : qv t (a1 * y * b + a2 * x * a) = qv t a1 + a * ((a2 - a1) * x *
          (t.1 * (a1 * y * b + a2 * x * a + a1) + t.2.1)) := by
        rw [← sub_eq_iff_eq_add', this]; ring
      rw [h3]; exact dvd_add (h1 t ht) (dvd_mul_right _ _)
    · have e : a1 * y * b + a2 * x * a - a2 = (b : ℤ) * ((a1 - a2) * y) := by
        linear_combination a2 * hxy
      have := qv_sub t (a1 * y * b + a2 * x * a) a2
      rw [e] at this
      simp only [Int.cast_id] at this
      have h3 : qv t (a1 * y * b + a2 * x * a) = qv t a2 + b * ((a1 - a2) * y *
          (t.1 * (a1 * y * b + a2 * x * a + a2) + t.2.1)) := by
        rw [← sub_eq_iff_eq_add', this]; ring
      rw [h3]; exact dvd_add (h2 t ht) (dvd_mul_right _ _)

end
end CDB
