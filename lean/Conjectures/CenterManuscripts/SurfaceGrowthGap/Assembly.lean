import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Final
import Conjectures.CenterManuscripts.SurfaceDigitLength.SecFinal
import Conjectures.CenterManuscripts.SurfaceGrowthGap.CountWords
import Conjectures.CenterManuscripts.SurfaceGrowthGap.PolyAsymp
import Conjectures.CenterManuscripts.SurfaceGrowthGap.SolWords

namespace SurfaceGrowthGap

open SurfaceCore SurfaceDigitLength Polynomial Filter Topology

/-- Helper: bound `(1 + e + t^2)^A < n^r` from `C' * (1 + e + t^2)^A ≤ C * (1 + e + n)^r`. -/
private lemma nonexact_et_pow {C r A C' e n : ℕ} {t : ℤ}
    (hA : r + 1 ≤ A) (hC' : C * 2 ^ r + 1 ≤ C')
    (hle : (C' : ℤ) * (1 + (e : ℤ) + t ^ 2) ^ A ≤ (C : ℤ) * (1 + (e : ℤ) + (n : ℤ)) ^ r) :
    (1 + (e : ℤ) + t ^ 2) ^ A < (n : ℤ) ^ r := by
  have hbase : (1 : ℤ) ≤ 1 + (e : ℤ) + t ^ 2 := by nlinarith [sq_nonneg t]
  have h1 : (1 + (e : ℤ) + t ^ 2) ^ r ≤ (1 + (e : ℤ) + t ^ 2) ^ A :=
    pow_le_pow_right₀ hbase (by omega)
  have hpos : (0 : ℤ) < (1 + (e : ℤ) + t ^ 2) ^ A := pow_pos (by linarith) _
  have hne : 1 + e < n := by
    by_contra hle'
    push Not at hle'
    have hsum : 1 + (e : ℤ) + (n : ℤ) ≤ 2 * (1 + (e : ℤ) + t ^ 2) := by
      have : (n : ℤ) ≤ 1 + (e : ℤ) := by exact_mod_cast hle'
      nlinarith [sq_nonneg t]
    have hpow : (1 + (e : ℤ) + (n : ℤ)) ^ r ≤ (2 : ℤ) ^ r * (1 + (e : ℤ) + t ^ 2) ^ r := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hsum r
    have hCnn : (0 : ℤ) ≤ (C : ℤ) := by positivity
    have h2r : (0 : ℤ) ≤ (2 : ℤ) ^ r := by positivity
    have hbig : (C : ℤ) * (1 + (e : ℤ) + (n : ℤ)) ^ r ≤
        (C : ℤ) * (2 : ℤ) ^ r * (1 + (e : ℤ) + t ^ 2) ^ A := by
      calc (C : ℤ) * (1 + (e : ℤ) + (n : ℤ)) ^ r
          ≤ (C : ℤ) * ((2 : ℤ) ^ r * (1 + (e : ℤ) + t ^ 2) ^ r) :=
            mul_le_mul_of_nonneg_left hpow hCnn
        _ = (C : ℤ) * (2 : ℤ) ^ r * (1 + (e : ℤ) + t ^ 2) ^ r := by ring
        _ ≤ (C : ℤ) * (2 : ℤ) ^ r * (1 + (e : ℤ) + t ^ 2) ^ A :=
            mul_le_mul_of_nonneg_left h1 (mul_nonneg hCnn h2r)
    have hC'Z : (C : ℤ) * (2 : ℤ) ^ r + 1 ≤ (C' : ℤ) := by exact_mod_cast hC'
    nlinarith
  have hsum2 : 1 + (e : ℤ) + (n : ℤ) ≤ 2 * (n : ℤ) := by
    have : 1 + (e : ℤ) < (n : ℤ) := by exact_mod_cast hne
    linarith
  have hpow2 : (1 + (e : ℤ) + (n : ℤ)) ^ r ≤ (2 : ℤ) ^ r * (n : ℤ) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsum2 r
  have hCnn : (0 : ℤ) ≤ (C : ℤ) := by positivity
  have hC'Z : (C : ℤ) * (2 : ℤ) ^ r + 1 ≤ (C' : ℤ) := by exact_mod_cast hC'
  have hC'pos : (0 : ℤ) < (C' : ℤ) := by
    have : (0 : ℤ) ≤ (C : ℤ) * (2 : ℤ) ^ r := by positivity
    linarith
  have hnrpos : (0 : ℤ) < (n : ℤ) ^ r := pow_pos (by exact_mod_cast (by omega : 0 < n)) r
  have hstep : (C' : ℤ) * (1 + (e : ℤ) + t ^ 2) ^ A < (C' : ℤ) * (n : ℤ) ^ r := by
    have hm1 : (C : ℤ) * (1 + (e : ℤ) + (n : ℤ)) ^ r ≤ (C : ℤ) * (2 : ℤ) ^ r * (n : ℤ) ^ r := by
      calc (C : ℤ) * (1 + (e : ℤ) + (n : ℤ)) ^ r
          ≤ (C : ℤ) * ((2 : ℤ) ^ r * (n : ℤ) ^ r) := mul_le_mul_of_nonneg_left hpow2 hCnn
        _ = (C : ℤ) * (2 : ℤ) ^ r * (n : ℤ) ^ r := by ring
    nlinarith
  exact lt_of_mul_lt_mul_left hstep hC'pos.le

/-- Bound on `w.length` from `T^w.length ≤ T^C3 * H` with `2 ≤ T`. -/
private lemma wlen_le_log {T : ℤ} (hT2 : 2 ≤ T) {C3 H n : ℕ}
    (h : T ^ n ≤ T ^ C3 * (H : ℤ)) : n ≤ C3 + Nat.log 2 H := by
  by_cases hle : n ≤ C3
  · omega
  · have hsplit : T ^ n = T ^ C3 * T ^ (n - C3) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit] at h
    have hTC3 : (0 : ℤ) < T ^ C3 := pow_pos (by omega) _
    have h1 : T ^ (n - C3) ≤ (H : ℤ) := le_of_mul_le_mul_left h hTC3
    have h2 : (2 : ℤ) ^ (n - C3) ≤ (H : ℤ) := (pow_le_pow_left₀ (by norm_num) hT2 _).trans h1
    have h2N : 2 ^ (n - C3) ≤ H := by exact_mod_cast h2
    have hlog := Nat.le_log_of_pow_le (by norm_num) h2N
    omega

/-- Counting solutions at a fixed `(e, b, t)` using `card_reduced_words_le`. -/
lemma card_sols_at_t {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T : ℤ} (B : Big D X T) (e H : ℕ) (hH : 2 ≤ H) :
    let S := {p : Fin 3 → ℤ // (∀ j, (p j).natAbs ≤ H) ∧ evP (pdOf X).P T e (p 0) (p 1) (p 2) = 0}
    Finite S ∧ Nat.card S ≤ 1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2 := by
  intro S
  set WS := {w : List (Fin 3) // Reduced w ∧ ∀ j : Fin 3, orbAt D w T j ≤ T ^ X.C3 * (H : ℤ)}
  have hfinW := card_reduced_words_le hD X B hH
  have hmap : ∀ s : S, ∃ w : WS,
      D.α.eval T + D.cX.eval T * s.1 0 = orbAt D w.1 T 0 ∧
      D.β.eval T + D.cY.eval T * s.1 1 = orbAt D w.1 T 1 ∧
      wnum X T e (s.1 0) (s.1 1) (s.1 2) = (X.M : ℤ) * orbAt D w.1 T 2 := by
    intro s
    obtain ⟨w, hred, hu, hv, hw⟩ := sol_word hD X B e (s.1 0) (s.1 1) (s.1 2) s.2.2
    obtain ⟨⟨_, _, hz1, _, _, _⟩, horb, _⟩ := sol_bounds hD X B e w hred _ _ _ hu hv hw
    have hzH : s.1 2 ≤ (H : ℤ) := by
      have := s.2.1 2
      have hcast : ((s.1 2).natAbs : ℤ) = |s.1 2| := Int.natCast_natAbs _
      have : (s.1 2) ≤ (H : ℤ) := by omega
      exact this
    have hb : ∀ j : Fin 3, orbAt D w T j ≤ T ^ X.C3 * (H : ℤ) := fun j =>
      (horb j).trans (mul_le_mul_of_nonneg_left hzH (pow_nonneg (by have := B.T2; omega) _))
    exact ⟨⟨w, hred, hb⟩, hu, hv, hw⟩
  choose f hf using hmap
  have hinj : Function.Injective f := by
    intro s1 s2 heq
    obtain ⟨hu1, hv1, hw1⟩ := hf s1
    obtain ⟨hu2, hv2, hw2⟩ := hf s2
    rw [heq] at hu1 hv1 hw1
    obtain ⟨hx, hy, hz⟩ := sol_unique_of_word X B e (f s2).1 hu1 hv1 hw1 hu2 hv2 hw2
    apply Subtype.ext
    funext j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  haveI : Finite WS := hfinW.1
  have hfinS : Finite S := Finite.of_injective f hinj
  exact ⟨hfinS, (Nat.card_le_card_of_injective f hinj).trans hfinW.2⟩

/-- Real upper bound on `(1 + 3*(M+1)^2)` and `(Ke+1)*(2*Kt+1)` in terms of `(1 + log H)`. -/
private lemma neg_count_arith (C3 r A H : ℕ) (hA : 0 < A) (hH : 2 ≤ H)
    {ε : ℚ} (hε : (3 * (r : ℝ)) / (2 * (A : ℝ)) ≤ (ε : ℝ)) :
    let M : ℕ := C3 + Nat.log 2 H
    let Ke : ℕ := Nat.floor ((M : ℝ) ^ ((r : ℝ) / (A : ℝ)))
    let Kt : ℕ := Nat.floor ((M : ℝ) ^ ((r : ℝ) / (2 * (A : ℝ))))
    ((Ke + 1 : ℕ) : ℝ) * ((2 * Kt + 1 : ℕ) : ℝ) * ((1 + 3 * (M + 1) ^ 2 : ℕ) : ℝ) ≤
      (24 * ((C3 + 3 : ℕ) : ℝ) ^ (2 + 2 * r)) * (1 + Real.log (H : ℝ)) ^ (2 + (ε : ℝ)) := by
  intro M Ke Kt
  have hlog_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
  have hL1 : (1 : ℝ) ≤ 1 + Real.log (H : ℝ) := by linarith
  have hMle : (M : ℝ) ≤ ((C3 + 2 : ℕ) : ℝ) * (1 + Real.log (H : ℝ)) := by
    have hlog2 := nat_log2_le_two_log H hH
    have : (M : ℝ) = (C3 : ℝ) + (Nat.log 2 H : ℝ) := by simp [M]
    rw [this]
    push_cast
    nlinarith
  have hM1le : ((M + 1 : ℕ) : ℝ) ≤ ((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ)) := by
    push_cast
    have : (M : ℝ) ≤ ((C3 + 2 : ℕ) : ℝ) * (1 + Real.log (H : ℝ)) := hMle
    push_cast at this
    nlinarith
  have hC3p : (1 : ℝ) ≤ ((C3 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ C3 + 3)
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  have hAr : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hrA_nn : (0 : ℝ) ≤ (r : ℝ) / (A : ℝ) := by positivity
  have hr2A_nn : (0 : ℝ) ≤ (r : ℝ) / (2 * (A : ℝ)) := by positivity
  have hC3le : (M : ℝ) ≤ ((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ)) := by
    have : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
    exact this.trans hM1le
  have hKe_le : ((Ke + 1 : ℕ) : ℝ) ≤ 2 * (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (A : ℝ)) := by
    have hfl : (Ke : ℝ) ≤ (M : ℝ) ^ ((r : ℝ) / (A : ℝ)) := Nat.floor_le (Real.rpow_nonneg hMnn _)
    have hmono : (M : ℝ) ^ ((r : ℝ) / (A : ℝ)) ≤
        (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (A : ℝ)) :=
      Real.rpow_le_rpow hMnn hC3le hrA_nn
    have hge1 : (1 : ℝ) ≤ (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (A : ℝ)) :=
      Real.one_le_rpow (by nlinarith) hrA_nn
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hKt_le : ((2 * Kt + 1 : ℕ) : ℝ) ≤
      3 * (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (2 * (A : ℝ))) := by
    have hfl : (Kt : ℝ) ≤ (M : ℝ) ^ ((r : ℝ) / (2 * (A : ℝ))) := Nat.floor_le (Real.rpow_nonneg hMnn _)
    have hmono : (M : ℝ) ^ ((r : ℝ) / (2 * (A : ℝ))) ≤
        (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (2 * (A : ℝ))) :=
      Real.rpow_le_rpow hMnn hC3le hr2A_nn
    have hge1 : (1 : ℝ) ≤ (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (2 * (A : ℝ))) :=
      Real.one_le_rpow (by nlinarith) hr2A_nn
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    linarith
  have hW_le : ((1 + 3 * (M + 1) ^ 2 : ℕ) : ℝ) ≤
      4 * (((C3 + 3 : ℕ) : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) ^ 2) := by
    have hsq : ((M + 1 : ℕ) : ℝ) ^ 2 ≤ (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hM1le 2
    rw [mul_pow] at hsq
    have h1a : (1 : ℝ) ≤ ((C3 + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1b : (1 : ℝ) ≤ (1 + Real.log (H : ℝ)) ^ 2 := by nlinarith
    have hge1 : (1 : ℝ) ≤ ((C3 + 3 : ℕ) : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) ^ 2 := by nlinarith
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    linarith
  have hprod1 : ((Ke + 1 : ℕ) : ℝ) * ((2 * Kt + 1 : ℕ) : ℝ) ≤
      6 * ((((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ)))) := by
    have h1 := mul_le_mul hKe_le hKt_le (by positivity) (by positivity)
    have hbase_pos : 0 < ((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ)) := by positivity
    have hadd : (r : ℝ) / (A : ℝ) + (r : ℝ) / (2 * (A : ℝ)) = (3 * (r : ℝ)) / (2 * (A : ℝ)) := by
      field_simp; ring
    calc ((Ke + 1 : ℕ) : ℝ) * ((2 * Kt + 1 : ℕ) : ℝ)
        ≤ (2 * (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (A : ℝ))) *
          (3 * (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (2 * (A : ℝ)))) := h1
      _ = 6 * ((((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (A : ℝ)) *
          (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((r : ℝ) / (2 * (A : ℝ)))) := by ring
      _ = 6 * ((((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ)))) := by
          rw [← Real.rpow_add hbase_pos, hadd]
  have hsplit : (((C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ))) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) =
      ((C3 + 3 : ℕ) : ℝ) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) *
      (1 + Real.log (H : ℝ)) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) :=
    Real.mul_rpow (by positivity) (by positivity)
  have hCpow : ((C3 + 3 : ℕ) : ℝ) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) ≤
      ((C3 + 3 : ℕ) : ℝ) ^ (2 * r : ℕ) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hC3p
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have : (3 * (r : ℝ)) / (2 * (A : ℝ)) ≤ (3 * (r : ℝ)) / 2 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    push_cast
    linarith
  have hLpow : (1 + Real.log (H : ℝ)) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) ≤
      (1 + Real.log (H : ℝ)) ^ (ε : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 hε
  have h24 : ((Ke + 1 : ℕ) : ℝ) * ((2 * Kt + 1 : ℕ) : ℝ) * ((1 + 3 * (M + 1) ^ 2 : ℕ) : ℝ) ≤
      24 * (((C3 + 3 : ℕ) : ℝ) ^ (2 * r : ℕ) * ((C3 + 3 : ℕ) : ℝ) ^ 2) *
      ((1 + Real.log (H : ℝ)) ^ (2 : ℕ) * (1 + Real.log (H : ℝ)) ^ (ε : ℝ)) := by
    have hmul := mul_le_mul hprod1 hW_le (by positivity) (by positivity)
    rw [hsplit] at hmul
    have hstep : ((C3 + 3 : ℕ) : ℝ) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) *
        (1 + Real.log (H : ℝ)) ^ ((3 * (r : ℝ)) / (2 * (A : ℝ))) ≤
        ((C3 + 3 : ℕ) : ℝ) ^ (2 * r : ℕ) * (1 + Real.log (H : ℝ)) ^ (ε : ℝ) :=
      mul_le_mul hCpow hLpow (by positivity) (by positivity)
    nlinarith [show (0 : ℝ) ≤ 4 * (((C3 + 3 : ℕ) : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) ^ 2) by positivity]
  have hLcomb : (1 + Real.log (H : ℝ)) ^ (2 : ℕ) * (1 + Real.log (H : ℝ)) ^ (ε : ℝ) =
      (1 + Real.log (H : ℝ)) ^ (2 + (ε : ℝ)) := by
    rw [Real.rpow_add (by linarith)]
    congr 1
    rw [← Real.rpow_natCast]
    norm_num
  have hCcomb : ((C3 + 3 : ℕ) : ℝ) ^ (2 * r : ℕ) * ((C3 + 3 : ℕ) : ℝ) ^ 2 =
      ((C3 + 3 : ℕ) : ℝ) ^ (2 + 2 * r) := by
    rw [← pow_add]; congr 1; omega
  rw [hLcomb, hCcomb] at h24
  exact h24

/-- Bound on non-exact solutions across a finite set `E` (used both for negative inputs and Bucket 2). -/
lemma nonexact_sum_bound {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T0 C r A C' : ℕ} (hBig : ∀ T : ℤ, (T0 : ℤ) ≤ T → Big D X T) (hT0 : 2 ≤ T0)
    (hlift : ∀ (e : ℕ) (w : List (Fin 3)) (t : ℤ),
      (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < t →
      (∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w)) →
      ExactWord D e w)
    (hA : r + 1 ≤ A) (hC'T0 : T0 ≤ C') (hC'C : C * 2 ^ r + 1 ≤ C')
    {ε : ℚ} (hε : (3 * (r : ℝ)) / (2 * (A : ℝ)) ≤ (ε : ℝ))
    (b H : ℕ) (hb : 2 ≤ b) (hH : 2 ≤ H) (E : Finset ℕ) :
    let NonEx := fun e : ℕ =>
      {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
        evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0 ∧
        ∃ w : List (Fin 3), Reduced w ∧ ¬ ExactWord D e w ∧
          D.α.eval (Tv C' A e b (v 0)) + D.cX.eval (Tv C' A e b (v 0)) * v 1 = orbAt D w (Tv C' A e b (v 0)) 0 ∧
          D.β.eval (Tv C' A e b (v 0)) + D.cY.eval (Tv C' A e b (v 0)) * v 2 = orbAt D w (Tv C' A e b (v 0)) 1 ∧
          wnum X (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = (X.M : ℤ) * orbAt D w (Tv C' A e b (v 0)) 2}
    (∑ e ∈ E, (Nat.card (NonEx e) : ℝ)) ≤
      (24 * ((X.C3 + 3 : ℕ) : ℝ) ^ (2 + 2 * r)) * (1 + Real.log (H : ℝ)) ^ (2 + (ε : ℝ)) := by
  intro NonEx
  set M : ℕ := X.C3 + Nat.log 2 H
  set Ke : ℕ := Nat.floor ((M : ℝ) ^ ((r : ℝ) / (A : ℝ)))
  set Kt : ℕ := Nat.floor ((M : ℝ) ^ ((r : ℝ) / (2 * (A : ℝ))))
  have hApos : 0 < A := by omega
  have hAposR : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hApos
  -- For any v ∈ NonEx e, we must have e ≤ Ke and (v 0).natAbs ≤ Kt
  have hdom : ∀ e : ℕ, ∀ v : NonEx e, e ≤ Ke ∧ (v.1 0).natAbs ≤ Kt := by
    intro e ⟨v, hbox, _, w, hred, hnot, hu, hv, hw⟩
    set T : ℤ := Tv C' A e b (v 0) with hTdef
    have hTge : (T0 : ℤ) ≤ T := by
      have := Tv_ge C' A e b (v 0)
      have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
      have : (0 : ℤ) ≤ b := by positivity
      linarith
    have B := hBig T hTge
    obtain ⟨⟨_, _, hz1, _, _, hlen⟩, _, _⟩ := sol_bounds hD X B e w hred _ _ _ hu hv hw
    have hzH : v 3 ≤ (H : ℤ) := by
      have := hbox 3
      have : ((v 3).natAbs : ℤ) = |v 3| := Int.natCast_natAbs _
      omega
    have hwlen : w.length ≤ M :=
      wlen_le_log B.T2 (hlen.trans (mul_le_mul_of_nonneg_left hzH (pow_nonneg (by have := B.T2; omega) _)))
    have hTle : T ≤ (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r :=
      sol_nonexact_bound X hlift hu hv hw hnot
    have hC'le : (C' : ℤ) * (1 + (e : ℤ) + (v 0) ^ 2) ^ A ≤ (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r := by
      have : (b : ℤ) + (C' : ℤ) * (1 + (e : ℤ) + (v 0) ^ 2) ^ A = T := rfl
      have : (0 : ℤ) ≤ b := by positivity
      linarith
    have hpow := nonexact_et_pow hA hC'C hC'le
    have hpowM : (1 + (e : ℤ) + (v 0) ^ 2) ^ A ≤ (M : ℤ) ^ r := by
      have h1 : (w.length : ℤ) ^ r ≤ (M : ℤ) ^ r :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hwlen) r
      linarith
    have hpowMR : ((1 + (e : ℤ) + (v 0) ^ 2 : ℤ) : ℝ) ^ A ≤ (M : ℝ) ^ r := by
      exact_mod_cast hpowM
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have he_le : (e : ℝ) ≤ (M : ℝ) ^ ((r : ℝ) / (A : ℝ)) := by
      have h1 : (e : ℝ) ^ A ≤ (M : ℝ) ^ r := by
        have h2 : (e : ℝ) ≤ ((1 + (e : ℤ) + (v 0) ^ 2 : ℤ) : ℝ) := by
          push_cast; nlinarith [sq_nonneg ((v 0 : ℤ) : ℝ)]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 A).trans hpowMR
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (A : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul hMnn, mul_one_div_cancel hAposR.ne', Real.rpow_one, mul_one_div] at h2
      exact h2
    have ht_le : ((v 0).natAbs : ℝ) ≤ (M : ℝ) ^ ((r : ℝ) / (2 * (A : ℝ))) := by
      have hsq : ((v 0).natAbs : ℝ) ^ 2 ≤ ((1 + (e : ℤ) + (v 0) ^ 2 : ℤ) : ℝ) := by
        have h1 : ((v 0).natAbs : ℝ) ^ 2 = ((v 0 : ℤ) : ℝ) ^ 2 := by
          have hz : ((v 0).natAbs : ℤ) ^ 2 = (v 0) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
          have hr := congrArg (Int.cast : ℤ → ℝ) hz
          simpa using hr
        push_cast
        nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ (e : ℝ))]
      have h1 : ((v 0).natAbs : ℝ) ^ (2 * A) ≤ (M : ℝ) ^ r := by
        rw [pow_mul]
        exact (pow_le_pow_left₀ (by positivity) hsq A).trans hpowMR
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * (A : ℝ)))
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        ← Real.rpow_mul hMnn] at h2
      have hcancel : ((2 * A : ℕ) : ℝ) * (1 / (2 * (A : ℝ))) = 1 := by
        push_cast; field_simp
      rw [hcancel, Real.rpow_one, mul_one_div] at h2
      exact h2
    exact ⟨Nat.le_floor he_le, Nat.le_floor ht_le⟩
  -- For each e, bound Nat.card (NonEx e)
  have hper_e : ∀ e : ℕ, Nat.card (NonEx e) ≤ (2 * Kt + 1) * (1 + 3 * (M + 1) ^ 2) := by
    intro e
    set Tset := Finset.Icc (-(Kt : ℤ)) (Kt : ℤ)
    let Slice (t : Tset) :=
      {p : Fin 3 → ℤ // (∀ j, (p j).natAbs ≤ H) ∧ evP (pdOf X).P (Tv C' A e b t.1) e (p 0) (p 1) (p 2) = 0}
    have hslice : ∀ t : Tset, Finite (Slice t) ∧ Nat.card (Slice t) ≤ 1 + 3 * (M + 1) ^ 2 := by
      intro t
      have hTge : (T0 : ℤ) ≤ Tv C' A e b t.1 := by
        have := Tv_ge C' A e b t.1
        have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
        have : (0 : ℤ) ≤ b := by positivity
        linarith
      exact card_sols_at_t hD X (hBig _ hTge) e H hH
    haveI : ∀ t : Tset, Finite (Slice t) := fun t => (hslice t).1
    let emb : NonEx e → (t : Tset) × Slice t := fun v =>
      ⟨⟨v.1 0, Finset.mem_Icc.mpr (by have := (hdom e v).2; omega)⟩,
       ⟨fun j => v.1 j.succ, fun j => v.2.1 j.succ, v.2.2.1⟩⟩
    have hinj : Function.Injective emb := by
      intro v1 v2 heq
      have h0 : v1.1 0 = v2.1 0 := congrArg (fun x => x.1.1) heq
      have htail : (fun j : Fin 3 => v1.1 j.succ) = (fun j : Fin 3 => v2.1 j.succ) :=
        congrArg (fun x => x.2.1) heq
      apply Subtype.ext
      funext i
      exact Fin.cases h0 (fun j => congrFun htail j) i
    have hle := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_sigma] at hle
    have hsum : ∑ t : Tset, Nat.card (Slice t) ≤ ∑ _t : Tset, (1 + 3 * (M + 1) ^ 2) :=
      Finset.sum_le_sum fun t _ => (hslice t).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc] at hsum
    have hcardT : ((Kt : ℤ) + 1 - -(Kt : ℤ)).toNat = 2 * Kt + 1 := by omega
    rw [hcardT, smul_eq_mul] at hsum
    exact hle.trans hsum
  -- Any e > Ke has NonEx e empty
  have hzero : ∀ e : ℕ, Ke < e → Nat.card (NonEx e) = 0 := by
    intro e hgt
    have : IsEmpty (NonEx e) := ⟨fun v => by have := (hdom e v).1; omega⟩
    exact Nat.card_eq_zero.mpr (Or.inl this)
  -- Sum over E is bounded by sum over E ∩ range (Ke + 1)
  have hsum_le : ∑ e ∈ E, Nat.card (NonEx e) ≤
      (Ke + 1) * ((2 * Kt + 1) * (1 + 3 * (M + 1) ^ 2)) := by
    have h1 : ∑ e ∈ E, Nat.card (NonEx e) =
        ∑ e ∈ E.filter (fun e => e ≤ Ke), Nat.card (NonEx e) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      split_ifs with h
      · rfl
      · exact hzero e (by omega)
    rw [h1]
    have h2 : ∑ e ∈ E.filter (fun e => e ≤ Ke), Nat.card (NonEx e) ≤
        ∑ _e ∈ E.filter (fun e => e ≤ Ke), ((2 * Kt + 1) * (1 + 3 * (M + 1) ^ 2)) :=
      Finset.sum_le_sum fun e _ => hper_e e
    rw [Finset.sum_const, smul_eq_mul] at h2
    have hcardE : (E.filter (fun e => e ≤ Ke)).card ≤ Ke + 1 := by
      have hsub : E.filter (fun e => e ≤ Ke) ⊆ Finset.range (Ke + 1) := by
        intro e he
        simp only [Finset.mem_filter, Finset.mem_range] at he ⊢
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    exact h2.trans (Nat.mul_le_mul_right _ hcardE)
  have hcast : (∑ e ∈ E, (Nat.card (NonEx e) : ℝ)) ≤
      ((Ke + 1 : ℕ) : ℝ) * ((2 * Kt + 1 : ℕ) : ℝ) * ((1 + 3 * (M + 1) ^ 2 : ℕ) : ℝ) := by
    have hR : ((∑ e ∈ E, Nat.card (NonEx e) : ℕ) : ℝ) ≤
        (((Ke + 1) * ((2 * Kt + 1) * (1 + 3 * (M + 1) ^ 2)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_le
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul] at hR
    linarith
  exact hcast.trans (neg_count_arith X.C3 r A H hApos hH hε)

set_option maxHeartbeats 1200000 in
/-- Positive-input asymptotic: for `W e`, `N e b H / H^(1/d) → c > 0`. -/
lemma pos_asymp {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T0 C r A C' : ℕ} (hBig : ∀ T : ℤ, (T0 : ℤ) ≤ T → Big D X T) (hT0 : 2 ≤ T0)
    (hSeed : ∀ T : ℤ, (T0 : ℤ) ≤ T → ∀ j : Fin 3, seedAt D T j < KS D T)
    (hlift : ∀ (e : ℕ) (w : List (Fin 3)) (t : ℤ),
      (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < t →
      (∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w)) →
      ExactWord D e w)
    (hA : r + 1 ≤ A) (hC'T0 : T0 ≤ C') (hC'C : C * 2 ^ r + 1 ≤ C')
    {ε : ℚ} (hε : (3 * (r : ℝ)) / (2 * (A : ℝ)) ≤ (ε : ℝ))
    (e : ℕ) (he : W e) :
    ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun H : ℕ =>
        (Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
          evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0} : ℝ) /
          (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds c) := by
  classical
  have hApos : 0 < A := by omega
  have hC'pos : 0 < C' := by omega
  -- For every exact reduced word w, pick its canonical (xp, yp, zp)
  let GoodW (w : List (Fin 3)) : Prop := Reduced w ∧ ExactWord D e w
  have hex_exists : ∃ w : List (Fin 3), GoodW w := by
    obtain ⟨w, hred, -, x, y, z, hfwd⟩ := hD.long_words e he 0
    exact ⟨w, hred, x, y, z, hfwd⟩
  -- Pick canonical polynomial triple for each GoodW w
  let xp (w : List (Fin 3)) : ℤ[X] :=
    if hw : GoodW w then (exact_poly_props hD X hBig hT0 hw.1 hw.2).choose else 0
  let yp (w : List (Fin 3)) : ℤ[X] :=
    if hw : GoodW w then (exact_poly_props hD X hBig hT0 hw.1 hw.2).choose_spec.choose else 0
  let zp (w : List (Fin 3)) : ℤ[X] :=
    if hw : GoodW w then
      (exact_poly_props hD X hBig hT0 hw.1 hw.2).choose_spec.choose_spec.choose
    else 0
  have hpoly : ∀ w, GoodW w →
      (∀ T : ℤ, (T0 : ℤ) ≤ T →
        evP (pdOf X).P T e ((xp w).eval T) ((yp w).eval T) ((zp w).eval T) = 0 ∧
        D.α.eval T + D.cX.eval T * (xp w).eval T = orbAt D w T 0 ∧
        D.β.eval T + D.cY.eval T * (yp w).eval T = orbAt D w T 1 ∧
        wnum X T e ((xp w).eval T) ((yp w).eval T) ((zp w).eval T) = (X.M : ℤ) * orbAt D w T 2) ∧
      2 ≤ (zp w).natDegree ∧ 0 < (zp w).leadingCoeff ∧ w.length ≤ X.C3 + (zp w).natDegree := by
    intro w hw
    simp only [xp, yp, zp, dif_pos hw]
    exact (exact_poly_props hD X hBig hT0 hw.1 hw.2).choose_spec.choose_spec.choose_spec
  -- Minimal degree m0 among GoodW words
  have hm_ex : ∃ m : ℕ, ∃ w : List (Fin 3), GoodW w ∧ (zp w).natDegree = m := by
    obtain ⟨w, hw⟩ := hex_exists
    exact ⟨(zp w).natDegree, w, hw, rfl⟩
  set m0 : ℕ := Nat.find hm_ex
  have hm0_spec : ∃ w : List (Fin 3), GoodW w ∧ (zp w).natDegree = m0 := Nat.find_spec hm_ex
  have hm0_min : ∀ w : List (Fin 3), GoodW w → m0 ≤ (zp w).natDegree :=
    fun w hw => Nat.find_min' hm_ex ⟨w, hw, rfl⟩
  have hm0_ge2 : 2 ≤ m0 := by
    obtain ⟨w, hw, heq⟩ := hm0_spec
    have := (hpoly w hw).2.1
    omega
  set d : ℕ := m0 * (2 * A)
  have hd_pos : 0 < d := by positivity
  refine ⟨d, hd_pos, fun b hb => ?_⟩
  -- For any GoodW w, compose zp w with Tpoly_t C' A e b
  let qw (w : List (Fin 3)) : ℤ[X] := (zp w).comp (Tpoly_t C' A e b)
  have hqw_eval : ∀ w t, (qw w).eval t = (zp w).eval (Tv C' A e b t) := fun w t => by
    simp [qw, eval_comp, eval_Tpoly_t]
  have hqw_deg : ∀ w, GoodW w → (qw w).natDegree = (zp w).natDegree * (2 * A) := by
    intro w hw
    have hT_deg := natDegree_Tpoly_t hC'pos hApos e b
    dsimp only [qw]
    rw [natDegree_comp, hT_deg]
  have hqw_lc : ∀ w, GoodW w → (qw w).leadingCoeff = (zp w).leadingCoeff * (C' : ℤ) ^ (zp w).natDegree := by
    intro w hw
    have hT_deg := natDegree_Tpoly_t hC'pos hApos e b
    have hT_lc := leadingCoeff_Tpoly_t hC'pos hApos e b
    dsimp only [qw]
    rw [Polynomial.leadingCoeff_comp (by omega : (Tpoly_t C' A e b).natDegree ≠ 0), hT_lc]
  have hqw_lc_pos : ∀ w, GoodW w → 0 < (qw w).leadingCoeff := by
    intro w hw
    rw [hqw_lc w hw]
    exact mul_pos (hpoly w hw).2.2.1 (pow_pos (by exact_mod_cast hC'pos) _)
  have hqw_even : ∀ w, GoodW w → Even (qw w).natDegree := by
    intro w hw
    rw [hqw_deg w hw]
    exact ⟨(zp w).natDegree * A, by ring⟩
  -- For any GoodW w, box condition is equivalent to qw w eval t ≤ H
  have hbox_iff : ∀ w, GoodW w → ∀ (H : ℕ) (t : ℤ),
      ((t.natAbs ≤ H) ∧ (((xp w).eval (Tv C' A e b t)).natAbs ≤ H) ∧
        (((yp w).eval (Tv C' A e b t)).natAbs ≤ H) ∧
        (((zp w).eval (Tv C' A e b t)).natAbs ≤ H)) ↔
        (qw w).eval t ≤ (H : ℤ) := by
    intro w hw H t
    set T := Tv C' A e b t
    have hTge : (T0 : ℤ) ≤ T := by
      have := Tv_ge C' A e b t
      have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
      have : (0 : ℤ) ≤ b := by positivity
      linarith
    have B := hBig T hTge
    obtain ⟨_, hu, hv, hw_eq⟩ := (hpoly w hw).1 T hTge
    obtain ⟨⟨hx0, hy0, hz1, hxz, hyz, _⟩, _, htd⟩ :=
      sol_bounds hD X B e w hw.1 _ _ _ hu hv hw_eq
    rw [hqw_eval w t]
    constructor
    · intro ⟨_, _, _, hzH⟩
      have hz_abs : (((zp w).eval T).natAbs : ℤ) = (zp w).eval T := by
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      have hzH' : (((zp w).eval T).natAbs : ℤ) ≤ (H : ℤ) := by exact_mod_cast hzH
      linarith
    · intro hzH
      have hd2 : 2 ≤ X.d := by simp only [Aux.d]; omega
      have hT2 := B.T2
      have hTleZ : T ≤ (zp w).eval T := by
        have h1 : T ^ 2 ≤ T ^ X.d := pow_le_pow_right₀ (by omega) hd2
        nlinarith
      have htleT : (t.natAbs : ℤ) ≤ T := by
        have h1 := natAbs_le_sq t
        have h2 : (1 : ℤ) ≤ 1 + (e : ℤ) + t ^ 2 := by nlinarith [sq_nonneg t]
        have h3 : 1 + (e : ℤ) + t ^ 2 ≤ (1 + (e : ℤ) + t ^ 2) ^ A := le_self_pow₀ h2 hApos.ne'
        have h4 : (1 : ℤ) ≤ C' := by exact_mod_cast hC'pos
        have h5 : T = (b : ℤ) + (C' : ℤ) * (1 + (e : ℤ) + t ^ 2) ^ A := rfl
        have h6 : (0 : ℤ) ≤ b := by positivity
        have h7 : (0 : ℤ) ≤ e := by positivity
        nlinarith
      have hx_abs : (((xp w).eval T).natAbs : ℤ) = (xp w).eval T := by
        rw [Int.natCast_natAbs, abs_of_nonneg hx0]
      have hy_abs : (((yp w).eval T).natAbs : ℤ) = (yp w).eval T := by
        rw [Int.natCast_natAbs, abs_of_nonneg hy0]
      have hz_abs : (((zp w).eval T).natAbs : ℤ) = (zp w).eval T := by
        rw [Int.natCast_natAbs, abs_of_nonneg (by omega)]
      refine ⟨Int.ofNat_le.mp (by linarith), Int.ofNat_le.mp (by linarith),
        Int.ofNat_le.mp (by linarith), Int.ofNat_le.mp (by linarith)⟩
  -- Finite sets of words of bounded length
  have hfin_len : ∀ L : ℕ, Set.Finite {w : List (Fin 3) | w.length ≤ L} := by
    intro L
    have hsub : {w : List (Fin 3) | w.length ≤ L} ⊆
        ⋃ k ∈ Finset.range (L + 1), Set.range (fun f : Fin k → Fin 3 => List.ofFn f) := by
      intro w hw
      have hw' : w.length ≤ L := hw
      simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_range]
      refine ⟨w.length, by omega, fun i => w.get i, ?_⟩
      simp
    refine (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => Set.finite_range _).subset hsub
  -- MinW: minimal-degree exact words
  have hMinW_fin : Set.Finite {w : List (Fin 3) | GoodW w ∧ (zp w).natDegree = m0} := by
    refine (hfin_len (X.C3 + m0)).subset fun w ⟨hw, hdeg⟩ => ?_
    change w.length ≤ X.C3 + m0
    have := (hpoly w hw).2.2.2
    omega
  set MinW : Finset (List (Fin 3)) := hMinW_fin.toFinset
  have hMinW_mem : ∀ w, w ∈ MinW ↔ GoodW w ∧ (zp w).natDegree = m0 := fun w =>
    Set.Finite.mem_toFinset hMinW_fin
  have hMinW_ne : MinW.Nonempty := by
    obtain ⟨w, hw, hdeg⟩ := hm0_spec
    exact ⟨w, (hMinW_mem w).mpr ⟨hw, hdeg⟩⟩
  -- ShortW: higher-degree exact words with length ≤ L0
  set L0 : ℕ := 2 * m0 + X.C3 + 2
  have hShortW_fin : Set.Finite {w : List (Fin 3) | GoodW w ∧ m0 < (zp w).natDegree ∧ w.length ≤ L0} :=
    (hfin_len L0).subset fun _ h => h.2.2
  set ShortW : Finset (List (Fin 3)) := hShortW_fin.toFinset
  have hShortW_mem : ∀ w, w ∈ ShortW ↔ GoodW w ∧ m0 < (zp w).natDegree ∧ w.length ≤ L0 := fun w =>
    Set.Finite.mem_toFinset hShortW_fin
  -- Target asymptotic constant c > 0
  set c : ℝ := ∑ w ∈ MinW, 2 * ((qw w).leadingCoeff : ℝ) ^ (-(1 / (d : ℝ)))
  have hc_pos : 0 < c := by
    refine Finset.sum_pos (fun w hw => ?_) hMinW_ne
    have hlc : (0 : ℝ) < ((qw w).leadingCoeff : ℝ) := by
      exact_mod_cast hqw_lc_pos w ((hMinW_mem w).mp hw).1
    positivity
  refine ⟨c, hc_pos, ?_⟩
  -- Define total solution set and decompose it
  let Sol (H : ℕ) := {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
    evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0}
  let MainCount (H : ℕ) : ℕ := ∑ w ∈ MinW, Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)}
  let ShortCount (H : ℕ) : ℕ := ∑ w ∈ ShortW, Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)}
  let NonEx (H : ℕ) :=
    {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
      evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0 ∧
      ∃ w : List (Fin 3), Reduced w ∧ ¬ ExactWord D e w ∧
        D.α.eval (Tv C' A e b (v 0)) + D.cX.eval (Tv C' A e b (v 0)) * v 1 = orbAt D w (Tv C' A e b (v 0)) 0 ∧
        D.β.eval (Tv C' A e b (v 0)) + D.cY.eval (Tv C' A e b (v 0)) * v 2 = orbAt D w (Tv C' A e b (v 0)) 1 ∧
        wnum X (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = (X.M : ℤ) * orbAt D w (Tv C' A e b (v 0)) 2}
  let LongCount (H : ℕ) : ℕ :=
    (2 * Nat.floor ((H : ℝ) ^ (1 / (2 * (d : ℝ)))) + 1) * (1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2)
  -- Lower bound: MainCount H ≤ Nat.card (Sol H)
  have hSol_fin : ∀ H : ℕ, Finite (Sol H) := fun H => by
    let hsub : Sol H → Fin 4 → Finset.Icc (-(H : ℤ)) (H : ℤ) := fun v i =>
      ⟨v.1 i, Finset.mem_Icc.mpr (by have := v.2.1 i; omega)⟩
    have hinj : Function.Injective hsub := fun a b hab =>
      Subtype.ext (funext fun i => congrArg (fun f => (f i).1) hab)
    exact Finite.of_injective hsub hinj
  have hlower : ∀ H : ℕ, MainCount H ≤ Nat.card (Sol H) := by
    intro H
    let dom := (w : MinW) × {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)}
    haveI : ∀ w : MinW, Finite {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)} := fun w => by
      have hw := ((hMinW_mem w.1).mp w.2).1
      have hdeg := hqw_deg w.1 hw
      exact poly_box_finite (qw w.1) (by rw [hdeg]; have := (hpoly w.1 hw).2.1; positivity)
        (hqw_even w.1 hw) (hqw_lc_pos w.1 hw) H
    let emb : dom → Sol H := fun ⟨⟨w, hwM⟩, ⟨t, ht⟩⟩ =>
      let hw := ((hMinW_mem w).mp hwM).1
      let T := Tv C' A e b t
      have hTge : (T0 : ℤ) ≤ T := by
        have := Tv_ge C' A e b t
        have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
        have : (0 : ℤ) ≤ b := by positivity
        linarith
      have hbox := (hbox_iff w hw H t).mpr ht
      ⟨![t, (xp w).eval T, (yp w).eval T, (zp w).eval T],
        fun i => by fin_cases i <;> [exact hbox.1; exact hbox.2.1; exact hbox.2.2.1; exact hbox.2.2.2],
        ((hpoly w hw).1 T hTge).1⟩
    have hinj : Function.Injective emb := by
      rintro ⟨⟨w1, hw1M⟩, ⟨t1, ht1⟩⟩ ⟨⟨w2, hw2M⟩, ⟨t2, ht2⟩⟩ heq
      have hval := congrArg Subtype.val heq
      have ht_eq : t1 = t2 := by simpa [emb] using congrFun hval 0
      subst ht_eq
      set T := Tv C' A e b t1
      have hTge : (T0 : ℤ) ≤ T := by
        have := Tv_ge C' A e b t1
        have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
        have : (0 : ℤ) ≤ b := by positivity
        linarith
      have hx_eq : (xp w1).eval T = (xp w2).eval T := by simpa [emb] using congrFun hval 1
      have hy_eq : (yp w1).eval T = (yp w2).eval T := by simpa [emb] using congrFun hval 2
      have hz_eq : (zp w1).eval T = (zp w2).eval T := by simpa [emb] using congrFun hval 3
      have hw1 := ((hMinW_mem w1).mp hw1M).1
      have hw2 := ((hMinW_mem w2).mp hw2M).1
      obtain ⟨_, hu1, hv1, hwn1⟩ := (hpoly w1 hw1).1 T hTge
      obtain ⟨_, hu2, hv2, hwn2⟩ := (hpoly w2 hw2).1 T hTge
      have horb : orbAt D w1 T = orbAt D w2 T := by
        funext j
        fin_cases j
        · change orbAt D w1 T 0 = orbAt D w2 T 0; rw [← hu1, ← hu2, hx_eq]
        · change orbAt D w1 T 1 = orbAt D w2 T 1; rw [← hv1, ← hv2, hy_eq]
        · change orbAt D w1 T 2 = orbAt D w2 T 2
          have hM0 : (X.M : ℤ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
          have : (X.M : ℤ) * orbAt D w1 T 2 = (X.M : ℤ) * orbAt D w2 T 2 := by
            rw [← hwn1, ← hwn2, hx_eq, hy_eq, hz_eq]
          exact mul_left_cancel₀ hM0 this
      have hw_eq : w1 = w2 := act_injective (gh hD T) (fun j => by rw [Ks_eq]; exact hSeed T hTge j)
        hw1.1 hw2.1 horb
      subst hw_eq
      rfl
    haveI : Finite (Sol H) := hSol_fin H
    have hle := Nat.card_le_card_of_injective emb hinj
    rw [Nat.card_sigma] at hle
    have hsum_eq : ∑ w : MinW, Nat.card {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)} = MainCount H :=
      Finset.sum_coe_sort MinW (fun w => Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)})
    omega
  -- Upper bound for H ≥ 2: Nat.card (Sol H) ≤ MainCount H + ShortCount H + Nat.card (NonEx H) + LongCount H
  have hupper : ∀ H : ℕ, 2 ≤ H →
      Nat.card (Sol H) ≤ MainCount H + ShortCount H + Nat.card (NonEx H) + LongCount H := by
    intro H hH
    set KL : ℕ := Nat.floor ((H : ℝ) ^ (1 / (2 * (d : ℝ))))
    set TsetL := Finset.Icc (-(KL : ℤ)) (KL : ℤ)
    let SliceL (t : TsetL) :=
      {p : Fin 3 → ℤ // (∀ j, (p j).natAbs ≤ H) ∧ evP (pdOf X).P (Tv C' A e b t.1) e (p 0) (p 1) (p 2) = 0}
    have hsliceL : ∀ t : TsetL, Finite (SliceL t) ∧ Nat.card (SliceL t) ≤ 1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2 := by
      intro t
      have hTge : (T0 : ℤ) ≤ Tv C' A e b t.1 := by
        have := Tv_ge C' A e b t.1
        have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
        have : (0 : ℤ) ≤ b := by positivity
        linarith
      exact card_sols_at_t hD X (hBig _ hTge) e H hH
    haveI : ∀ t : TsetL, Finite (SliceL t) := fun t => (hsliceL t).1
    let DomMain := (w : MinW) × {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)}
    let DomShort := (w : ShortW) × {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)}
    let DomLong := (t : TsetL) × SliceL t
    haveI : ∀ w : MinW, Finite {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)} := fun w => by
      have hw := ((hMinW_mem w.1).mp w.2).1
      have hdeg := hqw_deg w.1 hw
      exact poly_box_finite (qw w.1) (by rw [hdeg]; have := (hpoly w.1 hw).2.1; positivity)
        (hqw_even w.1 hw) (hqw_lc_pos w.1 hw) H
    haveI : ∀ w : ShortW, Finite {t : ℤ // (qw w.1).eval t ≤ (H : ℤ)} := fun w => by
      have hw := ((hShortW_mem w.1).mp w.2).1
      have hdeg := hqw_deg w.1 hw
      exact poly_box_finite (qw w.1) (by rw [hdeg]; have := (hpoly w.1 hw).2.1; positivity)
        (hqw_even w.1 hw) (hqw_lc_pos w.1 hw) H
    haveI : Finite (NonEx H) := by
      let proj : NonEx H → Sol H := fun v => ⟨v.1, v.2.1, v.2.2.1⟩
      haveI : Finite (Sol H) := hSol_fin H
      exact Finite.of_injective proj (fun a b hab =>
        Subtype.ext (by simpa [proj] using congrArg Subtype.val hab))
    -- Classify each v : Sol H into DomMain ⊕ DomShort ⊕ NonEx H ⊕ DomLong
    let classify (v : Sol H) : (DomMain ⊕ DomShort) ⊕ (NonEx H ⊕ DomLong) :=
      let t := v.1 0
      let T := Tv C' A e b t
      have hTge : (T0 : ℤ) ≤ T := by
        have := Tv_ge C' A e b t
        have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
        have : (0 : ℤ) ≤ b := by positivity
        linarith
      let B := hBig T hTge
      let hw_ex := sol_word hD X B e (v.1 1) (v.1 2) (v.1 3) v.2.2
      let w := hw_ex.choose
      let hw_spec := hw_ex.choose_spec
      if hex : ExactWord D e w then
        have hgw : GoodW w := ⟨hw_spec.1, hex⟩
        have hxyz : v.1 1 = (xp w).eval T ∧ v.1 2 = (yp w).eval T ∧ v.1 3 = (zp w).eval T := by
          obtain ⟨_, hu2, hv2, hw2⟩ := (hpoly w hgw).1 T hTge
          exact sol_unique_of_word X B e w hw_spec.2.1 hw_spec.2.2.1 hw_spec.2.2.2 hu2 hv2 hw2
        have hqle : (qw w).eval t ≤ (H : ℤ) := by
          rw [← hbox_iff w hgw H t]
          refine ⟨v.2.1 0, ?_, ?_, ?_⟩
          · rw [← hxyz.1]; exact v.2.1 1
          · rw [← hxyz.2.1]; exact v.2.1 2
          · rw [← hxyz.2.2]; exact v.2.1 3
        if hmin : (zp w).natDegree = m0 then
          Sum.inl (Sum.inl ⟨⟨w, (hMinW_mem w).mpr ⟨hgw, hmin⟩⟩, ⟨t, hqle⟩⟩)
        else if hlen : w.length ≤ L0 then
          have hgt : m0 < (zp w).natDegree := lt_of_le_of_ne (hm0_min w hgw) (Ne.symm hmin)
          Sum.inl (Sum.inr ⟨⟨w, (hShortW_mem w).mpr ⟨hgw, hgt, hlen⟩⟩, ⟨t, hqle⟩⟩)
        else
          have ht_in : t ∈ TsetL := by
            rw [Finset.mem_Icc]
            obtain ⟨⟨_, _, hz1, _, _, hlen_pow⟩, _, _⟩ :=
              sol_bounds hD X B e w hw_spec.1 _ _ _ hw_spec.2.1 hw_spec.2.2.1 hw_spec.2.2.2
            have hzH : v.1 3 ≤ (H : ℤ) := by
              have := v.2.1 3
              have : ((v.1 3).natAbs : ℤ) = |v.1 3| := Int.natCast_natAbs _
              omega
            have hTpos : (0 : ℤ) < T := by have := B.T2; omega
            have h1 : T ^ (2 * m0 + 3) ≤ (H : ℤ) := by
              have hsplit : T ^ (X.C3 + (2 * m0 + 3)) ≤ T ^ w.length :=
                pow_le_pow_right₀ (by omega) (by omega)
              have h2 : T ^ X.C3 * T ^ (2 * m0 + 3) ≤ T ^ X.C3 * (H : ℤ) := by
                rw [← pow_add]
                exact hsplit.trans (hlen_pow.trans (mul_le_mul_of_nonneg_left hzH (pow_nonneg hTpos.le _)))
              exact le_of_mul_le_mul_left h2 (pow_pos hTpos _)
            have htab_le : (t.natAbs : ℤ) ^ (2 * d) ≤ (H : ℤ) := by
              have hsq : ((t.natAbs : ℤ) ^ 2) ^ A ≤ T := by
                have hsq1 : (t.natAbs : ℤ) ^ 2 = t ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
                have h2 : (t.natAbs : ℤ) ^ 2 ≤ 1 + (e : ℤ) + t ^ 2 := by rw [hsq1]; linarith
                have h3 : ((t.natAbs : ℤ) ^ 2) ^ A ≤ (1 + (e : ℤ) + t ^ 2) ^ A :=
                  pow_le_pow_left₀ (by positivity) h2 A
                have h4 : (1 : ℤ) ≤ C' := by exact_mod_cast hC'pos
                have h5 : (0 : ℤ) ≤ b := by positivity
                have h6 : T = (b : ℤ) + (C' : ℤ) * (1 + (e : ℤ) + t ^ 2) ^ A := rfl
                nlinarith [pow_nonneg (show (0 : ℤ) ≤ 1 + (e : ℤ) + t ^ 2 by nlinarith [sq_nonneg t]) A]
              have hpow2 : (t.natAbs : ℤ) ^ (2 * d) ≤ T ^ (2 * m0 + 3) := by
                have hexp : 2 * d ≤ (2 * A) * (2 * m0 + 3) := by
                  simp only [d]; nlinarith
                have hle1 : (t.natAbs : ℤ) ^ (2 * d) ≤ (t.natAbs : ℤ) ^ ((2 * A) * (2 * m0 + 3)) := by
                  rcases Nat.eq_zero_or_pos t.natAbs with h0 | hpos
                  · rw [h0]; simp [show 2 * d ≠ 0 by omega]
                  · exact pow_le_pow_right₀ (by exact_mod_cast hpos) hexp
                have hle2 : (t.natAbs : ℤ) ^ ((2 * A) * (2 * m0 + 3)) ≤ T ^ (2 * m0 + 3) := by
                  rw [pow_mul, pow_mul]
                  exact pow_le_pow_left₀ (by positivity) hsq _
                exact hle1.trans hle2
              exact hpow2.trans h1
            have htabR : (t.natAbs : ℝ) ≤ (H : ℝ) ^ (1 / (2 * (d : ℝ))) := by
              have hR : (t.natAbs : ℝ) ^ (2 * d) ≤ (H : ℝ) := by exact_mod_cast htab_le
              have h2 := Real.rpow_le_rpow (by positivity) hR (by positivity : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)))
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h2
              have hcancel : ((2 * d : ℕ) : ℝ) * (1 / (2 * (d : ℝ))) = 1 := by
                push_cast; field_simp
              rw [hcancel, Real.rpow_one] at h2
              exact h2
            have hleKL : t.natAbs ≤ KL := Nat.le_floor htabR
            omega
          Sum.inr (Sum.inr ⟨⟨t, ht_in⟩, ⟨fun j => v.1 j.succ, fun j => v.2.1 j.succ, v.2.2⟩⟩)
      else
        Sum.inr (Sum.inl ⟨v.1, v.2.1, v.2.2, w, hw_spec.1, hex, hw_spec.2.1, hw_spec.2.2.1, hw_spec.2.2.2⟩)
    -- Prove classify is injective
    have hclass_inj : Function.Injective classify := by
      intro v1 v2 heq
      -- Helper to recover v from exact branch
      have hrec_exact : ∀ (v : Sol H) (w : List (Fin 3)) (t : ℤ),
          GoodW w →
          v.1 0 = t →
          D.α.eval (Tv C' A e b t) + D.cX.eval (Tv C' A e b t) * v.1 1 = orbAt D w (Tv C' A e b t) 0 →
          D.β.eval (Tv C' A e b t) + D.cY.eval (Tv C' A e b t) * v.1 2 = orbAt D w (Tv C' A e b t) 1 →
          wnum X (Tv C' A e b t) e (v.1 1) (v.1 2) (v.1 3) = (X.M : ℤ) * orbAt D w (Tv C' A e b t) 2 →
          v.1 = ![t, (xp w).eval (Tv C' A e b t), (yp w).eval (Tv C' A e b t), (zp w).eval (Tv C' A e b t)] := by
        intro v w t hgw h0 hu hv hw
        set T := Tv C' A e b t
        have hTge : (T0 : ℤ) ≤ T := by
          have := Tv_ge C' A e b t
          have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
          have : (0 : ℤ) ≤ b := by positivity
          linarith
        obtain ⟨_, hu2, hv2, hw2⟩ := (hpoly w hgw).1 T hTge
        obtain ⟨hx, hy, hz⟩ := sol_unique_of_word X (hBig T hTge) e w hu hv hw hu2 hv2 hw2
        funext i
        fin_cases i
        · exact h0
        · exact hx
        · exact hy
        · exact hz
      have hTv_ge : ∀ t : ℤ, (T0 : ℤ) ≤ Tv C' A e b t := fun t => by
        have := Tv_ge C' A e b t
        have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
        have : (0 : ℤ) ≤ b := by positivity
        linarith
      dsimp only [classify] at heq
      split_ifs at heq <;> simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at heq
      · -- Both in DomMain
        have hw_eq : (sol_word hD X (hBig _ (hTv_ge (v1.1 0))) e (v1.1 1) (v1.1 2) (v1.1 3) v1.2.2).choose =
            (sol_word hD X (hBig _ (hTv_ge (v2.1 0))) e (v2.1 1) (v2.1 2) (v2.1 3) v2.2.2).choose := by
          simpa using congrArg (fun x => x.1.1) heq
        have ht_eq : v1.1 0 = v2.1 0 := by
          simpa using congrArg (fun x => x.2.1) heq
        set w1 := (sol_word hD X (hBig _ (hTv_ge (v1.1 0))) e (v1.1 1) (v1.1 2) (v1.1 3) v1.2.2).choose
        set w2 := (sol_word hD X (hBig _ (hTv_ge (v2.1 0))) e (v2.1 1) (v2.1 2) (v2.1 3) v2.2.2).choose
        have hs1 := (sol_word hD X (hBig _ (hTv_ge (v1.1 0))) e (v1.1 1) (v1.1 2) (v1.1 3) v1.2.2).choose_spec
        have hs2 := (sol_word hD X (hBig _ (hTv_ge (v2.1 0))) e (v2.1 1) (v2.1 2) (v2.1 3) v2.2.2).choose_spec
        have h1 := hrec_exact v1 w1 (v1.1 0) ⟨hs1.1, ‹_›⟩ rfl hs1.2.1 hs1.2.2.1 hs1.2.2.2
        have h2 := hrec_exact v2 w2 (v2.1 0) ⟨hs2.1, ‹_›⟩ rfl hs2.2.1 hs2.2.2.1 hs2.2.2.2
        apply Subtype.ext
        rw [h1, h2, hw_eq, ht_eq]
      · -- Both in DomShort
        have hw_eq : (sol_word hD X (hBig _ (hTv_ge (v1.1 0))) e (v1.1 1) (v1.1 2) (v1.1 3) v1.2.2).choose =
            (sol_word hD X (hBig _ (hTv_ge (v2.1 0))) e (v2.1 1) (v2.1 2) (v2.1 3) v2.2.2).choose := by
          simpa using congrArg (fun x => x.1.1) heq
        have ht_eq : v1.1 0 = v2.1 0 := by
          simpa using congrArg (fun x => x.2.1) heq
        set w1 := (sol_word hD X (hBig _ (hTv_ge (v1.1 0))) e (v1.1 1) (v1.1 2) (v1.1 3) v1.2.2).choose
        set w2 := (sol_word hD X (hBig _ (hTv_ge (v2.1 0))) e (v2.1 1) (v2.1 2) (v2.1 3) v2.2.2).choose
        have hs1 := (sol_word hD X (hBig _ (hTv_ge (v1.1 0))) e (v1.1 1) (v1.1 2) (v1.1 3) v1.2.2).choose_spec
        have hs2 := (sol_word hD X (hBig _ (hTv_ge (v2.1 0))) e (v2.1 1) (v2.1 2) (v2.1 3) v2.2.2).choose_spec
        have h1 := hrec_exact v1 w1 (v1.1 0) ⟨hs1.1, ‹_›⟩ rfl hs1.2.1 hs1.2.2.1 hs1.2.2.2
        have h2 := hrec_exact v2 w2 (v2.1 0) ⟨hs2.1, ‹_›⟩ rfl hs2.2.1 hs2.2.2.1 hs2.2.2.2
        apply Subtype.ext
        rw [h1, h2, hw_eq, ht_eq]
      · -- Both in DomLong
        have h0 : v1.1 0 = v2.1 0 := congrArg (fun x => x.1.1) heq
        have htail : (fun j : Fin 3 => v1.1 j.succ) = (fun j : Fin 3 => v2.1 j.succ) :=
          congrArg (fun x => x.2.1) heq
        apply Subtype.ext
        funext i
        exact Fin.cases h0 (fun j => congrFun htail j) i
      · -- Both in NonEx
        exact Subtype.ext (by simpa using congrArg Subtype.val heq)
    -- Bound cardinality via Nat.card_le_card_of_injective
    have hcard_all := Nat.card_le_card_of_injective classify hclass_inj
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum] at hcard_all
    have hMain_eq : Nat.card DomMain = MainCount H := by
      rw [Nat.card_sigma]
      exact Finset.sum_coe_sort MinW (fun w => Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)})
    have hShort_eq : Nat.card DomShort = ShortCount H := by
      rw [Nat.card_sigma]
      exact Finset.sum_coe_sort ShortW (fun w => Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)})
    have hLong_le : Nat.card DomLong ≤ LongCount H := by
      rw [Nat.card_sigma]
      have hsum : ∑ t : TsetL, Nat.card (SliceL t) ≤
          ∑ _t : TsetL, (1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2) :=
        Finset.sum_le_sum fun t _ => (hsliceL t).2
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc] at hsum
      have hcardT : ((KL : ℤ) + 1 - -(KL : ℤ)).toNat = 2 * KL + 1 := by omega
      rw [hcardT, smul_eq_mul] at hsum
      exact hsum
    omega
  -- Helper for finite sum of Tendsto
  have hsum_tendsto : ∀ (S : Finset (List (Fin 3))) (F : List (Fin 3) → ℕ → ℝ) (L : List (Fin 3) → ℝ),
      (∀ w ∈ S, Tendsto (F w) atTop (nhds (L w))) →
      Tendsto (fun H => ∑ w ∈ S, F w H) atTop (nhds (∑ w ∈ S, L w)) := by
    intro S F L hF
    induction S using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      have h1 := hF a (Finset.mem_insert_self a s)
      have h2 := ih (fun w hw => hF w (Finset.mem_insert_of_mem hw))
      simpa [Finset.sum_insert ha] using h1.add h2
  -- Now prove limits of each piece
  have ht_main : Tendsto (fun H : ℕ => (MainCount H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds c) := by
    have hper : ∀ w ∈ MinW,
        Tendsto (fun H : ℕ => (Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)} : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)))
          atTop (nhds (2 * ((qw w).leadingCoeff : ℝ) ^ (-(1 / (d : ℝ))))) := by
      intro w hwM
      obtain ⟨hw, hdeg_eq⟩ := (hMinW_mem w).mp hwM
      have hqw_d : (qw w).natDegree = d := by rw [hqw_deg w hw, hdeg_eq]
      have h1 := poly_box_tendsto (qw w) (by rw [hqw_d]; exact hd_pos) (hqw_even w hw) (hqw_lc_pos w hw)
      simpa only [hqw_d] using h1
    have hsum := hsum_tendsto MinW _ _ hper
    refine hsum.congr fun H => ?_
    simp only [MainCount, Nat.cast_sum, Finset.sum_div]
  have ht_short : Tendsto (fun H : ℕ => (ShortCount H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds 0) := by
    have hper : ∀ w ∈ ShortW,
        Tendsto (fun H : ℕ => (Nat.card {t : ℤ // (qw w).eval t ≤ (H : ℤ)} : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)))
          atTop (nhds 0) := by
      intro w hwS
      obtain ⟨hw, hgt, _⟩ := (hShortW_mem w).mp hwS
      have hqw_gt : d < (qw w).natDegree := by
        rw [hqw_deg w hw]
        simp only [d]
        exact Nat.mul_lt_mul_of_pos_right hgt (by omega)
      exact poly_box_little_o (qw w) hd_pos hqw_gt (hqw_even w hw) (hqw_lc_pos w hw)
    have hsum := hsum_tendsto ShortW _ _ hper
    simp only [Finset.sum_const_zero] at hsum
    refine hsum.congr fun H => ?_
    simp only [ShortCount, Nat.cast_sum, Finset.sum_div]
  have ht_nonex : Tendsto (fun H : ℕ => (Nat.card (NonEx H) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds 0) := by
    have hbd_tends : Tendsto (fun H : ℕ =>
        (24 * ((X.C3 + 3 : ℕ) : ℝ) ^ (2 + 2 * r)) *
          ((1 + Real.log (H : ℝ)) ^ (2 + (ε : ℝ)) / (H : ℝ) ^ (1 / (d : ℝ)))) atTop (nhds 0) := by
      have h1 := (log_pow_div_rpow_tendsto_zero (2 + (ε : ℝ)) (by positivity : (0 : ℝ) < 1 / (d : ℝ))).const_mul
        (24 * ((X.C3 + 3 : ℕ) : ℝ) ^ (2 + 2 * r))
      rwa [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun H => by positivity) ?_ hbd_tends
    filter_upwards [eventually_ge_atTop 2] with H hH
    have h1 := nonexact_sum_bound hD X hBig hT0 hlift hA hC'T0 hC'C hε b H hb hH {e}
    simp only [Finset.sum_singleton] at h1
    have hHpos : (0 : ℝ) < (H : ℝ) ^ (1 / (d : ℝ)) := by
      apply Real.rpow_pos_of_pos; exact_mod_cast (by omega : 0 < H)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h1 hHpos.le
  have ht_long : Tendsto (fun H : ℕ => (LongCount H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds 0) := by
    have hbd_tends : Tendsto (fun H : ℕ =>
        (4 * ((X.C3 + 3 : ℕ) : ℝ) ^ 2) *
          (((2 * (H : ℝ) ^ (1 / (2 * (d : ℝ))) + 1) * (1 + Real.log (H : ℝ)) ^ (2 : ℕ)) /
            (H : ℝ) ^ (1 / (d : ℝ)))) atTop (nhds 0) := by
      have h1 := (rpow_log_sq_div_rpow_tendsto_zero hd_pos).const_mul (4 * ((X.C3 + 3 : ℕ) : ℝ) ^ 2)
      rwa [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun H => by positivity) ?_ hbd_tends
    filter_upwards [eventually_ge_atTop 2] with H hH
    have hHpos : (0 : ℝ) < (H : ℝ) ^ (1 / (d : ℝ)) := by
      apply Real.rpow_pos_of_pos; exact_mod_cast (by omega : 0 < H)
    have hfl : (Nat.floor ((H : ℝ) ^ (1 / (2 * (d : ℝ)))) : ℝ) ≤ (H : ℝ) ^ (1 / (2 * (d : ℝ))) :=
      Nat.floor_le (by positivity)
    have hlog_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ H))
    have hlog2 := nat_log2_le_two_log H hH
    have hM1 : ((X.C3 + Nat.log 2 H + 1 : ℕ) : ℝ) ≤ ((X.C3 + 3 : ℕ) : ℝ) * (1 + Real.log (H : ℝ)) := by
      push_cast; nlinarith
    have hW : ((1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2 : ℕ) : ℝ) ≤
        4 * ((X.C3 + 3 : ℕ) : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) ^ (2 : ℕ) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hM1 2
      rw [mul_pow] at hsq
      have hC3p : (1 : ℝ) ≤ ((X.C3 + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ X.C3 + 3)
      have h1a : (1 : ℝ) ≤ ((X.C3 + 3 : ℕ) : ℝ) ^ 2 := by nlinarith
      have h1b : (1 : ℝ) ≤ (1 + Real.log (H : ℝ)) ^ (2 : ℕ) := by nlinarith
      have hge1 : (1 : ℝ) ≤ ((X.C3 + 3 : ℕ) : ℝ) ^ 2 * (1 + Real.log (H : ℝ)) ^ (2 : ℕ) := by nlinarith
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
      linarith
    have hnum : (LongCount H : ℝ) ≤
        (4 * ((X.C3 + 3 : ℕ) : ℝ) ^ 2) *
          ((2 * (H : ℝ) ^ (1 / (2 * (d : ℝ))) + 1) * (1 + Real.log (H : ℝ)) ^ (2 : ℕ)) := by
      have h1 : (LongCount H : ℝ) =
          (2 * (Nat.floor ((H : ℝ) ^ (1 / (2 * (d : ℝ)))) : ℝ) + 1) *
            ((1 + 3 * (X.C3 + Nat.log 2 H + 1) ^ 2 : ℕ) : ℝ) := by
        simp only [LongCount]
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [h1]
      have h2 := mul_le_mul (show 2 * (Nat.floor ((H : ℝ) ^ (1 / (2 * (d : ℝ)))) : ℝ) + 1 ≤
          2 * (H : ℝ) ^ (1 / (2 * (d : ℝ))) + 1 by linarith) hW (by positivity) (by positivity)
      linarith
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnum hHpos.le
  -- Combine via squeeze theorem
  have ht_upper : Tendsto (fun H : ℕ =>
      ((MainCount H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) +
      ((ShortCount H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) +
      ((Nat.card (NonEx H) : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) +
      ((LongCount H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ)))) atTop (nhds c) := by
    have h := ((ht_main.add ht_short).add ht_nonex).add ht_long
    simpa only [add_zero] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_main ht_upper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with H hH
    have hHpos : (0 : ℝ) < (H : ℝ) ^ (1 / (d : ℝ)) := by
      apply Real.rpow_pos_of_pos; exact_mod_cast (by omega : 0 < H)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlower H) hHpos.le
  · filter_upwards [eventually_ge_atTop 2] with H hH
    have hHpos : (0 : ℝ) < (H : ℝ) ^ (1 / (d : ℝ)) := by
      apply Real.rpow_pos_of_pos; exact_mod_cast (by omega : 0 < H)
    have hupR : (Nat.card (Sol H) : ℝ) ≤
        (MainCount H : ℝ) + (ShortCount H : ℝ) + (Nat.card (NonEx H) : ℝ) + (LongCount H : ℝ) := by
      exact_mod_cast hupper H hH
    have h1 := div_le_div_of_nonneg_right hupR hHpos.le
    simpa only [add_div] using h1

/-- Top-level assembly for `SurfaceGrowthGap`. -/
theorem main_theorem :
    ∀ W : ℕ → Prop, (REPred W ∧ (∀ V : ℕ → Prop, REPred V → ManyOneReducible V W)) →
    ∀ ε : ℚ, 0 < ε →
    ∃ G : MvPolynomial (Fin 3) (MvPolynomial (Fin 3) ℤ), G.totalDegree = 3 ∧
    let N := fun (e b H : ℕ) =>
      Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
        MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ), (b : ℤ), v 0]) ![v 1, v 2, v 3] G = 0};
    (∃ C : ℝ, 0 < C ∧ ∀ b H : ℕ, 2 ≤ b → 2 ≤ H → ∀ E : Finset ℕ,
      (∀ e ∈ E, ¬ W e) → (∑ e ∈ E, (N e b H : ℝ)) ≤ C * (1 + Real.log H) ^ (2 + (ε : ℝ))) ∧
    ∀ e : ℕ, W e → ∃ d : ℕ, 0 < d ∧ ∀ b : ℕ, 2 ≤ b → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun H : ℕ => (N e b H : ℝ) / (H : ℝ) ^ (1 / (d : ℝ))) atTop (nhds c) := by
  intro W hW ε hε
  obtain ⟨D, hD⟩ := SurfaceCore.thm21 W hW.1
  obtain ⟨X⟩ := aux_exists D hD
  have hE : Extra D := ⟨hD.cX_lc, hD.cY_lc, hD.wz_lc, hD.wz_lt⟩
  obtain ⟨T1, hT1⟩ := ev_big hD hE X
  obtain ⟨T2, hT2⟩ : Ev (fun T => Sg D T < KS D T) := by
    obtain ⟨_, g1, g2, g3, g4⟩ := degs hD
    exact ev_lt (lo_KS hD) (ob_Sg hD) (by omega)
  obtain ⟨C, r, hlift⟩ := hD.lift
  set T0 : ℕ := (max (max T1 T2) 2).toNat
  have hT0_ge2 : 2 ≤ T0 := by omega
  have hBig : ∀ T : ℤ, (T0 : ℤ) ≤ T → Big D X T := fun T hT => hT1 T (by omega)
  have hSeed : ∀ T : ℤ, (T0 : ℤ) ≤ T → ∀ j : Fin 3, seedAt D T j < KS D T := by
    intro T hT j
    have hsg := hT2 T (by omega)
    rw [seedAt_val]
    have h1 := hD.α_pos T; have h2 := hD.β_pos T; have h3 := hD.γ_pos T; have h4 := hD.S_pos T
    simp only [Sg, eval_add] at hsg
    fin_cases j <;> simp [eval_add] <;> linarith
  -- Choose A large enough that 3*r/(2*A) ≤ ε and r + 1 ≤ A
  set A : ℕ := max (r + 1) (Nat.ceil (3 * (r : ℚ) / (2 * ε)) + 1)
  have hA : r + 1 ≤ A := le_max_left _ _
  have hεA : (3 * (r : ℝ)) / (2 * (A : ℝ)) ≤ (ε : ℝ) := by
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
    have hceil : 3 * (r : ℚ) / (2 * ε) ≤ (Nat.ceil (3 * (r : ℚ) / (2 * ε)) : ℚ) := Nat.le_ceil _
    have hceilR : 3 * (r : ℝ) / (2 * (ε : ℝ)) ≤ (A : ℝ) := by
      have h1N : Nat.ceil (3 * (r : ℚ) / (2 * ε)) ≤ A :=
        le_trans (Nat.le_succ _) (le_max_right (r + 1) _)
      have h1 : (Nat.ceil (3 * (r : ℚ) / (2 * ε)) : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr h1N
      have h2 : 3 * (r : ℝ) / (2 * (ε : ℝ)) ≤ (Nat.ceil (3 * (r : ℚ) / (2 * ε)) : ℝ) := by
        exact_mod_cast hceil
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (A : ℝ))]
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (ε : ℝ))).mp hceilR
    linarith
  set C' : ℕ := max T0 (C * 2 ^ r + 1)
  have hC'T0 : T0 ≤ C' := le_max_left _ _
  have hC'C : C * 2 ^ r + 1 ≤ C' := le_max_right _ _
  -- Check totalDegree of P = 3
  have hWz0 : X.Wz.eval 0 ≠ 0 := by
    intro h
    have := X.eval_W X.Wz D.wz X.hz 0
    rw [h] at this
    push_cast at this
    have hw := hD.wz_ne 0
    push_cast at hw
    have hM : (X.M : ℚ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
    exact hw ((mul_eq_zero.mp this.symm).resolve_left hM)
  set N0 : ℤ := if X.Wx.eval 0 + X.Wy.eval 0 = 0 then 1 else 0 with hN0
  have hN : X.Wx.eval 0 + X.Wy.eval 0 + N0 * X.Wz.eval 0 ≠ 0 := by
    rw [hN0]; split_ifs with h
    · rw [h, one_mul, zero_add]; exact hWz0
    · rw [zero_mul, add_zero]; exact h
  have hK0 : D.K.eval 0 ≠ 0 := by
    have h1 := hD.growth 0
    have := hD.α_pos 0; have := hD.β_pos 0; have := hD.γ_pos 0; have := hD.S_pos 0
    have := abs_nonneg (D.a.eval 0); have := abs_nonneg (D.b.eval 0)
    have := abs_nonneg (D.c.eval 0)
    intro h; rw [h] at h1; linarith
  have htd : (pdOf X).P.totalDegree = 3 :=
    (pdOf X).totalDegree_P N0 (by show ((X.M : ℤ)) ≠ 0; exact_mod_cast X.Mpos.ne')
      hK0 (hD.cX_ne 0) (hD.cY_ne 0) hN
  refine ⟨MvPolynomial.map (phi C' A) (pdOf X).P, ?_, ?_, ?_⟩
  · rw [totalDegree_map_phi]; exact htd
  · -- Negative inputs bound
    refine ⟨24 * ((X.C3 + 3 : ℕ) : ℝ) ^ (2 + 2 * r), by positivity, ?_⟩
    intro b H hb hH E hEneg
    have hbd := nonexact_sum_bound hD X hBig hT0_ge2 hlift hA hC'T0 hC'C hεA b H hb hH E
    have hle : ∀ e ∈ E,
        Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
          MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ), (b : ℤ), v 0]) ![v 1, v 2, v 3]
            (MvPolynomial.map (phi C' A) (pdOf X).P) = 0} ≤
        Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
          evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0 ∧
          ∃ w : List (Fin 3), Reduced w ∧ ¬ ExactWord D e w ∧
            D.α.eval (Tv C' A e b (v 0)) + D.cX.eval (Tv C' A e b (v 0)) * v 1 = orbAt D w (Tv C' A e b (v 0)) 0 ∧
            D.β.eval (Tv C' A e b (v 0)) + D.cY.eval (Tv C' A e b (v 0)) * v 2 = orbAt D w (Tv C' A e b (v 0)) 1 ∧
            wnum X (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = (X.M : ℤ) * orbAt D w (Tv C' A e b (v 0)) 2} := by
      intro e heE
      have hnotW : ¬ W e := hEneg e heE
      let S2 := {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
        evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0 ∧
        ∃ w : List (Fin 3), Reduced w ∧ ¬ ExactWord D e w ∧
          D.α.eval (Tv C' A e b (v 0)) + D.cX.eval (Tv C' A e b (v 0)) * v 1 = orbAt D w (Tv C' A e b (v 0)) 0 ∧
          D.β.eval (Tv C' A e b (v 0)) + D.cY.eval (Tv C' A e b (v 0)) * v 2 = orbAt D w (Tv C' A e b (v 0)) 1 ∧
          wnum X (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = (X.M : ℤ) * orbAt D w (Tv C' A e b (v 0)) 2}
      have : Finite S2 := by
        let box : S2 → Fin 4 → Finset.Icc (-(H : ℤ)) (H : ℤ) := fun v i =>
          ⟨v.1 i, Finset.mem_Icc.mpr (by have := v.2.1 i; omega)⟩
        exact Finite.of_injective box (fun a b hab =>
          Subtype.ext (funext fun i => congrArg (fun g => (g i).1) hab))
      let f : {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
          MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ), (b : ℤ), v 0]) ![v 1, v 2, v 3]
            (MvPolynomial.map (phi C' A) (pdOf X).P) = 0} → S2 := fun v =>
        have hev : evP (pdOf X).P (Tv C' A e b (v.1 0)) e (v.1 1) (v.1 2) (v.1 3) = 0 := by
          simpa only [eval_map_phi] using v.2.2
        have hTge : (T0 : ℤ) ≤ Tv C' A e b (v.1 0) := by
          have := Tv_ge C' A e b (v.1 0)
          have : (T0 : ℤ) ≤ C' := by exact_mod_cast hC'T0
          have : (0 : ℤ) ≤ b := by positivity
          linarith
        have hw_ex := sol_word hD X (hBig _ hTge) e (v.1 1) (v.1 2) (v.1 3) hev
        ⟨v.1, v.2.1, hev, hw_ex.choose, hw_ex.choose_spec.1,
          fun hex => hnotW (exact_W hD e hw_ex.choose hex),
          hw_ex.choose_spec.2.1, hw_ex.choose_spec.2.2.1, hw_ex.choose_spec.2.2.2⟩
      exact Nat.card_le_card_of_injective f (fun a b hab =>
        Subtype.ext (by simpa [f] using congrArg Subtype.val hab))
    have hsum : (∑ e ∈ E, (Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
          MvPolynomial.eval₂ (MvPolynomial.eval ![(e : ℤ), (b : ℤ), v 0]) ![v 1, v 2, v 3]
            (MvPolynomial.map (phi C' A) (pdOf X).P) = 0} : ℝ)) ≤
        ∑ e ∈ E, (Nat.card {v : Fin 4 → ℤ // (∀ i, (v i).natAbs ≤ H) ∧
          evP (pdOf X).P (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = 0 ∧
          ∃ w : List (Fin 3), Reduced w ∧ ¬ ExactWord D e w ∧
            D.α.eval (Tv C' A e b (v 0)) + D.cX.eval (Tv C' A e b (v 0)) * v 1 = orbAt D w (Tv C' A e b (v 0)) 0 ∧
            D.β.eval (Tv C' A e b (v 0)) + D.cY.eval (Tv C' A e b (v 0)) * v 2 = orbAt D w (Tv C' A e b (v 0)) 1 ∧
            wnum X (Tv C' A e b (v 0)) e (v 1) (v 2) (v 3) = (X.M : ℤ) * orbAt D w (Tv C' A e b (v 0)) 2} : ℝ) :=
      Finset.sum_le_sum fun e heE => by exact_mod_cast hle e heE
    exact hsum.trans hbd
  · -- Positive inputs asymptotic
    intro e he
    obtain ⟨d, hd, hpos⟩ := pos_asymp hD X hBig hT0_ge2 hSeed hlift hA hC'T0 hC'C hεA e he
    refine ⟨d, hd, fun b hb => ?_⟩
    obtain ⟨c, hc, htends⟩ := hpos b hb
    refine ⟨c, hc, ?_⟩
    refine htends.congr fun H => ?_
    congr 2
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun v => by simp only [eval_map_phi]

end SurfaceGrowthGap
