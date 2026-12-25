import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LiftBnd

/-!
Products of matrices `E + F N` (sign diagonal plus a multiple of `F`), for Lemma lift25.

A letter `a` acts on vectors by `lstep a v = s_a v + F (N_a v)`, with `|s_a j| <= 1`.
For a word of length `n` applied to a fixed vector, the result is congruent modulo `F^m`
to a polynomial vector of bounded degree whose coefficients are `O((1+n)^m)`.
Proof: the `F`-graded pieces `grd w l` satisfy `grd (a::w) (l+1) = s grd w (l+1) + N grd w l`,
so the `l`-th piece grows like `n^l`.
-/

namespace SurfaceCore

open Polynomial Finset

noncomputable section

variable (F : Polynomial ℤ) (s : Fin 3 → Fin 3 → ℤ) (n : Fin 3 → Fin 3 → Fin 3 → Polynomial ℤ)

/-- One letter. -/
def lstep (a : Fin 3) (v : Fin 3 → Polynomial ℤ) : Fin 3 → Polynomial ℤ :=
  fun j => C (s a j) * v j + F * ∑ k, n a j k * v k

/-- A word, the last letter acting first. -/
def lact (w : List (Fin 3)) (v : Fin 3 → Polynomial ℤ) : Fin 3 → Polynomial ℤ :=
  w.foldr (lstep F s n) v

@[simp] theorem lact_nil (v : Fin 3 → Polynomial ℤ) : lact F s n [] v = v := rfl

@[simp] theorem lact_cons (a : Fin 3) (w : List (Fin 3)) (v : Fin 3 → Polynomial ℤ) :
    lact F s n (a :: w) v = lstep F s n a (lact F s n w v) := rfl

/-- The `F`-graded pieces. -/
def grd (v0 : Fin 3 → Polynomial ℤ) : List (Fin 3) → ℕ → Fin 3 → Polynomial ℤ
  | [], l => if l = 0 then v0 else 0
  | a :: w, 0 => fun j => C (s a j) * grd v0 w 0 j
  | a :: w, l + 1 => fun j => C (s a j) * grd v0 w (l + 1) j + ∑ k, n a j k * grd v0 w l k

theorem grd_congr (v0 : Fin 3 → Polynomial ℤ) (w : List (Fin 3)) (m : ℕ) (j : Fin 3) :
    F ^ m ∣ lact F s n w v0 j - ∑ l ∈ range m, F ^ l * grd s n v0 w l j := by
  induction w generalizing m j with
  | nil =>
    rcases m with _ | m
    · simp
    · rw [sum_range_succ']
      simp [grd]
  | cons a w ih =>
    rcases m with _ | m
    · simp
    set x := lact F s n w v0
    set S1 := ∑ l ∈ range m, F ^ (l + 1) * grd s n v0 w (l + 1) j
    have hA : ∑ l ∈ range (m + 1), F ^ l * grd s n v0 (a :: w) l j =
        C (s a j) * (S1 + grd s n v0 w 0 j) +
          F * ∑ k, n a j k * ∑ l ∈ range m, F ^ l * grd s n v0 w l k := by
      rw [sum_range_succ']
      simp only [grd, pow_zero, one_mul, mul_add, sum_add_distrib, S1, mul_sum]
      rw [sum_comm]
      have h3 : ∑ y, ∑ x ∈ range m, F ^ (x + 1) * (n a j y * grd s n v0 w x y) =
          ∑ y, ∑ i ∈ range m, F * (n a j y * (F ^ i * grd s n v0 w i y)) :=
        sum_congr rfl (fun y _ => sum_congr rfl (fun i _ => by ring))
      rw [h3]; ring
    have hB : ∑ l ∈ range (m + 1), F ^ l * grd s n v0 w l j = S1 + grd s n v0 w 0 j := by
      rw [sum_range_succ']; simp [S1]
    have hdiff : lact F s n (a :: w) v0 j - ∑ l ∈ range (m + 1), F ^ l * grd s n v0 (a :: w) l j =
        C (s a j) * (x j - ∑ l ∈ range (m + 1), F ^ l * grd s n v0 w l j) +
          F * ∑ k, n a j k * (x k - ∑ l ∈ range m, F ^ l * grd s n v0 w l k) := by
      rw [hA, hB, lact_cons]
      simp only [lstep, mul_sub, sum_sub_distrib]
      ring
    rw [hdiff]
    refine dvd_add (dvd_mul_of_dvd_right (ih (m + 1) j) _) ?_
    rw [pow_succ, mul_comm (F ^ m) F]
    refine mul_dvd_mul_left F (dvd_sum (fun k _ => dvd_mul_of_dvd_right ?_ _))
    have := ih (m + 1) k
    rw [sum_range_succ] at this
    have e : x k - ∑ l ∈ range m, F ^ l * grd s n v0 w l k =
        (x k - (∑ l ∈ range m, F ^ l * grd s n v0 w l k + F ^ m * grd s n v0 w m k)) +
          F ^ m * grd s n v0 w m k := by ring
    rw [e]
    exact dvd_add (dvd_trans (pow_dvd_pow F (Nat.le_succ m)) this) (dvd_mul_right _ _)

theorem grd_bnd (v0 : Fin 3 → Polynomial ℤ) (hs : ∀ a j, |s a j| ≤ 1) {D0 δ : ℕ} {A0 An : ℤ}
    (h0 : ∀ j, Bnd D0 A0 (v0 j)) (hn : ∀ a j k, Bnd δ An (n a j k)) (m : ℕ) :
    ∀ (w : List (Fin 3)) (l : ℕ), l ≤ m → ∀ j,
      Bnd (D0 + l * δ) (A0 * (3 * ((D0 + m * δ + 1 : ℕ) : ℤ) * An + 1) ^ l *
        (1 + (w.length : ℤ)) ^ l) (grd s n v0 w l j) := by
  have hA0 : 0 ≤ A0 := (h0 0).nonneg
  have hAn : 0 ≤ An := (hn 0 0 0).nonneg
  set K : ℤ := 3 * ((D0 + m * δ + 1 : ℕ) : ℤ) * An + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : (0 : ℤ) ≤ ((D0 + m * δ + 1 : ℕ) : ℤ) := by positivity
                         nlinarith
  intro w
  induction w with
  | nil =>
    intro l _ j
    rcases l with _ | l
    · simpa [grd] using h0 j
    · simp only [grd, ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero l)), Pi.zero_apply]
      exact bnd_zero _ (by positivity)
  | cons a w ih =>
    intro l hl j
    have hlen : ((a :: w).length : ℤ) = (w.length : ℤ) + 1 := by simp
    set N : ℤ := (w.length : ℤ)
    have hN : 0 ≤ N := by positivity
    rcases l with _ | l
    · simp only [grd]
      have := (ih 0 (Nat.zero_le _) j).C_mul (s a j)
      refine this.mono (by simp) ?_
      simp only [pow_zero, mul_one]
      calc |s a j| * A0 ≤ 1 * A0 := mul_le_mul_of_nonneg_right (hs a j) hA0
        _ = A0 := one_mul _
    · simp only [grd]
      have t1 := (ih (l + 1) hl j).C_mul (s a j)
      have t2 : ∀ k, Bnd (D0 + (l + 1) * δ)
          (((D0 + m * δ + 1 : ℕ) : ℤ) * (An * (A0 * K ^ l * (1 + N) ^ l)))
          (n a j k * grd s n v0 w l k) := by
        intro k
        have := (hn a j k).mul (ih l (by omega) k)
        refine this.mono (Nat.le_of_eq (by ring)) ?_
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hAn (by positivity))
        have : δ + (D0 + l * δ) + 1 ≤ D0 + m * δ + 1 := by
          have : (l + 1) * δ ≤ m * δ := Nat.mul_le_mul_right _ hl
          nlinarith
        exact_mod_cast this
      have t3 := bnd_sum univ _ _ (fun k (_ : k ∈ univ) => t2 k)
      rw [sum_const, card_univ, Fintype.card_fin] at t3
      have t4 := t1.add t3
      refine t4.mono le_rfl ?_
      rw [hlen]
      set P : ℤ := A0 * K ^ l * (1 + N) ^ l with hP
      have hP0 : 0 ≤ P := by positivity
      have e1 : A0 * K ^ (l + 1) * (1 + N) ^ (l + 1) = P * K * (1 + N) := by
        rw [hP]; ring
      have e2 : A0 * K ^ (l + 1) * (1 + (N + 1)) ^ (l + 1) =
          A0 * K ^ (l + 1) * ((2 + N) ^ l * (2 + N)) := by ring
      rw [e1, e2, nsmul_eq_mul]
      have hpow : (1 + N) ^ l ≤ (2 + N) ^ l := pow_le_pow_left₀ (by linarith) (by linarith) l
      have hb : |s a j| * (P * K * (1 + N)) ≤ P * K * (1 + N) := by
        have : 0 ≤ P * K * (1 + N) := by positivity
        nlinarith [hs a j]
      have hc : ((3 : ℕ) : ℤ) * (((D0 + m * δ + 1 : ℕ) : ℤ) * (An * P)) ≤ K * P := by
        rw [hK]; push_cast; nlinarith
      have hd : P * K * (1 + N) + K * P ≤ A0 * K ^ (l + 1) * ((2 + N) ^ l * (2 + N)) := by
        have : P * K * (1 + N) + K * P = A0 * K ^ (l + 1) * ((1 + N) ^ l * (2 + N)) := by
          rw [hP]; ring
        rw [this]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right hpow (by linarith)
      linarith

/-- Lemma lift25, first paragraph: bounded representatives modulo `F^m`. -/
theorem lact_bnd (v0 : Fin 3 → Polynomial ℤ) (hs : ∀ a j, |s a j| ≤ 1) (m : ℕ) :
    ∃ (D : ℕ) (Cb : ℤ), 0 ≤ Cb ∧ ∀ w : List (Fin 3), ∃ ρ : Fin 3 → Polynomial ℤ, ∀ j,
      Bnd D (Cb * (1 + (w.length : ℤ)) ^ m) (ρ j) ∧ F ^ m ∣ lact F s n w v0 j - ρ j := by
  obtain ⟨D0, A0, h0⟩ := exists_bnd_fintype v0
  obtain ⟨δ, An, hn⟩ := exists_bnd_fintype (fun x : Fin 3 × Fin 3 × Fin 3 => n x.1 x.2.1 x.2.2)
  have hn' : ∀ a j k, Bnd δ An (n a j k) := fun a j k => hn (a, j, k)
  obtain ⟨Df, Af', hf'⟩ := exists_bnd_range (fun l => F ^ l) m
  set Af := max Af' 0
  have hAf : 0 ≤ Af := le_max_right _ _
  have hf : ∀ l < m, Bnd Df Af (F ^ l) := fun l hl => (hf' l hl).mono le_rfl (le_max_left _ _)
  have hA0 : 0 ≤ A0 := (h0 0).nonneg
  have hAn : 0 ≤ An := (hn (0, 0, 0)).nonneg
  set K : ℤ := 3 * ((D0 + m * δ + 1 : ℕ) : ℤ) * An + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; have : (0 : ℤ) ≤ ((D0 + m * δ + 1 : ℕ) : ℤ) := by positivity
                         nlinarith
  set Dt := Df + (D0 + m * δ)
  set c1 : ℤ := ((Dt + 1 : ℕ) : ℤ) * (Af * (A0 * K ^ m))
  refine ⟨Dt, (m : ℤ) * c1, by positivity, fun w => ?_⟩
  set N : ℤ := (w.length : ℤ)
  refine ⟨fun j => ∑ l ∈ range m, F ^ l * grd s n v0 w l j, fun j => ⟨?_, grd_congr F s n v0 w m j⟩⟩
  have hterm : ∀ l ∈ range m, Bnd Dt (c1 * (1 + N) ^ m) (F ^ l * grd s n v0 w l j) := by
    intro l hl
    have hl' := mem_range.mp hl
    have hg := grd_bnd s n v0 hs h0 hn' m w l hl'.le j
    have := (hf l hl').mul hg
    refine this.mono ?_ ?_
    · have : l * δ ≤ m * δ := Nat.mul_le_mul_right _ hl'.le
      omega
    · have hdeg : Df + (D0 + l * δ) + 1 ≤ Dt + 1 := by
        have : l * δ ≤ m * δ := Nat.mul_le_mul_right _ hl'.le
        omega
      have hKl : K ^ l * (1 + N) ^ l ≤ K ^ m * (1 + N) ^ m := by
        have hN : 0 ≤ N := by positivity
        exact mul_le_mul (pow_le_pow_right₀ hK1 hl'.le) (pow_le_pow_right₀ (by linarith) hl'.le)
          (by positivity) (by positivity)
      have e : c1 * (1 + N) ^ m = ((Dt + 1 : ℕ) : ℤ) * (Af * (A0 * (K ^ m * (1 + N) ^ m))) := by
        ring
      rw [e]
      have h1 : A0 * K ^ l * (1 + N) ^ l ≤ A0 * (K ^ m * (1 + N) ^ m) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hKl hA0
      have h2 : Af * (A0 * K ^ l * (1 + N) ^ l) ≤ Af * (A0 * (K ^ m * (1 + N) ^ m)) :=
        mul_le_mul_of_nonneg_left h1 hAf
      have h3 : (((Df + (D0 + l * δ) + 1 : ℕ)) : ℤ) ≤ ((Dt + 1 : ℕ) : ℤ) := by exact_mod_cast hdeg
      exact mul_le_mul h3 h2 (by positivity) (by positivity)
  have := bnd_sum (range m) _ _ hterm
  rw [sum_const, card_range, nsmul_eq_mul] at this
  refine this.mono le_rfl (le_of_eq ?_)
  ring

end

end SurfaceCore
