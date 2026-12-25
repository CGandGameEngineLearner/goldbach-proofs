import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.LinesDir2b

/-!
Lemma lines24 (final form): choice of the chain length and both directions.
-/

namespace SurfaceCore

open MvPolynomial

namespace LCfg

variable (C : LCfg)

theorem natAbs_prod' (s : Finset ℕ) (f : ℕ → ℤ) :
    (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs := by
  have := map_prod Int.natAbsHom f s
  simpa using this

theorem mh_le (x d : ℕ) (hx : x ≤ d) : mh x ≤ 4 ^ (d + 1) := by
  unfold mh; exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem diff_le (x y d : ℕ) (hx : x ≤ d) (hy : y ≤ d) : (mh x - mh y).natAbs ≤ 4 ^ (d + 1) := by
  have h1 := mh_le x d hx
  have h2 := mh_le y d hy
  have h3 := mh_pos x
  have h4 := mh_pos y
  have : |mh x - mh y| ≤ 4 ^ (d + 1) := by rw [abs_le]; constructor <;> linarith
  have h5 : ((mh x - mh y).natAbs : ℤ) ≤ 4 ^ (d + 1) := by rw [Int.natCast_natAbs]; exact this
  exact_mod_cast h5

theorem bound : (C.Bs * ∏ i ∈ C.R, C.om i).natAbs ≤ 2 ^ (9 * (C.d + 1) ^ 3) := by
  have hB : ∀ x ∈ C.R, ∀ y ∈ C.R, (mh x - mh y).natAbs ≤ 4 ^ (C.d + 1) := fun x hx y hy =>
    diff_le x y C.d (C.mem_R.mp hx) (C.mem_R.mp hy)
  have hD : C.Dd.natAbs ≤ (4 ^ (C.d + 1)) ^ ((C.d + 1) * (C.d + 1)) := by
    unfold Dd
    rw [natAbs_prod']
    calc _ ≤ ∏ _x ∈ C.R, (4 ^ (C.d + 1)) ^ (C.d + 1) := by
          refine Finset.prod_le_prod' (fun x hx => ?_)
          rw [natAbs_prod']
          have := Finset.prod_le_pow_card C.R
            (fun y => (if x = y then (1 : ℤ) else mh y - mh x).natAbs) (4 ^ (C.d + 1)) (fun y hy => by
              by_cases hxy : x = y
              · simp only [hxy, if_true, Int.natAbs_one]; exact Nat.one_le_pow _ _ (by norm_num)
              · simp only [hxy, if_false]; exact hB y hy x hx)
          simpa [R] using this
      _ = _ := by rw [Finset.prod_const, ← pow_mul]; simp [R]
  have hO : (∏ i ∈ C.R, C.om i).natAbs ≤ (4 ^ (C.d + 1)) ^ ((C.d + 1) * (C.d + 1)) := by
    rw [natAbs_prod']
    calc _ ≤ ∏ _i ∈ C.R, (4 ^ (C.d + 1)) ^ (C.d + 1) := by
          refine Finset.prod_le_prod' (fun i hi => ?_)
          unfold om
          rw [natAbs_prod']
          calc _ ≤ (4 ^ (C.d + 1)) ^ (C.R.erase i).card :=
                Finset.prod_le_pow_card _ _ _ (fun h hh => hB i hi h (Finset.mem_of_mem_erase hh))
            _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by
                have := Finset.card_erase_le (s := C.R) (a := i); simp [R] at this ⊢; omega)
      _ = _ := by rw [Finset.prod_const, ← pow_mul]; simp [R]
  have hL : C.Lc.natAbs = 2 ^ (2 * (2 * C.d + 2) + 1) := by
    unfold Lc; rw [Int.natAbs_pow]; rfl
  unfold Bs
  rw [Int.natAbs_mul, Int.natAbs_mul, hL]
  have h4 : (4 : ℕ) ^ (C.d + 1) = 2 ^ (2 * (C.d + 1)) := by rw [pow_mul]; norm_num
  calc _ ≤ 2 ^ (2 * (2 * C.d + 2) + 1) * (4 ^ (C.d + 1)) ^ ((C.d + 1) * (C.d + 1)) *
        (4 ^ (C.d + 1)) ^ ((C.d + 1) * (C.d + 1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul le_rfl hD) hO
    _ = 2 ^ (2 * (2 * C.d + 2) + 1 + 2 * (2 * (C.d + 1) * ((C.d + 1) * (C.d + 1)))) := by
        rw [h4, ← pow_mul, ← pow_add, ← pow_add]; ring_nf
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end LCfg

/-- The growth needed for the chain length. -/
theorem exists_chain_len (A m0 : ℕ) : ∃ s : ℕ, 9 * (A + m0 * s + 2) ^ 3 < 2 ^ s := by
  set K := A + m0 + 3
  set v := 9 * K ^ 3
  refine ⟨2 ^ (v + 10), ?_⟩
  set s := 2 ^ (v + 10)
  have hs1 : 1 ≤ s := Nat.one_le_two_pow
  have hK : A + m0 * s + 2 ≤ K * s := by
    have h := Nat.le_mul_of_pos_right A hs1
    have e : K * s = A * s + m0 * s + 3 * s := by simp only [K]; ring
    omega
  have hv : v < 2 ^ v := Nat.lt_two_pow_self
  have h1 : 9 * (A + m0 * s + 2) ^ 3 ≤ v * s ^ 3 := by
    calc 9 * (A + m0 * s + 2) ^ 3 ≤ 9 * (K * s) ^ 3 := by
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 3)
      _ = v * s ^ 3 := by simp only [v]; ring
  have h2 : v * s ^ 3 < 2 ^ v * s ^ 3 := Nat.mul_lt_mul_of_pos_right hv (by positivity)
  have h3 : 2 ^ v * s ^ 3 = 2 ^ (4 * v + 30) := by
    simp only [s]; rw [← pow_mul, ← pow_add]; ring_nf
  have h4 : 4 * v + 30 < 2 ^ (v + 10) := by
    have : v + 1 ≤ 2 ^ v := hv
    rw [pow_add]; nlinarith
  have h5 : 2 ^ (4 * v + 30) < 2 ^ s := Nat.pow_lt_pow_right (by norm_num) h4
  omega

/-- Lemma lines24. -/
theorem lines (W : ℕ → Prop) (hW : REPred W) : ∃ (d : ℕ) (tests : List Test),
    (∀ τ ∈ tests, ¬ IsSquare τ.r) ∧
    (∀ (e : ℕ) (p q : P3), p.IsHomogeneous d → q.IsHomogeneous (d + 1) →
      (∀ τ ∈ tests, τ.val p q e = 0) → W e) ∧
    (∀ e : ℕ, W e → ∃ p q : P3, p.IsHomogeneous d ∧ q.IsHomogeneous (d + 1) ∧
      (∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ p.coeff s) ∧
      (∀ s, (2 : ℤ) ^ (2 * (2 * d + 2) + 1) ∣ q.coeff s) ∧
      q.coeff (Finsupp.single 0 (d + 1)) = 0 ∧ ∀ τ ∈ tests, τ.val p q e = 0) := by
  obtain ⟨m0, A, hc⟩ := circuit_re W hW
  obtain ⟨s, hs⟩ := exists_chain_len A m0
  obtain ⟨n, gs, pin, hn, hg, hdist, hcomp, hsound⟩ := hc s
  let C : LCfg := ⟨n, gs, pin, A + m0 * s + 1, by omega, by omega, by omega, hdist⟩
  refine ⟨C.d, C.tests, C.tests_nonsq, ?_, ?_⟩
  · intro e p q hp hq hT
    obtain ⟨x, hgx, hpx, hint⟩ := C.dir1 e p q hp hq hT
    set M0 : ℤ := C.Bs * ∏ i ∈ C.R, C.om i
    have hM0 : M0 ≠ 0 := mul_ne_zero C.Bs_ne
      (Finset.prod_ne_zero_iff.mpr (fun i _ => C.om_ne i))
    refine hsound e x M0.natAbs (Int.natAbs_pos.mpr hM0) ?_ (fun w => ?_) hgx hpx
    · have hb := C.bound
      have : 9 * (C.d + 1) ^ 3 < 2 ^ s := by
        have : C.d + 1 = A + m0 * s + 2 := rfl
        rw [this]; exact hs
      exact lt_of_le_of_lt hb (Nat.pow_lt_pow_right (by norm_num) this)
    · obtain ⟨z, hz⟩ := hint w
      have hab : ((M0.natAbs : ℕ) : ℚ) = |(M0 : ℚ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]; norm_cast; simp
      rcases abs_choice (M0 : ℚ) with h | h
      · exact ⟨z, by rw [hab, h]; exact hz⟩
      · exact ⟨-z, by rw [hab, h]; push_cast; linarith⟩
  · intro e he
    obtain ⟨xZ, hgx, hpx⟩ := hcomp e he
    exact ⟨C.pF xZ, C.qF xZ, C.pF_homog xZ, C.qF_homog xZ, C.pF_dvd xZ, C.qF_dvd xZ,
      C.qF_coeff0 xZ, C.dir2 e xZ hgx hpx⟩

end SurfaceCore
