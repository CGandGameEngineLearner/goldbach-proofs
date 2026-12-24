import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/- We only need the individual character estimate, before orthogonality.
This step specializes the unsmoothing in GoldbachProgression.
progressionBound_of_smoothedTwistedBound from the verified module
Conjectures.Goldbach.GrhProgressionError (goldbach-proofs 89cce9426e). -/
noncomputable section
namespace O393
open GoldbachSmoothing GoldbachProgression
open Finset ArithmeticFunction

set_option maxHeartbeats 1000000 in
lemma sharp :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (X : ℕ), 2 ≤ X →
        ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
          C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2 := by
  classical
  have hSmoothed := Goldbach.uniform_smoothed_dirichlet_estimate LFunction_eq_zero_re
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring


def weight {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) : ℝ :=
  (χ m).re * vonMangoldt m

lemma re_twist {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) :
    (twistedVonMangoldt χ X).re = ∑ m ∈ Ioc 0 X, weight χ m := by
  have hI : (range (X+1)).erase 0 = Ioc 0 X := by
    ext m; simp
  rw [twistedVonMangoldt, Complex.re_sum, ← hI, sum_erase _ (f := weight χ) (by simp [weight])]
  simp [weight, Complex.mul_re]

lemma weight_le {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    weight χ m ≤ vonMangoldt m := by
  exact mul_le_of_le_one_left vonMangoldt_nonneg ((Complex.re_le_norm _).trans (χ.norm_le_one _))

lemma prime_lower {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) (hx : 2 ≤ X) (E : ℝ)
    (herr : ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤ E) :
    (principalMainTerm χ X).re ≤ E + 2 * Real.sqrt X * Real.log X +
        ∑ m ∈ Ioc 0 X with m.Prime, weight χ m := by
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr)).1
  rw [Complex.sub_re, re_twist, ← sum_filter_add_sum_filter_not _ Nat.Prime] at h
  have h' : (∑ m ∈ Ioc 0 X with ¬m.Prime, weight χ m) ≤ 2 * Real.sqrt X * Real.log X := by
    apply (sum_le_sum fun m _ => weight_le χ m).trans
    have he := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast (by omega : 1 ≤ X))
    rwa [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at he
  linarith
end O393
end


noncomputable section
namespace O393

lemma quadratic (n : ℕ) (hn : 0 < n) :
    ∃ χ : DirichletCharacter ℂ (8*n), ∀ p : ℕ, p.Prime → Nat.Coprime p (8*n) →
      (χ p = 1 ∧ IsSquare (n : ZMod p)) ∨ χ p = -1 := by
  classical
  have hm : 1 < 8*n := lt_of_lt_of_le (by decide : 1 < 8) (Nat.le_mul_of_pos_right 8 hn)
  have h2 : 2 ∣ 8*n := dvd_mul_of_dvd_left (by decide) n
  have h4 : 4*n ∣ 8*n := Nat.mul_dvd_mul_right (by decide : 4 ∣ 8) n
  have period (b : ℕ) (hb : Odd b) :
      jacobiSym n (b % (8*n)) = jacobiSym n b := by
    have hm : Odd (b % (8*n)) := hb.mod_even (even_iff_two_dvd.mpr h2)
    rw [jacobiSym.mod_right' n hm, Nat.mod_mod_of_dvd b h4, ← jacobiSym.mod_right' n hb]
  have oddval (x : ZMod (8*n)) (hx : IsUnit x) : Odd x.val := by
    have hc := ZMod.val_coe_unit_coprime hx.unit
    rw [IsUnit.unit_spec] at hc
    exact Nat.coprime_two_right.mp (hc.of_dvd_right h2)
  have nz {m : ℕ} (hm : Odd m) : m ≠ 0 := by
    obtain ⟨k, hk⟩ := hm
    omega
  let χ : DirichletCharacter ℂ (8*n) := {
    toFun := fun x => if IsUnit x then (jacobiSym n x.val : ℂ) else 0
    map_one' := by
      rw [ite_eq_left isUnit_one, ZMod.val_one'' hm.ne', jacobiSym.one_right, Int.cast_one]
    map_mul' := by
      intro x y
      by_cases hx : IsUnit x
      · by_cases hy : IsUnit y
        · have hx' := oddval x hx
          have hy' := oddval y hy
          rw [ite_eq_left (hx.mul hy), ite_eq_left hx, ite_eq_left hy, ZMod.val_mul,
            period _ (hx'.mul hy'), jacobiSym.mul_right' _ (nz hx') (nz hy'),
            Int.cast_mul]
        · simp [(Commute.all x y).isUnit_mul_iff, hy]
      · simp [(Commute.all x y).isUnit_mul_iff, hx]
    map_nonunit' := fun _ h => ite_eq_right h }
  refine ⟨χ, ?_⟩
  intro p hp hc
  have : Fact p.Prime := ⟨hp⟩
  have hv : χ p = (jacobiSym n p : ℂ) := by
    change (if IsUnit (p : ZMod (8*n)) then (jacobiSym n (p : ZMod (8*n)).val : ℂ)
      else 0) = _
    rw [ite_eq_left ((ZMod.isUnit_iff_coprime p _).mpr hc), ZMod.val_natCast,
      period _ (Nat.coprime_two_right.mp (hc.of_dvd_right h2))]
  have hg : Int.gcd n p = 1 := by
    simpa [Int.gcd] using (hc.of_dvd_right (dvd_mul_left n 8)).symm.gcd_eq_one
  rcases jacobiSym.eq_one_or_neg_one hg with h | h
  · exact Or.inl ⟨by rw [hv, h, Int.cast_one], by
      simpa using ZMod.isSquare_of_jacobiSym_eq_one h⟩
  · exact Or.inr (by rw [hv, h, Int.cast_neg, Int.cast_one])

end O393
end


noncomputable section
namespace O393

open Filter

private lemma log_small (D : ℝ) :
    ∀ᶠ x : ℝ in atTop, D * (Real.log x)^2 < Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul_left D
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have hp : ∀ᶠ x : ℝ in atTop, 0 < ‖Real.sqrt x‖ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_pos.2 hx
  filter_upwards [h.eventuallyLT_norm_of_eventually_pos hp] with x hx
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hx
  exact lt_of_le_of_lt (Real.le_norm_self _) hx

private lemma large_real (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, 1 ≤ y → y ≤ x^4 →
      2 * C * Real.sqrt x * (Real.log y)^2 + 4 * Real.sqrt x * Real.log x +
      2 * (k : ℝ) * Real.log x < x := by
  filter_upwards [log_small (32 * C + 4 + 2 * k),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℝ)]
      with x h hl hx
  intro y hy hyx
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlyx : Real.log y ≤ 4 * Real.log x := by
    simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < y) hyx
  have hl2 : Real.log x ≤ (Real.log x)^2 := by nlinarith
  have hls : Real.log x ≤ Real.sqrt x * (Real.log x)^2 :=
    hl2.trans (le_mul_of_one_le_left (sq_nonneg _) hs)
  calc
    _ ≤ 2 * C * Real.sqrt x * (4 * Real.log x)^2 +
        4 * Real.sqrt x * (Real.log x)^2 + 2 * (k : ℝ) * (Real.sqrt x * (Real.log x)^2) := by
      gcongr
    _ = (32 * C + 4 + 2 * k) * (Real.log x)^2 * Real.sqrt x := by ring
    _ < Real.sqrt x * Real.sqrt x := mul_lt_mul_of_pos_right h (by linarith)
    _ = x := Real.mul_self_sqrt (by linarith)

lemma large (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ X : ℕ, 2 ≤ X ∧ 2 * X^2 < n ∧
      2 * C * Real.sqrt (X : ℝ) * (Real.log (2 * ((8*n : ℕ) : ℝ) * (X : ℝ)))^2 +
      4 * Real.sqrt (X : ℝ) * Real.log X + 2 * (k : ℝ) * Real.log X < (X : ℝ) := by
  have ht : Tendsto (fun n : ℕ => Nat.sqrt (n / 4)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (4 * b^2)] with n hn
    exact Nat.le_sqrt'.2 (by omega)
  filter_upwards [ht.eventually_ge_atTop 256,
    (tendsto_natCast_atTop_atTop.comp ht).eventually (large_real C hC k)] with n hx h
  let X := Nat.sqrt (n / 4)
  change 256 ≤ X at hx
  have hx2 : X^2 ≤ n / 4 := Nat.sqrt_le' _
  have hn : 0 < n := by
    have : 0 < X^2 := by positivity
    omega
  refine ⟨X, by omega, by omega, h _ ?_ ?_⟩
  · norm_cast
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · change 2 * ((8 * n : ℕ) : ℝ) * (X : ℝ) ≤ (X : ℝ)^4
    norm_cast
    have hxn : n / 4 < (X+1)^2 := Nat.lt_succ_sqrt' _
    have hxn' : n ≤ 16 * X^2 := by
      have : (X+1)^2 ≤ (2*X)^2 := Nat.pow_le_pow_left (by omega) 2
      rw [mul_pow] at this
      norm_num at this
      omega
    calc
      2 * (8 * n) * X ≤ 2 * (8 * (16 * X^2)) * X := by gcongr
      _ = 256 * X^3 := by ring
      _ ≤ X * X^3 := Nat.mul_le_mul_right _ hx
      _ = X^4 := by ring

end O393
end


namespace O393
noncomputable section

lemma finish (h : ∀ k : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
    ∃ S : Finset ℕ, k < S.card ∧ ∀ p ∈ S, p.Prime ∧ ¬ p ∣ n ∧
      IsSquare (n : ZMod p) ∧ 2*p^2 < n) :
    let a (n : ℕ) : ℕ :=
      ((Finset.product (Finset.product (Finset.Icc 1 n) (Finset.Icc 1 n)) (Finset.Icc 1 n)).filter
        (fun t : (ℕ × ℕ) × ℕ =>
          t.1.1 < t.1.2 ∧ t.1.2 < t.2 ∧ t.1.1 ^ 2 + t.1.2 * t.2 = n)).card;
    ∀ k : ℕ, Set.Finite {n : ℕ | a n = k} := by
  intro a k
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h k)
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  change a n = k at hn
  change n < N
  by_contra! hlarge
  obtain ⟨S, hS, hp⟩ := hN n hlarge
  let sol := ((Finset.product (Finset.product (Finset.Icc 1 n) (Finset.Icc 1 n)) (Finset.Icc 1 n)).filter
    (fun t : (ℕ × ℕ) × ℕ =>
      t.1.1 < t.1.2 ∧ t.1.2 < t.2 ∧ t.1.1 ^ 2 + t.1.2 * t.2 = n))
  have hsub : S ⊆ sol.image (fun t => t.1.2) := by
    intro p hmem
    obtain ⟨hpr, hnd, ⟨r, hr⟩, hbig⟩ := hp p hmem
    let _ : NeZero p := ⟨hpr.ne_zero⟩
    let x := r.val
    have hxp : x < p := r.val_lt
    have he : ((x ^ 2 : ℕ) : ZMod p) = (n : ZMod p) := by
      rw [Nat.cast_pow, show (x : ZMod p) = r from ZMod.natCast_zmod_val r, pow_two, hr]
    have hx : 0 < x := by
      by_contra! hzero
      exact hnd ((ZMod.natCast_eq_zero_iff n p).mp (by simpa [Nat.eq_zero_of_le_zero hzero] using he.symm))
    have hx2 : x^2 < p^2 := by nlinarith
    have hd : p ∣ n - x^2 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [Nat.cast_sub (by omega : x^2 ≤ n), he, sub_self]
    let z := (n-x^2)/p
    have heq : p*z = n-x^2 := Nat.mul_div_cancel' hd
    have hpz : p < z := by
      by_contra! hzp
      have hle : p*z ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_left p hzp
      omega
    have hzn : z ≤ n := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    refine Finset.mem_image.mpr ⟨((x,p),z), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hxp, hpz, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_,
        Finset.mem_Icc.mpr ?_⟩, Finset.mem_Icc.mpr ?_⟩ <;> dsimp <;> omega
    · change x^2 + p*z = n
      omega
  have hcard : S.card ≤ a n := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

end
end O393

open O393 Filter Finset GoldbachProgression

set_option maxHeartbeats 1800000 in
theorem Conjectures.Oeis.A393710 : (let a (n : ℕ) : ℕ :=
  ((Finset.product (Finset.product (Finset.Icc 1 n) (Finset.Icc 1 n)) (Finset.Icc 1 n)).filter
    (fun t : (ℕ × ℕ) × ℕ =>
      t.1.1 < t.1.2 ∧ t.1.2 < t.2 ∧ t.1.1 ^ 2 + t.1.2 * t.2 = n)).card;
∀ k : ℕ, Set.Finite {n : ℕ | a n = k}) := by
  classical
  apply O393.finish
  obtain ⟨C,hC,hest⟩ := O393.sharp
  intro k
  filter_upwards [eventually_gt_atTop 0, O393.large C hC k] with n hn hn'
  obtain ⟨X,hX,hXn,herr⟩ := hn'
  let : NeZero (8*n) := ⟨by omega⟩
  obtain ⟨χ,hχ⟩ := quadratic n hn
  let χ₀ : DirichletCharacter ℂ (8*n) := 1
  let P := (Ioc 0 X).filter Nat.Prime
  let S := P.filter fun p => Nat.Coprime p (8*n) ∧ χ p = 1
  refine ⟨S, ?_, ?_⟩
  · by_contra! hcard
    have hp : (principalMainTerm χ₀ X).re = (X : ℝ) := by simp [principalMainTerm, χ₀]
    have hp' : 0 ≤ (principalMainTerm χ X).re := by
      by_cases e : χ = 1 <;> simp [principalMainTerm, e]
    have hsum : (∑ m ∈ P, weight χ₀ m) + (∑ m ∈ P, weight χ m) ≤
        2 * (k : ℝ) * Real.log X := by
      rw [← sum_add_distrib]
      calc
        _ ≤ ∑ m ∈ P, if Nat.Coprime m (8*n) ∧ χ m = 1 then 2 * Real.log X else 0 := by
          apply sum_le_sum
          intro m hm
          obtain ⟨hmX, hm'⟩ := mem_filter.mp hm
          by_cases hc : Nat.Coprime m (8*n)
          · have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
            have he : χ₀ m = 1 := MulChar.one_apply hu
            rcases hχ m hm' hc with ⟨e,_⟩ | e
            · rw [if_pos (And.intro hc e)]
              simp only [weight, he, e, Complex.one_re, one_mul,
                ArithmeticFunction.vonMangoldt_apply_prime hm']
              have hlog := Real.log_le_log (show (0 : ℝ) < m by exact_mod_cast hm'.pos)
                (show (m : ℝ) ≤ X by exact_mod_cast (mem_Ioc.mp hmX).2)
              linarith
            · simp [weight, he, e, show (-1:ℂ) ≠ 1 by norm_num]
          · have hu := mt (ZMod.isUnit_iff_coprime _ _).mp hc
            simp [weight, χ₀.map_nonunit hu, χ.map_nonunit hu, hc]
        _ = (S.card : ℝ) * (2 * Real.log X) := by rw [← sum_filter, sum_const, nsmul_eq_mul]
        _ ≤ 2 * (k : ℝ) * Real.log X := by
          have hx : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
          have hle : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hcard
          linarith only [mul_le_mul_of_nonneg_right hle hx]
    have hh₁ := prime_lower χ₀ X hX _ (hest (8*n) χ₀ X hX)
    have hh₂ := prime_lower χ X hX _ (hest (8*n) χ X hX)
    rw [hp] at hh₁
    dsimp [P] at hsum
    linarith
  · intro p h
    obtain ⟨hp,hc,e⟩ := mem_filter.mp h
    obtain ⟨hpX,hpr⟩ := mem_filter.mp hp
    have hsq : IsSquare (n : ZMod p) := by
      rcases hχ p hpr hc with ⟨_,hsq⟩ | hneg
      · exact hsq
      · rw [e] at hneg
        norm_num at hneg
    exact ⟨hpr, (hpr.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp hc).2),
      hsq, lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (mem_Ioc.mp hpX).2 2)) hXn⟩
