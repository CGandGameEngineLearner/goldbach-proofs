import Mathlib
import Conjectures.Goldbach.DswLeastPrimeSignedBand.DoubleRow
import Conjectures.Goldbach.DswBreachCut.RoughDivisorL2

section

open OddCarrier Polynomial Finset Filter
open scoped Classical

variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

namespace DswBreach.SmallCofactor

noncomputable section

open OddGoldbach OddGoldbach.Critical OddGoldbach.Pick DswCartierPellet DswLeastPrime
open SuperPolyChar2.Part52JointBinBound
open UniqueFactorizationMonoid (squarefree_iff_nodup_normalizedFactors)

def weightedCell (y n : ℕ) (a : 𝓚) (h : Poly) (W : ℕ → Poly → ℝ) (v u' : ℕ) : ℝ :=
  ∑ E ∈ Slice.outer v h, ∑ D ∈ Slice.marks y u' h,
    ∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
      if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
      then W v X * OddGoldbach.μ Y else 0

def exactWeightedSum (d : ℝ) (V_sub : Finset ℕ) (y n : ℕ) (a : 𝓚) (h : Poly)
    (W : ℕ → Poly → ℝ) : ℝ :=
  ∑ F ∈ monics n,
    let G := dswG a h F
    if dswRough y (F * G) then
      (∑ v ∈ primeDegRange d y n, ∑ E ∈ (primes v).filter (· ∣ F), W v (F /ₘ E)) *
      (∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), OddGoldbach.μ (G /ₘ D))
    else 0

theorem weightedCell_eq_strandA {y n v u' : ℕ} {a : 𝓚} {h : Poly}
    (hv : y < v) (W : ℕ → Poly → ℝ) :
    weightedCell y n a h W v u' =
      ∑ X ∈ Slice.support y (n - v), W v X * strandA a y v u' (n - u') h X := by
  have hfixed : ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
      (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
        if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
        then W v X * OddGoldbach.μ Y else 0) =
      ∑ X ∈ Slice.support y (n - v),
        W v X * Slice.sign y (n - u') h E D (C (-a) * X) := by
    intro E hE D hD
    have hrE := Pick.prime_rough (mem_filter.mp hE).1 hv
    have hrD := Slice.marks_rough hD
    rw [Slice.support, sum_filter]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : OddGoldbach.rough y X
    · rw [ite_eq_left hx, Slice.sign, mul_sum]
      refine sum_congr rfl fun Y _ => ?_
      have heq_iff : C a * (E * X) + h = D * Y ↔ E * (C (-a) * X) + D * Y = h := by
        rw [C_neg]
        constructor <;> intro hh <;> linear_combination -hh
      simp [heq_iff, rough_mul, hrE, hrD, hx, mul_ite]
    · rw [ite_eq_right hx]
      exact sum_eq_zero fun Y _ => ite_eq_right fun hh => hx (rough_mul.mp hh.2.1).2
  unfold weightedCell
  rw [sum_congr rfl fun E hE => sum_congr rfl fun D hD => hfixed E hE D hD]
  simp_rw [strandA, Slice.strand, one_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem weighted_square_bound_A {y n v : ℕ} {a : 𝓚} {h : Poly} {C_W : ℝ}
    (_hCW : 0 ≤ C_W) (hv : y < v) (U_band : Finset ℕ) (W : ℕ → Poly → ℝ)
    (hW_sq : ∀ X, ¬ Squarefree X → W v X = 0)
    (hW_bd : ∀ X, |W v X| ≤ C_W * (2 : ℝ) ^ (factors X).card) :
    |∑ u' ∈ U_band, weightedCell y n a h W v u'| ^ 2 ≤
      (C_W ^ 2 * ∑ X ∈ Slice.support y (n - v),
        if Squarefree X then (4 : ℝ) ^ (factors X).card else 0) *
        ∑ w' ∈ U_band, ∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h| := by
  let H (X : Poly) := ∑ u' ∈ U_band, strandA a y v u' (n - u') h X
  have he : ∑ u' ∈ U_band, weightedCell y n a h W v u' =
      ∑ X ∈ Slice.support y (n - v), W v X * H X := by
    simp_rw [weightedCell_eq_strandA hv]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have hs : ∑ X ∈ Slice.support y (n - v), (W v X) ^ 2 ≤
      C_W ^ 2 * ∑ X ∈ Slice.support y (n - v),
        if Squarefree X then (4 : ℝ) ^ (factors X).card else 0 := by
    rw [mul_sum]
    refine sum_le_sum fun X _ => ?_
    by_cases hsq : Squarefree X
    · rw [ite_eq_left hsq, ← sq_abs]
      calc
        |W v X| ^ 2 ≤ (C_W * (2 : ℝ) ^ (factors X).card) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (hW_bd X) 2
        _ = C_W ^ 2 * ((2 : ℝ) ^ (factors X).card) ^ 2 := by ring
        _ = C_W ^ 2 * (4 : ℝ) ^ (factors X).card := by rw [sq ((2 : ℝ) ^ _), ← mul_pow]; norm_num
    · rw [ite_eq_right hsq, hW_sq X hsq, sq, mul_zero, mul_zero]
  have hh : ∑ X ∈ Slice.support y (n - v), (H X) ^ 2 =
      ∑ w' ∈ U_band, ∑ u' ∈ U_band, pairA a y v w' u' (n - v) n h := by
    simp_rw [H, sq, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he, sq_abs]
  have hnn : 0 ≤ C_W ^ 2 * ∑ X ∈ Slice.support y (n - v),
      if Squarefree X then (4 : ℝ) ^ (factors X).card else 0 :=
    mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => by split_ifs <;> positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hs ?_ (sum_nonneg fun _ _ => sq_nonneg _) hnn)
  rw [hh]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _

theorem two_pow_factors_le_two_pow_Q {y m n Q : ℕ} {X : Poly}
    (hmn : m ≤ n) (hQ : n / (y + 1) ≤ Q)
    (hXm : monicAt m X) (hsq : Squarefree X) (hr : OddGoldbach.rough y X) :
    (2 : ℝ) ^ (factors X).card ≤ (2 : ℝ) ^ Q := by
  have hmod : X ∈ Pattern.Degree.modelSet y m :=
    Pattern.Degree.mem_modelSet.mpr
      ⟨hXm.1, hXm.2, hr, (squarefree_iff_nodup_normalizedFactors hXm.1.ne_zero).mp hsq⟩
  let S_div := (factors X).powerset.image (fun S => S.val.prod)
  have hcard_eq : S_div.card = 2 ^ (factors X).card := by
    dsimp only [S_div]
    rw [card_image_of_injOn, card_powerset]
    intro S₁ h₁ S₂ h₂ heq
    have hf1 := Pattern.Degree.factors_choice (mem_powerset.mp h₁)
    have hf2 := Pattern.Degree.factors_choice (mem_powerset.mp h₂)
    dsimp only at heq
    rw [← hf1, ← hf2, heq]
  have hle : S_div.card ≤ 2 ^ Q := by
    refine (rough_divisors (a := y) hXm.1.ne_zero ?_).trans
      (Nat.pow_le_pow_right (by decide) (by rw [hXm.2]; exact (Nat.div_le_div_right hmn).trans hQ))
    intro D hD
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hD
    have hSs := mem_powerset.mp hS
    have hprod := Pattern.Degree.choice_product hmod hSs
    have hDm : S.val.prod.Monic := by
      simpa using monic_multiset_prod_of_monic S.val id
        (fun P hP => ((mem_factors hXm.1.ne_zero).mp (hSs (Multiset.mem_toFinset.mp (by simpa using hP)))).1)
    have hdvd : S.val.prod ∣ X := ⟨(factors X \ S).val.prod, hprod.symm⟩
    have hrD : OddGoldbach.rough y S.val.prod := (rough_mul.mp (hprod.symm ▸ hr)).1
    exact ⟨hDm, hdvd, hrD⟩
  rw [hcard_eq] at hle
  exact_mod_cast hle

set_option maxHeartbeats 1500000 in
theorem exactWeightedSum_sub_relaxed_le {d v_lo v_hi : ℝ} {V_sub : Finset ℕ}
    {y n Q : ℕ} {a : 𝓚} {h : Poly} {C_W : ℝ}
    (hCW : 0 ≤ C_W) (hV : V_sub ⊆ degRange v_lo v_hi n)
    (ha : a ≠ 0) (hh0 : h ≠ 0) (hh_top : h - C (1 - a) * X ^ n ∈ vectors n)
    (hQ : n / (y + 1) ≤ Q) (W : ℕ → Poly → ℝ)
    (hW_sq : ∀ v X, ¬ Squarefree X → W v X = 0)
    (hW_bd : ∀ v X, |W v X| ≤ C_W * (2 : ℝ) ^ (factors X).card) :
    |exactWeightedSum d V_sub y n a h W -
      ∑ v ∈ primeDegRange d y n, ∑ u' ∈ V_sub, weightedCell y n a h W v u'| ≤
      C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n *
        Pattern.Degree.tail y := by
  have hrel_fib :
      ∀ v ∈ primeDegRange d y n, ∀ u' ∈ V_sub,
        weightedCell y n a h W v u' =
        ∑ F ∈ monics n,
          let G := dswG a h F
          if OddGoldbach.rough y F ∧ OddGoldbach.rough y G then
            (∑ E ∈ (Slice.outer v h).filter (· ∣ F), W v (F /ₘ E)) *
            (∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), OddGoldbach.μ (G /ₘ D))
          else 0 := by
    intro v hv u' hu'
    have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hu'n : u' ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hV hu')).1)
    have hstep1 :
        ∀ E ∈ Slice.outer v h, ∀ D ∈ Slice.marks y u' h,
          (∑ X ∈ monics (n - v), ∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
            then W v X * OddGoldbach.μ Y else 0) =
          ∑ F ∈ monics n,
            if E ∣ F ∧ D ∣ dswG a h F ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
            then W v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 := by
      intro E hE D hD
      have hEm : monicAt v E := Slice.outer_monic hE
      have hDm : monicAt u' D := Slice.marks_monic hD
      have hinner : ∀ X ∈ monics (n - v),
          (∑ Y ∈ monics (n - u'),
            if C a * (E * X) + h = D * Y ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (D * Y)
            then W v X * OddGoldbach.μ Y else 0) =
          if D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
          then W v X * OddGoldbach.μ (dswG a h (E * X) /ₘ D) else 0 := by
        intro X hX
        have hEX : E * X ∈ monics n := by
          rw [mem_monics] at hX ⊢
          have hm := monicAt_mul hEm hX
          rwa [Nat.add_sub_of_le hvn] at hm
        have hG : dswG a h (E * X) ∈ monics n := G_mem_monics hh_top hEX
        by_cases hcond : D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
        · rw [ite_eq_left hcond]
          obtain ⟨⟨Y₀, hGY₀⟩, hrEX, hrG⟩ := hcond
          have hY₀m : Y₀ ∈ monics (n - u') := by
            rw [mem_monics] at hG ⊢
            have hmY : Y₀.Monic := hDm.1.of_mul_monic_left (hGY₀ ▸ hG.1)
            have hdeg := hG.2
            rw [hGY₀, natDegree_mul hDm.1.ne_zero hmY.ne_zero, hDm.2] at hdeg
            exact ⟨hmY, by omega⟩
          have hdivY : dswG a h (E * X) /ₘ D = Y₀ := by
            rw [hGY₀, mul_divByMonic_cancel_left Y₀ hDm.1]
          rw [sum_eq_single_of_mem Y₀ hY₀m]
          · rw [hdivY, ite_eq_left ⟨hGY₀, hrEX, hGY₀ ▸ hrG⟩]
          · intro Y _ hne
            exact ite_eq_right fun hc => hne (mul_left_cancel₀ hDm.1.ne_zero (hc.1.symm.trans hGY₀))
        · rw [ite_eq_right hcond]
          refine sum_eq_zero fun Y _ => ite_eq_right fun hc => hcond ?_
          have hGeq : dswG a h (E * X) = D * Y := hc.1
          exact ⟨⟨Y, hGeq⟩, hc.2.1, hGeq.symm ▸ hc.2.2⟩
      rw [sum_congr rfl hinner]
      let g : Poly → Poly := fun X => E * X
      have hginj : Function.Injective g := fun X₁ X₂ he => mul_left_cancel₀ hEm.1.ne_zero he
      have hgmaps : (monics (n - v)).image g = (monics n).filter (E ∣ ·) := by
        ext F
        simp only [mem_image, mem_filter, g]
        constructor
        · rintro ⟨X, hX, rfl⟩
          have hEX : E * X ∈ monics n := by
            rw [mem_monics] at hX ⊢
            have hm := monicAt_mul hEm hX
            rwa [Nat.add_sub_of_le hvn] at hm
          exact ⟨hEX, dvd_mul_right E X⟩
        · rintro ⟨hF, ⟨X, rfl⟩⟩
          have hXm : X ∈ monics (n - v) := by
            rw [mem_monics] at hF ⊢
            have hmX : X.Monic := hEm.1.of_mul_monic_left hF.1
            have hdeg := hF.2
            rw [natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
            exact ⟨hmX, by omega⟩
          exact ⟨X, hXm, rfl⟩
      have hsum_img :
          (∑ X ∈ monics (n - v),
            if D ∣ dswG a h (E * X) ∧ OddGoldbach.rough y (E * X) ∧ OddGoldbach.rough y (dswG a h (E * X))
            then W v X * OddGoldbach.μ (dswG a h (E * X) /ₘ D) else 0) =
          ∑ F ∈ (monics n).filter (E ∣ ·),
            if D ∣ dswG a h F ∧ OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
            then W v (F /ₘ E) * OddGoldbach.μ (dswG a h F /ₘ D) else 0 := by
        rw [← hgmaps, sum_image (fun X₁ _ X₂ _ he => hginj he)]
        refine sum_congr rfl fun X _ => ?_
        simp only [g, mul_divByMonic_cancel_left X hEm.1]
      rw [hsum_img, sum_filter]
      refine sum_congr rfl fun F _ => ?_
      by_cases hEF : E ∣ F <;> simp [hEF]
    unfold weightedCell
    rw [sum_congr rfl fun E hE => sum_congr rfl fun D hD => hstep1 E hE D hD]
    simp_rw [sum_comm (s := Slice.marks y u' h) (t := monics n)]
    rw [sum_comm (s := Slice.outer v h) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      simp_rw [mul_sum, sum_filter]
      refine sum_congr rfl fun E _ => ?_
      by_cases hEF : E ∣ F
      · rw [ite_eq_left hEF]
        refine sum_congr rfl fun D _ => ?_
        by_cases hDG : D ∣ dswG a h F <;> simp [hr, hEF, hDG]
      · rw [ite_eq_right hEF]
        exact sum_eq_zero fun D _ => ite_eq_right fun hc => hEF hc.1
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun E _ => sum_eq_zero fun D _ => ite_eq_right fun hc => hr hc.2.2
  have hrel_tot :
      (∑ v ∈ primeDegRange d y n, ∑ u' ∈ V_sub, weightedCell y n a h W v u') =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if OddGoldbach.rough y F ∧ OddGoldbach.rough y G then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F), W v (F /ₘ E)) *
          (∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), OddGoldbach.μ (G /ₘ D))
        else 0 := by
    rw [sum_congr rfl fun v hv => sum_congr rfl fun u' hu' => hrel_fib v hv u' hu']
    simp_rw [sum_comm (s := V_sub) (t := monics n)]
    rw [sum_comm (s := primeDegRange d y n) (t := monics n)]
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · rw [ite_eq_left hr, sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u' _ => ?_
      rw [ite_eq_left hr]
    · rw [ite_eq_right hr]
      exact sum_eq_zero fun v _ => sum_eq_zero fun u' _ => ite_eq_right hr
  have hex_rewrite :
      exactWeightedSum d V_sub y n a h W =
      ∑ F ∈ monics n,
        let G := dswG a h F
        if dswRough y (F * G) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F), W v (F /ₘ E)) *
          (∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ G), OddGoldbach.μ (G /ₘ D))
        else 0 := by
    unfold exactWeightedSum
    refine sum_congr rfl fun F _ => ?_
    by_cases hr : dswRough y (F * dswG a h F)
    · rw [ite_eq_left hr, ite_eq_left hr]
      obtain ⟨hsqFG, _⟩ := (dswRough_iff y (F * dswG a h F)).mp hr
      obtain ⟨hcopFh, _, _, _, _⟩ := coprime_of_squarefree_mul_affine ha hsqFG
      have hfiltE : ∀ v, (Slice.outer v h).filter (· ∣ F) = (primes v).filter (· ∣ F) := by
        intro v
        ext E
        simp only [Slice.outer, mem_filter]
        exact ⟨fun ⟨⟨hE, _⟩, hd⟩ => ⟨hE, hd⟩,
          fun ⟨hE, hd⟩ => ⟨⟨hE, hcopFh.of_isCoprime_of_dvd_left hd⟩, hd⟩⟩
      simp_rw [hfiltE]
    · rw [ite_eq_right hr, ite_eq_right hr]
  rw [hex_rewrite, hrel_tot, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  set B := (monics n).filter fun F =>
    OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) ∧ ¬ Squarefree (F * dswG a h F)
  have hpt : ∀ F ∈ monics n,
      |(if dswRough y (F * dswG a h F) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F), W v (F /ₘ E)) *
          (∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
            OddGoldbach.μ (dswG a h F /ₘ D))
        else 0) -
       (if OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F) then
          (∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F), W v (F /ₘ E)) *
          (∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
            OddGoldbach.μ (dswG a h F /ₘ D))
        else 0)| ≤
      if F ∈ B then C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 else 0 := by
    intro F hF
    rw [dswRough_iff, rough_mul]
    by_cases hr : OddGoldbach.rough y F ∧ OddGoldbach.rough y (dswG a h F)
    · by_cases hsq : Squarefree (F * dswG a h F)
      · rw [ite_eq_left ⟨hsq, hr⟩, ite_eq_left hr, sub_self, abs_zero]
        split_ifs <;> positivity
      · have hFB : F ∈ B := mem_filter.mpr ⟨hF, hr.1, hr.2, hsq⟩
        rw [ite_eq_right (fun hc => hsq hc.1), ite_eq_left hr, ite_eq_left hFB,
          zero_sub, abs_neg, abs_mul]
        have hFmon := mem_monics.mp hF
        have hGmon := mem_monics.mp (G_mem_monics hh_top hF)
        have hW_pt : ∀ v ∈ primeDegRange d y n, ∀ E ∈ (Slice.outer v h).filter (· ∣ F),
            |W v (F /ₘ E)| ≤ C_W * (2 : ℝ) ^ Q := by
          intro v hv E hE
          by_cases hsqX : Squarefree (F /ₘ E)
          · have hvn : v ≤ n := le_of_lt (mem_Ioo.mp (mem_filter.mp hv).1).2
            obtain ⟨hEo, ⟨X, hFX⟩⟩ := mem_filter.mp hE
            have hEm : monicAt v E := Slice.outer_monic hEo
            have hdiv : F /ₘ E = X := by rw [hFX, mul_divByMonic_cancel_left X hEm.1]
            have hXm : monicAt (n - v) (F /ₘ E) := by
              rw [hdiv]
              have hmX : X.Monic := hEm.1.of_mul_monic_left (hFX ▸ hFmon.1)
              have hdeg := hFmon.2
              rw [hFX, natDegree_mul hEm.1.ne_zero hmX.ne_zero, hEm.2] at hdeg
              exact ⟨hmX, by omega⟩
            have hrX : OddGoldbach.rough y (F /ₘ E) := by
              rw [hdiv]; exact (rough_mul.mp (hFX ▸ hr.1)).2
            exact (hW_bd v (F /ₘ E)).trans
              (mul_le_mul_of_nonneg_left
                (two_pow_factors_le_two_pow_Q (Nat.sub_le n v) hQ hXm hsqX hrX) hCW)
          · rw [hW_sq v (F /ₘ E) hsqX, abs_zero]
            positivity
        have hE_bound :
            |∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F),
              W v (F /ₘ E)| ≤ C_W * (n : ℝ) * (2 : ℝ) ^ Q := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun v hv => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun E hE => hW_pt v hv E hE)).trans ?_
          simp only [sum_const, nsmul_eq_mul, ← sum_mul]
          have hdisj : (primeDegRange d y n : Set ℕ).PairwiseDisjoint
              fun v => (Slice.outer v h).filter (· ∣ F) := by
            intro v₁ _ v₂ _ hne
            change Disjoint ((Slice.outer v₁ h).filter (· ∣ F)) ((Slice.outer v₂ h).filter (· ∣ F))
            rw [Finset.disjoint_left]
            intro E hE₁ hE₂
            have hd1 := (Slice.outer_monic (mem_filter.mp hE₁).1).2
            have hd2 := (Slice.outer_monic (mem_filter.mp hE₂).1).2
            exact hne (hd1.symm.trans hd2)
          have hsubF : (primeDegRange d y n).biUnion (fun v => (Slice.outer v h).filter (· ∣ F)) ⊆
              factors F := by
            intro E hE
            obtain ⟨v, _, hEv⟩ := mem_biUnion.mp hE
            obtain ⟨hEo, hEd⟩ := mem_filter.mp hEv
            obtain ⟨hEm, hEi, _⟩ := mem_primes.mp (mem_filter.mp hEo).1
            exact (mem_factors hFmon.1.ne_zero).mpr ⟨hEm, hEi, hEd⟩
          have hnat : (∑ v ∈ primeDegRange d y n, ((Slice.outer v h).filter (· ∣ F)).card) ≤ n := by
            rw [← card_biUnion hdisj]
            exact (card_le_card hsubF).trans ((factors_card hFmon.1.ne_zero).trans hFmon.2.le)
          have hcast : ((∑ v ∈ primeDegRange d y n, ((Slice.outer v h).filter (· ∣ F)).card : ℕ) : ℝ) ≤
              (n : ℝ) := by exact_mod_cast hnat
          push_cast at hcast
          calc
            (∑ v ∈ primeDegRange d y n, (((Slice.outer v h).filter (· ∣ F)).card : ℝ)) *
                (C_W * (2 : ℝ) ^ Q)
                ≤ (n : ℝ) * (C_W * (2 : ℝ) ^ Q) :=
              mul_le_mul_of_nonneg_right hcast (by positivity)
            _ = C_W * (n : ℝ) * (2 : ℝ) ^ Q := by ring
        have hD_bound :
            |∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
              OddGoldbach.μ (dswG a h F /ₘ D)| ≤ (2 : ℝ) ^ Q := by
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine (sum_le_sum fun u' _ => (abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun D _ => mu_le (dswG a h F /ₘ D))).trans ?_
          simp only [sum_const, nsmul_eq_mul, mul_one]
          have hdisj : (V_sub : Set ℕ).PairwiseDisjoint
              fun u' => (Slice.marks y u' h).filter (· ∣ dswG a h F) := by
            intro u₁ _ u₂ _ hne
            change Disjoint ((Slice.marks y u₁ h).filter (· ∣ dswG a h F))
              ((Slice.marks y u₂ h).filter (· ∣ dswG a h F))
            rw [Finset.disjoint_left]
            intro D hD₁ hD₂
            have hd1 := (Slice.marks_monic (mem_filter.mp hD₁).1).2
            have hd2 := (Slice.marks_monic (mem_filter.mp hD₂).1).2
            exact hne (hd1.symm.trans hd2)
          set U_div := V_sub.biUnion fun u' => (Slice.marks y u' h).filter (· ∣ dswG a h F)
          have hU_card : U_div.card ≤ 2 ^ Q := by
            refine (rough_divisors (a := y) hGmon.1.ne_zero ?_).trans
              (Nat.pow_le_pow_right (by decide) (by rw [hGmon.2]; exact hQ))
            intro D hD
            obtain ⟨u', _, hDu'⟩ := mem_biUnion.mp hD
            obtain ⟨hDm, hDd⟩ := mem_filter.mp hDu'
            exact ⟨(Slice.marks_monic hDm).1, hDd, Slice.marks_rough hDm⟩
          have hnat : (∑ u' ∈ V_sub, ((Slice.marks y u' h).filter (· ∣ dswG a h F)).card) ≤ 2 ^ Q := by
            rw [← card_biUnion hdisj]
            exact hU_card
          exact_mod_cast hnat
        calc
          |∑ v ∈ primeDegRange d y n, ∑ E ∈ (Slice.outer v h).filter (· ∣ F), W v (F /ₘ E)| *
              |∑ u' ∈ V_sub, ∑ D ∈ (Slice.marks y u' h).filter (· ∣ dswG a h F),
                OddGoldbach.μ (dswG a h F /ₘ D)|
              ≤ (C_W * (n : ℝ) * (2 : ℝ) ^ Q) * (2 : ℝ) ^ Q :=
            mul_le_mul hE_bound hD_bound (abs_nonneg _) (by positivity)
          _ = C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 := by ring
    · rw [ite_eq_right (fun hc => hr hc.2), ite_eq_right hr, sub_self, abs_zero]
      split_ifs <;> positivity
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_filter]
  have hfeq : (monics n).filter (· ∈ B) = B := by
    ext F
    simp only [mem_filter, B]
    tauto
  rw [hfeq, sum_const, nsmul_eq_mul, mul_comm (B.card : ℝ)]
  have hbad := bad_pairs_count (y := y) ha hh0 hh_top
  calc
    C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (B.card : ℝ)
        ≤ C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 *
            ((3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y) :=
          mul_le_mul_of_nonneg_left hbad (by positivity)
    _ = C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n *
          Pattern.Degree.tail y := by ring

set_option maxHeartbeats 2500000 in
theorem weighted_relaxed_bound (d v_lo v_hi C_W ε : ℝ)
    (hd0 : 0 < d) (hdv : d < v_lo) (_hv0 : 0 ≤ v_lo) (hvhi : v_lo < v_hi) (_hhi : v_hi < 1 / 2)
    (hd2 : d + 2 * v_hi < 1) (hCW : 0 ≤ C_W) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ V_sub : Finset ℕ, V_sub ⊆ degRange v_lo v_hi n →
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ W : ℕ → Poly → ℝ,
      (∀ v X, ¬ Squarefree X → W v X = 0) →
      (∀ v X, |W v X| ≤ C_W * (2 : ℝ) ^ (factors X).card) →
      |∑ v ∈ primeDegRange d y n, ∑ u' ∈ V_sub, weightedCell y n a h W v u'| ≤
        ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  let gap : ℝ := 1 - d - 2 * v_hi
  have hgap : 0 < gap := by unfold gap; linarith
  let A₀ : ℕ := max 1 ⌈2 / gap⌉₊
  have hA₀ : 0 < A₀ := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hA₀_gap : 2 ≤ gap * (A₀ : ℝ) := by
    have h1 : 2 / gap ≤ (A₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    rwa [div_le_iff₀ hgap, mul_comm (A₀ : ℝ) gap] at h1
  let pieces : ℕ := 100 * 𝓹 * A₀
  have hpieces : 0 < pieces := by
    have := char_pos
    unfold pieces
    positivity
  let A_duo : ℕ := 400 * 𝓹 * A₀
  have hA_duo : 0 < A_duo := by
    have := char_pos
    unfold A_duo
    positivity
  obtain ⟨k_duo, hk_duo, hduo_main⟩ := flex_duo_uniform A_duo 14 12 hA_duo
  let C_tri : ℝ := 1001 * Real.exp 9 / euler 1
  have hC_tri : 0 < C_tri := by
    have he1 := euler_pos 1
    unfold C_tri
    positivity
  let C_amp : ℝ := 8 * (C_W + 1) * Real.sqrt (16387 * C_tri)
  let C_root : ℝ := 4 * (pieces : ℝ) * C_amp
  have hC_root_nn : 0 ≤ C_root := by unfold C_root C_amp; positivity
  let k : ℝ := min (min k_duo (gap / (4 * (8 + (𝓹 : ℝ)))))
    (min (min (1 / 4) (1 - d)) (ε / (C_root + 1)))
  have hp_pos : (0 : ℝ) < (𝓹 : ℝ) := by exact_mod_cast char_pos
  have hd1 : 0 < 1 - d := by linarith
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  have hκ_duo : κ < k_duo := hκk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hκ_gap : κ < gap / (4 * (8 + (𝓹 : ℝ))) :=
    hκk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hκ_4 : κ < 1 / 4 :=
    hκk.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hκ_d : κ < 1 - d :=
    hκk.trans_le (((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hκ_ε : κ < ε / (C_root + 1) :=
    hκk.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨N_duo, hN_duo⟩ := hduo_main κ hκ0 hκ_duo
  set Q : ℕ := ⌊1 / κ⌋₊
  let c₀ : ℝ := C_tri * (euler 1) ^ 4 / 16
  have hc₀ : 0 < c₀ := by
    have he1 := euler_pos 1
    unfold c₀
    positivity
  obtain ⟨C_pow5, hC_pow5⟩ := exists_nat_gt (1 / (c₀ * κ ^ 14))
  obtain ⟨C_near, hC_near⟩ := exists_nat_gt (2 * triFactor 0 / κ ^ 14)
  obtain ⟨C_exp_nat, hC_exp_nat⟩ := exists_nat_gt (9 * ((2 : ℝ) ^ Q) ^ 2 / (c₀ * κ ^ 14))
  let M_Q : ℕ := 2 * (Q + 1)
  obtain ⟨Y_exp, hY_exp⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_exp_nat + 1) 8)
  let N_exp_y : ℕ := ⌈((Y_exp : ℝ) + 1) / κ⌉₊ + 1
  let N_gap : ℕ := ⌈16 / gap⌉₊ + 1
  let N_y : ℕ := max (⌈2 / κ⌉₊ + 1) (max N_exp_y N_gap)
  let N_all : ℕ := max (max N_duo (max (C_pow5 + 1) (C_near ^ 2 + 1))) (max N_y 100)
  refine ⟨N_all, fun n hn => ?_⟩
  have hn_duo : N_duo ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn_pow5 : C_pow5 + 1 ≤ n :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_near : C_near ^ 2 + 1 ≤ n :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn100 : 100 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y V_sub hV_sub a ha h hh0 hh_top W hW_sq hW_bd
  have hh_deg : h.natDegree ≤ n := h_natDegree_le hh_top
  have hy_half : (κ / 2) * (n : ℝ) ≤ (y : ℝ) := by
    apply half_kappa_n_le_y hκ0
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    exact hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_pos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hy_ge_Y : Y_exp ≤ y := by
    have hc : ((Y_exp : ℝ) + 1) / κ ≤ (⌈((Y_exp : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : N_exp_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn_y
    have h1 : ((Y_exp : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_exp : ℝ) + 1) / κ⌉₊ ≤ n by dsimp only [N_exp_y] at hle; omega))
    have h2 : (Y_exp : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by unfold M_Q; push_cast; nlinarith
    exact_mod_cast h4
  have hav_low : c₀ * κ ^ 14 / (n : ℝ) ^ 7 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14 := by
    have hav := avoid_lower_n hy1 hyn h
    have hsq : ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 ≤ (OddGoldbach.avoid y h) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hav 2
    have hy3 : (y : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ hy_pos.le (by exact_mod_cast hyn) 3
    calc
      c₀ * κ ^ 14 / (n : ℝ) ^ 7
          = C_tri * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 * κ ^ 14 := by
            unfold c₀; field_simp; ring
      _ ≤ C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14 := by
            have h1 : C_tri * ((euler 1) ^ 2 / (4 * (n : ℝ) ^ 2)) ^ 2 / (n : ℝ) ^ 3 ≤
                C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 := by
              refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hC_tri.le)
                (by positivity)).trans ?_
              exact div_le_div_of_nonneg_left (mul_nonneg hC_tri.le (sq_nonneg _)) (by positivity) hy3
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have htau_absorb : 1 / (n : ℝ) ^ 12 ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14 := by
    refine le_trans ?_ hav_low
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1 / (c₀ * κ ^ 14) ≤ (n : ℝ) :=
      hC_pow5.le.trans (by exact_mod_cast (show C_pow5 ≤ n by omega))
    have h2 : (1 : ℝ) ≤ c₀ * κ ^ 14 * (n : ℝ) := by
      rwa [div_le_iff₀ (by positivity), mul_comm (n : ℝ)] at h1
    have h3 : (n : ℝ) ^ 7 ≤ (n : ℝ) ^ 11 :=
      pow_le_pow_right₀ (by exact_mod_cast hn1) (by decide)
    have h4 : (n : ℝ) ^ 12 = (n : ℝ) ^ 11 * (n : ℝ) := by ring
    rw [h4]
    nlinarith [pow_nonneg hn_pos.le 7, pow_nonneg hn_pos.le 11]
  have hrej_absorb : (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (𝓺 : ℝ) ^ y ≤
      C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14 := by
    refine le_trans ?_ hav_low
    have hexp_n : ((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_exp y hy_ge_Y n hn_le_MQ
    have h1 : 1 + 8 * (n : ℝ) ≤ 9 * (n : ℝ) := by
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have h2 : 9 * ((2 : ℝ) ^ Q) ^ 2 ≤ ((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ 14) := by
      have hc := (div_lt_iff₀ (by positivity : 0 < c₀ * κ ^ 14)).mp hC_exp_nat
      push_cast
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7
          ≤ (9 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 * (n : ℝ) ^ 7 := by gcongr
      _ = (9 * ((2 : ℝ) ^ Q) ^ 2) * (n : ℝ) ^ 8 := by ring
      _ ≤ (((C_exp_nat + 1 : ℕ) : ℝ) * (c₀ * κ ^ 14)) * (n : ℝ) ^ 8 := by gcongr
      _ = c₀ * κ ^ 14 * (((C_exp_nat + 1 : ℕ) : ℝ) * (n : ℝ) ^ 8) := by ring
      _ ≤ c₀ * κ ^ 14 * (𝓺 : ℝ) ^ y := by gcongr
  have hnear_absorb : 2 * (Nat.sqrt n : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 14 := by
    have h1 : 2 * triFactor 0 / κ ^ 14 ≤ (Nat.sqrt n : ℝ) := by
      have hsq : C_near ≤ Nat.sqrt n := Nat.le_sqrt'.mpr (by omega)
      exact hC_near.le.trans (by exact_mod_cast hsq)
    have h2 : 2 * triFactor 0 ≤ (Nat.sqrt n : ℝ) * κ ^ 14 := by
      rw [div_le_iff₀ (by positivity)] at h1
      linarith
    have h3 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le n
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.sqrt n), pow_nonneg hκ0.le 14]
  let part_A (u' : ℕ) : ℕ := u' / (n / pieces + 1)
  have hpart_range : ∀ u' ≤ n, part_A u' ∈ range pieces := fun u' hu' =>
    mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
      (hu'.trans_lt (Nat.lt_mul_div_succ _ hpieces)))
  have hpart_diam : ∀ u' w', part_A u' = part_A w' → w' ≤ u' + n / pieces := by
    intro u' w' hp
    let k_step := n / pieces + 1
    have h₀ := Nat.mod_add_div u' k_step
    have h₁ := Nat.mod_add_div w' k_step
    have h₂ : w' % k_step < n / pieces + 1 := Nat.mod_lt w' (Nat.succ_pos (n / pieces))
    have heq : u' / k_step = w' / k_step := hp
    rw [heq] at h₀
    omega
  have hband_bound : ∀ v ∈ primeDegRange d y n, ∀ i ∈ range pieces,
      let U_band := V_sub.filter fun u' => part_A u' = i
      |∑ u' ∈ U_band, weightedCell y n a h W v u'| ≤
        C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h := by
    intro v hv i _
    set U_band := V_sub.filter fun u' => part_A u' = i
    have hvy : y < v := (mem_Ioo.mp (mem_filter.mp hv).1).1
    have hvd : (v : ℝ) < d * (n : ℝ) := (mem_filter.mp hv).2
    have hvn : v < n := (mem_Ioo.mp (mem_filter.mp hv).1).2
    have hy_le_nv : y ≤ n - v := by
      have h1 : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
      have h2 : (y : ℝ) + (v : ℝ) ≤ (n : ℝ) := by nlinarith
      have h3 : y + v ≤ n := by exact_mod_cast h2
      omega
    have hvu_all : ∀ u' ∈ U_band, v < u' := by
      intro u' hu'
      have hu_deg := mem_filter.mp (hV_sub (mem_filter.mp hu').1)
      have hlo : v_lo * (n : ℝ) ≤ (u' : ℝ) := hu_deg.2.1
      have hlt : (v : ℝ) < (u' : ℝ) := by nlinarith
      exact_mod_cast hlt
    have hU_card : (U_band.card : ℝ) ≤ (n : ℝ) := by
      have hsub : U_band ⊆ Icc 1 n := by
        intro u' hu'
        have hu_deg := mem_filter.mp (hV_sub (mem_filter.mp hu').1)
        have hu'lt : u' < n + 1 := mem_range.mp hu_deg.1
        have hvu' : v < u' := hvu_all u' hu'
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      exact_mod_cast (card_le_card hsub).trans_eq (by rw [Nat.card_Icc]; omega)
    have hpair_ordered : ∀ w' ∈ U_band, ∀ u' ∈ U_band, u' ≤ w' →
        |pairA a y v w' u' (n - v) n h| ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            ((16386 * κ ^ 14) + if w' < u' + Nat.sqrt n then triFactor 0 else 0) := by
      intro w' hw' u' hu' huw
      have hvu' : v < u' := hvu_all u' hu'
      have hvw' : v < w' := hvu_all w' hw'
      have hw'U : (w' : ℝ) ≤ v_hi * (n : ℝ) := (mem_filter.mp (hV_sub (mem_filter.mp hw').1)).2.2
      have hu'U : (u' : ℝ) ≤ v_hi * (n : ℝ) := (mem_filter.mp (hV_sub (mem_filter.mp hu').1)).2.2
      have hdiam : w' ≤ u' + n / pieces :=
        hpart_diam u' w' ((mem_filter.mp hu').2.trans (mem_filter.mp hw').2.symm)
      have hsum_lt : v + u' + w' < n := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (n : ℝ) := by
          have : (v : ℝ) + (u' : ℝ) + (w' : ℝ) < (d + 2 * v_hi) * (n : ℝ) := by linarith
          nlinarith
        exact_mod_cast h1
      set m : ℕ := n - v - u' - w'
      have hm_eq : v + u' + w' + m = n := by omega
      have hm_gap_real : gap * (n : ℝ) ≤ (m : ℝ) := by
        have h1 : (v : ℝ) + (u' : ℝ) + (w' : ℝ) + (m : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
        unfold gap
        linarith
      have hm_room : n / A₀ ≤ m := by
        have hdiv : (A₀ : ℝ) * ((n / A₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast Nat.mul_div_le n A₀
        have h1 : ((n / A₀ : ℕ) : ℝ) ≤ (m : ℝ) := by
          have hA0_pos : (0 : ℝ) < (A₀ : ℝ) := by exact_mod_cast hA₀
          nlinarith [hA₀_gap, hm_gap_real, hdiv]
        exact_mod_cast h1
      have hm_duo : (𝓹 - 1) * (w' - u') + 30 * (𝓹 * (n / A_duo)) ≤ m := by
        have hgen : ∀ c : ℕ, c * (𝓹 * (n / (c * 𝓹 * A₀))) ≤ n / A₀ := by
          intro c
          rw [← mul_assoc, Nat.mul_comm (c * 𝓹) A₀, ← Nat.div_div_eq_div_mul]
          exact Nat.mul_div_le _ _
        have h1 := hgen 100
        have h2 := hgen 400
        have hdiam' : w' - u' ≤ n / (100 * 𝓹 * A₀) := by
          dsimp only [pieces] at hdiam
          omega
        have h3 : (𝓹 - 1) * (w' - u') ≤ 𝓹 * (n / (100 * 𝓹 * A₀)) :=
          Nat.mul_le_mul (Nat.sub_le 𝓹 1) hdiam'
        have h4 : 30 * (𝓹 * (n / A_duo)) = 30 * (𝓹 * (n / (400 * 𝓹 * A₀))) := rfl
        omega
      have g_size : Slice.Size v w' u' (n - v) (n - w') (n - u') m :=
        ⟨by omega, by omega, by omega, Or.inl (by omega)⟩
      have hrej := reject_total_A (h₁ := n - w') (h₂ := n - u') (w' := w') (u' := u')
        ha hh0 hh_deg hvy (by omega : v + (n - v) ≤ n) hy_le_nv hQ_div
      have hrej_norm :
          (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14) := by
        have hpow : (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * (𝓺 : ℝ) ^ y = (𝓺 : ℝ) ^ (n + v) := by
          rw [← pow_add, show 2 * v + (n - v) - y + y = n + v by omega]
        have heq : (1 + 8 * (n : ℝ)) * (𝓺 : ℝ) ^ (2 * v + (n - v) - y) * ((2 : ℝ) ^ Q) ^ 2 =
            (𝓺 : ℝ) ^ (n + v) * ((1 + 8 * (n : ℝ)) * ((2 : ℝ) ^ Q) ^ 2 / (𝓺 : ℝ) ^ y) := by
          rw [← hpow]
          field_simp
        rw [heq]
        exact mul_le_mul_of_nonneg_left hrej_absorb (by positivity)
      have hbase_le : |pairA a y v w' u' (n - v) n h| ≤
          (∑ q ∈ (Slice.rows y v w' u' h).filter (usableA a y v w' u' (n - v) (n - w') (n - u') h),
            lineA a y (n - w') (n - u') (n - v) h q) +
          (∑ q ∈ (Slice.rows y v w' u' h).filter (fun q => ¬ usableA a y v w' u' (n - v) (n - w') (n - u') h q),
            lineA a y (n - w') (n - u') (n - v) h q) := by
        refine (pairA_bound a y v w' u' (n - v) n h).trans ?_
        rw [← sum_filter_add_sum_filter_not (Slice.rows y v w' u' h)
          (usableA a y v w' u' (n - v) (n - w') (n - u') h)]
      have hm_pow : m + 2 * v + u' + w' = n + v := by omega
      by_cases hfar : u' + Nat.sqrt n ≤ w'
      · have hnotnear : ¬ w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_right hnotnear, add_zero]
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y ((2 : ℝ) ^ 14 * κ ^ 14) (1 / (n : ℝ) ^ 12) :=
          hN_duo n hn_duo v u' w' m (n - w') (n - u')
            (by omega) hfar hm_eq hm_duo (by omega) (by omega) (by omega) (by omega)
        have hret := retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (by positivity)
        rw [hm_pow] at hret
        have htot :
            |pairA a y v w' u' (n - v) n h| ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * ((2 : ℝ) ^ 14 * κ ^ 14) +
              1 / (n : ℝ) ^ 12) +
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have h1 : (2 : ℝ) ^ 14 = 16384 := by norm_num
        have hqnn : (0 : ℝ) ≤ (𝓺 : ℝ) ^ (n + v) := by positivity
        nlinarith [htau_absorb, h1]
      · have hnear : w' < u' + Nat.sqrt n := by omega
        rw [ite_eq_left hnear]
        have hm_near : 3 + 8 * y + 𝓹 * y ≤ m := by
          have hy_le : (y : ℝ) ≤ κ * (n : ℝ) := Nat.floor_le (by positivity)
          have h1 : (16 : ℝ) / gap ≤ (n : ℝ) := by
            have hc : 16 / gap ≤ (⌈16 / gap⌉₊ : ℝ) := Nat.le_ceil _
            have hle : N_gap ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_y
            exact hc.trans (by exact_mod_cast (show ⌈16 / gap⌉₊ ≤ n by dsimp only [N_gap] at hle; omega))
          have h3 : (3 : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have h1' : (16 : ℝ) ≤ gap * (n : ℝ) := by rwa [div_le_iff₀ hgap, mul_comm] at h1
            linarith
          have h4 : (8 + (𝓹 : ℝ)) * (y : ℝ) ≤ (gap / 4) * (n : ℝ) := by
            have hk' : (8 + (𝓹 : ℝ)) * κ ≤ gap / 4 := by
              have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (8 + (𝓹 : ℝ)))).mp hκ_gap
              linarith
            nlinarith
          have h5 : (3 : ℝ) + 8 * (y : ℝ) + (𝓹 : ℝ) * (y : ℝ) ≤ (m : ℝ) := by nlinarith [hm_gap_real]
          exact_mod_cast h5
        have hest : DuoEstimate v u' w' m (n - w') (n - u') y y (triFactor 0) 0 :=
          Slice.near_estimate (v := v) (u := u') (w := w') (h₁ := n - w') (h₂ := n - u') hy1 hm_near
        have hret := retained_total_A (h := h) ha g_size hy1 hvy (by omega) (by omega) hest (triFactor_pos 0).le
        rw [hm_pow, add_zero] at hret
        have htot :
            |pairA a y v w' u' (n - v) n h| ≤
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * triFactor 0) +
            (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3 * κ ^ 14) := by
          linarith [hbase_le, hret, hrej, hrej_norm]
        refine htot.trans ?_
        have hnn : (0 : ℝ) ≤ (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) := by positivity
        nlinarith [pow_nonneg hκ0.le 14]
    have hpair_both : ∀ w' ∈ U_band, ∀ u' ∈ U_band,
        |pairA a y v w' u' (n - v) n h| ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            ((16386 * κ ^ 14) + if Slice.Near n w' u' then triFactor 0 else 0) := by
      intro w' hw' u' hu'
      rcases le_total u' w' with hle | hle
      · refine (hpair_ordered w' hw' u' hu' hle).trans ?_
        have hiff : w' < u' + Nat.sqrt n ↔ Slice.Near n w' u' := by unfold Slice.Near; omega
        simp only [hiff, le_refl]
      · rw [pairA_swap]
        refine (hpair_ordered u' hu' w' hw' hle).trans ?_
        have hiff : u' < w' + Nat.sqrt n ↔ Slice.Near n w' u' := by unfold Slice.Near; omega
        simp only [hiff, le_refl]
    have hrow_sum : ∀ w' ∈ U_band,
        (∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h|) ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (16387 * (n : ℝ) * κ ^ 14) := by
      intro w' hw'
      refine (sum_le_sum fun u' hu' => hpair_both w' hw' u' hu').trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul]
      have hnear_c : ((U_band.filter (Slice.Near n w')).card : ℝ) ≤ 2 * (Nat.sqrt n : ℝ) := by
        have hsub : U_band.filter (Slice.Near n w') ⊆ Ico (w' - Nat.sqrt n) (w' + Nat.sqrt n) := by
          intro u' hu'
          have hnr := (mem_filter.mp hu').2
          unfold Slice.Near at hnr
          exact mem_Ico.mpr ⟨by omega, by omega⟩
        have hnat : (U_band.filter (Slice.Near n w')).card ≤ 2 * Nat.sqrt n := by
          refine (card_le_card hsub).trans ?_
          rw [Nat.card_Ico]; omega
        exact_mod_cast hnat
      have h1 : (U_band.card : ℝ) * (16386 * κ ^ 14) ≤ (n : ℝ) * (16386 * κ ^ 14) :=
        mul_le_mul_of_nonneg_right hU_card (by positivity)
      have h2 : ((U_band.filter (Slice.Near n w')).card : ℝ) * triFactor 0 ≤ (n : ℝ) * κ ^ 14 :=
        (mul_le_mul_of_nonneg_right hnear_c (triFactor_pos 0).le).trans hnear_absorb
      linarith
    have hdouble_sum :
        (∑ w' ∈ U_band, ∑ u' ∈ U_band, |pairA a y v w' u' (n - v) n h|) ≤
          (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
            (16387 * (n : ℝ) ^ 2 * κ ^ 14) := by
      refine (sum_le_sum hrow_sum).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hnn : 0 ≤ (𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
          (16387 * (n : ℝ) * κ ^ 14) := by positivity
      exact (mul_le_mul_of_nonneg_right hU_card hnn).trans_eq (by ring)
    have hl2 :
        C_W ^ 2 * (∑ X ∈ Slice.support y (n - v),
          if Squarefree X then (4 : ℝ) ^ (factors X).card else 0) ≤
          (C_W + 1) ^ 2 * (64 / κ ^ 4) * ((𝓺 : ℝ) ^ (n - v) / (y : ℝ)) := by
      have h1 := RoughL2.support_sqfree_four_pow_le hκ0 (by linarith) (by omega : 0 < y)
        (by omega : 0 < n - v) (Nat.sub_le n v) hy_half
      have hCW1 : C_W ^ 2 ≤ (C_W + 1) ^ 2 := pow_le_pow_left₀ hCW (by linarith) 2
      calc
        C_W ^ 2 * (∑ X ∈ Slice.support y (n - v), if Squarefree X then (4 : ℝ) ^ (factors X).card else 0)
            ≤ (C_W + 1) ^ 2 * ((64 / κ ^ 4) * ((𝓺 : ℝ) ^ (n - v) / (y : ℝ))) :=
              mul_le_mul hCW1 h1 (sum_nonneg fun _ _ => by split_ifs <;> positivity) (by positivity)
        _ = (C_W + 1) ^ 2 * (64 / κ ^ 4) * ((𝓺 : ℝ) ^ (n - v) / (y : ℝ)) := by ring
    have hsq_le :
        |∑ u' ∈ U_band, weightedCell y n a h W v u'| ^ 2 ≤
          (C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by
      refine (weighted_square_bound_A hCW hvy U_band W (hW_sq v) (hW_bd v)).trans ?_
      have hpow : (𝓺 : ℝ) ^ (n - v) * (𝓺 : ℝ) ^ (n + v) = ((𝓺 : ℝ) ^ n) ^ 2 := by
        rw [← pow_add, sq, ← pow_add, show n - v + (n + v) = n + n by omega]
      refine (mul_le_mul hl2 hdouble_sum
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans ?_
      have hsqrt_sq : (Real.sqrt (16387 * C_tri)) ^ 2 = 16387 * C_tri :=
        Real.sq_sqrt (by positivity)
      have hκ_cancel : (64 / κ ^ 4) * κ ^ 14 = 64 * κ ^ 10 := by
        have hne : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ0.ne'
        field_simp
      apply le_of_eq
      calc
        (C_W + 1) ^ 2 * (64 / κ ^ 4) * ((𝓺 : ℝ) ^ (n - v) / (y : ℝ)) *
            ((𝓺 : ℝ) ^ (n + v) * (C_tri * (OddGoldbach.avoid y h) ^ 2 / (y : ℝ) ^ 3) *
              (16387 * (n : ℝ) ^ 2 * κ ^ 14))
            = (C_W + 1) ^ 2 * ((64 / κ ^ 4) * κ ^ 14) * (16387 * C_tri) *
                ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) * ((𝓺 : ℝ) ^ (n - v) * (𝓺 : ℝ) ^ (n + v)) *
                (OddGoldbach.avoid y h) ^ 2 := by ring
        _ = (C_W + 1) ^ 2 * (64 * κ ^ 10) * (Real.sqrt (16387 * C_tri)) ^ 2 *
                ((n : ℝ) ^ 2 / (y : ℝ) ^ 4) * ((𝓺 : ℝ) ^ n) ^ 2 *
                (OddGoldbach.avoid y h) ^ 2 := by rw [hκ_cancel, hsqrt_sq, hpow]
        _ = (C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) * (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) ^ 2 := by
              unfold C_amp; ring
    exact le_of_sq_le_sq hsq_le (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by unfold C_amp; positivity) (by positivity)) (by positivity)) (by positivity))
      (avoid_positive y h).le)
  have hV_sum : ∀ v ∈ primeDegRange d y n,
      |∑ u' ∈ V_sub, weightedCell y n a h W v u'| ≤
        (pieces : ℝ) * (C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
    intro v hv
    have hmaps : ∀ u' ∈ V_sub, part_A u' ∈ range pieces :=
      fun u' hu' => hpart_range u' (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (hV_sub hu')).1))
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum fun i hi => hband_bound v hv i hi).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  have hV_card : ((primeDegRange d y n).card : ℝ) ≤ (n : ℝ) := by
    have hsub : primeDegRange d y n ⊆ range n := fun v hv =>
      mem_range.mpr (mem_Ioo.mp (mem_filter.mp hv).1).2
    exact_mod_cast (card_le_card hsub).trans_eq (card_range n)
  have hny : (n : ℝ) / (y : ℝ) ≤ 2 / κ := by
    rw [div_le_div_iff₀ hy_pos hκ0]
    linarith [hy_half]
  have hn2y2 : (n : ℝ) ^ 2 / (y : ℝ) ^ 2 ≤ 4 / κ ^ 2 := by
    calc
      (n : ℝ) ^ 2 / (y : ℝ) ^ 2 = ((n : ℝ) / (y : ℝ)) ^ 2 := (div_pow _ _ 2).symm
      _ ≤ (2 / κ) ^ 2 := pow_le_pow_left₀ (by positivity) hny 2
      _ = 4 / κ ^ 2 := by ring
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hV_sum).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  have hnn : 0 ≤ (pieces : ℝ) * (C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
      (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (by unfold C_amp; positivity) (by positivity)) (by positivity)) (by positivity))
      (avoid_positive y h).le)
  have hCκ : C_root * κ ≤ ε := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < C_root + 1)).mp hκ_ε
    nlinarith
  calc
    ((primeDegRange d y n).card : ℝ) *
        ((pieces : ℝ) * (C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h))
        ≤ (n : ℝ) * ((pieces : ℝ) * (C_amp * κ ^ 5 * ((n : ℝ) / (y : ℝ) ^ 2) *
          (𝓺 : ℝ) ^ n * OddGoldbach.avoid y h)) := mul_le_mul_of_nonneg_right hV_card hnn
    _ = ((pieces : ℝ) * C_amp * κ ^ 5 * ((n : ℝ) ^ 2 / (y : ℝ) ^ 2)) *
          ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by ring
    _ ≤ ((pieces : ℝ) * C_amp * κ ^ 5 * (4 / κ ^ 2)) *
          ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ = (C_root * κ) * κ ^ 2 * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            unfold C_root; field_simp
    _ ≤ ε * κ ^ 2 * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ ≤ ε * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * ((𝓺 : ℝ) ^ n * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
    _ = ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring

set_option maxHeartbeats 1500000 in
theorem exact_weighted_double_row_bound (d v_lo v_hi C_W ε : ℝ)
    (hd0 : 0 < d) (hdv : d < v_lo) (hv0 : 0 ≤ v_lo) (hvhi : v_lo < v_hi) (hhi : v_hi < 1 / 2)
    (hd2 : d + 2 * v_hi < 1) (hCW : 0 ≤ C_W) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ < k →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let y := ⌊κ * (n : ℝ)⌋₊
    ∀ V_sub : Finset ℕ, V_sub ⊆ degRange v_lo v_hi n →
    ∀ (a : 𝓚), a ≠ 0 → ∀ h : Poly, h ≠ 0 →
    h - C (1 - a) * X ^ n ∈ vectors n →
    ∀ W : ℕ → Poly → ℝ,
      (∀ v X, ¬ Squarefree X → W v X = 0) →
      (∀ v X, |W v X| ≤ C_W * (2 : ℝ) ^ (factors X).card) →
      |exactWeightedSum d V_sub y n a h W| ≤
        ε * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
  obtain ⟨k_rel, hk_rel, hrel⟩ := weighted_relaxed_bound d v_lo v_hi C_W (ε / 2)
    hd0 hdv hv0 hvhi hhi hd2 hCW (by positivity)
  let k : ℝ := min k_rel (1 / 2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k, hk, fun κ hκ0 hκk => ?_⟩
  obtain ⟨N_rel, hN_rel⟩ := hrel κ hκ0 (hκk.trans_le (min_le_left _ _))
  have hκ_half : κ < 1 / 2 := hκk.trans_le (min_le_right _ _)
  set Q : ℕ := ⌊1 / κ⌋₊
  let M_Q : ℕ := 2 * (Q + 1)
  have hc_err : 0 < (ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4) := by
    have he1 := euler_pos 1
    positivity
  obtain ⟨C_err, hC_err⟩ := exists_nat_gt
    ((C_W + 1) * ((2 : ℝ) ^ Q) ^ 2 * 6 / ((ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4)))
  obtain ⟨Y_err, hY_err⟩ := Filter.eventually_atTop.mp (exp_uniform M_Q (C_err + 1) 4)
  let N_y : ℕ := max (⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1) (⌈2 / κ⌉₊ + 1)
  refine ⟨max N_rel (max N_y 2), fun n hn => ?_⟩
  have hn_rel : N_rel ≤ n := (le_max_left _ _).trans hn
  have hn_y : N_y ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn1 : 1 ≤ n := by omega
  intro y V_sub hV_sub a ha h hh0 hh_top W hW_sq hW_bd
  have hy1 : 1 ≤ y := by
    have hc : 2 / κ ≤ (⌈2 / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈2 / κ⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn_y
    have h1 : 2 / κ ≤ (n : ℝ) := hc.trans (by exact_mod_cast (show ⌈2 / κ⌉₊ ≤ n by omega))
    have h2 : (2 : ℝ) ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by push_cast; linarith)
  have hyn : y ≤ n := by
    have hle : κ * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    exact Nat.floor_le_of_le (by exact_mod_cast hle)
  have hy_ge_Y : Y_err ≤ y := by
    have hc : ((Y_err : ℝ) + 1) / κ ≤ (⌈((Y_err : ℝ) + 1) / κ⌉₊ : ℝ) := Nat.le_ceil _
    have hle : ⌈((Y_err : ℝ) + 1) / κ⌉₊ + 1 ≤ n := (le_max_left _ _).trans hn_y
    have h1 : ((Y_err : ℝ) + 1) / κ ≤ (n : ℝ) :=
      hc.trans (by exact_mod_cast (show ⌈((Y_err : ℝ) + 1) / κ⌉₊ ≤ n by omega))
    have h2 : (Y_err : ℝ) + 1 ≤ κ * (n : ℝ) := by rwa [div_le_iff₀ hκ0, mul_comm] at h1
    exact Nat.le_floor (by linarith)
  have hn_le_MQ : n ≤ M_Q * y := by
    have h1 : 1 / κ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / κ)
    have h2 : (n : ℝ) < ((Q : ℝ) + 1) * ((y : ℝ) + 1) := by
      have hlt := Nat.lt_floor_add_one (κ * (n : ℝ))
      have hprod := mul_lt_mul'' h1 hlt (by positivity) (by positivity)
      have heq : (1 / κ) * (κ * (n : ℝ)) = (n : ℝ) := by
        rw [← mul_assoc, one_div_mul_cancel hκ0.ne', one_mul]
      linarith
    have h3 : (y : ℝ) + 1 ≤ 2 * (y : ℝ) := by linarith [show (1 : ℝ) ≤ (y : ℝ) by exact_mod_cast hy1]
    have h4 : (n : ℝ) ≤ (M_Q : ℝ) * (y : ℝ) := by unfold M_Q; push_cast; nlinarith
    exact_mod_cast h4
  have hQ_div : n / (y + 1) ≤ Q := floor_div_le_Q hκ0 hn1
  have hdiff := exactWeightedSum_sub_relaxed_le (d := d) hCW hV_sub ha hh0 hh_top hQ_div W hW_sq hW_bd
  have hmain := hN_rel n hn_rel V_sub hV_sub a ha h hh0 hh_top W hW_sq hW_bd
  have hκ_div : κ ^ 2 ≤ ((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
    rw [← div_pow]
    exact pow_le_pow_left₀ hκ0.le (kappa_le_y_succ_div hκ0 hn1) 2
  have hdiff_le :
      C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n *
          Pattern.Degree.tail y ≤
        (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by
    have hexp_n : ((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4 ≤ (𝓺 : ℝ) ^ y := by
      exact_mod_cast hY_err y hy_ge_Y n hn_le_MQ
    have hav := avoid_lower_n hy1 hyn h
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 : 3 * ((n : ℝ) + 1) ≤ 6 * (n : ℝ) := by linarith
    have hCW1 : C_W ≤ C_W + 1 := by linarith
    have h2 : (C_W + 1) * ((2 : ℝ) ^ Q) ^ 2 * 6 ≤
        ((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4)) := by
      have hc := (div_lt_iff₀ hc_err).mp hC_err
      push_cast
      nlinarith
    have hcoef : C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y ≤
        (ε / 2) * κ ^ 2 * OddGoldbach.avoid y h := by
      rw [Pattern.Degree.tail, mul_one_div]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity))
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * (4 * (n : ℝ) ^ 2)
            ≤ (C_W + 1) * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (6 * (n : ℝ)) * (4 * (n : ℝ) ^ 2) := by gcongr
        _ = 4 * ((C_W + 1) * ((2 : ℝ) ^ Q) ^ 2 * 6) * (n : ℝ) ^ 4 := by ring
        _ ≤ 4 * (((C_err + 1 : ℕ) : ℝ) * ((ε / 2) * κ ^ 2 * ((euler 1) ^ 2 / 4))) * (n : ℝ) ^ 4 := by gcongr
        _ = (ε / 2) * κ ^ 2 * (euler 1) ^ 2 * (((C_err + 1 : ℕ) : ℝ) * (n : ℝ) ^ 4) := by ring
        _ ≤ (ε / 2) * κ ^ 2 * (euler 1) ^ 2 * (𝓺 : ℝ) ^ y := by gcongr
    calc
      C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * (𝓺 : ℝ) ^ n * Pattern.Degree.tail y
          = (𝓺 : ℝ) ^ n * (C_W * (n : ℝ) * ((2 : ℝ) ^ Q) ^ 2 * (3 * ((n : ℝ) + 1)) * Pattern.Degree.tail y) := by ring
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * κ ^ 2 * OddGoldbach.avoid y h) :=
            mul_le_mul_of_nonneg_left hcoef (by positivity)
      _ ≤ (𝓺 : ℝ) ^ n * ((ε / 2) * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h) := by
            have ha0 := (avoid_positive y h).le
            gcongr
      _ = (ε / 2) * (𝓺 : ℝ) ^ n * (((y : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * OddGoldbach.avoid y h := by ring
  have htri := abs_sub_le (exactWeightedSum d V_sub y n a h W)
    (∑ v ∈ primeDegRange d y n, ∑ u' ∈ V_sub, weightedCell y n a h W v u') 0
  simp only [sub_zero] at htri
  dsimp only [y] at htri hdiff hdiff_le ⊢
  linarith [htri, hdiff, hdiff_le, hmain]

end

end DswBreach.SmallCofactor

end
