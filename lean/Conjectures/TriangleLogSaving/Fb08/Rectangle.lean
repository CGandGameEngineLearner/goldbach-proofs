import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm
import Conjectures.Goldbach.AlpogeWangPrimeBoxContinuousMellinDecay

noncomputable section
namespace FB08
open scoped Classical
open Filter Finset MeasureTheory

namespace Rect

variable {q : ℕ} [NeZero q]

private def err (χ : DirichletCharacter ℂ q) (l u : ℝ) (g : ℝ → ℂ) : ℂ :=
  (∑ x ∈ primesI l u, χ (x : ZMod q) * g x) -
    (if χ = 1 then contP l u g else 0)

private lemma log_lb {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x :=
  (by linarith only [Real.log_two_gt_d9] : 1/2 ≤ Real.log 2).trans
    (Real.log_le_log (by norm_num) hx)

private lemma phase_cont {l u : ℝ} (hl : 2 ≤ l) (t : ℝ) :
    ContinuousOn (logPhase t) (Set.Icc l u) := by
  have hh : ContinuousOn (fun x : ℝ => Real.log x) (Set.Icc l u) :=
    continuousOn_id.log (fun x hx => (show 0 < x by linarith only [hl, hx.1]).ne')
  exact ((Complex.continuous_ofReal.comp_continuousOn (hh.const_mul (-t))).mul_const
    Complex.I).cexp

private lemma int_log {l u : ℝ} (hl : 2 ≤ l) {g : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc l u)) :
    IntegrableOn (fun x => g x / (Real.log x : ℂ)) (Set.Ioc l u) := by
  have hh : ContinuousOn (fun x : ℝ => Real.log x) (Set.Icc l u) :=
    continuousOn_id.log (fun x hx => (show 0 < x by linarith only [hl, hx.1]).ne')
  have ht : ContinuousOn (fun x => g x / (Real.log x : ℂ)) (Set.Icc l u) :=
    hg.div (Complex.continuous_ofReal.comp_continuousOn hh) (fun x hx =>
      Complex.ofReal_ne_zero.mpr (Real.log_pos (show 1 < x by linarith only [hl, hx.1])).ne')
  exact ht.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma err_split (χ : DirichletCharacter ℂ q) {l a u : ℝ}
    (hl : 2 ≤ l) (hla : l ≤ a) (hau : a ≤ u) (t : ℝ) :
    err χ l u (logPhase t) = err χ l a (logPhase t) + err χ a u (logPhase t) := by
  have hI : contP l u (logPhase t) = contP l a (logPhase t) + contP a u (logPhase t) := by
    unfold contP
    rw [← Set.Ioc_union_Ioc_eq_Ioc hla hau]
    apply setIntegral_union
    · exact Set.Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
    · exact measurableSet_Ioc
    · exact int_log hl (phase_cont hl t)
    · exact int_log (hl.trans hla) (phase_cont (hl.trans hla) t)
  unfold err primesI
  simp only [sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.floor_mono hla) (Nat.floor_mono hau), hI]
  split <;> ring

private lemma primes_mem {l u : ℝ} (hl : 0 ≤ l) (hu : l ≤ u)
    {x : ℕ} (hx : x ∈ primesI l u) : l < (x:ℝ) ∧ (x:ℝ) ≤ u := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hx).1
  exact ⟨(Nat.floor_lt hl).mp ha, (Nat.le_floor_iff (hl.trans hu)).mp hb⟩

private lemma primes_card {l u : ℝ} (hu : 0 ≤ u) : ((primesI l u).card:ℝ) ≤ u := by
  have h : (primesI l u).card ≤ ⌊u⌋₊ := by
    apply (card_filter_le _ _).trans
    rw [Nat.card_Ioc]
    exact Nat.sub_le _ _
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hu)

private lemma contP_near {l u δ : ℝ} (hl : 2 ≤ l) (hu : l ≤ u) (hδ : 0 ≤ δ)
    {g j : ℝ → ℂ} (hg : ContinuousOn g (Set.Icc l u)) (hj : ContinuousOn j (Set.Icc l u))
    (h : ∀ x ∈ Set.Icc l u, ‖g x - j x‖ ≤ δ) :
    ‖contP l u g - contP l u j‖ ≤ 2 * u * δ := by
  unfold contP
  rw [← integral_sub (int_log hl hg) (int_log hl hj)]
  have hfin : volume (Set.Ioc l u) < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  apply (norm_setIntegral_le_of_norm_le_const (C := 2 * δ) hfin ?_).trans
  · rw [Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hu)]
    nlinarith only [mul_nonneg (show 0 ≤ l by linarith only [hl]) hδ]
  · intro x hx
    have hx' := log_lb (hl.trans hx.1.le)
    rw [← sub_div, norm_div, Complex.norm_of_nonneg (show 0 ≤ Real.log x by
      linarith only [hx'])]
    apply (div_le_iff₀ (by linarith only [hx'] : 0 < Real.log x)).mpr
    exact (h x (Set.Ioc_subset_Icc_self hx)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hx' hδ])

private lemma err_near (χ : DirichletCharacter ℂ q) {l u δ : ℝ}
    (hl : 2 ≤ l) (hu : l ≤ u) (hδ : 0 ≤ δ) {g j : ℝ → ℂ}
    (hg : ContinuousOn g (Set.Icc l u)) (hj : ContinuousOn j (Set.Icc l u))
    (h : ∀ x ∈ Set.Icc l u, ‖g x - j x‖ ≤ δ) :
    ‖err χ l u g - err χ l u j‖ ≤ 3 * u * δ := by
  have hl0 : 0 ≤ l := by linarith only [hl]
  have hu0 := hl0.trans hu
  have hsum : ‖(∑ x ∈ primesI l u, χ (x:ZMod q) * g x) -
      (∑ x ∈ primesI l u, χ (x:ZMod q) * j x)‖ ≤ u*δ := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ δ ?_).trans ?_
    · intro x hx
      rw [← mul_sub, norm_mul]
      have hm := primes_mem hl0 hu hx
      exact (mul_le_mul (χ.norm_le_one _) (h x ⟨hm.1.le,hm.2⟩) (norm_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (primes_card hu0) hδ
  have hint : ‖(if χ = 1 then contP l u g else 0) -
      (if χ = 1 then contP l u j else 0)‖ ≤ 2 * u * δ := by
    split
    · exact contP_near hl hu hδ hg hj h
    · rw [sub_self, norm_zero]
      positivity
  unfold err
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add hsum hint).trans (by right; ring))

private lemma contP_linear {l u : ℝ} (hl : 2 ≤ l)
    (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ) :
    contP l u (fun x => ∑ k ∈ s, b k * logPhase (t k) x) =
      ∑ k ∈ s, b k * contP l u (logPhase (t k)) := by
  have hint : ∀ k ∈ s, Integrable
      (fun x => b k * (logPhase (t k) x / (Real.log x : ℂ)))
      (volume.restrict (Set.Ioc l u)) := by
    intro k _
    exact (Integrable.const_mul (int_log hl (phase_cont hl (t k))) (b k))
  unfold contP
  simp only [sum_div, mul_div_assoc]
  rw [integral_finsetSum s hint]
  exact sum_congr rfl fun k _ => integral_const_mul (b k) _

private lemma err_linear (χ : DirichletCharacter ℂ q) {l u : ℝ} (hl : 2 ≤ l)
    (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ) :
    err χ l u (fun x => ∑ k ∈ s, b k * logPhase (t k) x) =
      ∑ k ∈ s, b k * err χ l u (logPhase (t k)) := by
  have hsum : (∑ x ∈ primesI l u, χ (x:ZMod q) * ∑ k ∈ s, b k * logPhase (t k) x) =
      ∑ k ∈ s, b k * ∑ x ∈ primesI l u, χ (x:ZMod q) * logPhase (t k) x := by
    simp only [mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun x _ => ?_
    ring
  unfold err
  simp only [mul_sub, sum_sub_distrib]
  rw [hsum, contP_linear hl]
  by_cases h : χ = 1 <;> simp only [h, ↓reduceIte, mul_zero, sum_const_zero]

private lemma err_lift (χ : DirichletCharacter ℂ q) {l u δ : ℝ}
    (hl : 2 ≤ l) (hu : l ≤ u) (hδ : 0 ≤ δ) (g : ℝ → ℂ)
    (hg : ContinuousOn g (Set.Icc l u))
    (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ)
    (he : ∀ x ∈ Set.Icc l u, ‖g x - ∑ k ∈ s, b k * logPhase (t k) x‖ ≤ δ) :
    ‖err χ l u g - ∑ k ∈ s, b k * err χ l u (logPhase (t k))‖ ≤ 3 * u * δ := by
  rw [← err_linear χ hl]
  exact err_near χ hl hu hδ hg
    (continuousOn_finsetSum s fun k _ => (phase_cont hl (t k)).const_mul (b k)) he

private lemma phase_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    logPhase t (x*y) = logPhase t x * logPhase t y := by
  unfold logPhase
  rw [Real.log_mul hx.ne' hy.ne', mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private def PrimeBound (X : ℕ) (B : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t l u : ℝ),
    (q:ℝ) ≤ 4 * Real.sqrt X → |t| ≤ 8*((X:ℝ)^4)^3 →
    2 ≤ l → l ≤ u → u ≤ 2*l → l ≤ 2*X →
    ‖err χ l u (logPhase t)‖ ≤ B * L X ^ 3 * Real.sqrt l

private lemma L_ge {X : ℕ} (hx : 1 ≤ (X:ℝ)) : 1 ≤ L X :=
  le_add_of_nonneg_right (Real.log_nonneg (by linarith only [hx]))

private lemma L_compare {X : ℕ} (hx : 1 ≤ (X:ℝ)) :
    1 + Real.log (2 * (X:ℝ)^4) ≤ 4 * L X := by
  have hx0 : 0 < (X:ℝ) := by linarith only [hx]
  unfold L
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (by norm_num) hx0.ne']
  norm_num
  linarith only [Real.log_two_gt_d9]

private lemma prime_bound (hr : GRHInput) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, PrimeBound X B := by
  obtain ⟨C,hC,prime⟩ := Conjectures.Goldbach.AlpogeWangPrimeBoxGrhSingleMellinMainTerm hr
  refine ⟨64*C, by positivity, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4:ℝ))]
    with X hx
  intro q _ χ t l u hq ht hl hu hu2 hl2
  have hx1 : 1 ≤ (X:ℝ) := by linarith only [hx]
  have hxpow : (X:ℝ) ≤ (X:ℝ)^4 := le_self_pow₀ hx1 (by decide)
  have hq4 : (q:ℝ) ≤ (X:ℝ)^4 := by
    calc
      (q:ℝ) ≤ 4 * Real.sqrt X := hq
      _ ≤ (X:ℝ) * X := by
        have ht1 : Real.sqrt X ≤ (X:ℝ) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, le_self_pow₀ hx1 (by decide)⟩
        gcongr
      _ ≤ (X:ℝ)^4 := by
        rw [← sq, show (4:ℕ) = 2 * 2 by decide, pow_mul]
        exact le_self_pow₀ (one_le_pow₀ hx1) (by decide)
  have hpr : ‖err χ l u (logPhase t)‖ ≤
      C * Real.sqrt l * (1 + Real.log (2*(X:ℝ)^4))^3 :=
    prime ((X:ℝ)^4) l l u t q χ (by linarith only [hx,hxpow]) hl
      (hl2.trans (by gcongr)) le_rfl hu hu2 hq4 ht
  have hlog : 0 ≤ 1 + Real.log (2*(X:ℝ)^4) := add_nonneg
    zero_le_one (Real.log_nonneg (by linarith only [hx,hxpow]))
  calc
    _ ≤ _ := hpr
    _ ≤ C * Real.sqrt l * (4 * L X)^3 := by
      have hL := L_compare hx1
      gcongr
    _ = _ := by ring

private lemma err_iter (χ : DirichletCharacter ℂ q) (t u Z : ℝ)
    (hZ : 0 ≤ Z) (hb : ∀ a b : ℝ, 2 ≤ a → a ≤ b → b ≤ 2*a → b ≤ u →
      ‖err χ a b (logPhase t)‖ ≤ Z)
    (k : ℕ) {l : ℝ} (hl : 2 ≤ l) (hu : l ≤ u) (h : u ≤ 2^k * l) :
    ‖err χ l u (logPhase t)‖ ≤ (k:ℝ) * Z := by
  induction k generalizing l with
  | zero =>
    have heq : u = l := le_antisymm (by simpa only [pow_zero, one_mul] using h) hu
    subst l
    simp [err, primesI, contP]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm]
    by_cases h' : u ≤ 2*l
    · exact (hb l u hl hu h' le_rfl).trans (le_add_of_nonneg_right (by positivity))
    · have ha : l ≤ 2*l := by linarith only [hl]
      rw [err_split χ hl ha (le_of_not_ge h') t]
      have h2 : u ≤ 2^k * (2*l) := by rwa [pow_succ, mul_assoc] at h
      exact (norm_add_le _ _).trans (add_le_add
        (hb l (2*l) hl ha le_rfl (le_of_not_ge h'))
        (ih (hl.trans ha) (le_of_not_ge h') h2))

private lemma err_range {X : ℕ} {B : ℝ} (hx : 1 ≤ (X:ℝ)) (hB : 0 < B)
    (hb : PrimeBound X B) (χ : DirichletCharacter ℂ q)
    (hq : (q:ℝ) ≤ 4 * Real.sqrt X)
    {t l Y : ℝ} (ht : |t| ≤ 8*((X:ℝ)^4)^3)
    (hl : 2 ≤ l) (hu : l ≤ 2*Y) (hy : Y ≤ X) (h : 2*Y ≤ 32*l) :
    ‖err χ l (2*Y) (logPhase t)‖ ≤ 10 * B * L X ^ 3 * Real.sqrt Y := by
  have hL : 0 ≤ L X := zero_le_one.trans (L_ge hx)
  have hy0 : 0 ≤ Y := by linarith only [hl,hu]
  have hse : Real.sqrt (2*Y) ≤ 2 * Real.sqrt Y := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr (by norm_num)) (by positivity)
  calc
    _ ≤ (5:ℕ) * (B * L X ^ 3 * Real.sqrt (2*Y)) := by
      apply err_iter χ t (2*Y) (B * L X ^ 3 * Real.sqrt (2*Y)) (by positivity) _ 5 hl hu
      · norm_num; exact h
      · intro a b ha hab hb2 hbu
        have ha2 : a ≤ 2 * (X:ℝ) := hab.trans (hbu.trans (by gcongr))
        exact (hb q χ t a b hq ht ha hab hb2 ha2).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hab.trans hbu)) (by positivity))
    _ ≤ (5:ℕ) * (B * L X ^ 3 * (2 * Real.sqrt Y)) := by gcongr
    _ = _ := by norm_num; ring

private def rawP (χ : DirichletCharacter ℂ q) (R u t : ℝ) : ℂ :=
  ∑ p ∈ primesI R u, χ (p:ZMod q) * logPhase t p

private lemma raw_bound {X : ℕ} {B : ℝ} (hb : PrimeBound X B)
    (χ : DirichletCharacter ℂ q) (hq : (q:ℝ) ≤ 4 * Real.sqrt X)
    {t R u : ℝ} (ht : |t| ≤ 8*((X:ℝ)^4)^3)
    (hr : 2 ≤ R) (hu : R ≤ u) (h2 : u ≤ 2*R) (hrx : R ≤ 2*X) :
    ‖rawP χ R u t‖ ≤ B * L X ^ 3 * Real.sqrt R +
      (if χ = 1 then 24 * R else 0) / (1 + |t|) := by
  have h0 : 0 < 1 + |t| := by positivity
  have he := hb q χ t R u hq ht hr hu h2 hrx
  change ‖rawP χ R u t - (if χ = 1 then contP R u (logPhase t) else 0)‖ ≤ _ at he
  have hbnd : ‖contP R u (logPhase t)‖ ≤ 24 * R / (1+|t|) := by
    have hd : ‖contP R u (logPhase t)‖ ≤ 12 * R / ((1+|t|) * Real.log R) :=
      Conjectures.Goldbach.AlpogeWangPrimeBoxContinuousMellinDecay
        R R u t hr le_rfl hu h2
    apply hd.trans
    have hl := log_lb hr
    calc
      _ ≤ 12 * R / ((1+|t|) * (1/2)) := by
        exact div_le_div_of_nonneg_left (by linarith only [hr]) (by positivity)
          (mul_le_mul_of_nonneg_left hl h0.le)
      _ = _ := by field_simp; ring
  by_cases hχ : χ = 1
  · rw [ite_eq_left hχ] at he ⊢
    calc
      _ ≤ ‖rawP χ R u t - contP R u (logPhase t)‖ + ‖contP R u (logPhase t)‖ :=
        by simpa only [sub_add_cancel] using
          norm_add_le (rawP χ R u t - contP R u (logPhase t)) (contP R u (logPhase t))
      _ ≤ _ := add_le_add he hbnd
  · rw [ite_eq_right hχ, sub_zero] at he
    rw [ite_eq_right hχ, zero_div, add_zero]
    exact he

private lemma err_uniform {X : ℕ} {B K M : ℝ} (hx : 16 ≤ (X:ℝ)) (hB : 0 < B)
    (hb : PrimeBound X B) (hK : 1 ≤ K)
    (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hq : (q:ℝ) ≤ 4 * Real.sqrt X) (hM : 1 ≤ M)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X))) (ha : MApprox X M K g) :
    ‖err χ ((X:ℝ)/8) (2*X) g‖ ≤
      (6*K+10*B*K) * L X ^ 6 * Real.sqrt ((X:ℝ)*M) := by
  obtain ⟨s,b,t,ht,hb1,_,he⟩ := ha
  have hx1 : 1 ≤ (X:ℝ) := by linarith only [hx]
  have hx0 : 0 < (X:ℝ) := by linarith only [hx]
  have hK0 : 0 < K := by linarith only [hK]
  have hL := L_ge hx1
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hl : 2 ≤ (X:ℝ) / 8 := by linarith only [hx]
  have hu : (X:ℝ) / 8 ≤ 2 * X := by linarith only [hx]
  have hsub : Set.Icc ((X:ℝ)/8) (2*X) ⊆ Set.Icc ((X:ℝ)/16) (4*X) :=
    Set.Icc_subset_Icc (by linarith only [hx]) (by linarith only [hx])
  have hd := err_lift χ hl hu (show 0 ≤ K / X by positivity) g
    (hc.mono hsub) s b t (fun x h => he x (hsub h).1 (hsub h).2)
  have hcst : 3 * (2*(X:ℝ)) * (K/X) = 6*K := by field_simp; ring
  rw [hcst] at hd
  have hsum :
      ‖∑ k ∈ s, b k * err χ ((X:ℝ)/8) (2*X) (logPhase (t k))‖ ≤
        10 * B * K * L X ^ 6 * Real.sqrt ((X:ℝ)*M) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ s, ‖b k‖ * (10 * B * L X ^ 3 * Real.sqrt X) := by
        refine sum_le_sum fun k hk => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (err_range hx1 hB hb χ hq (ht k hk) hl hu le_rfl (by linarith only [hx]))
          (norm_nonneg _)
      _ = (∑ k ∈ s, ‖b k‖) * (10 * B * L X ^ 3 * Real.sqrt X) := (sum_mul ..).symm
      _ ≤ (K * Real.sqrt M) * (10 * B * L X ^ 6 * Real.sqrt X) := by
        have hpow : L X ^ 3 ≤ L X ^ 6 := pow_le_pow_right₀ hL (by decide)
        exact mul_le_mul hb1 (by gcongr) (by positivity) (by positivity)
      _ = _ := by rw [Real.sqrt_mul hx0.le]; ring
  have he1 : (1:ℝ) ≤ L X ^ 6 * Real.sqrt ((X:ℝ)*M) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL)
      (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hx1 hM))
  rw [add_mul, add_mul]
  refine (norm_le_norm_add_norm_sub
    (∑ k ∈ s, b k * err χ ((X:ℝ)/8) (2*X) (logPhase (t k))) _).trans ?_
  rw [norm_sub_rev, add_comm]
  refine add_le_add (hd.trans ?_) hsum
  rw [mul_assoc (6*K)]
  exact le_mul_of_one_le_right (by positivity) he1

end Rect

theorem mellin_single (hr : GRHInput) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M : ℝ) (g : ℝ → ℂ),
      (q:ℝ) ≤ 4 * Real.sqrt X → 1 ≤ M → M ≤ 4 * Real.sqrt X →
      ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X)) → MApprox X M K g →
      ‖(∑ x ∈ primesI ((X:ℝ)/8) (2*X), χ (x : ZMod q) * g x) -
        (if χ = 1 then contP ((X:ℝ)/8) (2*X) g else 0)‖ ≤
        C * L X ^ 6 * Real.sqrt ((X:ℝ)*M) := by
  obtain ⟨B,hB,hb⟩ := Rect.prime_bound hr
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨6*K + 10*B*K, by linarith only [hK, mul_pos hB hK0], ?_⟩
  filter_upwards [hb,
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16:ℝ))]
    with X ht hx
  intro q _ χ M g hq hM _ hc ha
  exact Rect.err_uniform hx hB ht hK χ g hq hM hc ha

namespace Rect

variable {q : ℕ} [NeZero q]

private def doubleErr (χ : DirichletCharacter ℂ q) (R u l v : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∑ p ∈ primesI R u, χ (p:ZMod q) * err χ l v (fun y => g ((p:ℝ)*y))

private lemma double_eq (χ : DirichletCharacter ℂ q) (R u l v : ℝ) (g : ℝ → ℂ) :
    (∑ p ∈ primesI R u, ∑ y ∈ primesI l v,
        χ (p:ZMod q) * χ (y:ZMod q) * g ((p:ℝ)*y)) -
      (if χ = 1 then ∑ p ∈ primesI R u,
        χ (p:ZMod q) * contP l v (fun y => g ((p:ℝ)*y)) else 0) =
      doubleErr χ R u l v g := by
  unfold doubleErr err
  simp only [mul_sub, mul_sum, sum_sub_distrib, mul_assoc]
  by_cases h : χ = 1 <;> simp only [h, ↓reduceIte, mul_zero, sum_const_zero]

private lemma distribute (χ : DirichletCharacter ℂ q) (R u l v : ℝ)
    (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ) :
    (∑ k ∈ s, b k * rawP χ R u (t k) * err χ l v (logPhase (t k))) =
      ∑ p ∈ primesI R u, χ (p:ZMod q) *
        ∑ k ∈ s, (b k * logPhase (t k) p) * err χ l v (logPhase (t k)) := by
  unfold rawP
  simp only [mul_sum, sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun k _ => ?_
  ring

private lemma product_interval {X R Y p y : ℝ}
    (hxy : R*Y = X) (hr : 0 < R) (hy : 0 < Y)
    (hp : R ≤ p) (hp2 : p ≤ 2*R) (hw : y ∈ Set.Icc (Y/16) (2*Y)) :
    p*y ∈ Set.Icc (X/16) (4*X) := by
  constructor
  · calc
      X/16 = R * (Y/16) := by rw [← hxy]; ring
      _ ≤ _ := mul_le_mul hp hw.1 (by positivity) (hr.le.trans hp)
  · calc
      p*y ≤ 2*R * (2*Y) := mul_le_mul hp2 hw.2
        ((show 0 ≤ Y/16 by positivity).trans hw.1) (by positivity)
      _ = _ := by rw [← hxy]; ring

private lemma product_near {X : ℕ} {R Y K : ℝ}
    (hxy : R*Y = X) (hr : 0 < R) (hl : 2 ≤ Y/16) (hk : 0 ≤ K)
    (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X)))
    (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ)
    (he : ∀ x : ℝ, (X:ℝ)/16 ≤ x → x ≤ 4*(X:ℝ) →
      ‖g x - ∑ k ∈ s, b k * logPhase (t k) x‖ ≤ K / (X:ℝ))
    {p : ℕ} (hp : R ≤ p) (hp2 : (p:ℝ) ≤ 2*R) :
    ‖err χ (Y/16) (2*Y) (fun y => g ((p:ℝ) * y)) -
        ∑ k ∈ s, (b k * logPhase (t k) p) * err χ (Y/16) (2*Y) (logPhase (t k))‖ ≤
      3 * (2*Y) * (K / (X:ℝ)) := by
  have hy : 0 < Y := by linarith only [hl]
  have hmap : Set.MapsTo (fun y => (p:ℝ) * y) (Set.Icc (Y/16) (2*Y))
      (Set.Icc ((X:ℝ)/16) (4*X)) :=
    fun _ h => product_interval hxy hr hy hp hp2 h
  have hc' : ContinuousOn (fun y => g ((p:ℝ) * y)) (Set.Icc (Y/16) (2*Y)) :=
    hc.comp (continuousOn_id.const_mul (p:ℝ)) hmap
  apply err_lift χ hl (by linarith only [hy]) (by positivity) _ hc' s
    (fun k => b k * logPhase (t k) p) t
  intro y hw
  have hy0 : 0 < y := (show 0 < Y/16 by positivity).trans_le hw.1
  have h := he ((p:ℝ)*y) (hmap hw).1 (hmap hw).2
  simpa only [phase_mul (hr.trans_le hp) hy0, mul_assoc] using h

private lemma double_near {X : ℕ} {R Y K u : ℝ}
    (hxy : R*Y = X) (hr : 0 < R) (hl : 2 ≤ Y/16) (hk : 0 ≤ K)
    (hu : R ≤ u) (hu2 : u ≤ 2*R)
    (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X)))
    (s : Finset ℤ) (b : ℤ → ℂ) (t : ℤ → ℝ)
    (he : ∀ x : ℝ, (X:ℝ)/16 ≤ x → x ≤ 4*(X:ℝ) →
      ‖g x - ∑ k ∈ s, b k * logPhase (t k) x‖ ≤ K / (X:ℝ)) :
    ‖doubleErr χ R u (Y/16) (2*Y) g -
      ∑ k ∈ s, b k * rawP χ R u (t k) * err χ (Y/16) (2*Y) (logPhase (t k))‖ ≤
      12*K := by
  have hy : 0 < Y := by linarith only [hl]
  have hx : 0 < (X:ℝ) := hxy ▸ mul_pos hr hy
  unfold doubleErr
  rw [distribute, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (3 * (2*Y) * (K/X)) ?_).trans ?_)
  · intro p hpm
    obtain ⟨hp,hp2⟩ := primes_mem hr.le hu hpm
    rw [← mul_sub, norm_mul]
    apply (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans
    rw [one_mul]
    exact product_near hxy hr hl hk χ g hc s b t he hp.le (hp2.trans hu2)
  · rw [nsmul_eq_mul]
    have hc' : ((primesI R u).card:ℝ) ≤ 2*R := (primes_card (hr.le.trans hu)).trans hu2
    refine (mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ 3 * (2*Y) * (K/X))).trans ?_
    apply le_of_eq
    rw [← hxy]
    field_simp
    ring

private lemma weighted_prod_norm (s : Finset ℤ) (b U V : ℤ → ℂ) (t : ℤ → ℝ)
    {M K A H D : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (hb : (∑ k ∈ s, ‖b k‖) ≤ K * Real.sqrt M)
    (hb' : (∑ k ∈ s, ‖b k‖/(1+|t k|)) ≤ K)
    (hu : ∀ k ∈ s, ‖U k‖ ≤ A + H / (1+|t k|))
    (hv : ∀ k ∈ s, ‖V k‖ ≤ D) :
    ‖∑ k ∈ s, b k * U k * V k‖ ≤ (K * Real.sqrt M * A + K * H) * D := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ s, (‖b k‖ * A + ‖b k‖/(1+|t k|) * H) * D := by
      apply sum_le_sum
      intro k hk
      rw [norm_mul, norm_mul]
      apply mul_le_mul _ (hv k hk) (norm_nonneg _) (by positivity)
      apply (mul_le_mul_of_nonneg_left (hu k hk) (norm_nonneg _)).trans
      right
      ring
    _ = ((∑ k ∈ s, ‖b k‖)*A + (∑ k ∈ s, ‖b k‖/(1+|t k|))*H) * D := by
      rw [← sum_mul, sum_add_distrib, ← sum_mul, ← sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hb hA) (mul_le_mul_of_nonneg_right hb' hH)) hD

private lemma weights_combine {X M B K H R Y : ℝ} (hxy : R*Y = X)
    (hX : 1 ≤ X) (hM : 1 ≤ M) (hB : 0 < B) (hK : 0 < K) (hH : 1 ≤ H)
    (hR : 0 < R) (P : Prop) [Decidable P] :
    12*K + (K * Real.sqrt M * (B * H^3 * Real.sqrt R) +
        K * (if P then 24 * R else 0)) * (10 * B * H^3 * Real.sqrt Y) ≤
      (12*K + 10*B^2*K + 240*B*K) * H ^ 6 *
        (Real.sqrt (X*M) + if P then Real.sqrt (X*R) else 0) := by
  have hx0 : 0 ≤ X := zero_le_one.trans hX
  have hh0 : 0 ≤ H := zero_le_one.trans hH
  have a : Real.sqrt R * Real.sqrt Y = Real.sqrt X := by
    rw [← Real.sqrt_mul hR.le, hxy]
  have b : R * Real.sqrt Y = Real.sqrt (X*R) := by
    rw [Real.sqrt_mul hx0, ← a, mul_right_comm, Real.mul_self_sqrt hR.le]
  have p1 : K * Real.sqrt M * (B * H^3 * Real.sqrt R) *
      (10 * B * H^3 * Real.sqrt Y) = 10*B^2*K * H^6 * Real.sqrt (X*M) := by
    rw [Real.sqrt_mul hx0, ← a]
    ring
  have p2 : K * (if P then 24 * R else 0) * (10 * B * H^3 * Real.sqrt Y) =
      240*B*K * H^3 * (if P then Real.sqrt (X*R) else 0) := by
    rw [← b]
    split <;> ring
  let Z := Real.sqrt (X*M) + if P then Real.sqrt (X*R) else 0
  have hp0 : 0 ≤ (if P then Real.sqrt (X*R) else 0) := by split <;> positivity
  have h1 : Real.sqrt (X*M) ≤ Z := le_add_of_nonneg_right hp0
  have h2 : (if P then Real.sqrt (X*R) else 0) ≤ Z :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have h3 : H^3 ≤ H^6 := pow_le_pow_right₀ hH (by decide)
  have hZ := (Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hX hM)).trans h1
  have h4 : 12*K ≤ 12*K * H^6 * Z := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hH) hZ)
  rw [add_mul, p1, p2, ← add_assoc]
  change _ ≤ (12*K + 10*B^2*K + 240*B*K) * H ^ 6 * Z
  rw [add_mul, add_mul, add_mul, add_mul]
  refine add_le_add (add_le_add h4 ?_) ?_
  · exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 hp0 (by positivity)

private lemma double_est {X : ℕ} {M B K R Y u : ℝ} (hxy : R * Y = X)
    (hx : 1 ≤ (X:ℝ)) (hbnd : PrimeBound X B) (hB : 0 < B) (hK : 0 < K)
    (χ : DirichletCharacter ℂ q) (g : ℝ → ℂ)
    (hq : (q:ℝ) ≤ 4 * Real.sqrt X) (hM : 1 ≤ M)
    (hr : 2 ≤ R) (hrx : R ≤ 2*X) (hl : 2 ≤ Y/16) (hy : Y ≤ X)
    (hu : R ≤ u) (hu2 : u ≤ 2*R)
    (hc : ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X))) (ha : MApprox X M K g) :
    ‖doubleErr χ R u (Y/16) (2*Y) g‖ ≤
      (12*K + 10*B^2*K + 240*B*K) * L X ^ 6 *
        (Real.sqrt ((X:ℝ)*M) + if χ = 1 then Real.sqrt ((X:ℝ)*R) else 0) := by
  obtain ⟨s,b,t,ht,hb,hb',he⟩ := ha
  have hr0 : 0 < R := by linarith only [hr]
  have hL := L_ge hx
  have hL0 : 0 ≤ L X := zero_le_one.trans hL
  have hd := double_near hxy hr0 hl hK.le hu hu2 χ g hc s b t he
  have hu' : ∀ k ∈ s, ‖rawP χ R u (t k)‖ ≤
      B * L X ^ 3 * Real.sqrt R + (if χ = 1 then 24 * R else 0) / (1 + |t k|) :=
    fun k hk => raw_bound hbnd χ hq (ht k hk) hr hu hu2 hrx
  have hv' : ∀ k ∈ s, ‖err χ (Y/16) (2*Y) (logPhase (t k))‖ ≤
      10 * B * L X ^ 3 * Real.sqrt Y :=
    fun k hk => err_range hx hB hbnd χ hq (ht k hk) hl (by linarith only [hl]) hy
      (by linarith only [hl])
  have hbound := weighted_prod_norm s b (fun k => rawP χ R u (t k))
    (fun k => err χ (Y/16) (2*Y) (logPhase (t k))) t
    (show 0 ≤ B * L X ^ 3 * Real.sqrt R by positivity)
    (show 0 ≤ (if χ = 1 then 24 * R else 0) by split <;> positivity)
    (show 0 ≤ 10 * B * L X ^ 3 * Real.sqrt Y by positivity) hb hb' hu' hv'
  refine (norm_le_norm_add_norm_sub
    (∑ k ∈ s, b k * rawP χ R u (t k) * err χ (Y/16) (2*Y) (logPhase (t k))) _).trans ?_
  rw [norm_sub_rev, add_comm]
  exact (add_le_add hd hbound).trans (weights_combine hxy hx hM hB hK hL hr0 (χ = 1))

end Rect

theorem mellin_rect (hr : GRHInput) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (M R u : ℝ) (g : ℝ → ℂ),
      (q:ℝ) ≤ 4 * Real.sqrt X → 1 ≤ M → M ≤ 4 * Real.sqrt X →
      (X:ℝ)^(42/100:ℝ) ≤ R → R ≤ (X:ℝ)^(43/100:ℝ) →
      R ≤ u → u ≤ 2*R →
      ContinuousOn g (Set.Icc ((X:ℝ)/16) (4*X)) → MApprox X M K g →
      ‖(∑ p ∈ primesI R u, ∑ y ∈ primesI ((X:ℝ)/(16*R)) (2*X/R),
          χ (p : ZMod q) * χ (y : ZMod q) * g ((p:ℝ)*y)) -
        (if χ = 1 then ∑ p ∈ primesI R u,
          χ (p : ZMod q) * contP ((X:ℝ)/(16*R)) (2*X/R)
            (fun y => g ((p:ℝ)*y)) else 0)‖ ≤
        C * L X ^ 6 * (Real.sqrt ((X:ℝ)*M) +
          if χ = 1 then Real.sqrt ((X:ℝ)*R) else 0) := by
  obtain ⟨B,hB,hb⟩ := Rect.prime_bound hr
  have hK0 : 0 < K := by linarith only [hK]
  refine ⟨12*K + 10*B^2*K + 240*B*K,
    by linarith only [hK, mul_pos hB hK0, mul_pos (sq_pos_of_pos hB) hK0], ?_⟩
  have tend : Tendsto (fun X : ℕ => (X:ℝ)^(42/100:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<42/100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hb, tend.eventually (eventually_ge_atTop 32),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with X ht hs hx
  intro q _ χ M R u g hq hM _ hr1 hr2 hu hu2 hc ha
  have hx0 : 0 ≤ (X:ℝ) := zero_le_one.trans hx
  have hr32 : 32 ≤ R := hs.trans hr1
  have hr0 : 0 < R := by linarith only [hr32]
  have hr' : R ≤ Real.sqrt X := by
    rw [Real.sqrt_eq_rpow]
    exact hr2.trans (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  have h2x : R ≤ 2 * X := by
    have h := Real.sqrt_le_iff.mpr ⟨hx0,le_self_pow₀ hx (by decide)⟩
    linarith only [hr', h, hx0]
  have hy : (X:ℝ) / R ≤ X := (div_le_iff₀ hr0).mpr
    (le_mul_of_one_le_right hx0 (by linarith only [hr32]))
  have h32 : 32 ≤ (X:ℝ)/R := by
    rw [le_div_iff₀ hr0, ← Real.mul_self_sqrt hx0]
    exact mul_le_mul (hr32.trans hr') hr' hr0.le (Real.sqrt_nonneg _)
  have hl : 2 ≤ (X:ℝ)/R/16 := by linarith only [h32]
  have hxy : R * ((X:ℝ)/R) = X := by field_simp
  rw [show (X:ℝ)/(16*R) = (X:ℝ)/R/16 by ring,
    show 2*(X:ℝ)/R = 2*((X:ℝ)/R) by ring, Rect.double_eq]
  exact Rect.double_est hxy hx ht hB hK0 χ g hq hM (by linarith only [hr32]) h2x hl hy
    hu hu2 hc ha

end FB08
end
