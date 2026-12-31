import Conjectures.TriangleLogSaving.Gr05.Sieve
import Conjectures.Goldbach.RoughTwoResidueProgressionUpperSieve
import Conjectures.TriangleLogSaving.Gf05

-- Adapted from our GU06, specializing to a single residue.
-- The telescoping correction and squarefree moment estimates below are adapted
-- from kamyururi's Gu01 and Gf05. The related Two.rankin sieve is by zcxiaobao.
namespace Crown
open Finset Filter Real
open scoped Classical
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section
private def costCorr (p : ℕ) : ℝ := (p:ℝ)^2 / ((p:ℝ)^2-1)

private lemma costCorr_one (p : ℕ) (h : 2 ≤ p) : 1 ≤ costCorr p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast h
  unfold costCorr
  rw [one_le_div (by nlinarith)]
  linarith

private lemma costTel (y : ℕ) (hy : 1 ≤ y) :
    (∏ p ∈ Icc 2 y, costCorr p) = 2*(y:ℝ)/((y:ℝ)+1) := by
  induction y,hy using Nat.le_induction with
  | base => norm_num [show Icc 2 1 = ∅ by decide]
  | succ y hy ih =>
    rw [prod_Icc_succ_top (by omega), ih, costCorr, Nat.cast_succ]
    have h : (1:ℝ) ≤ y := by exact_mod_cast hy
    have h₁ : 0 < (y:ℝ)+1 := by linarith
    have h₂ : 0 < (y:ℝ)+1+1 := by linarith
    have h₃ : 0 < ((y:ℝ)+1)^2 - 1 := by nlinarith
    field_simp
    ring

private lemma costCorr_le (y : ℕ) (hy : 2 ≤ y) : (∏ p ∈ y.primesLE, costCorr p) ≤ 2 := by
  have sub : y.primesLE ⊆ Icc 2 y := by
    intro p hp
    obtain ⟨h,pP⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pP.two_le,h⟩
  calc
    _ ≤ ∏ p ∈ Icc 2 y, costCorr p := prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => zero_le_one.trans (costCorr_one p (mem_Icc.mp (sub hp)).1))
      (fun p hp _ => costCorr_one p (mem_Icc.mp hp).1)
    _ ≤ 2 := by
      rw [costTel y (by omega), div_le_iff₀ (by positivity)]
      linarith

private lemma costSquarefree (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*Real.log y) := by
  let Q := y.primesLE.powerset
  let idx := fun t : Finset ℕ => ∏ p ∈ t, p
  let W := fun t : Finset ℕ => ((idx t):ℝ)⁻¹
  let M := ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹)
  have prime (t : Finset ℕ) (ht : t ∈ Q) (p : ℕ) (hp : p ∈ t) : p.Prime :=
    Nat.prime_of_mem_primesLE (mem_powerset.mp ht hp)
  have idxpos (t : Finset ℕ) (ht : t ∈ Q) : 0 < idx t :=
    prod_pos fun p hp => (prime t ht p hp).pos
  have Wpos (t : Finset ℕ) : 0 ≤ W t := by unfold W; positivity
  have Wprod (t : Finset ℕ) : W t = ∏ p ∈ t, (p:ℝ)⁻¹ := by
    unfold W idx
    rw [Nat.cast_prod, prod_inv_distrib]
  have total : (∑ t ∈ Q, W t) = M :=
    (sum_congr rfl fun t _ => Wprod t).trans (prod_one_add _).symm
  have Mpos : 0 ≤ M := total ▸ sum_nonneg (fun t _ => Wpos t)
  have avg : (∑ p ∈ y.primesLE, (p:ℝ)⁻¹ / (1+(p:ℝ)⁻¹) * Real.log p) ≤ 2*Real.log y := by
    apply le_trans _ (CentralSelberg.weighted_harmonic y (by omega))
    apply sum_le_sum
    intro p hp
    have h : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
    rw [div_eq_mul_inv (Real.log p), mul_comm (Real.log p)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))) (Real.log_nonneg h)
  have moment : (∑ t ∈ Q, W t * Real.log (idx t)) ≤ M * (2*Real.log y) := by
    calc
      _ = ∑ t ∈ Q, (∏ p ∈ t, (p:ℝ)⁻¹)*(∑ p ∈ t, Real.log p) := by
        refine sum_congr rfl fun t ht => ?_
        rw [Wprod, show Real.log (idx t) = ∑ p ∈ t, Real.log p by
          unfold idx
          rw [Nat.cast_prod,Real.log_prod]
          intro p hp
          exact_mod_cast (prime t ht p hp).ne_zero]
      _ = M * (∑ p ∈ y.primesLE, (p:ℝ)⁻¹/(1+(p:ℝ)⁻¹) * Real.log p) :=
        CentralSelberg.powerset_moment y.primesLE (fun p => (p:ℝ)⁻¹)
          (fun p => Real.log (p:ℝ)) (by intros; positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left avg Mpos
  let T := Q.filter fun t => idx t ≤ y^4
  have hhead : (∑ t ∈ T, W t) ≤ 1+4*Real.log y := by
    have inj : Set.InjOn idx T := by
      intro t ht u hu e
      have ft : (idx t).primeFactors = t := Nat.primeFactors_prod (prime t (mem_filter.mp ht).1)
      have fu : (idx u).primeFactors = u := Nat.primeFactors_prod (prime u (mem_filter.mp hu).1)
      exact ft.symm.trans ((congrArg Nat.primeFactors e).trans fu)
    have sub : T.image idx ⊆ Icc 1 (y^4) := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
      obtain ⟨hQ,hz⟩ := mem_filter.mp ht
      exact mem_Icc.mpr ⟨idxpos t hQ,hz⟩
    calc
      _ = ∑ a ∈ T.image idx, (a:ℝ)⁻¹ := (sum_image inj).symm
      _ ≤ ∑ a ∈ Icc 1 (y^4), (a:ℝ)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
      _ = (harmonic (y^4) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
      _ ≤ 1+4*Real.log y := by
        apply (harmonic_le_one_add_log (y^4)).trans_eq
        rw [show ((y^4:ℕ):ℝ) = (y:ℝ)^4 by norm_cast,Real.log_pow,Nat.cast_ofNat]
  have tail (t : Finset ℕ) (ht : t ∈ Q) :
      (if idx t ≤ y^4 then 0 else W t) * (4*Real.log y) ≤ W t * Real.log (idx t) := by
    split
    · rw [zero_mul]
      exact mul_nonneg (Wpos _) (Real.log_nonneg (by exact_mod_cast idxpos t ht))
    · rename_i hb
      apply mul_le_mul_of_nonneg_left _ (Wpos _)
      have h := Real.log_le_log (by positivity : (0:ℝ) < ((y^4:ℕ):ℝ))
        (by exact_mod_cast (le_of_not_ge hb : y^4 ≤ idx t) : ((y^4:ℕ):ℝ) ≤ idx t)
      simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using h
  have diff : (∑ t ∈ Q, if idx t ≤ y^4 then 0 else W t) = M - ∑ t ∈ T, W t := by
    unfold T
    rw [← total,sum_filter,← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    split <;> simp
  have hh := (sum_le_sum tail).trans moment
  rw [← sum_mul,diff] at hh
  have ly : 0 < Real.log y := Real.log_pos (by exact_mod_cast hy)
  have keep : M ≤ 2 * ∑ t ∈ T, W t := by
    apply le_of_mul_le_mul_right _ ly
    linarith only [hh]
  exact keep.trans (mul_le_mul_of_nonneg_left hhead (by norm_num))

private def leftSet (y : ℕ) (P : Finset ℕ) :=
  (Icc 1 y).filter fun n => ∀ p ∈ P, ¬p ∣ n

private theorem removePrime (y : ℕ) (P : Finset ℕ) (p : ℕ) (hp : 2 ≤ p) :
    (∑ n ∈ leftSet y P, (n:ℝ)⁻¹) ≤
      ((p:ℝ)/(p-1)) * ∑ n ∈ leftSet y (insert p P), (n:ℝ)⁻¹ := by
  let S := leftSet y P
  let T := S.filter (fun n => p ∣ n)
  have he : leftSet y (insert p P) = S.filter (fun n => ¬p ∣ n) := by
    ext n
    simp [leftSet,S,and_assoc,and_left_comm,and_comm]
  have hin (n : ℕ) (hn : n ∈ T) : p*(n/p) = n := Nat.mul_div_cancel' (mem_filter.mp hn).2
  have hf : Set.InjOn (fun n => n/p) ↑T := by
    intro a ha b hb e
    change a/p = b/p at e
    rw [← hin a ha, ← hin b hb, e]
  have hs : T.image (fun n => n/p) ⊆ S := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨h1,h2⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨hl,hu⟩ := mem_Icc.mp h1
    have h0 : n/p ≠ 0 := by
      intro h
      have eq := hin n hn
      rw [h,mul_zero] at eq
      omega
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0, (Nat.div_le_self _ _).trans hu⟩,
      fun q hq hd => h2 q hq (hd.trans (dvd_of_mul_left_eq _ (hin n hn)))⟩
  have hb : (p:ℝ) * (∑ n ∈ T, (n:ℝ)⁻¹) ≤ ∑ n ∈ S, (n:ℝ)⁻¹ := by
    calc
      _ = ∑ m ∈ T.image (fun n => n/p), (m:ℝ)⁻¹ := by
        rw [sum_image hf,mul_sum]
        apply sum_congr rfl
        intro n hn
        have eq : (n:ℝ) = p * ((n/p:ℕ):ℝ) := by exact_mod_cast (hin n hn).symm
        rw [eq,mul_inv_rev,← mul_assoc,mul_comm (p:ℝ),mul_assoc,mul_inv_cancel₀
          (by positivity : (p:ℝ) ≠ 0),mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  rw [he,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  have ht : (∑ n ∈ T, (n:ℝ)⁻¹) + (∑ n ∈ S.filter (fun n => ¬p ∣ n), (n:ℝ)⁻¹) =
      ∑ n ∈ S, (n:ℝ)⁻¹ := sum_filter_add_sum_filter_not _ _ _
  change (∑ n ∈ S, (n:ℝ)⁻¹) * _ ≤ _
  linarith only [hb,congrArg ((p:ℝ) * ·) ht]

private theorem harmonicCash (y : ℕ) :
    (harmonic y : ℝ) ≤ ∏ p ∈ y.primesLE, (p:ℝ)/(p-1) := by
  have hi (P : Finset ℕ) (h : P ⊆ y.primesLE) :
      (harmonic y : ℝ) ≤ (∏ p ∈ P, (p:ℝ)/(p-1)) * ∑ n ∈ leftSet y P, (n:ℝ)⁻¹ := by
    induction P using Finset.induction_on with
    | empty =>
      rw [harmonic_eq_sum_Icc]
      push_cast
      simp [leftSet]
    | @insert p P hp ih =>
      have hs : P ⊆ y.primesLE := (subset_insert _ _).trans h
      have hq := (Nat.prime_of_mem_primesLE (h (mem_insert_self p P))).two_le
      rw [prod_insert hp,mul_comm ((p:ℝ)/_),mul_assoc]
      apply (ih hs).trans
      apply mul_le_mul_of_nonneg_left (removePrime y P p hq)
      refine prod_nonneg fun q hq => ?_
      have : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE (hs hq)).two_le
      exact div_nonneg (by positivity) (by linarith)
  have he : leftSet y y.primesLE ⊆ {1} := by
    intro n hn
    obtain ⟨h,hp⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp h
    apply mem_singleton.mpr
    by_contra h1
    exact hp n.minFac (Nat.mem_primesLE.mpr ⟨(Nat.minFac_le (by omega)).trans hu,
      Nat.minFac_prime h1⟩) (Nat.minFac_dvd n)
  refine (hi _ (Subset.refl _)).trans ?_
  refine mul_le_of_le_one_right (prod_nonneg fun q hq => ?_) ?_
  · have : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).two_le
    exact div_nonneg (by positivity) (by linarith)
  · simpa using (sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (n:ℝ)⁻¹) he
      (by intros; positivity))

private theorem upperCash (y : ℕ) (hy : 2 ≤ y) :
    (∏ p ∈ y.primesLE, (p:ℝ)/(p-1)) ≤ 2 * (2 * (1+4*log y)) := by
  calc
    _ = (∏ p ∈ y.primesLE, costCorr p) * ∏ p ∈ y.primesLE, (1+(p:ℝ)⁻¹) := by
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hd : 0 < (p:ℝ)^2 - 1 := by nlinarith
      have he : 0 < (p:ℝ) - 1 := by linarith
      have h0 : 0 < (p:ℝ) := by linarith
      unfold costCorr
      field_simp
      ring
    _ ≤ _ := mul_le_mul (costCorr_le y hy) (costSquarefree y hy)
      (prod_nonneg fun _ _ => by positivity) (by norm_num)

private theorem upperCost (y : ℕ) (hy : 2 ≤ y) (P : Finset ℕ) (hp : P ⊆ y.primesLE) :
    costT P ≤ (2*(1+4*log y))^2 := by
  calc
    _ ≤ ∏ p ∈ P, (1+(p:ℝ)⁻¹)^2 := by
      refine prod_le_prod₀ (fun _ _ => by positivity) (fun p _ => ?_)
      rw [div_eq_mul_inv]
      nlinarith [sq_nonneg (p:ℝ)⁻¹]
    _ ≤ _ := by
      rw [prod_pow]
      apply pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
      apply le_trans _ (costSquarefree y hy)
      exact prod_le_prod_of_subset_of_one_le₀ hp (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity))

theorem price : ∃ a : ℝ, 0 < a ∧ ∀ᶠ N : ℕ in atTop, a*root N ≤ cash N ∧
    cash N ≤ root N/a ∧ ∀ P ⊆ (Y N).primesLE, costT P ≤ (level N)^2 := by
  refine ⟨1/40, by norm_num, ?_⟩
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 400), eventually_ge_atTop (1:ℕ)]
    with N hl hn
  let t := sqrt (log (23*N : ℝ))
  have hn' : (0:ℝ) < N := by positivity
  have hr : 20 ≤ root N := by
    unfold root
    apply Real.le_sqrt_of_sq_le
    norm_num
    exact hl
  have hs : root N ^ 2 = level N := sq_sqrt (by linarith)
  have hlow : root N ≤ t := sqrt_le_sqrt (log_le_log hn' (by linarith))
  have hu : t ≤ 2 * root N := by
    unfold t
    rw [log_mul (by norm_num) hn'.ne', sqrt_le_iff]
    refine ⟨by linarith, ?_⟩
    change log 23 + level N ≤ _
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 23 by norm_num)]
  have hfloor : exp t < (Y N:ℝ)+1 := Nat.lt_floor_add_one _
  have hy : 2 ≤ Y N := by
    exact_mod_cast (show (2:ℝ) ≤ Y N by linarith [add_one_le_exp t])
  have hlog : log (Y N) ≤ t := by
    exact (log_le_log (by positivity) (show (Y N:ℝ) ≤ exp t from
      Nat.floor_le (exp_pos _).le)).trans_eq (log_exp _)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : t ≤ log ((Y N:ℝ)+1) := (log_exp t).symm.le.trans
      (log_le_log (exp_pos _) hfloor.le)
    rw [← Nat.cast_succ] at h1
    exact (show 1/40 * root N ≤ t by linarith).trans
      (h1.trans ((log_add_one_le_harmonic _).trans (harmonicCash _)))
  · exact (upperCash _ hy).trans (by linarith)
  · intro P hp
    refine (upperCost _ hy P hp).trans (pow_le_pow_left₀ ?_ ?_ _)
    · have := log_nonneg (show (1:ℝ) ≤ Y N by exact_mod_cast (show 1 ≤ Y N by omega))
      positivity
    · nlinarith only [hlog,hu,hr,hs]

end
end Crown
