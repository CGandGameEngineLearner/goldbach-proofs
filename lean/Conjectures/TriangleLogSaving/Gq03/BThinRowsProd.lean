import Conjectures.TriangleLogSaving.Gr05.Price

-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 ThinRowsProd with its original credits.
-- Adapted from our GR05 Price and GU06, and kamyururi's Gf05 and Gu01
-- (squarefree moment, discriminant and harmonic correction).
-- The related Two.rankin sieve is by zcxiaobao.
open Finset Filter Real
open scoped BigOperators Classical Topology
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337
noncomputable section
namespace EngineA.RowAux
open Crown SiftGU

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

private def boost (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

private lemma boost_le (p : ℕ) (hp : p.Prime) : 1 ≤ boost p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have u := inv_lt_one_of_one_lt₀ h
  unfold boost
  rw [le_inv_comm₀ (by norm_num) (by linarith)]
  simp only [inv_one]
  exact sub_le_self _ (by positivity)

private lemma boost_pos (p : ℕ) (hp : p.Prime) : 0 < boost p :=
  zero_lt_one.trans_le (boost_le p hp)


private def harmonic (y r d : ℕ) : ℝ := ∏ p ∈ good y r d, boost p

private lemma harmonic_pos (y r d : ℕ) : 0 < harmonic y r d :=
  prod_pos fun p hp => boost_pos p (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1)

private lemma harmonic_bound (y r d : ℕ) (hd : 0 < d) :
    Real.log ((y:ℝ)+1) ≤ harmonic y r d * cost (r.factorial*d) := by
  let B := y.primesLE.filter fun p => ¬ (r < p ∧ ¬ p ∣ d)
  have sub : B ⊆ (r.factorial*d).primeFactors := by
    intro p hp
    obtain ⟨pm,pe⟩ := mem_filter.mp hp
    have pp := Nat.prime_of_mem_primesLE pm
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,(Nat.mul_pos (Nat.factorial_pos r) hd).ne'⟩
    by_cases hv : p ∣ d
    · exact dvd_mul_of_dvd_right hv _
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial pp.pos (by omega)) _
  have corr : (∏ p ∈ B, boost p) ≤ cost (r.factorial*d) :=
    prod_le_prod_of_subset_of_one_le₀ sub
      (fun p hp => (boost_pos p (Nat.prime_of_mem_primeFactors (sub hp))).le)
      (fun p hp _ => boost_le p (Nat.prime_of_mem_primeFactors hp))
  apply (CentralSelberg.harmonic_product y).trans
  change (∏ p ∈ y.primesLE, boost p) ≤ _
  rw [← prod_filter_mul_prod_filter_not y.primesLE (fun p => r < p ∧ ¬ p ∣ d)]
  exact mul_le_mul_of_nonneg_left corr (harmonic_pos y r d).le

private lemma discrLog (n : ℕ) (hn : 200 ≤ n) (hl : 100 ≤ log n)
    (D : Finset ℤ) (hr : D.card ≤ 30) (ha : ∀ a ∈ D, |a| ≤ 100*(n:ℤ)) :
    log (Nat.factorial 30 * discr D : ℕ) ≤ (log n)^3 := by
  have rn : 30 ≤ n := by omega
  have four : 200*n ≤ n^2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ hn
  have bd : discr D ≤ ((n^2) ^ D.card) ^ D.card := by
    unfold discr
    calc
      _ ≤ ∏ _a ∈ D, ∏ _b ∈ D, n^2 := by
        apply Finset.prod_le_prod
        intro a ma
        apply Finset.prod_le_prod
        intro b mb
        obtain ⟨a₁,a₂⟩ := abs_le.mp (ha a ma)
        obtain ⟨b₁,b₂⟩ := abs_le.mp (ha b mb)
        split <;> omega
      _ = _ := by rw [prod_const,prod_const]
  have total : Nat.factorial 30 * discr D ≤ n^(30 + 2*D.card*D.card) := by
    rw [pow_add,pow_mul n (2*D.card),pow_mul n 2]
    exact Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left rn _)) bd
  have positive := Nat.mul_pos (Nat.factorial_pos 30) (discr_pos D)
  calc
    _ ≤ Real.log ((n:ℝ)^(30 + 2*D.card*D.card)) :=
      Real.log_le_log (by exact_mod_cast positive) (by exact_mod_cast total)
    _ ≤ _ := by
      rw [log_pow, pow_succ]
      apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
      have h : 30 + 2*D.card*D.card ≤ 100^2 := by
        calc
          _ ≤ 30+2*30*30 := by gcongr
          _ ≤ _ := by decide
      exact le_trans (by exact_mod_cast h : ((30 + 2*D.card*D.card : ℕ):ℝ) ≤ 100^2)
        (pow_le_pow_left₀ (by norm_num) hl 2)

theorem cheap : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ D : Finset ℤ, D.card ≤ 30 → (∀ a ∈ D, |a| ≤ 100*(n:ℤ)) →
      cost (Nat.factorial 30 * discr D) ≤ C*log (level n) := by
  obtain ⟨C,hC,N,hN⟩ := costBound
  refine ⟨C,hC,?_⟩
  have ht : Tendsto level atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 200, ht.eventually_ge_atTop 100]
    with n hn hn' hl D hr ha
  exact hN n hn _ (Nat.mul_pos (Nat.factorial_pos 30) (discr_pos D)) (discrLog n hn' hl D hr ha)

def shifts (F G : Finset ℤ) (y p : ℕ) := if p ≤ y then G else F

theorem inflate (F G : Finset ℤ) (y z d : ℕ) (hz : 2 ≤ z)
    (hf : F ⊆ G) (hg : G.card ≤ 30) :
    (∏ p ∈ good z 30 d, (1+2*((shifts F G y p).card/(p:ℝ)))) ≤ (2*(1+4*log z))^60 := by
  have hs (p : ℕ) : (shifts F G y p).card ≤ 30 := by
    unfold shifts
    split
    · exact hg
    exact (card_le_card hf).trans hg
  calc
    _ ≤ ∏ p ∈ good z 30 d, (1+(p:ℝ)⁻¹)^60 := by
      refine prod_le_prod₀ (fun _ _ => by positivity) fun p _ => ?_
      refine le_trans ?_ (one_add_mul_le_pow (show (-2:ℝ) ≤ (p:ℝ)⁻¹ by
        linarith [show 0 ≤ (p:ℝ)⁻¹ by positivity]) 60)
      rw [div_eq_mul_inv, ← mul_assoc]
      gcongr
      exact_mod_cast (show 2*(shifts F G y p).card ≤ 60 by have := hs p; omega)
    _ ≤ _ := by
      rw [prod_pow]
      apply pow_le_pow_left₀ (prod_nonneg fun _ _ => by positivity)
      apply le_trans _ (costSquarefree z hz)
      exact prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity))

private lemma squeeze (y d : ℕ) {t b : ℝ} (hd : 0 < d) (hc : cost (Nat.factorial 30*d) ≤ t)
    (hy : b ≤ log ((y:ℝ)+1)) :
    (∏ p ∈ good y 30 d, (1-(p:ℝ)⁻¹))*b ≤ t := by
  have h := hy.trans ((harmonic_bound y 30 d hd).trans
    (mul_le_mul_of_nonneg_left hc (harmonic_pos y 30 d).le))
  apply le_of_mul_le_mul_left _ (harmonic_pos y 30 d)
  rw [← mul_assoc]
  have hh : harmonic y 30 d * (∏ p ∈ good y 30 d, (1-(p:ℝ)⁻¹)) = 1 := by
    unfold harmonic boost
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro p hp
    have h1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt
    exact inv_mul_cancel₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)).ne'
  rwa [hh,one_mul]

private lemma den_nn (y d : ℕ) : 0 ≤ ∏ p ∈ good y 30 d, (1-(p:ℝ)⁻¹) := by
  refine prod_nonneg fun p hp => sub_nonneg.mpr ?_
  exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE
    (mem_filter.mp hp).1).one_lt : (1:ℝ) < p)).le

theorem mainBound (F G : Finset ℤ) (y z d : ℕ) (hyz : y ≤ z)
    (hf : F ⊆ G) (hg : G.card ≤ 30) {t b : ℝ} (ht : 1 ≤ t) (hb : 0 ≤ b)
    (hd : 0 < d) (hc : cost (Nat.factorial 30*d) ≤ t)
    (hy : b ≤ log ((y:ℝ)+1)) (hz : b^2 ≤ log ((z:ℝ)+1)*t) :
    (∏ p ∈ good z 30 d, (1-(shifts F G y p).card/(p:ℝ)))*b^(G.card+F.card) ≤ t^60 := by
  have hfg := card_le_card hf
  have ht' : 0 < t := by linarith
  let m := G.card-F.card
  have hm : m+F.card = G.card := Nat.sub_add_cancel hfg
  have he : (good z 30 d).filter (fun p => p ≤ y) = good y 30 d := by
    ext p
    simp only [good,mem_filter,Nat.mem_primesLE]
    grind
  have hprod : (∏ p ∈ good z 30 d, (1-(shifts F G y p).card/(p:ℝ))) ≤
      (∏ p ∈ good y 30 d, (1-(p:ℝ)⁻¹))^m * (∏ p ∈ good z 30 d, (1-(p:ℝ)⁻¹))^F.card := by
    rw [← he, prod_filter, ← prod_pow, ← prod_pow, ← prod_mul_distrib]
    refine prod_le_prod₀ ?_ ?_
    · intro p hp
      have h := (mem_filter.mp hp).2.1
      exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ)<p)).mpr (by
        unfold shifts
        split <;> exact_mod_cast (by omega : _ ≤ p)))
    intro p hp
    have h1 : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_lt
    have u := inv_lt_one_of_one_lt₀ h1
    have hh (j : ℕ) : 1-(j:ℝ)/p ≤ (1-(p:ℝ)⁻¹)^j := by
      simpa only [div_eq_mul_inv,mul_neg,sub_eq_add_neg] using
        one_add_mul_le_pow (show (-2:ℝ) ≤ -(p:ℝ)⁻¹ by linarith) j
    unfold shifts
    split
    · rw [← pow_add, hm]
      exact hh _
    rw [one_pow,one_mul]
    exact hh _
  have h1 := squeeze y d hd hc hy
  have h2 : (∏ p ∈ good z 30 d, (1-(p:ℝ)⁻¹))*b^2 ≤ t^2 := by
    refine (mul_le_mul_of_nonneg_left hz (den_nn _ _)).trans ?_
    rw [← mul_assoc,sq t]
    exact mul_le_mul_of_nonneg_right (squeeze z d hd hc le_rfl) ht'.le
  refine (mul_le_mul_of_nonneg_right hprod (pow_nonneg hb _)).trans ?_
  rw [show G.card+F.card = m+2*F.card by omega, pow_add b, pow_mul b,
    mul_mul_mul_comm, ← mul_pow, ← mul_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (mul_nonneg (den_nn _ _) hb) h1 m)
    (pow_le_pow_left₀ (mul_nonneg (den_nn _ _) (sq_nonneg _)) h2 F.card)
    (by exact pow_nonneg (mul_nonneg (den_nn _ _) (sq_nonneg _)) _) (by positivity)).trans
    (by rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ ht (by omega))

end EngineA.RowAux
