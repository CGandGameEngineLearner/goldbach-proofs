import Mathlib
import Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2
import Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval

theorem focusCount : ∀ n j : ℕ, 40003 ≤ n → j < Nat.sqrt n →
    (((Finset.Icc 2 (n+2*j-2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card ≤
      2 * (((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card) +
      2 * Nat.sqrt n + 2) := by
  intro n j hn hj
  let A := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let T := (Finset.Icc 2 (n+2*j-2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let B := A.image (fun x => n+2*j-x)
  let J := Finset.Ico (n/2+1) (n/2+1+2*j)
  let E : Finset ℕ := {2,n+2*j-2}
  have sub : T ⊆ ((A ∪ B) ∪ J) ∪ E := by
    intro x hx
    obtain ⟨h,hp,hq⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp h
    rw [Finset.mem_union,Finset.mem_union,Finset.mem_union]
    by_cases h2 : x=2 ∨ x=n+2*j-2
    · exact Or.inr (by simpa [E] using h2)
    left
    by_cases ha : x ≤ n/2
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,ha⟩,hp,hq⟩))
    by_cases hb : n+2*j-x ≤ n/2
    · left; right
      have eq : n+2*j-(n+2*j-x)=x := by omega
      exact Finset.mem_image.mpr ⟨n+2*j-x, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega,hb⟩, hq, by rw [eq]; exact hp⟩,eq⟩
    exact Or.inr (Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
  have hb : B.card ≤ A.card := Finset.card_image_le
  have he : E.card ≤ 2 := by
    simpa [E] using Finset.card_insert_le 2 ({n+2*j-2} : Finset ℕ)
  have hj' : J.card = 2*j := by simp [J]
  change T.card ≤ 2 * A.card + 2 * Nat.sqrt n + 2
  have h1 := Finset.card_le_card sub
  have h2 := Finset.card_union_le ((A ∪ B) ∪ J) E
  have h3 := Finset.card_union_le (A ∪ B) J
  have h4 := Finset.card_union_le A B
  omega

theorem focusSing (P k : ℕ) : (1:ℝ) ≤
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2))) := by
  classical
  let f := fun p : ℕ => 1 - 1 / (((p:ℝ)-1)^2)
  have ht (m : ℕ) (hm : 2 ≤ m) :
      2 * (∏ p ∈ Finset.Icc 3 m, f p) * ((m:ℝ)-1) = m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num [Finset.Icc_eq_empty_of_lt (by decide : 2 < (3:ℕ))]
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega)]
      have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      rw [show f (m+1) = 1-1/(m:ℝ)^2 by simp [f], Nat.cast_add, Nat.cast_one]
      calc
        _ = (2 * (∏ p ∈ Finset.Icc 3 m, f p) * ((m:ℝ)-1)) * ((m+1)/m) := by
          field_simp
          ring
        _ = _ := by rw [ih]; field_simp
  have h1 : (1:ℝ) ≤ 2 * ∏ p ∈ Finset.Icc 3 P, f p := by
    by_cases hp : 2 ≤ P
    · have hp' : (2:ℝ) ≤ P := by exact_mod_cast hp
      apply le_of_mul_le_mul_right _ (by linarith : 0 < (P:ℝ)-1)
      rw [ht P hp]
      linarith
    · rw [Finset.Icc_eq_empty_of_lt (by omega : P < 3)]
      norm_num
  have h2 : (∏ p ∈ Finset.Icc 3 P, f p) ≤
      ∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, f p := by
    rw [Finset.prod_filter]
    apply Finset.prod_le_prod₀
    · intro p hp
      have hp' : (3:ℝ) ≤ p := by exact_mod_cast (Finset.mem_Icc.mp hp).1
      apply sub_nonneg.mpr
      exact div_le_one_of_le₀ (by nlinarith) (by positivity)
    · intro p _
      split
      · exact le_rfl
      · exact sub_le_self _ (by positivity)
  apply one_le_mul_of_one_le_of_one_le
  · exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  · apply Finset.one_le_prod₀
    intro p hp
    have hp' : (3:ℝ) ≤ p := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    exact (le_div_iff₀ (by linarith : 0 < (p:ℝ)-2)).mpr (by linarith)

theorem focusVariance (hPP : (letI := Classical.propDecidable;
∀ (A ε : ℝ), 0 < A → 0 < ε →
  ∃ (B C : ℝ), 0 < B ∧ 0 < C ∧
    ∀ (X H : ℕ),
      4 ≤ X → ((X : ℝ) ^ (((1 : ℝ) / 3) + ε)) ≤ (H : ℝ) → H ≤ X →
      let P : ℕ := max 3 (Nat.floor ((Real.log (X : ℝ)) ^ B));
      let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (∑ k ∈ (Finset.Ioc X (X + H)).filter (fun k : ℕ => 2 ∣ k),
        |(∑ m ∈ Finset.Icc 1 k,
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)) -
          (k : ℝ) * sing k| ^ 2) ≤
        C * (H : ℝ) * ((X : ℝ) ^ 2) * ((Real.log (X : ℝ)) ^ (-A))))
    (hbad : ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, j < Nat.sqrt n →
      ¬ ((n:ℝ) ≤ 1000 * ((((Finset.Icc 3 (n/2)).filter fun x =>
          x.Prime ∧ (n+2*j-x).Prime).card):ℝ) * Real.log n ^ 2) →
      (∑ m ∈ Finset.Icc 1 (n+2*j), ArithmeticFunction.vonMangoldt m *
          ArithmeticFunction.vonMangoldt (n+2*j-m)) ≤ (n:ℝ)/2) : (
by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => (((W n).filter fun j => ¬ rich n j).card:ℝ) * l n ≤ 16 * (H n:ℝ)) := by
  classical
  obtain ⟨B,C,_hB,hC,hPP'⟩ := hPP 2 (1/6) (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := hbad
  have ht : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (ht.eventually (Filter.eventually_ge_atTop C))
  refine ⟨max 40003 (max K N), by omega, ?_⟩
  intro n hn he
  let H := Nat.sqrt n
  let L := Real.log n
  let D := (Finset.Ico 1 H).filter (fun j =>
      ¬ ((n:ℝ) ≤ 1000 * ((((Finset.Icc 3 (n/2)).filter fun x =>
          x.Prime ∧ (n+2*j-x).Prime).card):ℝ) * L ^ 2))
  change (D.card:ℝ) * L ≤ 16 * (H:ℝ)
  have hL : C ≤ L := hK n (by omega)
  have hLp : 0 < L := hC.trans_le hL
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hHp : 1 ≤ H := Nat.sqrt_pos.mpr (by omega)
  have hsq : H^2 ≤ n := by rw [pow_two]; exact Nat.sqrt_le n
  have hhi : 2*H ≤ n := by nlinarith [show 4 ≤ n by omega]
  have hlo : (n : ℝ) ^ (((1 : ℝ) / 3) + 1/6) ≤ ((2*H:ℕ):ℝ) := by
    rw [show ((1:ℝ)/3+1/6) = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hu : n < (H+1)^2 := by rw [pow_two]; exact Nat.lt_succ_sqrt n
    exact_mod_cast hu.le.trans (Nat.pow_le_pow_left (by omega : H+1 ≤ 2*H) 2)
  let P := max 3 (Nat.floor (L^B))
  let sing : ℕ → ℝ := fun k =>
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ k),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)))
  let R (k : ℕ) := ∑ m ∈ Finset.Icc 1 k,
            ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k - m)
  let F (k : ℕ) : ℝ := |R k - (k : ℝ) * sing k| ^ 2
  let W := (Finset.Ioc n (n + 2*H)).filter (fun k : ℕ => 2 ∣ k)
  have hv : (∑ k ∈ W, F k) ≤
      C * ((2*H:ℕ):ℝ) * (n:ℝ)^2 * (L ^ (-(2:ℝ))) :=
    by
      have htmp := hPP' n (2*H) (by omega) hlo hhi
      dsimp only at htmp
      refine le_trans ?_ htmp
      apply le_of_eq
      unfold F sing W R P L
      refine Finset.sum_congr ?_ ?_
      · ext k
        simp only [Finset.mem_filter]
      · intro k _
        congr 6
        · apply Finset.prod_congr
          · ext p
            simp only [Finset.mem_filter]
          · intro p _
            rfl
        · ext p
          simp only [Finset.mem_filter]
  have hsub : D.image (fun j => n+2*j) ⊆ W := by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    have hh := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,by omega⟩,
      dvd_add (even_iff_two_dvd.mp he) (dvd_mul_right 2 j)⟩
  have hpt (j : ℕ) (hj : j ∈ D) : ((n:ℝ)/2)^2 ≤ F (n+2*j) := by
    obtain ⟨hi,hj'⟩ := Finset.mem_filter.mp hj
    have hr : R (n+2*j) ≤ (n:ℝ)/2 :=
      hN n (by omega) he j (Finset.mem_Ico.mp hi).2 hj'
    have hs : 1 ≤ sing (n+2*j) := focusSing P (n+2*j)
    have ht : (n:ℝ) ≤ ((n+2*j:ℕ):ℝ)*sing (n+2*j) :=
      (show (n:ℝ) ≤ ((n+2*j:ℕ):ℝ) by exact_mod_cast Nat.le_add_right n (2*j)).trans
        (le_mul_of_one_le_right (by positivity) hs)
    unfold F
    apply pow_le_pow_left₀ (by positivity)
    exact le_trans (by linarith only [hr, ht]) (neg_le_abs _)
  have hd : (D.card:ℝ) * ((n:ℝ)/2)^2 ≤
      C * ((2*H:ℕ):ℝ) * (n:ℝ)^2 * (L ^ (-(2:ℝ))) := by
    calc
      _ = ∑ _j ∈ D, ((n:ℝ)/2)^2 := by simp
      _ ≤ ∑ j ∈ D, F (n+2*j) := Finset.sum_le_sum hpt
      _ = ∑ k ∈ D.image (fun j => n+2*j), F k := by
        rw [Finset.sum_image (by intro a _ b _ hab; dsimp only at hab; omega)]
      _ ≤ ∑ k ∈ W, F k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => sq_nonneg _)
      _ ≤ _ := hv
  rw [Real.rpow_neg hLp.le, Real.rpow_two, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hLp 2)] at hd
  push_cast at hd
  apply le_of_mul_le_mul_right _ (mul_pos (pow_pos hn' 2) hLp)
  have ht' := mul_le_mul_of_nonneg_right (show C ≤ 2*L by linarith only [hL,hLp])
    (show 0 ≤ (H:ℝ)*(n:ℝ)^2 by positivity)
  linear_combination 4 * hd + 8 * ht'

private theorem focusLogSmall (r : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, Real.sqrt k * Real.log k ^ r ≤ (k:ℝ)/1000 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (r:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
    (show 0 < (1:ℝ)/1000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  have hx := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (Real.sqrt_nonneg (k:ℝ))
  nlinarith only [hx,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]

theorem focusBad (hremove : (letI := Classical.propDecidable;
∀ (n : ℕ), 4 ≤ n → 2 ∣ n →
  let R_lam : ℝ :=
    ∑ a ∈ Finset.Icc 1 (n - 1),
      ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (n - a);
  let R_pri : ℝ :=
    ∑ p ∈ (Finset.Icc 2 (n - 2)).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p)),
      Real.log (p : ℝ) * Real.log ((n - p : ℕ) : ℝ);
  0 ≤ R_lam - R_pri ∧ R_lam - R_pri ≤ 4 * Real.sqrt (n : ℝ) * ((Real.log (n : ℝ)) ^ 3)))
    (hcount : ∀ n j : ℕ, 40003 ≤ n → j < Nat.sqrt n →
      (((Finset.Icc 2 (n+2*j-2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card ≤
      2 * (((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card) +
      2 * Nat.sqrt n + 2)) :
    ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ j : ℕ, j < Nat.sqrt n →
      ¬ ((n:ℝ) ≤ 1000 * ((((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card):ℝ) * Real.log n ^ 2) →
      (∑ m ∈ Finset.Icc 1 (n+2*j), ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (n+2*j-m)) ≤ (n:ℝ)/2 := by
  classical
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 ((focusLogSmall 2).and (focusLogSmall 3))
  refine ⟨max N 40003, ?_⟩
  intro n hn he j hj hbad
  let k := n+2*j
  let T := (Finset.Icc 2 (k-2)).filter fun p => p.Prime ∧ (k-p).Prime
  let A := (Finset.Icc 3 (n/2)).filter fun p => p.Prime ∧ (k-p).Prime
  have hn4 : 40003 ≤ n := by omega
  have hkn : n ≤ k := by unfold k; omega
  have hk4 : 4 ≤ k := by omega
  have hke : 2 ∣ k := dvd_add (even_iff_two_dvd.mp he) (dvd_mul_right _ _)
  have hjn : j ≤ n := by have := Nat.sqrt_le_self n; omega
  have hk3 : (k:ℝ) ≤ 3*n := by exact_mod_cast (show k ≤ 3*n by unfold k; omega)
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog : Real.log k ≤ 2*Real.log n := by
    have h := Real.log_le_log hk0 (show (k:ℝ) ≤ (n:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hs : (Nat.sqrt n:ℝ) ≤ Real.sqrt k :=
    Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (by exact_mod_cast hkn))
  have hsc : 1 ≤ Real.sqrt k := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  have htc : (T.card:ℝ) ≤ 2*(A.card:ℝ) + 2*(Nat.sqrt n:ℝ) + 2 := by
    exact_mod_cast hcount n j hn4 hj
  have htc' : (T.card:ℝ) ≤ 2*(A.card:ℝ) + 4*Real.sqrt k := by linarith
  have hpair :
      (∑ p ∈ T, Real.log p * Real.log (k-p:ℕ)) ≤ (T.card:ℝ) * Real.log k ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
    rw [pow_two]
    exact mul_le_mul
      (Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast (show p ≤ k by omega)))
      (Real.log_le_log (by exact_mod_cast (show 0 < k-p by omega)) (by exact_mod_cast Nat.sub_le k p))
      (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hpair' := hpair.trans (mul_le_mul_of_nonneg_right htc' (sq_nonneg _))
  have hl2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg k) hlog 2)
    (Nat.cast_nonneg (α:=ℝ) A.card)
  change ¬ ((n:ℝ) ≤ 1000 * (A.card:ℝ) * Real.log n ^ 2) at hbad
  obtain ⟨h2,h3⟩ := hN k (by omega)
  let Tc := @Finset.filter ℕ (fun p => p.Prime ∧ (k-p).Prime)
    (fun p => Classical.propDecidable _) (Finset.Icc 2 (k-2))
  have htEq : Tc = T := by ext i; simp [Tc,T]
  have hrem := (hremove k hk4 hke).2
  change (∑ a ∈ Finset.Icc 1 (k-1), ArithmeticFunction.vonMangoldt a * ArithmeticFunction.vonMangoldt (k-a)) -
    (∑ p ∈ Tc, Real.log p * Real.log (k-p:ℕ)) ≤ 4 * Real.sqrt k * Real.log k ^ 3 at hrem
  rw [htEq] at hrem
  have heq : Finset.Icc 1 k = insert k (Finset.Icc 1 (k-1)) := by
    ext i
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  change (∑ m ∈ Finset.Icc 1 k, ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (k-m)) ≤ (n:ℝ)/2
  rw [heq,Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), Nat.sub_self, ArithmeticFunction.map_zero, mul_zero, zero_add]
  linarith only [hpair',hl2,not_le.mp hbad,h2,h3,hrem,hk3,hn3]

theorem focusProg (h : (
by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => (((W n).filter fun j => ¬ rich n j).card:ℝ) * l n ≤ 16 * (H n:ℝ))) : (
by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^2 ≤ l n → ∀ a < q,
    let J := (W n).filter fun j => j % q = a ∧ rich n j
    H n ≤ 2*q*J.card) := by
  classical
  obtain ⟨n₀,h₀,hbad⟩ := h
  have hl : Filter.Tendsto (fun n : ℕ => Real.log n) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨n₁,h₁⟩ := Filter.eventually_atTop.1 (hl.eventually (Filter.eventually_ge_atTop 4096))
  refine ⟨max n₀ n₁, h₀.trans (le_max_left _ _), ?_⟩
  intro n hn he q hq hqL a ha J
  have hn0 := (le_max_left _ _).trans hn
  have hL : 4096 ≤ Real.log n := h₁ n ((le_max_right _ _).trans hn)
  change (q:ℝ)^2 ≤ Real.log n at hqL
  have hq64 : 64 * (q:ℝ) ≤ Real.log n := by
    rcases le_total (q:ℝ) 64 with h|h
    · linarith
    · nlinarith
  have hnpos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos hnpos)
  rw [Real.log_sqrt hnpos.le] at hs
  have hr : Real.sqrt n < (Nat.sqrt n:ℝ)+1 := by
    rw [Real.sqrt_lt (by positivity) (by positivity)]
    exact_mod_cast Nat.lt_succ_sqrt' n
  have h8 : 8*q ≤ Nat.sqrt n := by
    have hu : 8*(q:ℝ) ≤ (Nat.sqrt n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) q]
    exact_mod_cast hu
  let H := Nat.sqrt n
  let rich := fun j : ℕ => (n:ℝ) ≤ 1000 *
    (((Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime).card:ℝ) * Real.log n ^ 2
  let bad := (Finset.Ico 1 H).filter fun j => ¬ rich j
  have hb : (bad.card:ℝ) * Real.log n ≤ 16 * H := hbad n hn0 he
  have hb4 : 4*q*bad.card ≤ H := by
    have hu : 4*(q:ℝ)*bad.card ≤ (H:ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hq64 (Nat.cast_nonneg (α:=ℝ) bad.card)]
    exact_mod_cast hu
  let f := fun i : ℕ => q*(i+1)+a
  let I := Finset.range (H/q-1)
  have hi : Function.Injective f := by
    intro i j h
    dsimp [f] at h
    have hj := Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel h)
    omega
  have hsub : I.image f ⊆ J ∪ bad := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hi' : i < H/q - 1 := Finset.mem_range.mp hi
    have hmem : f i ∈ Finset.Ico 1 H := by
      have hle := Nat.mul_le_mul_left q (show i+2 ≤ H/q by omega)
      have hd := Nat.mul_div_le H q
      rw [Finset.mem_Ico]
      dsimp [f]
      constructor <;> nlinarith
    have hmod : f i % q = a := by
      simp [f, Nat.add_mod, Nat.mod_eq_of_lt ha]
    by_cases hj : rich (f i)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hmem,hmod,hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hmem,hj⟩)
  have hcount := (Finset.card_le_card hsub).trans (Finset.card_union_le J bad)
  rw [Finset.card_image_of_injective _ hi, Finset.card_range] at hcount
  have hmul := Nat.mul_le_mul_left q (show H/q ≤ J.card + bad.card + 1 by omega)
  have hmod := Nat.mod_lt H hq
  have hs := Nat.mod_add_div H q
  change 8*q ≤ H at h8
  change H ≤ 2*q*J.card
  nlinarith

theorem focusReturn (h : (
by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  exact Ev fun n => ∀ q : ℕ, 0 < q → (q:ℝ)^2 ≤ l n → ∀ a < q,
    let J := (W n).filter fun j => j % q = a ∧ rich n j
    H n ≤ 2*q*J.card)) : (
by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  let miss (n : ℕ) := (S n).card = 0
  exact Ev fun n => miss n →
    let X := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ ¬ (n-x).Prime ∧
      (H n:ℝ) ≤ 4000 * (((W n).filter fun j => x ∈ A n j).card:ℝ) * l n ^ 2
    (n:ℝ) ≤ 4000 * (X.card:ℝ) * l n ^ 2) := by
  classical
  obtain ⟨n₀,h₀,hJ⟩ := h
  refine ⟨n₀,h₀,?_⟩
  intro n hn he hm
  let H := Nat.sqrt n
  let L := Real.log n
  let W := Finset.Ico 1 H
  let I := Finset.Icc 3 (n/2)
  let A := fun j : ℕ => I.filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let D := fun x : ℕ => W.filter fun j => x ∈ A j
  let rich := fun j : ℕ => (n:ℝ) ≤ 1000 * ((A j).card:ℝ) * L ^ 2
  let J := W.filter fun j => j % 1 = 0 ∧ rich j
  let X := I.filter fun x => x.Prime ∧ ¬ (n-x).Prime ∧
      (H:ℝ) ≤ 4000 * ((D x).card:ℝ) * L ^ 2
  change (n:ℝ) ≤ 4000 * (X.card:ℝ) * L ^ 2
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hH : (0:ℝ) < H := by
    exact_mod_cast (show 0 < H from Nat.sqrt_pos.mpr (by omega))
  have hlog : ((1:ℕ):ℝ)^2 ≤ L := by
    norm_num
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hn3)
  have hj : H ≤ 2*1*J.card := hJ n hn he 1 (by decide) hlog 0 (by decide)
  have hjr : (H:ℝ) ≤ 2*(J.card:ℝ) := by
    rw [mul_one] at hj
    exact_mod_cast hj
  let c := 4000 * L^2
  have hc : 0 ≤ c := by unfold c; positivity
  have hl : 2 * n * (H:ℝ) ≤ ∑ j ∈ W, c * ((A j).card:ℝ) := by
    calc
      _ ≤ (J.card:ℝ) * (4 * n) := by
        nlinarith only [mul_le_mul_of_nonneg_left hjr (Nat.cast_nonneg (α := ℝ) n)]
      _ = ∑ _j ∈ J, (4:ℝ)*n := by simp
      _ ≤ ∑ j ∈ J, c * ((A j).card:ℝ) := by
        apply Finset.sum_le_sum
        intro j hj'
        have hb : (n:ℝ) ≤ 1000 * ((A j).card:ℝ) * L ^ 2 :=
          (Finset.mem_filter.mp hj').2.2
        unfold c
        linear_combination 4 * hb
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => mul_nonneg hc (Nat.cast_nonneg _))
  have hsum : (∑ j ∈ W, c * ((A j).card:ℝ)) =
      ∑ x ∈ I, c * ((D x).card:ℝ) := by
    have e (j : ℕ) : c * ((A j).card:ℝ) = ∑ x ∈ I, if x ∈ A j then c else 0 := by
      rw [← Finset.sum_filter]
      have hfi : I.filter (fun x => x ∈ A j) = A j := by
        ext x
        rw [Finset.mem_filter]
        exact and_iff_right_of_imp (fun hx => (Finset.mem_filter.mp hx).1)
      rw [hfi]
      simp [mul_comm]
    simp_rw [e]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    simp [D,mul_comm]
  have row (x : ℕ) (hx : x ∈ I) :
      c * ((D x).card:ℝ) ≤ (H:ℝ) + (if x ∈ X then c * H else 0) := by
    by_cases hX : x ∈ X
    · simp only [hX, ite_true]
      have hd : (D x).card ≤ H := (Finset.card_filter_le _ _).trans (by
        unfold W
        rw [Nat.card_Ico]
        omega)
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hc).trans
        (le_add_of_nonneg_left hH.le)
    simp only [hX, ite_false, add_zero]
    by_cases hd : (D x).Nonempty
    · obtain ⟨j,hj'⟩ := hd
      have hp : x.Prime :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hj').2).2.1
      have hnp : ¬ (n-x).Prime := by
        intro hq
        have hb := Finset.mem_Icc.mp hx
        have hne : ((Finset.Icc 3 (n-3)).filter
            fun t => t.Prime ∧ (n-t).Prime).Nonempty :=
          ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, by omega⟩, hp, hq⟩⟩
        exact (Finset.card_pos.mpr hne).ne' hm
      apply le_of_not_ge
      intro hge
      apply hX
      refine Finset.mem_filter.mpr ⟨hx,hp,hnp,?_⟩
      unfold c at hge
      convert hge using 1
      ring
    · rw [Finset.not_nonempty_iff_eq_empty.mp hd]
      simp
  have hi : (I.card:ℝ) ≤ n := by
    have hcI : I.card ≤ n := by unfold I; rw [Nat.card_Icc]; omega
    exact_mod_cast hcI
  have hfi : I.filter (fun x => x ∈ X) = X := by
    ext x
    rw [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hx => (Finset.mem_filter.mp hx).1)
  have hu := (hl.trans_eq hsum).trans (Finset.sum_le_sum row)
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfi, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hu
  apply le_of_mul_le_mul_right _ hH
  unfold c at hu
  linarith only [hu, mul_le_mul_of_nonneg_right hi hH.le]



theorem Conjectures.Goldbach.FocusCompositeReturnDensity : (by
  classical
  let Ev (P : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → P n
  let H (n : ℕ) := Nat.sqrt n
  let l (n : ℕ) := Real.log n
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let W (n : ℕ) := Finset.Ico 1 (H n)
  let A (n j : ℕ) := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ (n+2*j-x).Prime
  let rich (n j : ℕ) := (n:ℝ) ≤ 1000 * ((A n j).card:ℝ) * l n ^ 2
  let miss (n : ℕ) := (S n).card = 0
  exact Ev fun n => miss n →
    let X := (Finset.Icc 3 (n/2)).filter fun x => x.Prime ∧ ¬ (n-x).Prime ∧
      (H n:ℝ) ≤ 4000 * (((W n).filter fun j => x ∈ A n j).card:ℝ) * l n ^ 2
    (n:ℝ) ≤ 4000 * (X.card:ℝ) * l n ^ 2) := by
  exact focusReturn (focusProg (focusVariance Conjectures.Goldbach.PerelliPintz1993WeightedGoldbachShortIntervalL2 (focusBad Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval focusCount)))
