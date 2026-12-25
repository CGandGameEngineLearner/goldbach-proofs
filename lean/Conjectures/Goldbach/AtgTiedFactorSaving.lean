import Mathlib
import Conjectures.Goldbach.KcOmegaTwoLinearSieve

open Finset Real Filter
noncomputable section
namespace TiedBudget

lemma identify {m : ℕ} (hm : 1 < m) (h : m.primeFactorsList.length = 3)
    (ht : (m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)) = 3) :
    ∃ a q : ℕ, a.Prime ∧ q.Prime ∧ a = m.minFac ∧ a ≤ q ∧ m = a*q^2 := by
  obtain ⟨a,b,q,e⟩ : ∃ a b q, m.primeFactorsList = [a,b,q] := by
    generalize m.primeFactorsList = s at h ⊢
    match s with
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at h
    | [a,b,q] => exact ⟨a,b,q,rfl⟩
  have ha : Nat.Prime a := Nat.prime_of_mem_primeFactorsList (n:=m) (by simp [e])
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (n:=m) (by simp [e])
  have hd := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  rw [e,List.prod_cons,List.prod_cons,List.prod_singleton] at hd
  have hs := Nat.primeFactorsList_sorted m
  rw [e] at hs
  have hab := (List.sortedLE_cons.mp hs).1 b (by simp)
  have hbq := (List.sortedLE_cons.mp (List.sortedLE_cons.mp hs).2).1 q (by simp)
  have heq : a = m.minFac := by
    apply le_antisymm
    · have u : m.minFac ∈ m.primeFactorsList :=
        (Nat.mem_primeFactorsList (by omega : m ≠ 0)).mpr
          ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m⟩
      simp [e] at u
      omega
    · exact Nat.minFac_le_of_dvd ha.two_le ⟨b*q,hd.symm⟩
  have hlast : m.minFac*q^2 ≤ m := by
    by_contra np
    rw [e] at ht
    simp only [List.countP_cons,List.countP_nil,decide_eq_true_eq,if_neg np] at ht
    split_ifs at ht <;> omega
  rw [← heq,← hd,sq] at hlast
  have l := Nat.le_of_mul_le_mul_left hlast ha.pos
  have qa : q ≤ b := Nat.le_of_mul_le_mul_right l hq.pos
  have bq := le_antisymm hbq qa
  exact ⟨a,q,ha,hq,heq,hab.trans hbq,by rw [bq] at hd;rw [sq];exact hd.symm⟩

structure Witness (n p a q : ℕ) : Prop where
  hprime : p.Prime
  aprime : a.Prime
  qprime : q.Prime
  rough : n < a^5
  order : a ≤ q
  same : n = p + a*q^2
  cop : (q^2).Coprime n

lemma witness {n p : ℕ} (hp : p.Prime) (h : n < 3*p) (hm : 1 < n-p)
    (ht : n < (n-p).minFac^5) (ho : (n-p).primeFactorsList.length = 3)
    (hc : ((n-p).primeFactorsList.countP fun q => decide ((n-p).minFac*q^2 ≤ n-p)) = 3) :
    ∃ a q, Witness n p a q := by
  obtain ⟨a,q,ha,hq,rfl,hb,prod⟩ := identify hm ho hc
  have he : n = p + (n-p).minFac*q^2 := by omega
  have h2 : 2*q ≤ (n-p).minFac*q^2 :=
    Nat.mul_le_mul ha.two_le (Nat.le_self_pow (by decide) q)
  refine ⟨_,q,hp,ha,hq,ht,hb,he,Nat.Coprime.pow_left 2 (hq.coprime_iff_not_dvd.mpr ?_)⟩
  intro d
  have u : q ∣ n-p := by rw [prod];exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have z : q ∣ p := by
    have hh := Nat.dvd_sub d u
    rwa [Nat.sub_sub_self (show p ≤ n by omega)] at hh
  rcases (Nat.dvd_prime hp).mp z with u | u
  · exact hq.ne_one u
  · omega

lemma primeMass {S : Finset ℕ} {X : ℝ} (hX : 0 ≤ X) (p : ∀ q ∈ S, Nat.Prime q)
    (h : ∀ q ∈ S, (q:ℝ) ≤ X) : ∑ q ∈ S, log q ≤ log 4 * X := by
  apply le_trans _ (Chebyshev.theta_le_log4_mul_x hX)
  unfold Chebyshev.theta
  apply sum_le_sum_of_subset_of_nonneg
  · intro q hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(p q hq).pos,Nat.le_floor (h q hq)⟩,p q hq⟩
  · intro q hq _
    exact log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.one_le)

lemma tailMass (S : Finset ℕ) (p : ∀ q ∈ S, Nat.Prime q)
    (X : ℝ) (hx : 0 < X) (gt : ∀ q ∈ S, X < (q:ℝ)) :
    ∑ q ∈ S, log q / (q:ℝ)^2 ≤ 4*log 4/X := by
  have log4 : 0 < log 4 := log_pos (by norm_num)
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · rw [h,sum_empty]; positivity
    let a := S.min' h
    have ha : a ∈ S := min'_mem _ _
    have xa := gt a ha
    have ap := hx.trans xa
    let L := S.filter fun q : ℕ => (q:ℝ) ≤ 2*a
    let H := S.filter fun q : ℕ => ¬(q:ℝ) ≤ 2*a
    have sh : H ⊂ S := by
      refine ⟨filter_subset _ _,fun bad => (mem_filter.mp (bad ha)).2 ?_⟩
      linarith
    have upper := ih H sh (fun q u => p q (mem_filter.mp u).1) (2*a) (by positivity)
      (fun q u => lt_of_not_ge (mem_filter.mp u).2)
    have lower : ∑ q ∈ L, log q / (q:ℝ)^2 ≤ log 4 * (2*a) / (a:ℝ)^2 := by
      apply le_trans _ (div_le_div_of_nonneg_right
        (primeMass (S:=L) (by positivity : (0:ℝ) ≤ 2*a)
          (fun q u => p q (mem_filter.mp u).1) (fun q u => (mem_filter.mp u).2)) (sq_nonneg _))
      rw [sum_div]
      apply sum_le_sum
      intro q uq
      have v := (mem_filter.mp uq).1
      have aq : (a:ℝ) ≤ q := by exact_mod_cast (min'_le S q v)
      exact div_le_div_of_nonneg_left (log_nonneg (by exact_mod_cast (p q v).one_le))
        (by positivity) (by gcongr)
    rw [← sum_filter_add_sum_filter_not S (fun q : ℕ => (q:ℝ) ≤ 2*a)]
    apply (add_le_add lower upper).trans
    apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*log 4) hx xa.le)
    field_simp
    <;> linarith

def cap (n q : ℕ) := min (q:ℝ) (n/(q:ℝ)^2)

lemma totalMass (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (p : ∀ q ∈ S, Nat.Prime q) :
    ∑ q ∈ S, log q * cap n q ≤ 5*log 4*(n:ℝ)^((2:ℝ)/3) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  let X := (n:ℝ)^((1:ℝ)/3)
  have xp : 0 < X := by unfold X;positivity
  let L := S.filter fun q : ℕ => (q:ℝ) ≤ X
  let H := S.filter fun q : ℕ => ¬(q:ℝ) ≤ X
  have low : ∑ q ∈ L, log q * cap n q ≤ log 4 * X * X := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (primeMass (S:=L) xp.le
      (fun q h => p q (mem_filter.mp h).1) (fun q h => (mem_filter.mp h).2)) xp.le)
    rw [sum_mul]
    exact sum_le_sum fun q h => mul_le_mul_of_nonneg_left
      ((min_le_left ..).trans (mem_filter.mp h).2)
      (log_nonneg (by exact_mod_cast (p q (mem_filter.mp h).1).one_le))
  have high : ∑ q ∈ H, log q * cap n q ≤ 4*log 4/X*n := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (tailMass H
      (fun q h => p q (mem_filter.mp h).1) X xp
      (fun q h => lt_of_not_ge (mem_filter.mp h).2)) np.le)
    rw [sum_mul]
    apply sum_le_sum
    intro q h
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right ..)
      (log_nonneg (by exact_mod_cast (p q (mem_filter.mp h).1).one_le)))
    apply le_of_eq
    ring
  have e : X * X = (n:ℝ)^((2:ℝ)/3) := by
    unfold X; rw [← Real.rpow_add np];norm_num
  have en : X*X*X = (n:ℝ) := by
    unfold X; rw [← Real.rpow_add np,← Real.rpow_add np];norm_num
  rw [← sum_filter_add_sum_filter_not S (fun q : ℕ => (q:ℝ) ≤ X)]
  apply (add_le_add low high).trans
  rw [← e]
  apply le_of_eq
  field_simp
  <;> linear_combination -4*en

def sing (n : ℕ) := ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

lemma sing_nonneg (n : ℕ) : 0 ≤ sing n := by
  apply prod_nonneg
  intro p h
  have hp : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp h).2
  exact div_nonneg (by linarith) (by linarith)

lemma sing_two {q : ℕ} (hq : Nat.Prime q) : sing (q^2) ≤ 2 := by
  unfold sing
  rw [Nat.primeFactors_prime_pow (by decide) hq]
  by_cases h : 2 < q
  · simp only [filter_singleton,h,if_true,prod_singleton]
    have u : (3:ℝ) ≤ q := by exact_mod_cast h
    exact (div_le_iff₀ (by linarith : (0:ℝ) < q-2)).mpr (by linarith)
  · rw [filter_singleton,if_neg h,prod_empty];norm_num

def line (n q : ℕ) := (Finset.range (⌊cap n q⌋₊ + 1)).filter (fun a =>
  Nat.Prime a ∧ Nat.Prime (Int.toNat ((n:ℤ) + (-1:ℤ) * ((q^2:ℕ):ℤ) * (a:ℤ))))

lemma lower {n p a q : ℕ} (w : Witness n p a q) : (a:ℝ) ≤ cap n q := by
  have pos : (0:ℝ) < q := by exact_mod_cast w.qprime.pos
  refine le_min (by exact_mod_cast w.order) ((le_div_iff₀ (by positivity)).mpr ?_)
  exact_mod_cast (by have := w.same;omega : a*q^2 ≤ n)

lemma toLine {n p a q : ℕ} (w : Witness n p a q) : a ∈ line n q := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (lower w))),
    w.aprime,?_⟩
  have e : (n:ℤ) + (-1:ℤ) * ((q^2:ℕ):ℤ) * (a:ℤ) = p := by
    have b : (n:ℤ) = (p:ℤ)+(a:ℤ)*((q^2:ℕ):ℤ) := by exact_mod_cast w.same
    linear_combination b
  rw [e,Int.toNat_natCast]
  exact w.hprime

lemma sieveBound (siev : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sstar : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let rho : ℕ → ℝ := fun e => ∏ p ∈ e.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ (e : ℕ) (b : ℤ) (σ : ℤ), 1 ≤ e → b ≠ 0 → Nat.Coprime e (Int.natAbs b) → Even (b * (e:ℤ)) → (σ = 1 ∨ σ = -1) →
        (((Finset.range (Nat.floor X + 1)).filter (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + σ * (e:ℤ) * (q:ℤ))))).card : ℝ) ≤ (4 + ε) * Sstar b * rho e * X / (Real.log X)^2)) :
    ∃ K X₀ : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n → Even n → ∀ q : ℕ, Nat.Prime q →
      (q^2).Coprime n → X₀ ≤ cap n q →
      ((line n q).card:ℝ) ≤ K * sing n * cap n q / log (cap n q)^2 := by
  let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
  obtain ⟨X₀,hs⟩ := siev 1 zero_lt_one
  refine ⟨20*(|C₂|+1),X₀,by positivity,?_⟩
  intro n hn he q hq hc hx
  have ep : 1 ≤ q^2 := pow_pos hq.pos _
  have e : Even ((n:ℤ) * ((q^2:ℕ):ℤ)) := by
    apply Even.mul_right
    obtain ⟨i,rfl⟩ := he
    exact ⟨i,by simp⟩
  have h := hs (cap n q) hx (q^2) n (-1) ep (by omega) (by simpa using hc) e (Or.inr rfl)
  change ((line n q).card:ℝ) ≤ (4+1)*(2*C₂*sing n)*sing (q^2)*cap n q/log (cap n q)^2 at h
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) (sq_nonneg _))
  · have a : C₂ * sing (q^2) ≤ (|C₂|+1)*2 :=
      mul_le_mul (by linarith [le_abs_self C₂]) (sing_two hq) (sing_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a (sing_nonneg n)]
  · unfold cap
    exact le_min (by positivity) (by positivity)

lemma spend {n p a q : ℕ} (w : Witness n p a q) (hn : 1 < n)
    (K : ℝ) (hk : 0 < K)
    (h : ((line n q).card:ℝ) ≤ K * sing n * cap n q / log (cap n q)^2) :
    ((line n q).card:ℝ) * log n^3 ≤ (125*K*sing n)*(log q*cap n q) := by
  have ap : (1:ℝ) < a := by exact_mod_cast w.aprime.one_lt
  have np : (1:ℝ) < n := by exact_mod_cast hn
  have xp := ap.trans_le (lower w)
  have xl := log_pos xp
  have xp' := zero_lt_one.trans xp
  have h' : log n ≤ 5 * log (cap n q) := by
    have b : (n:ℝ) ≤ cap n q ^ 5 :=
      le_trans (by exact_mod_cast w.rough.le : (n:ℝ) ≤ (a:ℝ)^5)
        (pow_le_pow_left₀ (by positivity) (lower w) 5)
    have t := Real.log_le_log (zero_lt_one.trans np) b
    rwa [Real.log_pow,Nat.cast_ofNat] at t
  have ql : log (cap n q) ≤ log q := log_le_log xp' (min_le_left ..)
  have l3 : log n ^ 3 ≤ 125*log (cap n q)^2 * log q := by
    calc
      _ ≤ (5*log (cap n q))^3 := pow_le_pow_left₀ (log_pos np).le h' 3
      _ = 125*log (cap n q)^2 * log (cap n q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ql (by positivity)
  have hl := (le_div_iff₀ (by positivity : 0 < log (cap n q)^2)).mp h
  calc
    _ ≤ ((line n q).card:ℝ) * (125*log (cap n q)^2*log q) :=
      mul_le_mul_of_nonneg_left l3 (by positivity)
    _ = ((line n q).card*log (cap n q)^2)*(125*log q) := by ring
    _ ≤ (K*sing n*cap n q)*(125*log q) :=
      mul_le_mul_of_nonneg_right hl (mul_nonneg (by norm_num) (xl.le.trans ql))
    _ = _ := by ring

lemma group {n : ℕ} (S : Finset ℕ) (a q : ℕ → ℕ)
    (w : ∀ p ∈ S, Witness n p (a p) (q p)) (j : ℕ) :
    (S.filter fun p => q p = j).card ≤ (line n j).card := by
  apply card_le_card_of_injOn a
  · intro p hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    exact e ▸ toLine (w p h)
  · intro b hb c hc e
    obtain ⟨h1,h2⟩ := mem_filter.mp hb
    obtain ⟨h3,h4⟩ := mem_filter.mp hc
    have x := (w b h1).same
    have y := (w c h3).same
    rw [e,h2] at x
    rw [h4] at y
    omega

lemma combine {n : ℕ} (hn : 1 < n) (he : Even n)
    (K X₀ : ℝ) (hk : 0 < K) (H : ℕ) (hh : X₀ < H) (high : H^5 ≤ n)
    (g : ∀ q : ℕ, Nat.Prime q → (q^2).Coprime n → X₀ ≤ cap n q →
      ((line n q).card:ℝ) ≤ K * sing n * cap n q / log (cap n q)^2)
    (S : Finset ℕ) (a q : ℕ → ℕ) (w : ∀ p ∈ S, Witness n p (a p) (q p)) :
    (S.card:ℝ) * log n ^ 3 ≤ (625*K*log 4) * (n:ℝ)^((2:ℝ)/3) * sing n := by
  have l : 0 ≤ log n := log_nonneg (by exact_mod_cast hn.le)
  have up (j : ℕ) (hj : j ∈ S.image q) :
      ((S.filter fun p => q p = j).card:ℝ) * log n^3 ≤ (125*K*sing n)*(log j*cap n j) := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    have t := w p hp
    have small : H ≤ a p := by
      by_contra! z
      exact (not_le.mpr t.rough) ((Nat.pow_le_pow_left z.le 5).trans high)
    have hs : X₀ ≤ cap n (q p) :=
      le_trans hh.le (le_trans (by exact_mod_cast small : (H:ℝ) ≤ a p) (lower t))
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast group S a q w (q p) :
       ((S.filter fun u => q u = q p).card:ℝ) ≤ (line n (q p)).card) (by positivity :
        0 ≤ log n ^ 3)).trans (spend t hn K hk (g (q p) t.qprime t.cop hs))
  have lsum := sum_le_sum up
  rw [← sum_mul,← mul_sum,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter] at lsum
  have e : (S.filter fun p => q p ∈ S.image q) = S :=
    filter_true_of_mem (fun p hp => mem_image_of_mem q hp)
  rw [e] at lsum
  have sg := sing_nonneg n
  have gq (j : ℕ) (hj : j ∈ S.image q) : Nat.Prime j := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact (w p hp).qprime
  exact lsum.trans ((mul_le_mul_of_nonneg_left (totalMass n (by omega) _ gq)
    (by positivity : 0 ≤ 125*K*sing n)).trans (le_of_eq (by ring)))

end TiedBudget
end

theorem Conjectures.Goldbach.AtgTiedFactorSaving : (
by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let om (m : ℕ) := m.primeFactorsList.length
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let loss (n : ℕ) := ((T n).filter fun p => ad (n-p) = 3).card
  exact ∃ C : ℝ, 0 < C ∧ Ev fun n => (loss n:ℝ) * l n ^ 3 ≤ C * (n:ℝ)^((2:ℝ)/3) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
) := by
  classical
  intro Ev W R P l om ad T loss
  obtain ⟨K,X₀,hk,g⟩ := TiedBudget.sieveBound Conjectures.Goldbach.KcOmegaTwoLinearSieve
  obtain ⟨H,hH⟩ := exists_nat_gt X₀
  have lp : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨625*K*Real.log 4,by positivity,H^5+40003,by omega,?_⟩
  intro n hn he
  let S := (T n).filter fun p => ad (n-p) = 3
  have ws (p : ℕ) (hp : p ∈ S) : ∃ a q, TiedBudget.Witness n p a q := by
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    obtain ⟨h3,h4⟩ := mem_filter.mp h1
    obtain ⟨h5,h6⟩ := mem_filter.mp h3
    obtain ⟨h7,h8,h9⟩ := mem_filter.mp h5
    exact TiedBudget.witness h6 (mem_filter.mp h7).2.1 h8 h9 h4 h2
  choose! a q hw using ws
  exact TiedBudget.combine (by omega : 1 < n) he K X₀ hk H hH
    (by omega) (g n (by omega) he) S a q hw
