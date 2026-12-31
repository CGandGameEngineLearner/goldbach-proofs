import Conjectures.TriangleLogSaving.Gr05.Defs

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace Crown

open scoped Topology


-- General weighted form of the pairing argument in our earlier GU06.
def qr (s : Finset ℕ) := ∏ p ∈ s, p
def tiny (P : Finset ℕ) (k : ℕ) := P.powerset.filter fun s => s.card ≤ k
def costT (P : Finset ℕ) := ∏ p ∈ P, (1+2/(p:ℝ))

private def sg (k n : ℕ) : ℂ := if n < k then (-1)^n else 0

private lemma pair_bound (A : Finset ℕ) (k : ℕ) (hk : 0 < k) :
    ‖(∑ s ∈ A.powerset, sg k s.card) - (if A = ∅ then 1 else 0)‖ ≤
      ∑ s ∈ A.powerset, if s.card = k then (1:ℝ) else 0 := by
  by_cases ha : A = ∅
  · simp [ha, sg,hk]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr ha
  rw [ite_eq_right ha, sub_zero, ← insert_erase hx, sum_powerset_insert (notMem_erase _ _),
    sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s hs => ?_)
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) (notMem_erase _ _))]
  by_cases h : s.card+1 < k
  · simp [sg,h,show s.card < k by omega,pow_succ]
    split_ifs <;> norm_num
  by_cases h' : s.card < k
  · simp [sg,h',show s.card+1=k by omega, norm_pow]
    split_ifs <;> norm_num
  simp [sg,h,h']
  split_ifs <;> norm_num

private lemma paired (I P : Finset ℕ) (bad : ℕ → ℕ → Prop) (k : ℕ) (hk : 0 < k)
    (f : ℕ → ℂ) :
    let J := fun s : Finset ℕ => I.filter fun i => ∀ p ∈ s, bad i p
    ‖(∑ s ∈ P.powerset, sg k s.card * ∑ i ∈ J s, f i) -
        ∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), f i‖ ≤
    ∑ s ∈ P.powerset, if s.card = k then ∑ i ∈ J s, ‖f i‖ else (0:ℝ) := by
  dsimp only
  have e (s : Finset ℕ) : (if s.card = k then ∑ i ∈ I.filter (fun i => ∀ p ∈ s, bad i p), ‖f i‖ else (0:ℝ)) =
      ∑ i ∈ I, if ∀ p ∈ s, bad i p then (if s.card = k then ‖f i‖ else 0) else 0 := by
    by_cases h : s.card = k <;> simp [h, sum_filter]
  simp only [e]
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm, ← sum_sub_distrib, sum_comm (s := P.powerset)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  let A := P.filter (bad i)
  have hset : P.powerset.filter (fun s => ∀ p ∈ s, bad i p) = A.powerset := by
    ext s; simp only [A, mem_filter, mem_powerset, subset_iff]; grind
  have hn : (∀ p ∈ P, ¬bad i p) ↔ A = ∅ := by simp [A,filter_eq_empty_iff]
  rw [← sum_filter, ← sum_filter, hset, ← sum_mul]
  simp only [hn]
  simpa only [← norm_mul,sub_mul,ite_mul,one_mul,zero_mul,sum_mul] using
    mul_le_mul_of_nonneg_right (pair_bound A k hk) (norm_nonneg (f i))


theorem tiny_le {P : Finset ℕ} {y k : ℕ} (hy : 1 ≤ y) (hp : P ⊆ y.primesLE)
    {s : Finset ℕ} (hs : s ∈ tiny P k) : 0 < qr s ∧ qr s ≤ y^k ∧ s ⊆ y.primesLE := by
  obtain ⟨a,c⟩ := mem_filter.mp hs
  have h := (mem_powerset.mp a).trans hp
  refine ⟨prod_pos (fun p hp => (Nat.prime_of_mem_primesLE (h hp)).pos), ?_, h⟩
  calc
    _ ≤ ∏ _p ∈ s, y := prod_le_prod (fun p hp => Nat.le_of_mem_primesLE (h hp))
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right hy c

theorem tiny_card {P : Finset ℕ} {y k : ℕ} (hy : 1 ≤ y) (hp : P ⊆ y.primesLE) :
    (tiny P k).card ≤ y^k := by
  have inj (s : Finset ℕ) (hs : s ∈ tiny P k) : (qr s).primeFactors = s :=
    Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primesLE ((tiny_le hy hp hs).2.2 h)
  suffices (tiny P k).card ≤ (Icc 1 (y^k)).card by simpa using this
  exact card_le_card_of_injOn qr (fun s hs => mem_Icc.mpr ⟨(tiny_le hy hp hs).1,
    (tiny_le hy hp hs).2.1⟩)
    (fun s hs t ht e => (inj s hs).symm.trans ((congrArg Nat.primeFactors e).trans (inj t ht)))

private lemma majorize (n k q : ℕ) (A S : ℂ) (M B C D : ℝ) (ha : ‖A‖ ≤ B)
    (hc : 0 ≤ C) (_hd : 0 ≤ D)
    (h : n ≤ k → ‖S - A/q‖ ≤ C/q+D ∧ M ≤ B/q+D) :
    (if n=k then M else 0) + ‖sg k n * S - (-1)^n * (A/q)‖ ≤
      (C+2*B/2^k)*(2^n/(q:ℝ)) + (if n ≤ k then D else 0) := by
  have hb := le_trans (norm_nonneg _) ha
  have h1 : (1:ℝ) ≤ 2^n := one_le_pow₀ (by norm_num)
  have h2 (hk : k ≤ n) : 2*B/(q:ℝ) ≤ 2*B/2^k*(2^n/(q:ℝ)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  rw [mul_div_assoc] at h2
  rcases lt_trichotomy n k with hn|rfl|hn
  · rw [sg, ite_eq_right (ne_of_lt hn), ite_eq_left hn, ite_eq_left hn.le, zero_add, ← mul_sub]
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    apply (h hn.le).1.trans
    gcongr
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity))
      (le_mul_of_one_le_right (by positivity) h1)) (by positivity)
  · simp only [sg,lt_self_iff_false, ite_false, ite_true, le_refl, zero_mul, zero_sub,
      norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul, norm_div, Complex.norm_natCast]
    rw [add_mul]
    linarith [(h le_rfl).2, h2 le_rfl, div_le_div_of_nonneg_right ha (Nat.cast_nonneg q),
      show 0 ≤ C*(2^n/(q:ℝ)) by positivity]
  · simp only [sg,not_lt_of_ge hn.le,ite_false, ne_of_gt hn, not_le_of_gt hn,
      zero_mul, zero_sub, norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul,
      norm_div, Complex.norm_natCast, zero_add,add_zero]
    rw [add_mul]
    linarith [h2 hn.le, div_le_div_of_nonneg_right ha (Nat.cast_nonneg q),
      show 0 ≤ B/(q:ℝ) by positivity, show 0 ≤ C*(2^n/(q:ℝ)) by positivity]


def den (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

theorem sieve (I P : Finset ℕ) (bad : ℕ → ℕ → Prop) (k : ℕ) (hk : 0 < k)
    (f : ℕ → ℂ) (A : ℂ) (B C D : ℝ) (ha : ‖A‖ ≤ B)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h : ∀ s ∈ tiny P k, let J := I.filter fun i => ∀ p ∈ s, bad i p
      ‖(∑ i ∈ J, f i) - A/(qr s)‖ ≤ C/(qr s)+D ∧ (∑ i ∈ J, ‖f i‖) ≤ B/(qr s)+D) :
    ‖(∑ i ∈ I.filter (fun i => ∀ p ∈ P, ¬bad i p), f i) - A * (den P:ℂ)‖ ≤
      (C+2*B/2^k)*costT P + (tiny P k).card*D := by
  let J := fun s : Finset ℕ => I.filter fun i => ∀ p ∈ s, bad i p
  have hD : A * (den P:ℂ) = ∑ s ∈ P.powerset, (-1)^s.card * (A/(qr s)) := by
    simp only [den, sub_eq_add_neg, prod_one_add, prod_neg, prod_div_distrib,
      prod_const_one, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_div, mul_sum, qr,
      Nat.cast_prod, Complex.ofReal_prod, Complex.ofReal_natCast]
    apply sum_congr rfl
    intros
    ring
  have hT : costT P = ∑ s ∈ P.powerset, 2^s.card/(qr s:ℝ) := by
    simp only [costT, prod_one_add, prod_div_distrib, prod_const, qr, Nat.cast_prod]
  have hK : (tiny P k).card*D = ∑ s ∈ P.powerset, if s.card ≤ k then D else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  rw [hD,hT,hK]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ s ∈ P.powerset,
    sg k s.card * ∑ i ∈ J s, f i) _).trans ?_
  rw [norm_sub_rev, ← sum_sub_distrib]
  refine (add_le_add (paired I P bad k hk f) (norm_sum_le _ _)).trans ?_
  rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun s hs => majorize _ _ _ A _ _ B C D ha hc hd
    (fun hsk => h s (mem_filter.mpr ⟨hs,hsk⟩))

end Crown
