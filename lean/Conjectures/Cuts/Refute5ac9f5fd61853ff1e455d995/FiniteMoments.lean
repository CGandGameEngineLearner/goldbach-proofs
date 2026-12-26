import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Core
import Conjectures.Cuts.Refute5ac9f5fd61853ff1e455d995.Counting

noncomputable section
open scoped Classical
open Finset

namespace BH01

abbrev Sample (B : Blocks) (s : Finset ℕ) :=
  ∀ j : s, {p // p ∈ cell B j.val}

private lemma av_cell (B : Blocks) (j : ℕ) : (cell B j).Nonempty := by
  by_contra! h
  have hm : 1 ≤ ∑ p ∈ cell B j, q p := B.mass_lo j
  simp [h] at hm
  linarith

def draw (B : Blocks) (s : Finset ℕ) (z : Sample B s) (j : ℕ) : ℕ :=
  if hj : j ∈ s then (z ⟨j,hj⟩).val else (av_cell B j).choose

theorem draw_valid (B : Blocks) (s : Finset ℕ) (z : Sample B s) : Valid B (draw B s z) := by
  intro j
  unfold draw
  split
  · exact (z _).property
  · exact (av_cell B j).choose_spec

def pw (B : Blocks) (s : Finset ℕ) (z : Sample B s) : ℝ :=
  ∏ j : s, prob B j.val (z j).val

theorem pw_nonneg (B : Blocks) (s : Finset ℕ) (z : Sample B s) : 0 ≤ pw B s z := by
  refine prod_nonneg (fun j _ => div_nonneg ?_ ?_)
  · unfold q; positivity
  · exact zero_le_one.trans (B.mass_lo j.val)

theorem av_prob_sum (B : Blocks) (j : ℕ) : (∑ p ∈ cell B j, prob B j p) = 1 := by
  have hm : 1 ≤ S B j := B.mass_lo j
  simp only [prob, ← sum_div]
  exact div_self (zero_lt_one.trans_le hm).ne'

theorem pw_sum (B : Blocks) (s : Finset ℕ) : (∑ z : Sample B s, pw B s z) = 1 := by
  unfold pw
  rw [← Fintype.prod_sum (κ := fun j : s => {p // p ∈ cell B j.val})
    (fun j p => prob B j.val p.val)]
  refine prod_eq_one (fun j _ => ?_)
  change (∑ p ∈ (cell B j.val).attach, prob B j.val p.val) = 1
  rw [sum_attach]
  exact av_prob_sum B j.val

def av (B : Blocks) (s : Finset ℕ) (f : (ℕ → ℕ) → ℝ) : ℝ :=
  ∑ z : Sample B s, pw B s z * f (draw B s z)

theorem av_const (B : Blocks) (s : Finset ℕ) (c : ℝ) : av B s (fun _ => c) = c := by
  rw [av, ← sum_mul, pw_sum, one_mul]

theorem av_congr {B : Blocks} {s : Finset ℕ} {f g : (ℕ → ℕ) → ℝ}
    (h : ∀ z, Valid B z → f z = g z) : av B s f = av B s g :=
  sum_congr rfl fun z _ => congrArg (pw B s z * ·) (h _ (draw_valid B s z))

theorem av_mono {B : Blocks} {s : Finset ℕ} {f g : (ℕ → ℕ) → ℝ}
    (h : ∀ z, Valid B z → f z ≤ g z) : av B s f ≤ av B s g :=
  sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h _ (draw_valid B s z)) (pw_nonneg B s z)

theorem av_sum {ι : Type} (B : Blocks) (s : Finset ℕ) (S : Finset ι)
    (f : (ℕ → ℕ) → ι → ℝ) :
    av B s (fun z => ∑ i ∈ S, f z i) = ∑ i ∈ S, av B s (fun z => f z i) := by
  simp only [av, mul_sum]
  rw [sum_comm]

theorem av_add (B : Blocks) (s : Finset ℕ) (f g : (ℕ → ℕ) → ℝ) :
    av B s (fun z => f z + g z) = av B s f + av B s g := by
  simp only [av, mul_add, sum_add_distrib]

theorem av_sub (B : Blocks) (s : Finset ℕ) (f g : (ℕ → ℕ) → ℝ) :
    av B s (fun z => f z - g z) = av B s f - av B s g := by
  simp only [av, mul_sub, sum_sub_distrib]

theorem av_cmul (B : Blocks) (s : Finset ℕ) (c : ℝ) (f : (ℕ → ℕ) → ℝ) :
    av B s (fun z => c * f z) = c * av B s f := by
  rw [av, av, mul_sum]
  exact sum_congr rfl fun z _ => mul_left_comm _ _ _

theorem av_mul (B : Blocks) (s : Finset ℕ) (f : (ℕ → ℕ) → ℝ) (c : ℝ) :
    av B s (fun z => f z * c) = av B s f * c := by
  simp only [av, sum_mul, mul_assoc]

theorem av_nonneg {B : Blocks} {s : Finset ℕ} {f : (ℕ → ℕ) → ℝ}
    (h : ∀ z, Valid B z → 0 ≤ f z) : 0 ≤ av B s f :=
  sum_nonneg fun z _ => mul_nonneg (pw_nonneg B s z) (h _ (draw_valid B s z))

theorem av_jensen (B : Blocks) (s : Finset ℕ) (f : (ℕ → ℕ) → ℝ) (k : ℕ) :
    |av B s f|^k ≤ av B s (fun z => |f z|^k) := by
  have h : |av B s f| ≤ av B s (fun z => |f z|) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine sum_congr rfl (fun z _ => ?_)
    rw [abs_mul, abs_of_nonneg (pw_nonneg B s z)]
  exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans
    (Real.pow_arith_mean_le_arith_mean_pow univ (pw B s) (fun z => |f (draw B s z)|)
      (fun z _ => pw_nonneg B s z) (pw_sum B s) (fun _ _ => abs_nonneg _) k)

end BH01

end

noncomputable section
open scoped Classical
open Finset

namespace BH01

private lemma mom_choose (k j : ℕ) :
    (2*k).choose (2*j) ≤ (2*k)^j * k.choose j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2*j + 2 by omega]
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*j + 2 by omega)
    calc
      _ ≤ (2*k).choose (2*j+2) * (2*j+2) * (2*j+1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      _ = (2*k).choose (2*j) * (2 * (k-j)) * (2*k-(2*j+1)) := by
        rw [Nat.choose_succ_right_eq (2*k) (2*j+1), mul_right_comm,
          Nat.choose_succ_right_eq, Nat.mul_sub 2 k j]
      _ ≤ ((2*k)^j * k.choose j) * (2 * (k-j)) * (2*k) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ ih) (Nat.sub_le _ _)
      _ = (2*k)^(j+1) * (k.choose j * (k-j)) * 2 := by ring
      _ = _ := by
        rw [← Nat.choose_succ_right_eq]
        ring

private lemma mom_even_pairs (f : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ range (2*k), f i) = ∑ j ∈ range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2*k + 2 by omega, sum_range_succ, sum_range_succ f,
      ih, sum_range_succ, add_assoc]

private def mom_term (x y : ℝ) (k i : ℕ) : ℝ :=
  y^i * x^(2*k-i) * ((2*k).choose i : ℝ) + (-y)^i * x^(2*k-i) * ((2*k).choose i : ℝ)

private lemma mom_term_pair (x y : ℝ) (k j : ℕ) :
    mom_term x y k (2*j) + mom_term x y k (2*j+1) =
      2 * ((y^2)^j * (x^2)^(k-j) * ((2*k).choose (2*j) : ℝ)) := by
  unfold mom_term
  rw [pow_succ y, pow_succ (-y), ← Nat.mul_sub, pow_mul y, pow_mul (-y), neg_sq,
    pow_mul x]
  ring

private lemma mom_expand (x y : ℝ) (k : ℕ) :
    (x+y)^(2*k) + (x-y)^(2*k) =
      2 * ∑ j ∈ range (k+1), (y^2)^j * (x^2)^(k-j) * ((2*k).choose (2*j) : ℝ) := by
  have hp : mom_term x y k (2*k+1) = 0 := by
    simp [mom_term]
  calc
    _ = (y+x)^(2*k) + (-y+x)^(2*k) := by
      rw [add_comm x y, sub_eq_add_neg, add_comm x (-y)]
    _ = ∑ i ∈ range (2*k+1), mom_term x y k i := by
      rw [add_pow, add_pow, ← sum_add_distrib]
      rfl
    _ = ∑ i ∈ range (2*(k+1)), mom_term x y k i := by
      rw [show 2*(k+1) = 2*k+2 by omega, sum_range_succ _ (2*k+1), hp, add_zero]
    _ = _ := by
      rw [mom_even_pairs, mul_sum]
      exact sum_congr rfl (fun j _ => mom_term_pair x y k j)

private lemma mom_two (x y : ℝ) (k : ℕ) :
    (x+y)^(2*k) + (x-y)^(2*k) ≤
      2 * (x^2 + ((2*k : ℕ):ℝ) * y^2)^k := by
  rw [mom_expand, add_comm (x^2), add_pow]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro j _
  have h : ((2*k).choose (2*j) : ℝ) ≤ ((2*k:ℕ):ℝ)^j * (k.choose j : ℝ) :=
    by exact_mod_cast mom_choose k j
  calc
    _ ≤ (y^2)^j * (x^2)^(k-j) * (((2*k:ℕ):ℝ)^j * (k.choose j:ℝ)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [mul_pow]; ring


private lemma mom_zero {ι : Type} {Z : Finset ι} {f : ι → ℝ} {k : ℕ}
    (hk : 1 ≤ k) (h₀ : ∀ i ∈ Z, 0 ≤ f i)
    (h : (∑ i ∈ Z, (f i)^k) ≤ (Z.card:ℝ) * (0:ℝ)^k) :
    ∀ i ∈ Z, f i = 0 := by
  rw [zero_pow (show k ≠ 0 by omega), mul_zero] at h
  intro i hi
  have h₁ : (f i)^k ≤ (0:ℝ) :=
    (single_le_sum (f:=fun j => (f j)^k) (fun j hj => pow_nonneg (h₀ j hj) k) hi).trans h
  exact le_antisymm (le_of_not_gt (fun ht => not_le.mpr (pow_pos ht k) h₁)) (h₀ i hi)

private lemma mom_convex_row {f g A B : ℝ} (k : ℕ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (ha : 0 < A) (hb : 0 < B) :
    ((f+g)/(A+B))^k ≤ A/(A+B) * (f/A)^k + B/(A+B) * (g/B)^k := by
  have ht : 0 < A+B := by positivity
  have he : A/(A+B) + B/(A+B) = 1 := by rw [← add_div, div_self ht.ne']
  have hc := (convexOn_pow (𝕜:=ℝ) k).2 (show f/A ∈ Set.Ici (0:ℝ) from div_nonneg hf ha.le)
    (show g/B ∈ Set.Ici (0:ℝ) from div_nonneg hg hb.le)
    (show 0 ≤ A/(A+B) by positivity) (show 0 ≤ B/(A+B) by positivity) he
  simp only [smul_eq_mul] at hc
  have hfg : A/(A+B) * (f/A) + B/(A+B) * (g/B) = (f+g)/(A+B) := by
    field_simp
  rw [hfg] at hc
  exact hc

private lemma mom_normalize {ι : Type} {Z : Finset ι} {f : ι → ℝ} {k : ℕ}
    {A : ℝ} (ha : 0 < A)
    (h : (∑ i ∈ Z, (f i)^k) ≤ (Z.card:ℝ)*A^k) :
    (∑ i ∈ Z, (f i/A)^k) ≤ (Z.card:ℝ) := by
  simp_rw [div_pow]
  rw [← sum_div]
  exact (div_le_iff₀ (pow_pos ha k)).mpr h

private lemma mom_sum_pair {ι : Type} {Z : Finset ι} {f g : ι → ℝ} {k : ℕ}
    {A B : ℝ} (hk : 1 ≤ k) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hf : ∀ i ∈ Z, 0 ≤ f i) (hg : ∀ i ∈ Z, 0 ≤ g i)
    (hf' : (∑ i ∈ Z, (f i)^k) ≤ (Z.card:ℝ)*A^k)
    (hg' : (∑ i ∈ Z, (g i)^k) ≤ (Z.card:ℝ)*B^k) :
    (∑ i ∈ Z, (f i + g i)^k) ≤ (Z.card:ℝ)*(A+B)^k := by
  rcases ha.eq_or_lt with he | ha'
  · subst A
    rw [zero_add]
    exact (le_of_eq (sum_congr rfl (fun i hi => by rw [mom_zero hk hf hf' i hi, zero_add]))).trans hg'
  rcases hb.eq_or_lt with he | hb'
  · subst B
    rw [add_zero]
    exact (le_of_eq (sum_congr rfl (fun i hi => by rw [mom_zero hk hg hg' i hi, add_zero]))).trans hf'
  have ht : 0 < A+B := by positivity
  rw [← div_le_iff₀ (pow_pos ht k), sum_div]
  simp_rw [← div_pow]
  calc
    _ ≤ ∑ i ∈ Z, (A/(A+B) * (f i/A)^k + B/(A+B) * (g i/B)^k) :=
      sum_le_sum (fun i hi => mom_convex_row k (hf i hi) (hg i hi) ha' hb')
    _ = A/(A+B) * (∑ i ∈ Z, (f i/A)^k) + B/(A+B) * (∑ i ∈ Z, (g i/B)^k) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ A/(A+B) * Z.card + B/(A+B) * Z.card := by
      exact add_le_add (mul_le_mul_of_nonneg_left (mom_normalize ha' hf') (by positivity))
        (mul_le_mul_of_nonneg_left (mom_normalize hb' hg') (by positivity))
    _ = _ := by rw [← add_mul, ← add_div, div_self ht.ne', one_mul]

def mom_sign (ω I : Finset ℕ) : ℝ :=
  ∏ i ∈ I, if i ∈ ω then (-1:ℝ) else 1

private def mom_eval (S : Finset ℕ) (b : Finset ℕ → ℝ) (ω : Finset ℕ) : ℝ :=
  ∑ I ∈ S.powerset, mom_sign ω I * b I

private def mom_mass (S : Finset ℕ) (b : Finset ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ S.powerset, ((2*k:ℕ):ℝ)^I.card * b I ^ 2

private lemma mom_mass_nonneg (S : Finset ℕ) (b : Finset ℕ → ℝ) (k : ℕ) :
    0 ≤ mom_mass S b k := by
  exact sum_nonneg fun _ _ => by positivity

private lemma mom_eval_insert {i : ℕ} {S : Finset ℕ} (hi : i ∉ S)
    (b : Finset ℕ → ℝ) (ω : Finset ℕ) :
    mom_eval (insert i S) b ω = mom_eval S b ω +
      (if i ∈ ω then (-1:ℝ) else 1) * mom_eval S (fun I => b (insert i I)) ω := by
  unfold mom_eval
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro I hI
  have hiI : i ∉ I := fun h => hi (mem_powerset.mp hI h)
  unfold mom_sign
  rw [prod_insert hiI, mul_assoc]

private lemma mom_sign_skip {i : ℕ} {S : Finset ℕ} (hi : i ∉ S)
    (b : Finset ℕ → ℝ) (ω : Finset ℕ) :
    mom_eval S b (insert i ω) = mom_eval S b ω := by
  unfold mom_eval
  apply sum_congr rfl
  intro I hI
  apply congrArg (fun t : ℝ => t * b I)
  apply prod_congr rfl
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    exact hi (mem_powerset.mp hI hj)
  simp only [mem_insert, hji, false_or]

private lemma mom_mass_insert {i : ℕ} {S : Finset ℕ} (hi : i ∉ S)
    (b : Finset ℕ → ℝ) (k : ℕ) :
    mom_mass (insert i S) b k = mom_mass S b k +
      ((2*k:ℕ):ℝ) * mom_mass S (fun I => b (insert i I)) k := by
  unfold mom_mass
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro I hI
  have hiI : i ∉ I := fun h => hi (mem_powerset.mp hI h)
  rw [card_insert_of_notMem hiI, pow_succ']
  exact mul_assoc _ _ _

private lemma mom_insert_bound {i : ℕ} {S : Finset ℕ} (hi : i ∉ S)
    (b : Finset ℕ → ℝ) (k : ℕ) (ω : Finset ℕ) (hω : ω ∈ S.powerset) :
    (mom_eval (insert i S) b ω)^(2*k) +
      (mom_eval (insert i S) b (insert i ω))^(2*k) ≤
      2 * ((mom_eval S b ω)^2 + ((2*k:ℕ):ℝ) *
        (mom_eval S (fun I => b (insert i I)) ω)^2)^k := by
  have hiω : i ∉ ω := fun h => hi (mem_powerset.mp hω h)
  rw [mom_eval_insert hi, mom_eval_insert hi, mom_sign_skip hi, mom_sign_skip hi,
    ite_eq_right hiω, ite_eq_left (mem_insert_self _ _), one_mul, neg_one_mul, ← sub_eq_add_neg]
  exact mom_two _ _ _

private lemma mom_hyper (S : Finset ℕ) (b : Finset ℕ → ℝ) (k : ℕ) (hk : 1 ≤ k) :
    (∑ ω ∈ S.powerset, (mom_eval S b ω)^(2*k)) ≤
      (S.powerset.card:ℝ) * (mom_mass S b k)^k := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    simp [mom_eval, mom_mass, mom_sign, pow_mul]
  | @insert i S hi ih =>
    let c := fun I : Finset ℕ => b (insert i I)
    let t := ((2*k:ℕ):ℝ)
    have ht : 0 ≤ t := by unfold t; positivity
    have hf : (∑ ω ∈ S.powerset, ((mom_eval S b ω)^2)^k) ≤
        (S.powerset.card:ℝ) * (mom_mass S b k)^k := by
      simpa only [pow_mul] using ih b
    have hg : (∑ ω ∈ S.powerset, (t * (mom_eval S c ω)^2)^k) ≤
        (S.powerset.card:ℝ) * (t * mom_mass S c k)^k := by
      simp_rw [mul_pow, ← pow_mul]
      rw [← mul_sum, mul_left_comm (S.powerset.card:ℝ)]
      exact mul_le_mul_of_nonneg_left (ih c) (pow_nonneg ht k)
    have hj := mom_sum_pair (f:=fun ω => (mom_eval S b ω)^2)
      (g:=fun ω => t * (mom_eval S c ω)^2) hk
      (mom_mass_nonneg S b k) (mul_nonneg ht (mom_mass_nonneg S c k))
      (fun _ _ => sq_nonneg _) (fun _ _ => mul_nonneg ht (sq_nonneg _)) hf hg
    have hc : ((insert i S).powerset.card:ℝ) = 2 * S.powerset.card := by
      rw [card_powerset, card_powerset, card_insert_of_notMem hi, pow_succ']
      norm_cast
    rw [sum_powerset_insert hi, ← sum_add_distrib, hc, mom_mass_insert hi, mul_assoc]
    calc
      _ ≤ ∑ ω ∈ S.powerset, 2 * ((mom_eval S b ω)^2 + t * (mom_eval S c ω)^2)^k :=
        sum_le_sum (mom_insert_bound hi b k)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hj (by norm_num)


private lemma mom_extend {S T : Finset (Finset ℕ)} (h : T ⊆ S)
    (u b : Finset ℕ → ℝ) :
    (∑ I ∈ S, u I * (if I ∈ T then b I else 0)) = ∑ I ∈ T, u I * b I := by
  calc
    _ = ∑ I ∈ T, u I * (if I ∈ T then b I else 0) :=
      (sum_subset h (fun I _ hI => by rw [ite_eq_right hI, mul_zero])).symm
    _ = _ := sum_congr rfl (fun I hI => by rw [ite_eq_left hI])

/-- A single moment bound across all orders of a finite Walsh polynomial. -/
theorem walsh_heterogeneous {S : Finset ℕ} {T : Finset (Finset ℕ)} {k : ℕ}
    (hk : 1 ≤ k) (hT : T ⊆ S.powerset) (b : Finset ℕ → ℝ) :
    (∑ ω ∈ S.powerset, |∑ I ∈ T, mom_sign ω I * b I|^(2*k)) ≤
      (S.powerset.card:ℝ) * (∑ I ∈ T, (2*(k:ℝ))^I.card * (b I)^2)^k := by
  let c := fun I => if I ∈ T then b I else 0
  have hm : mom_mass S c k = ∑ I ∈ T, (2*(k:ℝ))^I.card * (b I)^2 := by
    have he : ∀ I, (c I)^2 = if I ∈ T then (b I)^2 else 0 := by
      intro I
      by_cases h : I ∈ T <;> simp [c, h]
    unfold mom_mass
    simp_rw [he]
    rw [mom_extend hT (fun I => ((2*k:ℕ):ℝ)^I.card) (fun I => (b I)^2)]
    push_cast
    rfl
  rw [← hm]
  refine le_trans (le_of_eq ?_) (mom_hyper S c k hk)
  apply sum_congr rfl
  intro ω _
  have he : mom_eval S c ω = ∑ I ∈ T, mom_sign ω I * b I :=
    mom_extend hT (mom_sign ω) b
  rw [he, pow_mul, sq_abs, ← pow_mul]

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private def sw (w : Finset ℕ) (z z' : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j ∈ w then z' j else z j

private def swS {B : Blocks} {s : Finset ℕ} (w : Finset ℕ)
    (z z' : Sample B s) : Sample B s :=
  fun i => if i.val ∈ w then z' i else z i

private def pairSwap {B : Blocks} {s : Finset ℕ} (w : Finset ℕ)
    (a : Sample B s × Sample B s) : Sample B s × Sample B s :=
  (swS w a.1 a.2, swS w a.2 a.1)

private lemma swS_invol {B : Blocks} {s : Finset ℕ} (w : Finset ℕ) (z z' : Sample B s) :
    swS w (swS w z z') (swS w z' z) = z := by
  funext i
  by_cases hi : i.val ∈ w <;> simp only [swS,hi,ite_true,ite_false]

private lemma swap_invol {B : Blocks} {s : Finset ℕ} (w : Finset ℕ)
    (a : Sample B s × Sample B s) : pairSwap w (pairSwap w a) = a := by
  simp only [pairSwap,swS_invol]

private lemma swS_draw {B : Blocks} {s : Finset ℕ} (w : Finset ℕ) (z z' : Sample B s) :
    draw B s (swS w z z') = sw w (draw B s z) (draw B s z') := by
  funext i
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ w <;> simp [draw,swS,sw,hi,hj]

private lemma swS_pw {B : Blocks} {s : Finset ℕ} (w : Finset ℕ) (z z' : Sample B s) :
    pw B s (swS w z z') * pw B s (swS w z' z) = pw B s z * pw B s z' := by
  unfold pw
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ w <;> simp [swS,hi,mul_comm]

private def av2 (B : Blocks) (s : Finset ℕ) (f : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) : ℝ :=
  av B s (fun z => av B s (f z))

private lemma av2_pair (B : Blocks) (s : Finset ℕ) (f : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    av2 B s f = ∑ z : Sample B s × Sample B s, pw B s z.1 * pw B s z.2 *
      f (draw B s z.1) (draw B s z.2) := by
  simp only [av2,av,Fintype.sum_prod_type,mul_sum,mul_assoc]

private lemma av2_sw (B : Blocks) (s w : Finset ℕ) (f : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    av2 B s (fun z z' => f (sw w z z') (sw w z' z)) = av2 B s f := by
  rw [av2_pair, av2_pair]
  refine sum_bij' (fun z _ => pairSwap w z) (fun z _ => pairSwap w z)
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (fun z _ => swap_invol w z)
    (fun z _ => swap_invol w z) ?_
  intro z _
  simp only [pairSwap,swS_draw,swS_pw]

private lemma av2_avg (B : Blocks) (s : Finset ℕ) (f : (ℕ → ℕ) → (ℕ → ℕ) → ℝ) :
    (s.powerset.card:ℝ)*av2 B s f =
    av2 B s (fun z z' => ∑ w ∈ s.powerset, f (sw w z z') (sw w z' z)) := by
  have h (w : Finset ℕ) := av2_sw B s w f
  unfold av2 at *
  simp only [av_sum,h,sum_const,nsmul_eq_mul]

private def xorS (I w J : Finset ℕ) : Finset ℕ :=
  I.filter (fun i => ¬(i ∈ w ↔ i ∈ J))

private lemma xor_mem (I w J : Finset ℕ) : xorS I w J ∈ I.powerset :=
  mem_powerset.mpr (filter_subset _ _)

private lemma xor_invol {I J : Finset ℕ} (w : Finset ℕ) (hJ : J ∈ I.powerset) :
    xorS I w (xorS I w J) = J := by
  ext i
  by_cases hi : i ∈ I
  · by_cases hw : i ∈ w <;> simp [xorS,hi,hw]
  · have hn : i ∉ J := fun hj => hi (mem_powerset.mp hJ hj)
    simp [xorS,hi,hn]

private lemma xor_prod (I w J : Finset ℕ) (z z' : ℕ → ℕ) :
    choiceProd (sw w z z') (sw w z' z) I J = choiceProd z z' I (xorS I w J) := by
  unfold choiceProd
  apply prod_congr rfl
  intro i hi
  by_cases hiw : i ∈ w <;> by_cases hij : i ∈ J <;> simp [sw,xorS,hi,hiw,hij]

private lemma sign_card {I J : Finset ℕ} (hJ : J ∈ I.powerset) :
    mom_sign J I = (-1:ℝ)^J.card := by
  unfold mom_sign
  rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (mem_powerset.mp hJ), prod_const]

private lemma xor_card {I J : Finset ℕ} (w : Finset ℕ) (hJ : J ∈ I.powerset) :
    (-1:ℝ)^J.card = mom_sign w I * (-1:ℝ)^(xorS I w J).card := by
  rw [← sign_card hJ, ← sign_card (xor_mem I w J)]
  unfold mom_sign
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  by_cases hiw : i ∈ w <;> by_cases hij : i ∈ J <;> simp [xorS,hi,hiw,hij]

private lemma atom_sw (B : Blocks) (z z' : ℕ → ℕ) (I w : Finset ℕ) (x : ℝ) :
    atom B (sw w z z') (sw w z' z) I x = mom_sign w I * atom B z z' I x := by
  unfold atom
  rw [mul_sum]
  refine sum_bij' (fun J _ => xorS I w J) (fun J _ => xorS I w J)
    (fun J _ => xor_mem I w J) (fun J _ => xor_mem I w J)
    (fun J hJ => xor_invol w hJ) (fun J hJ => xor_invol w hJ) ?_
  intro J hJ
  rw [xor_prod, xor_card w hJ, mul_assoc]

private def incAtom (B : Blocks) (x y : ℝ) (z z' : ℕ → ℕ) (I : Finset ℕ) : ℝ :=
  (atom B z z' I y - atom B z z' I x) / y^θ

private theorem av2_moment (B : Blocks) (s : Finset ℕ) (p k : ℕ)
    (x y : ℝ) (hp : 1 ≤ p) :
    av2 B s (fun z z' => |∑ I ∈ group B s k, incAtom B x y z z' I|^(2*p)) ≤
      av2 B s (fun z z' => (V B s p k z z' x y)^p) := by
  have hc : 0 < (s.powerset.card:ℝ) := by
    exact_mod_cast card_pos.mpr ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  apply le_of_mul_le_mul_left _ hc
  rw [av2_avg]
  unfold av2
  rw [← av_cmul]
  apply av_mono
  intro z _
  rw [← av_cmul]
  apply av_mono
  intro z' _
  have h (w I : Finset ℕ) :
      incAtom B x y (sw w z z') (sw w z' z) I = mom_sign w I * incAtom B x y z z' I := by
    unfold incAtom
    rw [atom_sw,atom_sw, ← mul_sub, mul_div_assoc]
  simp only [h]
  exact walsh_heterogeneous hp (show group B s k ⊆ s.powerset from filter_subset _ _)
    (incAtom B x y z z')

theorem av_atom_moment (B : Blocks) (s : Finset ℕ) (p k : ℕ) (x x' : ℝ) (hp : 1 ≤ p) :
    av B s (fun z => |((∑ I ∈ group B s k, av B s (fun z' => atom B z z' I x')) -
      (∑ I ∈ group B s k, av B s (fun z' => atom B z z' I x))) / x'^θ|^(2*p)) ≤
    av B s (fun z => av B s (fun z' => (V B s p k z z' x x')^p)) := by
  refine le_trans ?_ (av2_moment B s p k x x' hp)
  unfold av2
  apply av_mono
  intro z _
  have h : ((∑ I ∈ group B s k, av B s (fun z' => atom B z z' I x')) -
      (∑ I ∈ group B s k, av B s (fun z' => atom B z z' I x))) / x'^θ =
      av B s (fun z' => ∑ I ∈ group B s k, incAtom B x x' z z' I) := by
    rw [av_sum, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl
    intro I _
    rw [← av_sub, div_eq_mul_inv, ← av_mul]
    simp only [incAtom, div_eq_mul_inv]
  rw [h]
  exact av_jensen _ _ _ _

private lemma av_at_coord {B : Blocks} {s : Finset ℕ} (i : s) (f : ℕ → ℝ) :
    av B s (fun z => f (z i.val)) = ∑ p ∈ cell B i.val, prob B i.val p * f p := by
  let g : (j : s) → {p // p ∈ cell B j.val} → ℝ :=
    fun j p => prob B j.val p.val * (if j = i then f p.val else 1)
  have h (z : Sample B s) : pw B s z * f (draw B s z i.val) = ∏ j : s, g j (z j) := by
    unfold g pw
    rw [prod_mul_distrib]
    congr 1
    rw [prod_ite_eq' _ i]
    simp [draw,i.property]
  rw [av]
  simp_rw [h]
  rw [← Fintype.prod_sum g, prod_eq_single i]
  · simp only [g,ite_true]
    change (∑ p ∈ (cell B i.val).attach, prob B i.val p.val * f p.val) = _
    exact sum_attach _ (fun p => prob B i.val p * f p)
  · intro j _ hji
    simp only [g,ite_eq_right hji,mul_one]
    change (∑ p ∈ (cell B j.val).attach, prob B j.val p.val) = 1
    rw [sum_attach]
    exact av_prob_sum B _
  · simp

theorem av_independent {B : Blocks} {s : Finset ℕ} {i : ℕ} (hi : i ∈ s)
    (f : (ℕ → ℕ) → ℕ → ℝ)
    (hf : ∀ z z' p, (∀ j : ℕ, j ≠ i → z j = z' j) → f z p = f z' p) :
    av B s (fun z => f z (z i)) =
      av B s (fun z => ∑ p ∈ cell B i, prob B i p * f z p) := by
  have eq := av2_sw B s {i} (fun z _ => f z (z i))
  have h (z z' : ℕ → ℕ) :
      f (sw {i} z z') (sw {i} z z' i) = f z (z' i) := by
    rw [hf (sw {i} z z') z _ (fun j hj => by simp [sw,hj])]
    simp [sw]
  unfold av2 at eq
  simp only [h,av_const] at eq
  rw [← eq]
  refine av_congr (fun z _ => ?_)
  exact av_at_coord (s := s) ⟨i,hi⟩ (f z)

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private lemma an_pos {B : Blocks} {z : ℕ → ℕ} (hz : Valid B z) (i : ℕ) :
    0 < (z i : ℝ) :=
  Nat.cast_pos.mpr (mem_filter.mp (hz i)).2.pos

private lemma cp_pos {B : Blocks} {z w : ℕ → ℕ} (hz : Valid B z) (hw : Valid B w)
    (I J : Finset ℕ) : 0 < (choiceProd z w I J : ℝ) := by
  unfold choiceProd
  rw [Nat.cast_prod]
  refine prod_pos fun j _ => ?_
  split <;> first | exact an_pos hz j | exact an_pos hw j

private lemma cp_skip {i : ℕ} {I J : Finset ℕ} (z w : ℕ → ℕ) (hi : i ∉ I)
    (hJ : J ⊆ I) :
    choiceProd z w (insert i I) J = w i * choiceProd z w I J := by
  have hiJ : i ∉ J := fun h => hi (hJ h)
  unfold choiceProd
  rw [prod_insert hi, ite_eq_right hiJ]

private lemma cp_take {i : ℕ} {I : Finset ℕ} (J : Finset ℕ) (z w : ℕ → ℕ)
    (hi : i ∉ I) :
    choiceProd z w (insert i I) (insert i J) = z i * choiceProd z w I J := by
  unfold choiceProd
  rw [prod_insert hi, ite_eq_left (mem_insert_self _ _)]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun h => hi (h ▸ hj)
  simp [hji]

private lemma cp_indep {i : ℕ} {I : Finset ℕ} (J : Finset ℕ) (z w w' : ℕ → ℕ)
    (hi : i ∉ I) (hw : ∀ j : ℕ, j ≠ i → w j = w' j) :
    choiceProd z w I J = choiceProd z w' I J := by
  refine prod_congr rfl fun j hj => ?_
  rw [hw j (fun h => hi (h ▸ hj))]

private def avj (B : Blocks) (s : Finset ℕ) (z : ℕ → ℕ) (A I J : Finset ℕ)
    (x : ℝ) : ℝ :=
  av B s (fun w => E B A (x / (choiceProd z w I J : ℝ)))

private lemma avj_rec {B : Blocks} {s A I J : Finset ℕ} {i : ℕ} {z : ℕ → ℕ}
    (hz : Valid B z) (his : i ∈ s) (hi : i ∉ I) (hiA : i ∉ A) (hJ : J ⊆ I)
    (x : ℝ) (hx : 0 < x) :
    avj B s z A I J x + avj B s z (insert i A) (insert i I) J x =
     avj B s z (insert i A) I J x := by
  let g (w : ℕ → ℕ) (p : ℕ) := E B (insert i A) (x / (choiceProd z w I J : ℝ) / p)
  have hleft : avj B s z (insert i A) (insert i I) J x = av B s (fun w => g w (w i)) := by
    refine av_congr (fun w _ => ?_)
    unfold g
    rw [cp_skip z w hi hJ, Nat.cast_mul, div_div, mul_comm (w i : ℝ)]
  have hs := av_independent (B:=B) his g (fun w w' p hw => by
    unfold g
    rw [cp_indep J z w w' hi hw])
  rw [hleft, hs, avj, ← av_add]
  refine av_congr (fun w hw => ?_)
  exact (E_insert B A hiA _ (div_pos hx (cp_pos hz hw I J))).symm

private lemma avj_take {B : Blocks} {s I : Finset ℕ} {i : ℕ} (z : ℕ → ℕ)
    (A J : Finset ℕ) (hi : i ∉ I) (x : ℝ) :
    avj B s z A (insert i I) (insert i J) x = avj B s z A I J (x/z i) := by
  refine av_congr (fun w _ => ?_)
  rw [cp_take J z w hi, Nat.cast_mul, div_div]

private def avI (B : Blocks) (s : Finset ℕ) (z : ℕ → ℕ) (R I : Finset ℕ) (x : ℝ) :=
  ∑ J ∈ I.powerset, (-1:ℝ)^J.card * avj B s z (R ∪ I) I J x

private lemma avI_rec {B : Blocks} {s R I : Finset ℕ} {i : ℕ} {z : ℕ → ℕ}
    (hz : Valid B z) (his : i ∈ s) (hi : i ∉ I) (hiR : i ∉ R) (x : ℝ) (hx : 0 < x) :
    avI B s z R I x + avI B s z R (insert i I) x =
      avI B s z (insert i R) I x - avI B s z (insert i R) I (x/z i) := by
  have hA : i ∉ R ∪ I := by simp [hiR,hi]
  unfold avI
  rw [sum_powerset_insert hi, ← add_assoc, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_sub_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have hiJ : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
  rw [union_insert, insert_union, card_insert_of_notMem hiJ, pow_succ, ← mul_add,
    avj_rec hz his hi hA (mem_powerset.mp hJ) x hx, avj_take z _ J hi]
  ring

private lemma avI_sum {B : Blocks} {s : Finset ℕ} {z : ℕ → ℕ} (hz : Valid B z)
    (A R : Finset ℕ) (hs : A ⊆ s) (hd : Disjoint A R) (x : ℝ) (hx : 0 < x) :
    (∑ I ∈ A.powerset, avI B s z R I x) =
      ∑ J ∈ A.powerset, (-1:ℝ)^J.card * E B (R ∪ A) (x / (∏ j ∈ J,z j : ℕ)) := by
  induction A using Finset.induction_on generalizing R x with
  | empty =>
    simp [avI,avj,choiceProd,av_const]
  | @insert i A hi ih =>
    have hiR : i ∉ R := fun him => disjoint_left.mp hd (mem_insert_self _ _) him
    have hAs : A ⊆ s := fun j hj => hs (mem_insert_of_mem hj)
    have hd' : Disjoint A (insert i R) := by
      rw [disjoint_insert_right]
      exact ⟨hi,Disjoint.mono_left (subset_insert _ _) hd⟩
    rw [sum_powerset_insert hi, ← sum_add_distrib]
    calc
      _ = ∑ I ∈ A.powerset, (avI B s z (insert i R) I x -
            avI B s z (insert i R) I (x/z i)) := by
          refine sum_congr rfl fun I hI => avI_rec hz (hs (mem_insert_self i A))
            (fun h => hi (mem_powerset.mp hI h)) hiR x hx
      _ = _ := by
        rw [sum_sub_distrib, ih _ hAs hd' x hx,
          ih _ hAs hd' _ (div_pos hx (an_pos hz i)), sum_powerset_insert hi,
          union_insert, insert_union, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1
        refine sum_congr rfl fun J hJ => ?_
        have hiJ : i ∉ J := fun h => hi (mem_powerset.mp hJ h)
        rw [card_insert_of_notMem hiJ, pow_succ, prod_insert hiJ, Nat.cast_mul,
          div_div]
        ring

/-- Summing the means of all signed difference orders recovers the error
conditioned on the choices in s. -/
theorem av_atom_eq (B : Blocks) (s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    (x : ℝ) (hx : 0 < x) :
    (∑ I ∈ s.powerset, av B s (fun z' => atom B z z' I x)) = condE B s z x := by
  rw [condE_eq_sum B s hz x hx]
  simpa only [avI,avj,empty_union,atom,av_sum,av_cmul] using
    (avI_sum hz s ∅ (Subset.refl s) (disjoint_empty_right s) x hx)

end BH01

end

noncomputable section
open scoped Classical
open Finset
namespace BH01

private def belowGroup (B : Blocks) (s : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun I => ∀ i ∈ I, (B.y i : ℝ) < dy k

private lemma below_zero (B : Blocks) (s : Finset ℕ) :
    belowGroup B s 0 = {∅} := by
  ext I
  rw [mem_singleton,belowGroup,mem_filter]
  constructor
  · intro hi
    apply eq_empty_of_forall_notMem
    intro i h
    have hlo : (2:ℝ) ≤ B.y i := by exact_mod_cast B.low i
    exact (not_lt.mpr hlo) (by simpa [dy] using hi.2 i h)
  · rintro rfl
    simp

private lemma below_step (B : Blocks) (s : Finset ℕ) (k : ℕ) :
    belowGroup B s (k+1) = belowGroup B s k ∪ group B s k := by
  have hdy : dy (k+1) = 2*dy k := by rw [dy,dy,pow_succ']
  have hp : 0 < dy k := by unfold dy; positivity
  ext I
  simp only [mem_union,belowGroup,group,mem_filter,hdy]
  constructor
  · rintro ⟨hI,hb⟩
    by_cases ha : ∀ i ∈ I, (B.y i:ℝ) < dy k
    · exact Or.inl ⟨hI,ha⟩
    · push Not at ha
      exact Or.inr ⟨hI,hb,ha⟩
  · rintro (⟨hI,hb⟩|⟨hI,hb,_⟩)
    · exact ⟨hI, fun i hi => (hb i hi).trans (by linarith only [hp])⟩
    · exact ⟨hI,hb⟩

private lemma below_disjoint (B : Blocks) (s : Finset ℕ) (k : ℕ) :
    Disjoint (belowGroup B s k) (group B s k) := by
  refine disjoint_left.mpr (fun I h h' => ?_)
  obtain ⟨i,hi,hlo⟩ := (mem_filter.mp h').2.2
  exact (not_lt.mpr hlo) ((mem_filter.mp h).2 i hi)

private lemma below_full (B : Blocks) (s : Finset ℕ) :
    belowGroup B s (s.sup B.y) = s.powerset := by
  refine filter_true_of_mem (fun I hi i hiI => ?_)
  have hle : B.y i ≤ s.sup B.y := le_sup (f:=B.y) (mem_powerset.mp hi hiI)
  have hlt : B.y i < 2^(s.sup B.y + 1) :=
    (Nat.lt_succ_of_le hle).trans Nat.lt_two_pow_self
  unfold dy
  exact_mod_cast hlt

private lemma below_sum (B : Blocks) (s : Finset ℕ) (f : Finset ℕ → ℝ) (K : ℕ) :
    (∑ I ∈ belowGroup B s K, f I) =
      f ∅ + ∑ k ∈ range K, ∑ I ∈ group B s k, f I := by
  induction K with
  | zero => simp [below_zero]
  | succ k ih =>
    rw [below_step, sum_union (below_disjoint _ _ _), ih, sum_range_succ, add_assoc]

private lemma cond_group {B : Blocks} (s : Finset ℕ) {z : ℕ → ℕ} (hz : Valid B z)
    (x : ℝ) (hx : 0 < x) :
    condE B s z x = E B ∅ x +
      ∑ k ∈ range (s.sup B.y), ∑ I ∈ group B s k, av B s (fun w => atom B z w I x) := by
  have he : av B s (fun w => atom B z w ∅ x) = E B ∅ x := by
    simp [atom,choiceProd,av_const]
  rw [← av_atom_eq B s hz x hx, ← he, ← below_sum B s (fun I => av B s (fun w => atom B z w I x)), below_full]

private lemma kernel_empty {B : Blocks} (hk : Kernel B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |E B ∅ x| ≤ C*x^θ := by
  obtain ⟨A,δ,hA,_,h,_⟩ := hk
  have ha : 0 < A := zero_lt_one.trans_le hA
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A / Real.sqrt (Real.log 2), by positivity, ?_⟩
  intro x hx
  refine (h ∅ x hx).trans ?_
  simp only [card_empty,zero_add,pow_one,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact Real.sqrt_le_sqrt (Real.log_le_log (by norm_num) (by linarith))

theorem av_choice {B : Blocks} (hk : Kernel B)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (s : Finset ℕ) (N K : ℕ), ∃ z, Valid B z ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ 2^N →
       |∑ k ∈ range K, ∑ I ∈ group B s k, av B s (fun w => atom B z w I n)| ≤ C*(n:ℝ)^θ) :
    FiniteChoice B := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨A,hA,ha⟩ := kernel_empty hk
  refine ⟨A+C,by positivity,?_⟩
  intro N s
  obtain ⟨z,hz,he⟩ := hc s N (s.sup B.y)
  refine ⟨z,hz,?_⟩
  intro n h₁ h₂
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast h₁
  rw [cond_group s hz n (zero_lt_one.trans_le hn), add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha _ hn) (he n h₁ h₂))

end BH01

end
