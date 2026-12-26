import Mathlib

section

open Finset Classical
noncomputable section
namespace MenuCoding

abbrev Sample (X : Type) := Finset (X × Bool)
abbrev Law (X : Type) := Sample X → (X → Bool) → ℝ
variable {X : Type} [Fintype X]

def hit (S : Sample X) (f : X → Bool) : Prop := ∀ x b, (x,b) ∈ S → f x = b
def real (H : Set (X → Bool)) (S : Sample X) : Prop := ∃ f ∈ H, hit S f
def law (H : Set (X → Bool)) (p : Bool) (q : Law X) : Prop :=
  (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
    (p = true → ∀ T f, 0 < q T f → f ∈ H)
open Classical in
def win (q : Law X) (S T : Sample X) : ℝ :=
  ∑ f : X → Bool, if hit S f then q T f else 0

abbrev Msg (X : Type) (n : ℕ) := Fin n → Sample X
abbrev Out (X : Type) (n : ℕ) := Fin n → X → Bool
abbrev Kernel (X : Type) (n : ℕ) := Msg X n → Out X n → ℝ

def proper (H : Set (X → Bool)) (p : Bool) {n : ℕ} (q : Kernel X n) : Prop :=
  p = true → ∀ T f, 0 < q T f → ∀ i, f i ∈ H

open Classical in
def score {n : ℕ} (k : ℕ) (q : Kernel X n) (S : Msg X n) : ℝ :=
  ∑ T : Msg X n,
    if (∀ i, T i ⊆ S i) ∧ (∑ i, (T i).card) ≤ k then
      ∑ f : Out X n, if ∀ i, hit (S i) (f i) then q T f else 0
    else 0

def budget (H : Set (X → Bool)) (p : Bool) (n k : ℕ) : Prop :=
  ∃ (enc : Sample (Fin n × X) → Sample (Fin n × X))
    (dec : Sample (Fin n × X) → (Fin n × X) → Bool),
    (p = true → ∀ T i, (fun x => dec T (i,x)) ∈ H) ∧
    ∀ S, real {f | ∀ i, (fun x => f (i,x)) ∈ H} S →
      enc S ⊆ S ∧ (enc S).card ≤ k ∧ ∀ y b, (y,b) ∈ S → dec (enc S) y = b

end MenuCoding
end


/-!
# Product laws with a residual message budget

We generalize the induction of the pentagon case, following the product
construction in §2 of hellocym, *SC06*, commit 7dc8aa7.
https://github.com/hellocym/linear-sample-compression/blob/7dc8aa7f6b2b4b20763ea2e3b4e152e661bbe20e/docs/SC06PowerRate.md

The first component determines the budget passed to the tail. Even an
over-budget input has a normalized output law, using a zero tail budget.
This makes the support condition hold for every message.
-/

open Finset Classical
noncomputable section
namespace MenuCoding

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {p : Bool}

private lemma split_sum {α : Type} [Fintype α] {n : ℕ} (f : (Fin (n + 1) → α) → ℝ) :
    ∑ x, f x = ∑ a, ∑ x : Fin n → α, f (Fin.cons a x) := by
  rw [← (Fin.consEquiv (n := n) (fun _ => α)).sum_comp f, Fintype.sum_prod_type]
  rfl

private def attachLaw {n : ℕ} (k : ℕ) (q : Law X) (r : ℕ → Kernel X n) :
    Kernel X (n + 1) :=
  fun T f => q (T 0) (f 0) * r (k - (T 0).card) (Fin.tail T) (Fin.tail f)

private lemma attach_sum {n k : ℕ} {q : Law X} {r : ℕ → Kernel X n}
    (hq : ∀ t, ∑ a, q t a = 1) (hr : ∀ j T, ∑ f, r j T f = 1)
    (T : Msg X (n + 1)) : ∑ f, attachLaw k q r T f = 1 := by
  rw [split_sum]
  simp only [attachLaw, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, hr, mul_one, hq]

private lemma attach_proper {n k : ℕ} {q : Law X} {r : ℕ → Kernel X n}
    (hq : law H p q) (hr : ∀ j T f, 0 ≤ r j T f)
    (hp : ∀ j, proper H p (r j)) :
    proper H p (attachLaw k q r) := by
  intro h T f hpos i
  unfold attachLaw at hpos
  cases i using Fin.cases with
  | zero => exact hq.2.2 h _ _ (pos_of_mul_pos_left hpos (hr _ _ _))
  | succ i => exact hp _ h _ _ (pos_of_mul_pos_right hpos (hq.1 _ _)) i

private lemma attach_score {n : ℕ} (k : ℕ) (q : Law X) (r : ℕ → Kernel X n)
    (s : Sample X) (S : Msg X n) :
    score k (attachLaw k q r) (Fin.cons s S) =
      ∑ t ∈ s.powerset, if t.card ≤ k then
        win q s t * score (k - t.card) (r (k - t.card)) S else 0 := by
  classical
  have hs : s.powerset = univ.filter (fun t : Sample X => t ⊆ s) := by
    ext t
    simp
  unfold score
  rw [split_sum, hs, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Fin.forall_fin_succ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases hts : t ⊆ s
  · simp only [hts, true_and, ite_true]
    by_cases ht : t.card ≤ k
    · have hk (a : ℕ) : t.card + a ≤ k ↔ a ≤ k - t.card := by omega
      rw [ite_eq_left ht, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      simp only [hk]
      split
      · rw [split_sum, win, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro f _
        simp only [Fin.cons_zero, Fin.cons_succ, attachLaw, Fin.tail_cons]
        by_cases ha : hit s a <;> simp [ha]
      · simp
    · have hk (a : ℕ) : ¬t.card + a ≤ k := by omega
      simp [ht, hk]
  · simp [hts]

private lemma win_nonnegative {q : Law X} (hq : ∀ T f, 0 ≤ q T f)
    (S T : Sample X) : 0 ≤ win q S T :=
  sum_nonneg fun f _ => ite_nonneg (hq T f) le_rfl

/-- Iterate the one-coordinate score bound, allowing the next law to depend
on both the block length and the remaining message budget. -/
theorem product_law {G : ℕ → ℕ → ℝ} {ε : ℝ}
    (base : ∀ k, G 0 k ≤ 0)
    (advance : ∀ n k : ℕ, ∃ q : Law X, law H p q ∧ ∀ S, real H S →
      Real.exp (G (n+1) k + ε * S.card) ≤
        ∑ T ∈ S.powerset, if T.card ≤ k then
          win q S T * Real.exp (G n (k - T.card)) else 0)
    (n k : ℕ) :
    ∃ q : Kernel X n, (∀ T f, 0 ≤ q T f) ∧ (∀ T, ∑ f, q T f = 1) ∧
      proper H p q ∧ ∀ S : Msg X n, (∀ i, real H (S i)) →
        Real.exp (G n k + ε * ∑ i, ((S i).card : ℝ)) ≤ score k q S := by
  induction n generalizing k with
  | zero =>
    refine ⟨fun _ _ => 1, fun _ _ => zero_le_one, ?_, ?_, ?_⟩
    · intro T
      simp
    · exact fun _ _ _ _ i => Fin.elim0 i
    intro S _
    simpa [score] using Real.exp_le_one_iff.mpr (base k)
  | succ n ih =>
    choose r hrn hrs hrp hr using ih
    obtain ⟨q, hq, step⟩ := advance n k
    refine ⟨attachLaw k q r, fun _ _ => mul_nonneg (hq.1 _ _) (hrn _ _ _),
      attach_sum hq.2.1 hrs, attach_proper hq hrn hrp, ?_⟩
    intro S
    induction S using Fin.consCases with
    | cons s S =>
      intro hs
      simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ] at hs
      rw [attach_score, Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, mul_add, ← add_assoc]
      rw [Real.exp_add]
      refine le_trans (mul_le_mul_of_nonneg_right (step s hs.1) (Real.exp_pos _).le) ?_
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro t _
      split
      · rw [mul_assoc, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (hr _ S hs.2) (win_nonnegative hq.1 s t)
      · simp

end MenuCoding
end
/-!
# From a discounted fractional cover to a deterministic block code

The discounted-cover framework and the randomized decoder argument are
inspired by the power-rate manuscript at
https://github.com/hellocym/linear-sample-compression/blob/7dc8aa7f6b2b4b20763ea2e3b4e152e661bbe20e/docs/SC06PowerRate.md

We use an adaptive recurrence with a one-sided quadratic penalty for
budget shortage. The discount is the exponential of its negative slope.
Only a pointwise choice of law at each discount is needed.
-/

open Finset
noncomputable section
namespace MenuCoding

/-- A penalty applied to a real budget deficit. -/
def loss (c x : ℝ) : ℝ := -c * max x 0 ^ 2

lemma loss_shift {c : ℝ} (hc : 0 < c) (x y : ℝ) :
    loss c x - 2 * c * max x 0 * y - c * y^2 ≤ loss c (x + y) := by
  have h : max (x + y) 0 ^ 2 ≤ (max x 0 + y)^2 := by
    rcases le_total (x + y) 0 with e | e
    · rw [max_eq_right e,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · rw [max_eq_left e]
      exact pow_le_pow_left₀ e (add_le_add_left (le_max_left x 0) _) 2
  unfold loss
  linarith [mul_le_mul_of_nonneg_left h hc.le]

lemma loss_anti {c : ℝ} (hc : 0 < c) : Antitone (loss c) := fun _ _ h =>
  mul_le_mul_of_nonpos_left
    (pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) 2) (neg_nonpos.mpr hc.le)

def deficit (a R : ℝ) (n k : ℕ) : ℝ := R + a * n - k

def G (a R c : ℝ) (n k : ℕ) := loss c (deficit a R n k)

variable {X : Type} [Fintype X] {H : Set (X → Bool)} {p : Bool}

lemma uniform_hit (hH : H.Nonempty) :
    ∃ (q : Law X) (L : ℝ), law H p q ∧
      ∀ S, real H S → Real.exp (-L) ≤ win q S ∅ := by
  classical
  let F := Finset.univ.filter (fun f : X → Bool => f ∈ H)
  have hc : 0 < (F.card : ℝ) := by
    obtain ⟨f,hf⟩ := hH
    exact_mod_cast card_pos.mpr (show F.Nonempty from ⟨f,mem_filter.mpr ⟨mem_univ _,hf⟩⟩)
  let q : Law X := fun _ f => if f ∈ F then (F.card : ℝ)⁻¹ else 0
  have hn (T f) : 0 ≤ q T f := ite_nonneg (by positivity) le_rfl
  refine ⟨q,Real.log F.card,⟨hn,?_,?_⟩,?_⟩
  · intro T
    simp only [q,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_inv_cancel₀ hc.ne'
  · intro _ T f hf
    by_cases e : f ∈ F
    · exact (mem_filter.mp e).2
    · simp [q,e] at hf
  · rintro S ⟨f,hf,k⟩
    have e : f ∈ F := mem_filter.mpr ⟨mem_univ _,hf⟩
    unfold win
    have hn' (i) (_ : i ∈ Finset.univ) : 0 ≤ if hit S i then q ∅ i else 0 :=
      ite_nonneg (hn ∅ i) le_rfl
    refine le_trans ?_ (single_le_sum hn' (mem_univ f))
    simp [Real.exp_neg,Real.exp_log hc,k,q,e]

lemma hit_nonneg {q : Law X} (h : law H p q) (s t) : 0 ≤ win q s t :=
  sum_nonneg fun _ _ => ite_nonneg (h.1 _ _) le_rfl

lemma empty_hit {q : Law X} (h : law H p q) :
    win q ∅ ∅ = 1 := by
  classical
  simpa [win, hit] using h.2.1 ∅

def nextScore (g : ℕ → ℕ → ℝ) (n k : ℕ) (q : Law X) (S : Sample X) :=
  ∑ T ∈ S.powerset, if T.card ≤ k then win q S T * Real.exp (g n (k - T.card)) else 0

lemma via_empty {q : Law X} (h : law H p q) (g : ℕ → ℕ → ℝ) (n k : ℕ) (S : Sample X) :
    win q S ∅ * Real.exp (g n k) ≤ nextScore g n k q S := by
  classical
  have e : (∅ : Sample X) ∈ S.powerset := by simp
  have pos (T : Sample X) (_ : T ∈ S.powerset) :
      0 ≤ if T.card ≤ k then win q S T * Real.exp (g n (k - T.card)) else 0 :=
    ite_nonneg (mul_nonneg (hit_nonneg h S T) (Real.exp_pos _).le) le_rfl
  simpa [nextScore] using single_le_sum pos e

lemma fallback {a c ε L R D : ℝ} (ha : 0 < a) (hc : 0 < c) (hp : 0 < ε)
    (hr : D ≤ R) (hl : L + ε * D ≤ 2 * c * a * (R-D))
    (n k : ℕ) (hk : (k : ℝ) ≤ D) {q : Law X} (h : law H p q) (S : Sample X)
    (hS : (S.card : ℝ) ≤ D) (hw : Real.exp (-L) ≤ win q S ∅) :
    Real.exp (G a R c (n+1) k + ε * S.card) ≤ nextScore (G a R c) n k q S := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hw (Real.exp_pos _).le).trans
    (via_empty h _ _ _ _))
  rw [← Real.exp_add, Real.exp_le_exp]
  have hd : R - D ≤ deficit a R n k := by
    unfold deficit
    linarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) n)]
  have hd' : 0 ≤ deficit a R n k := (sub_nonneg.mpr hr).trans hd
  have e : deficit a R (n + 1) k = deficit a R n k + a := by
    simp only [deficit, Nat.cast_succ]
    ring
  unfold G loss
  rw [e,max_eq_left hd',max_eq_left (add_nonneg hd' ha.le)]
  linarith [mul_le_mul_of_nonneg_left hS hp.le, mul_le_mul_of_nonneg_left hd
    (by positivity : 0 ≤ 2 * c * a), mul_nonneg hc.le (sq_nonneg a)]

lemma shift_gain {a c δ R D : ℝ} (ha : 0 < a) (hc : 0 < c)
    (need : c * (D + (a+D)^2) ≤ δ) (n k i j : ℕ)
    (hi : (i : ℝ) ≤ D) (hj : (j : ℝ) ≤ D) (hk : j ≤ k) :
    let d := deficit a R (n+1) k
    let z := Real.exp (-(2 * c * max d 0))
    Real.exp (G a R c (n+1) k + c * i - (δ + a * Real.log z)) * z ^ j ≤
      Real.exp (G a R c n (k-j)) := by
  dsimp only
  have h : deficit a R n (k-j) = deficit a R (n+1) k + (j-a) := by
    unfold deficit
    rw [Nat.cast_sub hk,Nat.cast_succ]
    ring
  rw [Real.log_exp,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  unfold G
  rw [h]
  refine le_trans ?_ (loss_shift hc _ _)
  have bd : ((j:ℝ)-a)^2 ≤ (a+D)^2 := by
    rw [sq_le_sq]
    apply (abs_le.mpr ?_).trans (le_abs_self _)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]
  linarith [mul_le_mul_of_nonneg_left (add_le_add hi bd) hc.le]

def Discount (H : Set (X → Bool)) (p : Bool) (a δ : ℝ) : Prop :=
  ∀ z : ℝ, 0 < z → z ≤ 1 → ∃ q, law H p q ∧
    ∀ S, real H S → S.Nonempty →
      Real.exp (δ + a * Real.log z) ≤ ∑ T ∈ S.powerset, win q S T * z^T.card

theorem growing_scores {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hH : H.Nonempty)
    (d : Discount H p a δ) :
    ∃ R c : ℝ, 0 ≤ R ∧ 0 < c ∧ ∀ n k : ℕ,
      ∃ q : Kernel X n, (∀ T f, 0 ≤ q T f) ∧ (∀ T, ∑ f, q T f = 1) ∧ proper H p q ∧
        ∀ S : Msg X n, (∀ i, real H (S i)) →
          Real.exp (G a R c n k + c * ∑ i, ((S i).card : ℝ)) ≤ score k q S := by
  classical
  obtain ⟨q,L,hq,hw⟩ := uniform_hit (p := p) hH
  let D : ℝ := Fintype.card (X × Bool)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have size (S : Sample X) : (S.card : ℝ) ≤ D := Nat.cast_le.mpr (card_le_univ S)
  let c := δ / (D + (a+D)^2)
  have hc : 0 < c := by unfold c; positivity
  have need : c * (D + (a+D)^2) ≤ δ := (div_mul_cancel₀ _ (by positivity)).le
  let R := D + max 0 ((L + c * D) / (2 * c * a))
  have hr : D ≤ R := le_add_of_nonneg_right (le_max_left _ _)
  have hl : L + c * D ≤ 2 * c * a * (R-D) := by
    rw [mul_comm (2 * c * a),← div_le_iff₀ (by positivity : (0:ℝ) < 2 * c * a)]
    simp [R]
  refine ⟨R,c,hD.trans hr,hc,product_law ?_ ?_⟩
  · exact fun _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)
  intro n k
  rcases le_total (k:ℝ) D with hk | hk
  · exact ⟨q,hq,fun S hs => fallback ha hc hc hr hl n k hk hq S (size S) (hw _ hs)⟩
  let z := Real.exp (-(2 * c * max (deficit a R (n+1) k) 0))
  have hz : z ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨u,hu,hgain⟩ := d z (Real.exp_pos _) hz
  refine ⟨u,hu,?_⟩
  intro S hs
  rcases eq_empty_or_nonempty S with rfl | hne
  · refine le_trans ?_ (via_empty hu (G a R c) n k ∅)
    rw [empty_hit hu,one_mul,card_empty,Nat.cast_zero,mul_zero,add_zero,Real.exp_le_exp]
    apply loss_anti hc
    simp only [deficit, Nat.cast_succ]
    linarith
  let A := G a R c (n+1) k + c * S.card
  let B := δ + a * Real.log z
  calc
    _ = Real.exp (A - B) * Real.exp B := by rw [← Real.exp_add, sub_add_cancel]
    _ ≤ Real.exp (A - B) * ∑ T ∈ S.powerset, win u S T * z ^ T.card :=
      mul_le_mul_of_nonneg_left (hgain _ hs hne) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro T _
      have ht : T.card ≤ k := Nat.cast_le.mp ((size T).trans hk)
      rw [ite_eq_left ht, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (shift_gain (R := R) ha hc need n k _ _ (size S) (size T) ht)
        (hit_nonneg hu S T)


end MenuCoding
end


/-!
# Rounding finite kernels on block samples

The covering argument follows §2 of hellocym, *SC06*, commit 7dc8aa7.
https://github.com/hellocym/linear-sample-compression/blob/7dc8aa7f6b2b4b20763ea2e3b4e152e661bbe20e/docs/SC06PowerRate.md

We adapt the residual product proof in the local PentRound.lean to arbitrary
finite domains. A positive product gives positive weight to every chosen
prediction, so proper kernels yield proper tables. A blockwise correction
keeps every successful prediction and decodes small samples in full.
-/

noncomputable section
namespace MenuCoding

open Finset

namespace Rounding

section Selection

variable {A B X : Type} [Fintype A] [DecidableEq A] [Fintype B]

/-- The total residual weight of all tables factors as a product over messages. -/
private lemma residual (p s : A → B → ℝ)
    (psum : ∀ a, ∑ b, p a b = 1) (hs : ∀ a b, s a b ≤ p a b) :
    (∑ d : A → B, ∏ a, (p a (d a) - s a (d a))) ≤
      Real.exp (-(∑ a, ∑ b, s a b)) := by
  rw [← Fintype.prod_sum (fun a b => p a b - s a b), ← sum_neg_distrib, Real.exp_sum]
  apply prod_le_prod₀
  · exact fun a _ => sum_nonneg fun b _ => sub_nonneg.mpr (hs a b)
  intro a _
  rw [sum_sub_distrib, psum, sub_eq_add_neg, add_comm]
  exact Real.add_one_le_exp _

/-- Choose a single prediction per message so that every required sample
has some message receiving positive successful weight. -/
lemma select [Fintype X] [Nonempty X] (need : X → Prop)
    (p : A → B → ℝ) (pn : ∀ a b, 0 ≤ p a b) (psum : ∀ a, ∑ b, p a b = 1)
    (s : X → A → B → ℝ) (hs : ∀ x a b, s x a b ≤ p a b)
    (big : ∀ x, need x → Real.log (Fintype.card X : ℝ) < ∑ a, ∑ b, s x a b) :
    ∃ d : A → B, (∀ a, 0 < p a (d a)) ∧ ∀ x, need x → ∃ a, 0 < s x a (d a) := by
  classical
  let W (d : A → B) := ∏ a, p a (d a)
  let miss (x : X) (d : A → B) :=
    if need x then ∏ a, (p a (d a) - s x a (d a)) else 0
  have mass : ∑ d, W d = 1 := by
    unfold W
    rw [← Fintype.prod_sum]
    exact prod_eq_one fun a _ => psum a
  have mm (x : X) (d : A → B) : 0 ≤ miss x d := by
    unfold miss
    split
    · exact prod_nonneg fun a _ => sub_nonneg.mpr (hs x a _)
    · exact le_rfl
  have pos : (0 : ℝ) < Fintype.card X := by exact_mod_cast (Fintype.card_pos (α := X))
  have each (x : X) : ∑ d, miss x d < (Fintype.card X : ℝ)⁻¹ := by
    by_cases hx : need x
    · simp only [miss, hx, ↓reduceIte]
      have h := Real.exp_lt_exp.mpr (neg_lt_neg (big x hx))
      rw [Real.exp_neg (Real.log _), Real.exp_log pos] at h
      exact (residual p (s x) psum (hs x)).trans_lt h
    · simp only [miss, hx, ↓reduceIte, sum_const_zero]
      exact inv_pos.mpr pos
  have all : (∑ d, ∑ x, miss x d) < ∑ d, W d := by
    rw [sum_comm, mass]
    refine (sum_lt_sum_of_nonempty univ_nonempty fun x _ => each x).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ pos.ne']
  obtain ⟨d, hd⟩ : ∃ d, (∑ x, miss x d) < W d := by
    by_contra! h
    exact all.not_ge (sum_le_sum fun d _ => h d)
  have hdpos : 0 < W d := (sum_nonneg fun x _ => mm x d).trans_lt hd
  have positive (a : A) : 0 < p a (d a) := by
    refine lt_of_le_of_ne (pn a _) fun he => hdpos.ne' ?_
    exact prod_eq_zero (mem_univ a) he.symm
  refine ⟨d, positive, fun x hx => ?_⟩
  by_contra! h
  apply hd.not_ge
  refine le_trans ?_ (single_le_sum (f := fun x => miss x d) (fun y _ => mm y d) (mem_univ x))
  unfold W miss
  rw [ite_eq_left hx]
  exact prod_le_prod₀ (fun a _ => pn a _) (fun a _ => by linarith [h a])

end Selection

variable {X : Type} {H : Set (X → Bool)} {p : Bool} {n k : ℕ}

open Classical in
private lemma table [Fintype X] (q : Kernel X n)
    (pn : ∀ T f, 0 ≤ q T f) (psum : ∀ T, ∑ f, q T f = 1)
    (big : ∀ S : Msg X n, (∀ i, real H (S i)) → k < ∑ i, (S i).card →
      (n : ℝ) * Real.log (Fintype.card (Sample X)) < score k q S) :
    ∃ d : Msg X n → Out X n, (∀ T, 0 < q T (d T)) ∧
      ∀ S : Msg X n, (∀ i, real H (S i)) → k < ∑ i, (S i).card →
        ∃ T : Msg X n, (∀ i, T i ⊆ S i) ∧ (∑ i, (T i).card) ≤ k ∧ ∀ i, hit (S i) (d T i) := by
  let need (S : Msg X n) := (∀ i, real H (S i)) ∧ k < ∑ i, (S i).card
  let legal (S T : Msg X n) := (∀ i, T i ⊆ S i) ∧ (∑ i, (T i).card) ≤ k
  let s (S T : Msg X n) (f : Out X n) :=
    if legal S T then (if ∀ i, hit (S i) (f i) then q T f else 0) else 0
  have hs (S T : Msg X n) (f : Out X n) : s S T f ≤ q T f := by
    unfold s
    split_ifs <;> first | exact le_rfl | exact pn _ _
  have large (S : Msg X n) (h : need S) :
      Real.log (Fintype.card (Msg X n) : ℝ) < ∑ T, ∑ f, s S T f := by
    have card : Real.log (Fintype.card (Msg X n) : ℝ) =
        n * Real.log (Fintype.card (Sample X)) := by
      simp only [Msg, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    rw [card]
    refine (big S h.1 h.2).trans_eq ?_
    unfold score
    refine sum_congr rfl fun T _ => ?_
    by_cases ht : legal S T
    · simp only [s, ht, ↓reduceIte]
      rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      simp [s, ht]
  obtain ⟨d, pos, hd⟩ := select need q pn psum s hs large
  refine ⟨d, pos, fun S hS hsize => ?_⟩
  obtain ⟨T, ht⟩ := hd S ⟨hS, hsize⟩
  unfold s at ht
  split_ifs at ht with hsub hh
  · exact ⟨T, hsub.1, hsub.2, hh⟩
  · exact (lt_irrefl _ ht).elim
  · exact (lt_irrefl _ ht).elim

/-- Collect independent messages by attaching their block numbers. -/
private def attachLabel : (Σ _ : Fin n, X × Bool) ↪ ((Fin n × X) × Bool) where
  toFun z := ((z.1,z.2.1),z.2.2)
  inj' := by
    rintro ⟨i,x,b⟩ ⟨j,y,c⟩ h
    change ((i,x),b) = ((j,y),c) at h
    cases h
    rfl

private def pack (T : Msg X n) : Sample (Fin n × X) :=
  (univ.sigma T).map attachLabel

private lemma mem_pack (T : Msg X n) (i : Fin n) (x : X) (b : Bool) :
    ((i,x),b) ∈ pack T ↔ (x,b) ∈ T i := by
  rw [pack, mem_map]
  constructor
  · rintro ⟨⟨j,y,c⟩,h,e⟩
    change ((j,y),c) = ((i,x),b) at e
    cases e
    exact (mem_sigma.mp h).2
  · intro h
    exact ⟨⟨i,x,b⟩,mem_sigma.mpr ⟨mem_univ _,h⟩,rfl⟩

private lemma card_pack (T : Msg X n) : (pack T).card = ∑ i, (T i).card := by
  rw [pack, card_map, card_sigma]

open Classical in
private def slices [Fintype X] (S : Sample (Fin n × X)) : Msg X n :=
  fun i => univ.filter fun y => ((i,y.1),y.2) ∈ S

private lemma mem_slices [Fintype X] (S : Sample (Fin n × X)) (i : Fin n) (x : X) (b : Bool) :
    (x,b) ∈ slices S i ↔ ((i,x),b) ∈ S := by
  simp [slices]

private lemma pack_slices [Fintype X] (S : Sample (Fin n × X)) : pack (slices S) = S := by
  ext ⟨⟨i,x⟩,b⟩
  rw [mem_pack, mem_slices]

private lemma slices_pack [Fintype X] (T : Msg X n) : slices (pack T) = T := by
  funext i
  ext ⟨x,b⟩
  rw [mem_slices, mem_pack]

open Classical in
/-- For messages outside the range of the encoder, a fixed member of H
supplies a proper answer even when the block itself is inconsistent. -/
private def repair (hH : H.Nonempty) (p : Bool) (S : Sample X) (f : X → Bool) : X → Bool :=
  if hit S f ∧ (p = true → f ∈ H) then f
  else if hs : real H S then hs.choose else hH.choose

private lemma repair_proper (hH : H.Nonempty) (hp : p = true) (S : Sample X) (f : X → Bool) :
    repair hH p S f ∈ H := by
  unfold repair
  split
  next hf => exact hf.2 hp
  next =>
    split
    next hs => exact hs.choose_spec.1
    next => exact hH.choose_spec

private lemma repair_full (hH : H.Nonempty) (p : Bool) {S : Sample X}
    (hS : real H S) (f : X → Bool) : hit S (repair hH p S f) := by
  unfold repair
  split
  next hf => exact hf.1
  next => exact hS.choose_spec.2

private lemma repair_keep (hH : H.Nonempty) {T : Sample X} {f : X → Bool}
    (h : hit T f) (hp : p = true → f ∈ H) : repair hH p T f = f := by
  unfold repair
  exact ite_eq_left ⟨h,hp⟩

end Rounding

open Rounding

open Classical in
theorem roundBudget {X : Type} [Fintype X] {H : Set (X → Bool)} {p : Bool}
    (hH : H.Nonempty) {n k : ℕ} (q : Kernel X n)
    (pn : ∀ T f, 0 ≤ q T f) (psum : ∀ T, ∑ f, q T f = 1)
    (pr : proper H p q)
    (big : ∀ S : Msg X n, (∀ i, real H (S i)) → k < ∑ i, (S i).card →
      (n : ℝ) * Real.log (Fintype.card (Sample X)) < score k q S) :
    budget H p n k := by
  obtain ⟨d, pos, hd⟩ := table q pn psum big
  let dec (T : Sample (Fin n × X)) (y : Fin n × X) :=
    repair hH p (slices T y.1) (d (slices T) y.1) y.2
  have send (S : Sample (Fin n × X)) :
      ∃ T : Sample (Fin n × X), real {f | ∀ i, (fun x => f (i,x)) ∈ H} S →
        T ⊆ S ∧ T.card ≤ k ∧ ∀ y b, (y,b) ∈ S → dec T y = b := by
    by_cases hr : real {f | ∀ i, (fun x => f (i,x)) ∈ H} S
    · obtain ⟨f,hf,fit⟩ := hr
      have realS (i : Fin n) : real H (slices S i) :=
        ⟨fun x => f (i,x), hf i, fun x b h => fit (i,x) b ((mem_slices S i x b).mp h)⟩
      rcases le_or_gt S.card k with hs | hs
      · refine ⟨S, fun _ => ⟨Subset.rfl, hs, ?_⟩⟩
        rintro ⟨i,x⟩ b hb
        exact repair_full hH p (realS i) (d (slices S) i) x b ((mem_slices S i x b).mpr hb)
      have size : k < ∑ i, (slices S i).card := by
        rw [← card_pack, pack_slices]
        exact hs
      obtain ⟨T,sub,bound,ok⟩ := hd (slices S) realS size
      have inc : pack T ⊆ S := by
        rintro ⟨⟨i,x⟩,b⟩ hb
        exact (mem_slices S i x b).mp (sub i ((mem_pack T i x b).mp hb))
      refine ⟨pack T, fun _ => ⟨inc, (card_pack T).trans_le bound, ?_⟩⟩
      rintro ⟨i,x⟩ b hb
      have keep : repair hH p (T i) (d T i) = d T i :=
        repair_keep hH (fun z c h => ok i z c (sub i h)) (fun hp => pr hp T _ (pos T) i)
      simp only [dec, slices_pack, keep]
      exact ok i x b ((mem_slices S i x b).mpr hb)
    · exact ⟨∅, fun h => (hr h).elim⟩
  choose enc he using send
  exact ⟨enc, dec, fun hp T i => repair_proper hH hp (slices T i) (d (slices T) i), he⟩

end MenuCoding
end

namespace MenuCoding

private lemma largeBlock (R a b c L : ℝ) (hr : 0 ≤ R) (ha : 0 < a) (hab : a < b)
    (hc : 0 < c) :
    ∃ n k : ℕ, 0 < n ∧ (k : ℝ) < b * n ∧ R + a * n ≤ k ∧
      (n : ℝ) * L < Real.exp (c * (a * n)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (max ((R+1)/(b-a)) (2 * L / (c*a)^2)))
  rw [max_lt_iff, max_lt_iff] at hn
  have hn' := hn.1
  have h₁ := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn.2.1
  have h₂ := (div_lt_iff₀ (by positivity : 0 < (c*a)^2)).mp hn.2.2
  let k := ⌈R + a * n⌉₊
  refine ⟨n,k,by exact_mod_cast hn',?_,Nat.le_ceil _,?_⟩
  · exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ R + a * n)).trans (by linarith)
  · have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * (a * n)) 3
    norm_num [sum_range_succ,Nat.factorial] at h
    linarith [mul_lt_mul_of_pos_left h₂ hn',show 0 < c * (a * n) by positivity]

theorem coding {X : Type} [Fintype X] {H : Set (X → Bool)} {p : Bool} {a b δ : ℝ}
    (hH : H.Nonempty) (ha : 0 < a) (hab : a < b) (hδ : 0 < δ)
    (h : Discount H p a δ) :
    ∃ n k : ℕ, 0 < n ∧ (k : ℝ) < b * n ∧ budget H p n k := by
  classical
  obtain ⟨R,c,hr,hc,hq⟩ := growing_scores ha hδ hH h
  obtain ⟨n,k,hn,hk,hR,hL⟩ := largeBlock R a b c (Real.log (Fintype.card (Sample X))) hr ha hab hc
  obtain ⟨q,hqn,hqs,hp,hw⟩ := hq n k
  refine ⟨n,k,hn,hk,roundBudget hH q hqn hqs hp ?_⟩
  intro S hs hbig
  refine hL.trans_le (le_trans ?_ (hw _ hs))
  have hg : G a R c n k = 0 := by
    simp [G,loss,deficit,max_eq_right (sub_nonpos.mpr hR)]
  rw [Real.exp_le_exp,hg,zero_add]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hsk : (k:ℝ) ≤ ∑ i, ((S i).card : ℝ) := by exact_mod_cast hbig.le
  exact (le_add_of_nonneg_left hr).trans (hR.trans hsk)

end MenuCoding


end

theorem Conjectures.SampleCompression.MenuBlockDecoding : (by
  classical
  let real (X : Type) (H : Set (X → Bool)) (S : Finset (X × Bool)) : Prop :=
    ∃ h ∈ H, ∀ x b, (x,b) ∈ S → h x = b
  let law (X : Type) [Fintype X] (H : Set (X → Bool)) (p : Bool)
      (q : Finset (X × Bool) → (X → Bool) → ℝ) : Prop :=
    (∀ T f, 0 ≤ q T f) ∧ (∀ T, (∑ f, q T f) = 1) ∧
    (p = true → ∀ T f, 0 < q T f → f ∈ H)
  let score (X : Type) [Fintype X] (q : Finset (X × Bool) → (X → Bool) → ℝ)
      (z : ℝ) (S : Finset (X × Bool)) : ℝ :=
    ∑ T ∈ S.powerset, z^T.card *
      (∑ f : X → Bool, if (∀ x b, (x,b) ∈ S → f x = b) then q T f else 0)
  let menu (X : Type) [Fintype X] (H : Set (X → Bool)) (p : Bool) (a : ℝ) : Prop :=
    ∃ (m : ℕ) (C : ℝ) (q : Fin m → Finset (X × Bool) → (X → Bool) → ℝ),
      0 < m ∧ 1 < C ∧ (∀ j, law X H p (q j)) ∧
      ∀ z : ℝ, 0 < z → z ≤ 1 → ∃ j : Fin m, ∀ S, real X H S → S.Nonempty →
        C * z ^ a ≤ score X (q j) z S
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)), H.Nonempty →
    ∀ (p : Bool) (a b : ℝ), 0 < a → a < b → menu X H p a →
      ∃ n k : ℕ, 0 < n ∧ (k : ℝ) < b * n ∧
        ∃ (enc : Finset ((Fin n × X) × Bool) → Finset ((Fin n × X) × Bool))
          (dec : Finset ((Fin n × X) × Bool) → (Fin n × X) → Bool),
          (p = true → ∀ T i, (fun x => dec T (i,x)) ∈ H) ∧
          ∀ S, real (Fin n × X) {f | ∀ i, (fun x => f (i,x)) ∈ H} S →
            enc S ⊆ S ∧ (enc S).card ≤ k ∧ ∀ y b, (y,b) ∈ S → dec (enc S) y = b) := by
  classical
  intro real law score menu X _ H hH p a b ha hab hc
  obtain ⟨m,C,q,_,hC,hq,h⟩ := hc
  apply MenuCoding.coding (p := p) hH ha hab (Real.log_pos hC)
  intro z hz hle
  obtain ⟨j,hj⟩ := h z hz hle
  refine ⟨q j,hq j,?_⟩
  intro S hs hn
  rw [Real.exp_add,Real.exp_log (by linarith : 0 < C),mul_comm a,
    ← Real.rpow_def_of_pos hz]
  refine (hj S hs hn).trans_eq ?_
  apply Finset.sum_congr rfl
  intro T _
  rw [mul_comm]
  apply congrArg (· * z ^ T.card)
  unfold MenuCoding.win
  apply Finset.sum_congr rfl
  intro f _
  by_cases e : MenuCoding.hit S f
  · have k : ∀ x b, (x,b) ∈ S → f x = b := e
    rw [ite_eq_left k,ite_eq_left e]
  · have k : ¬ (∀ x b, (x,b) ∈ S → f x = b) := e
    simp only [e,k,ite_false]
