import Mathlib
import Conjectures.Bsd.FlatsIndstepSpeedRadixV1.PairCore

/-!
Permutation bags, discrepancy potential, two-sort mixer, and certified local
row sort (Bag, Potential, Mixer, Local) for FlatsIndstepSpeedRadixV1.
-/

noncomputable section

namespace Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix

open scoped Classical BigOperators Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire
open Conjectures.Bsd.ShaFlatsIndstepV1
open Conjectures.Bsd.ShaFlatsIndstepV1.Speed
open Conjectures.Bsd.ShaFlatsIndstepV1.RadixWire

variable {I J K α β : Type}

/-! ## 1. Permutation of Records (Bag) -/

lemma pop_congr (e : I ≃ J) {a : I → Prop} {b : J → Prop}
    (h : ∀ i, a i ↔ b (e i)) : pop a = pop b :=
  Nat.card_congr (e.subtypeEquiv h)

def Same (x : I → α) (y : J → α) : Prop :=
  ∃ e : I ≃ J, ∀ i, x i = y (e i)

section SameProps
variable {x : I → α} {y : J → α} {z : K → α}

lemma Same.refl (x : I → α) : Same x x :=
  ⟨.refl _, fun _ => rfl⟩

lemma Same.pull (x : I → α) (e : J ≃ I) : Same (fun j => x (e j)) x :=
  ⟨e, fun _ => rfl⟩

lemma Same.map (h : Same x y) (f : α → β) :
    Same (fun i => f (x i)) (fun j => f (y j)) :=
  let ⟨e, p⟩ := h
  ⟨e, fun i => congrArg f (p i)⟩

lemma Same.symm (h : Same x y) : Same y x :=
  let ⟨e, p⟩ := h
  ⟨e.symm, fun j => by rw [p, e.apply_symm_apply]⟩

lemma Same.trans (h : Same x y) (g : Same y z) : Same x z :=
  let ⟨e, p⟩ := h
  let ⟨f, q⟩ := g
  ⟨e.trans f, fun i => (p i).trans (q _)⟩

lemma Same.pop (h : Same x y) (p : α → Prop) :
    pop (fun i => p (x i)) = pop (fun j => p (y j)) :=
  let ⟨e, q⟩ := h
  pop_congr e (fun i => by rw [q])

lemma Same.row {x : I × J → α} {y : I × K → α}
    (h : ∀ i, Same (fun j => x (i, j)) (fun k => y (i, k))) :
    Same x y := by
  choose e p using h
  exact ⟨Equiv.prodShear (.refl _) e, fun ij => p ij.1 ij.2⟩

end SameProps

/-! ## 2. Permutation Discrepancy Potential (Potential) -/

def gap (x z : I → Prop) (σ : Equiv.Perm I) : ℝ :=
  pop (fun i => x (σ i) ∧ z i) - (pop x : ℝ) * pop z / Nat.card I

private def ind (b : Prop) : ℝ := if b then 1 else 0

private lemma pop_ind [Fintype I] (x : I → Prop) :
    (pop x : ℝ) = ∑ i, ind (x i) := by
  rw [pop_eq]; simp [ind]

private lemma gap_sum [Fintype I] (x z : I → Prop) (σ : Equiv.Perm I) :
    gap x z σ = (∑ i, ind (x (σ i)) * ind (z i)) -
      (pop x : ℝ) * pop z / Nat.card I := by
  rw [gap, pop_ind]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : z i <;> simp [h, ind]

section Swap
variable (x z : I → Prop) (σ : Equiv.Perm I)

private lemma inc [Finite I] (i j : I) :
    gap x z ((Equiv.swap i j).trans σ) - gap x z σ =
      (ind (x (σ j)) - ind (x (σ i))) * (ind (z i) - ind (z j)) := by
  let _ := Fintype.ofFinite I
  rw [gap_sum, gap_sum, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((if i = k then (ind (x (σ j)) - ind (x (σ i))) * ind (z i) else 0) -
               if j = k then (ind (x (σ j)) - ind (x (σ i))) * ind (z j) else 0) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Equiv.trans_apply]
      split_ifs with hi hj hj
      · subst i; subst j; simp
      · subst i; rw [Equiv.swap_apply_left]; ring
      · subst j; rw [Equiv.swap_apply_right]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]; simp
    _ = _ := by rw [Finset.sum_sub_distrib]; simp; ring

variable [Fintype I]

private lemma drift [Nonempty I] :
    ∑ i, ∑ j, (gap x z ((Equiv.swap i j).trans σ) - gap x z σ) =
      -(2 * (Nat.card I : ℝ)) * gap x z σ := by
  simp_rw [inc, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [gap_sum, pop_ind, pop_ind, ← Equiv.sum_comp σ (fun i => ind (x i))]
  simp only [Finset.sum_const]
  simp only [nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_univ,
    Nat.card_eq_fintype_card]
  have : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  field_simp
  ring

private lemma delta {t D D' : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hi : |D' - D| ≤ 1) :
    Real.exp (t * D') - Real.exp (t * D) ≤ Real.exp (t * D) * (t * (D' - D) + t ^ 2) := by
  have hu : |t * (D' - D)| ≤ 1 := by
    rw [abs_mul, abs_of_pos ht]
    calc
      t * |D' - D| ≤ t * 1 := mul_le_mul_of_nonneg_left hi ht.le
      _ = t := mul_one t
      _ ≤ 1 := ht'
  have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hu)).2
  have hsq : (t * (D' - D)) ^ 2 ≤ t ^ 2 := by
    have h2 : (D' - D) ^ 2 ≤ 1 := by
      have := sq_le_sq.mpr (by simpa using hi : |D' - D| ≤ |(1 : ℝ)|)
      simpa using this
    rw [mul_pow]
    nlinarith [sq_nonneg t]
  conv_lhs =>
    rw [show t * D' = t * D + t * (D' - D) by ring, Real.exp_add, ← mul_sub_one]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

private lemma delta_sum [Nonempty I] {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∑ i, ∑ j, (Real.exp (t * gap x z ((Equiv.swap i j).trans σ)) - Real.exp (t * gap x z σ)) ≤
      2 * (Nat.card I : ℝ) * (Real.exp (t ^ 2 * Nat.card I / 2) - Real.exp (t * gap x z σ)) := by
  have h i j : |gap x z ((Equiv.swap i j).trans σ) - gap x z σ| ≤ 1 := by
    rw [inc, abs_mul]
    have aux (p q : Prop) : |ind p - ind q| ≤ 1 := by unfold ind; split_ifs <;> norm_num
    have h1 := aux (x (σ j)) (x (σ i))
    have h2 := aux (z i) (z j)
    nlinarith [abs_nonneg (ind (x (σ j)) - ind (x (σ i))), abs_nonneg (ind (z i) - ind (z j))]
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    Finset.sum_le_sum (fun j _ => delta ht ht' (h i j)))) ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [drift]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have tan := Real.add_one_le_exp (t ^ 2 * Nat.card I / 2 - t * gap x z σ)
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at tan
  linear_combination 2 * (Nat.card I : ℝ) * tan

end Swap

lemma potential [Finite I] [Nonempty I] [Finite K] (x z : K → I → Prop)
    {t v : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hv : (Nat.card K : ℝ) ≤ Real.exp v) :
    ∃ σ : Equiv.Perm I, ∀ k, t * gap (x k) (z k) σ ≤ v + t ^ 2 * Nat.card I / 2 := by
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite K
  let pot σ := ∑ k, Real.exp (t * gap (x k) (z k) σ)
  let _ := Fintype.ofFinite (Equiv.Perm I)
  obtain ⟨σ, _, min⟩ := Finset.univ.exists_min_image pot Finset.univ_nonempty
  have h : 0 ≤ ∑ i, ∑ j, (pot ((Equiv.swap i j).trans σ) - pot σ) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      sub_nonneg.mpr (min _ (Finset.mem_univ _))))
  unfold pot at h
  simp only [← Finset.sum_sub_distrib] at h
  conv at h =>
    rhs
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm] at h
  have g := h.trans (Finset.sum_le_sum (fun k _ => delta_sum (x k) (z k) σ ht ht'))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card] at g
  have pos : 0 < (Nat.card I : ℝ) := by exact_mod_cast Nat.card_pos
  have total := sub_nonneg.mp (nonneg_of_mul_nonneg_right g (by positivity))
  refine ⟨σ, fun k => ?_⟩
  rw [← Real.exp_le_exp, Real.exp_add]
  refine le_trans ?_ (total.trans (by gcongr))
  exact Finset.single_le_sum (fun i _ => (Real.exp_pos (t * gap (x i) (z i) σ)).le) (Finset.mem_univ k)

/-! ## 3. Two-Sort Mixer (Mixer) -/

def Sorted {b : ℕ} {α : Type} [Preorder α] (x : I × Fin b → α) : Prop :=
  ∀ i, Monotone fun j => x (i, j)

def Mixer {b : ℕ} (t : ℕ) (σ : Equiv.Perm (I × Fin b)) : Prop :=
  ∀ {x y : I × Fin b → Fin t} {u : Fin b → Fin t},
    Sorted x → Sorted y → Monotone u →
    (∀ i, Same (fun j => y (i, j)) (fun j => x (σ (i, j)))) →
    Same y (fun p : I × Fin b => u p.2) →
    pop (fun p => y p ≠ u p.2) ≤ Nat.card (I × Fin b) / t ^ 8

private lemma compare_prefix {b : ℕ} {p q : Fin b → Prop} (hp : Antitone p) (hq : Antitone q) :
    p ≤ q ∨ q ≤ p := by
  by_cases h : ∃ j, p j ∧ ¬ q j
  · right
    obtain ⟨j, pj, nj⟩ := h
    intro k qk
    rcases le_total k j with le | le
    · exact hp le pj
    · exact (nj (hq le qk)).elim
  · left
    exact fun j pj => by_contra (fun nj => h ⟨j, pj, nj⟩)

lemma eq_of_pop [Finite I] {p q : I → Prop} (h : p ≤ q) (eq : pop p = pop q) : p = q := by
  have := pop_sdiff_add h
  exact le_antisymm h (fun i g => by_contra (fun n =>
    pop_zero.mp (show pop (fun j => q j ∧ ¬ p j) = 0 by omega) i ⟨g, n⟩))

private abbrev Initial (b : ℕ) := {p : Fin b → Prop // Antitone p}

private lemma initial_le (b : ℕ) : Nat.card (Initial b) ≤ b + 1 := by
  let f (p : Initial b) : Fin (b + 1) := ⟨pop p.1, Nat.lt_succ_of_le
    ((pop_le _).trans (Nat.card_fin b).le)⟩
  refine (Nat.card_le_card_of_injective f ?_).trans (Nat.card_fin _).le
  intro p q h
  have eq : pop p.1 = pop q.1 := congrArg Fin.val h
  apply Subtype.ext
  cases compare_prefix p.2 q.2 with
  | inl le => exact eq_of_pop le eq
  | inr le => exact (eq_of_pop le eq.symm).symm

private def Cuts {b : ℕ} (t : ℕ) (σ : Equiv.Perm (I × Fin b)) : Prop :=
  ∀ (p : I × Fin b → Prop) (z : I → Prop),
    (∀ i, Antitone (fun j => p (i, j))) →
    gap p (fun ij => z ij.1) σ ≤ Nat.card (I × Fin b) / (t : ℝ) ^ 16

private lemma cuts_exists [Finite I] [Nonempty I] {b t : ℕ} (ht : 256 ≤ t) (hb : b = t ^ 128) :
    ∃ σ : Equiv.Perm (I × Fin b), Cuts t σ := by
  have hb_pos : 0 < b := by rw [hb]; positivity
  have : Nonempty (Fin b) := ⟨⟨0, hb_pos⟩⟩
  have htR : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  let K := I → Initial b × Prop
  have card : (Nat.card K : ℝ) ≤ Real.exp ((Nat.card I : ℝ) * (256 * (t : ℝ))) := by
    rw [Real.exp_nat_mul]
    dsimp [K]
    rw [Nat.card_fun, Nat.card_prod,
      show Nat.card Prop = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_prop], Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hinit : (Nat.card (Initial b) : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast initial_le b
    have hbR : (b : ℝ) = (t : ℝ) ^ 128 := by exact_mod_cast hb
    have hexp : (t : ℝ) ^ 256 ≤ Real.exp (256 * (t : ℝ)) := by
      rw [show (256 * (t : ℝ)) = ((256 : ℕ) : ℝ) * (t : ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ ht_pos.le (by linarith [Real.add_one_le_exp (t : ℝ)]) 256
    have ht128 : (256 : ℝ) ≤ (t : ℝ) ^ 128 := by
      have : (256 : ℝ) ≤ (t : ℝ) ^ 1 := by simpa using htR
      exact this.trans (pow_le_pow_right₀ (by linarith) (by omega))
    have hpoly : ((b : ℝ) + 1) * 2 ≤ (t : ℝ) ^ 256 := by
      rw [hbR, show (256 : ℕ) = 128 + 128 by rfl, pow_add]
      have ht128_pos : (0 : ℝ) ≤ (t : ℝ) ^ 128 := by positivity
      calc ((t : ℝ) ^ 128 + 1) * 2 ≤ (t : ℝ) ^ 128 * 256 := by linarith
        _ ≤ (t : ℝ) ^ 128 * (t : ℝ) ^ 128 := mul_le_mul_of_nonneg_left ht128 ht128_pos
    push_cast
    linarith [hinit, hpoly, hexp]
  have ht32_pos : (0 : ℝ) < 1 / (t : ℝ) ^ 32 := by positivity
  have ht32_le : 1 / (t : ℝ) ^ 32 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
  obtain ⟨σ, h⟩ := potential
    (fun k : K => fun ij : I × Fin b => (k ij.1).1.1 ij.2)
    (fun k ij => (k ij.1).2) (t := 1 / (t : ℝ) ^ 32) ht32_pos ht32_le card
  refine ⟨σ, fun p z hp => ?_⟩
  specialize h (fun i => (⟨_, hp i⟩, z i))
  change 1 / (t : ℝ) ^ 32 * gap p (fun ij => z ij.1) σ ≤ _ at h
  rw [Nat.card_prod, Nat.card_fin] at h ⊢
  have hbR : (b : ℝ) = (t : ℝ) ^ 128 := by exact_mod_cast hb
  have hmul : gap p (fun ij => z ij.1) σ ≤
      (t : ℝ) ^ 32 * ((Nat.card I : ℝ) * (256 * (t : ℝ)) +
        (1 / (t : ℝ) ^ 32) ^ 2 * ((Nat.card I * b : ℕ) : ℝ) / 2) := by
    have h1 := mul_le_mul_of_nonneg_left h (pow_nonneg ht_pos.le 32)
    have hcancel : (t : ℝ) ^ 32 * (1 / (t : ℝ) ^ 32 * gap p (fun ij => z ij.1) σ) =
        gap p (fun ij => z ij.1) σ := by
      field_simp [ht_pos.ne']
    linarith
  refine hmul.trans ?_
  push_cast
  rw [hbR]
  have h1 : (t : ℝ) ^ 32 * (256 * (t : ℝ)) ≤ (t : ℝ) ^ 128 / (2 * (t : ℝ) ^ 16) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : (t : ℝ) ^ 32 * (256 * (t : ℝ)) * (2 * (t : ℝ) ^ 16) = 512 * (t : ℝ) ^ 49 := by
      rw [show (49 : ℕ) = 32 + (1 + 16) by rfl, pow_add, pow_add, pow_one]
      generalize (t : ℝ) ^ 32 = A; generalize (t : ℝ) ^ 16 = B; ring
    rw [hpow]
    have ht2 : (512 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith only [htR]
    have ht79 : (t : ℝ) ^ 2 * (t : ℝ) ^ 49 ≤ (t : ℝ) ^ 128 := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    exact (mul_le_mul_of_nonneg_right ht2 (pow_nonneg ht_pos.le 49)).trans ht79
  have h2 : (t : ℝ) ^ 32 * ((1 / (t : ℝ) ^ 32) ^ 2 * ((Nat.card I : ℝ) * (t : ℝ) ^ 128) / 2) ≤
      (Nat.card I : ℝ) * ((t : ℝ) ^ 128 / (2 * (t : ℝ) ^ 16)) := by
    have hsimp : (t : ℝ) ^ 32 * ((1 / (t : ℝ) ^ 32) ^ 2 * ((Nat.card I : ℝ) * (t : ℝ) ^ 128) / 2) =
        (Nat.card I : ℝ) * ((t : ℝ) ^ 128 / (2 * (t : ℝ) ^ 32)) := by
      field_simp [ht_pos.ne']
    rw [hsimp]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : (t : ℝ) ^ 16 ≤ (t : ℝ) ^ 32 := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have h3 : (Nat.card I : ℝ) * ((t : ℝ) ^ 128 / (2 * (t : ℝ) ^ 16)) +
      (Nat.card I : ℝ) * ((t : ℝ) ^ 128 / (2 * (t : ℝ) ^ 16)) =
      (Nat.card I : ℝ) * (t : ℝ) ^ 128 / (t : ℝ) ^ 16 := by
    generalize (t : ℝ) ^ 128 = A; generalize (t : ℝ) ^ 16 = B; ring
  have h1' := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (Nat.card I))
  have hdist : (t : ℝ) ^ 32 * ((Nat.card I : ℝ) * (256 * (t : ℝ)) +
      (1 / (t : ℝ) ^ 32) ^ 2 * ((Nat.card I : ℝ) * (t : ℝ) ^ 128) / 2) =
      (Nat.card I : ℝ) * ((t : ℝ) ^ 32 * (256 * (t : ℝ))) +
      (t : ℝ) ^ 32 * ((1 / (t : ℝ) ^ 32) ^ 2 * ((Nat.card I : ℝ) * (t : ℝ) ^ 128) / 2) := by
    generalize (t : ℝ) ^ 32 = A; generalize (t : ℝ) ^ 128 = B; ring
  linarith

private lemma hamming [Finite I] (x y z : I → Prop) (eq : pop x = pop y)
    (h : ∀ i, (z i → y i → x i) ∧ (¬ z i → x i → y i)) :
    (pop (fun i => x i ≠ y i) : ℝ) =
      2 * ((pop (fun i => x i ∧ z i) : ℝ) - pop (fun i => y i ∧ z i)) := by
  let _ := Fintype.ofFinite I
  conv => rhs; rw [← sub_zero (2 * _),
    ← show (pop x : ℝ) - pop y = 0 by rw [eq, sub_self]]
  simp only [pop_eq, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  specialize h i
  by_cases a : x i <;> by_cases b : y i <;> by_cases c : z i <;>
    simp [a, b, c] at h ⊢
  norm_num

private lemma prediction [Finite I] [Nonempty I] {b : ℕ} (hb : 0 < b)
    (y : Fin b → Prop) (z : I → Prop) :
    (pop (fun ij : I × Fin b => y ij.2) : ℝ) *
      pop (fun ij : I × Fin b => z ij.1) / Nat.card (I × Fin b) =
      pop (fun ij : I × Fin b => y ij.2 ∧ z ij.1) := by
  have left := pop_prod (fun _ : I => True) y
  simp only [true_and, pop_univ] at left
  rw [left, pop_lift, show pop (fun ij : I × Fin b => y ij.2 ∧ z ij.1) = pop z * pop y from by
    simpa [and_comm] using pop_prod z y, Nat.card_prod, Nat.card_fin]
  have hI : (Nat.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := I)).ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  push_cast
  field_simp [hI, hb']

private lemma binary [Finite I] [Nonempty I] {b t : ℕ} (hb : 0 < b)
    {σ : Equiv.Perm (I × Fin b)} (K : Cuts t σ)
    (p q : I × Fin b → Prop) (y : Fin b → Prop)
    (hp : ∀ i, Antitone (fun j => p (i, j))) (hq : ∀ i, Antitone (fun j => q (i, j)))
    (hy : Antitone y)
    (row : ∀ i, Same (fun j => q (i, j)) (fun j => p (σ (i, j))))
    (eq : pop q = pop (fun ij : I × Fin b => y ij.2)) :
    (pop (fun ij => q ij ≠ y ij.2) : ℝ) ≤ 2 * (Nat.card (I × Fin b) / (t : ℝ) ^ 16) := by
  let z i := y ≤ fun j => q (i, j)
  have d : pop q = pop p := ((Same.row row).trans (Same.pull _ _)).pop id
  have e : pop (fun ij => q ij ∧ z ij.1) = pop (fun ij => p (σ ij) ∧ z ij.1) :=
    (Same.row (fun i => (row i).map (fun v => v ∧ z i))).pop id
  have h := K p z hp
  rw [gap, ← e, ← d, eq, prediction hb y z] at h
  rw [hamming q (fun ij => y ij.2) (fun ij => z ij.1) eq]
  · exact mul_le_mul_of_nonneg_left h (by norm_num)
  · exact fun ⟨i, j⟩ => ⟨fun h => h j, fun h => (compare_prefix (hq i) hy).resolve_right h j⟩

lemma mixer [Finite I] [Nonempty I] {b t : ℕ} (ht : 256 ≤ t) (hb : b = t ^ 128) :
    ∃ σ : Equiv.Perm (I × Fin b), Mixer t σ := by
  have hb_pos : 0 < b := by rw [hb]; positivity
  obtain ⟨σ, K⟩ := cuts_exists (I := I) ht hb
  refine ⟨σ, ?_⟩
  intro x y u hx hy hu row eq
  let p (v : Fin t) (ij : I × Fin b) := (y ij ≤ v) ≠ (u ij.2 ≤ v)
  have low : pop (fun ij => y ij ≠ u ij.2) ≤ ∑ v, pop (p v) := by
    apply le_trans _ (pop_ex p)
    refine pop_mono (fun ij h => ?_)
    rcases lt_or_gt_of_ne h with lt | lt
    · exact ⟨y ij, by simp [p, lt]⟩
    · exact ⟨u ij.2, by simp [p, lt]⟩
  have high : ((∑ v, pop (p v) : ℕ) : ℝ) ≤
      ∑ _v : Fin t, 2 * (Nat.card (I × Fin b) / (t : ℝ) ^ 16) := by
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    exact binary hb_pos K (fun ij => x ij ≤ v) (fun ij => y ij ≤ v) (fun j => u j ≤ v)
      (fun i _ _ h => le_trans (hx i h))
      (fun i _ _ h => le_trans (hy i h))
      (fun _ _ h => le_trans (hu h))
      (fun i => (row i).map (· ≤ v)) (eq.pop (· ≤ v))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at high
  rw [Nat.le_div_iff_mul_le (by positivity)]
  have hlowR : (pop (fun ij => y ij ≠ u ij.2) : ℝ) ≤
      (t : ℝ) * (2 * (Nat.card (I × Fin b) / (t : ℝ) ^ 16)) :=
    (by exact_mod_cast low : (pop (fun ij => y ij ≠ u ij.2) : ℝ) ≤ _).trans high
  have htR : (256 : ℝ) ≤ t := by exact_mod_cast ht
  have ht_pos : (0 : ℝ) < t := by linarith
  have hmul : (pop (fun ij => y ij ≠ u ij.2) : ℝ) * (t : ℝ) ^ 8 ≤ (Nat.card (I × Fin b) : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hlowR (pow_nonneg ht_pos.le 8)
    have h2 : (t : ℝ) * (2 * ((Nat.card (I × Fin b) : ℝ) / (t : ℝ) ^ 16)) * (t : ℝ) ^ 8 =
        (Nat.card (I × Fin b) : ℝ) * (2 / (t : ℝ) ^ 7) := by
      field_simp [ht_pos.ne']
    have h3 : (2 : ℝ) / (t : ℝ) ^ 7 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ (t : ℝ) ^ 1 := by linarith
      exact this.trans (pow_le_pow_right₀ (by linarith) (by omega))
    calc
      (pop (fun ij => y ij ≠ u ij.2) : ℝ) * (t : ℝ) ^ 8
          ≤ (Nat.card (I × Fin b) : ℝ) * (2 / (t : ℝ) ^ 7) := by linarith
      _ ≤ (Nat.card (I × Fin b) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ = (Nat.card (I × Fin b) : ℝ) := mul_one _
  exact_mod_cast hmul

/-! ## 4. Certified Local Row Sort (Local) -/

def pad (W : ℕ) {α : Type} [Bus α] [Finite (Bus.Pin α)] (x : α) : Bits W :=
  fun j => if h : j.val < width α then Bus.send x ((Finite.equivFin _).symm ⟨_, h⟩) else false

lemma pad_gates (W : ℕ) (α : Type) [Bus α] [Finite (Bus.Pin α)] :
    Gates (fun x : α => pad W x) 0 := by
  apply Cost.piZero
  intro j
  by_cases hj : j.val < width α
  · exact ((Cost.own α).send_wire.eval ((Finite.equivFin (Bus.Pin α)).symm ⟨j.val, hj⟩)).congr
      (fun x => by simp [pad, hj])
  · exact (Cost.const _ false).congr (fun x => by simp [pad, hj])

lemma pad_inj {W : ℕ} {α : Type} [Bus α] [Finite (Bus.Pin α)] (h : width α ≤ W) :
    Function.Injective (fun x : α => pad W x) := by
  intro x y eq
  apply Bus.inj
  funext i
  let j := Finite.equivFin _ i
  have hj : j.val < width α := j.isLt
  have := congrFun eq (⟨_, hj.trans_le h⟩ : Fin W)
  simp only [pad, dite_eq_left hj] at this
  change Bus.send x ((Finite.equivFin (Bus.Pin α)).symm j) =
    Bus.send y ((Finite.equivFin (Bus.Pin α)).symm j) at this
  simpa only [j, Equiv.symm_apply_apply] using this

abbrev Rec (n w : ℕ) := Fin n × Bits w

abbrev Rows (B b n w : ℕ) := Fin B × Fin b → Rec n w

abbrev Table (B b n w : ℕ) := Rows B b n w × (Fin B → Fin b → Fin b)

namespace Local

variable {B b n w : ℕ}

def check (t : Table B b n w) : Prop :=
  ∀ i, StrictMono (fun j => toLex ((t.1 (i, j)).1, t.2 i j))

def socket (x : Rows B b n w) (t : Table B b n w) (i : Fin B) : Call b (4 * w) :=
  ⟨t.2 i, fun j => pad _ (t.1 (i, j)), fun j => pad _ (x (i, j))⟩

def perm (x : Rows B b n w) (i : Fin B) : Equiv.Perm (Fin b) :=
  Tuple.sort (fun j => (x (i, j)).1)

def sort (x : Rows B b n w) : Table B b n w :=
  ((fun p => x (p.1, perm x p.1 p.2)), fun i => perm x i)

lemma sorted (x : Rows B b n w) : Sorted (fun p => ((sort x).1 p).1) :=
  fun i => Tuple.monotone_sort (fun j => (x (i, j)).1)

lemma row (x : Rows B b n w) (i : Fin B) :
    Same (fun j => (sort x).1 (i, j)) (fun j => x (i, j)) :=
  ⟨perm x i, fun _ => rfl⟩

lemma same (x : Rows B b n w) : Same (sort x).1 x :=
  Same.row (row x)

lemma verify (x : Rows B b n w) (t : Table B b n w) (h : Nat.clog 2 n ≤ w) :
    check t ∧ (∀ i, (socket x t i).Valid) ↔ t = sort x := by
  have hw : width (Rec n w) ≤ 4 * w := by
    rw [width_prod, width_fin, width_bits]; omega
  constructor
  · rintro ⟨hc, hv⟩
    let e i := Equiv.ofBijective (t.2 i) (hv i).1
    have eq i j : t.1 (i, j) = x (i, e i j) :=
      (pad_inj (α := Rec n w) (W := 4 * w) hw) ((hv i).2 j).symm
    have pe i : e i = perm x i := by
      rw [perm, Tuple.eq_sort_iff']
      have := hc i
      simp_rw [eq] at this
      exact this
    exact Prod.ext
      (funext (fun ⟨i, j⟩ => by rw [eq, pe]; rfl))
      (funext (fun i => by change ⇑(e i) = _; rw [pe]; rfl))
  · rintro rfl
    refine ⟨?_, fun i => ⟨(perm x i).bijective, fun _ => rfl⟩⟩
    intro i
    exact (Tuple.eq_sort_iff' (f := fun j => (x (i, j)).1)).1 rfl

lemma check_gates :
    Gates (fun t : Table B b n w => check t)
      (2 ^ 40 * B * b * (1 + Nat.clog 2 n + Nat.clog 2 b)) := by
  cases b with
  | zero =>
    have htr : ∀ t : Table B 0 n w, check t := fun _ _ i => Fin.elim0 i
    exact ((Cost.const _ True).congr (fun t => propext (by simp [htr t]))).le (by omega)
  | succ b' =>
    have hstep : Cost (.own (Table B (b' + 1) n w))
        (fun t => ∀ i : Fin B, ∀ j : Fin b',
          (t.1 (i, j.castSucc)).1 < (t.1 (i, j.succ)).1 ∨
          ((t.1 (i, j.castSucc)).1 = (t.1 (i, j.succ)).1 ∧ t.2 i j.castSucc < t.2 i j.succ))
        (B * (b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2) + b') + B) := by
      have hrows : Cost (.own (Table B (b' + 1) n w))
          (fun t => fun i : Fin B => ∀ j : Fin b',
            (t.1 (i, j.castSucc)).1 < (t.1 (i, j.succ)).1 ∨
            ((t.1 (i, j.castSucc)).1 = (t.1 (i, j.succ)).1 ∧ t.2 i j.castSucc < t.2 i j.succ))
          (B * (b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2) + b')) := by
        simpa [Nat.card_fin] using Cost.piConst (ι := Fin B) (fun i => by
          have hj : Cost (.own (Table B (b' + 1) n w))
              (fun t => fun j : Fin b' =>
                (t.1 (i, j.castSucc)).1 < (t.1 (i, j.succ)).1 ∨
                ((t.1 (i, j.castSucc)).1 = (t.1 (i, j.succ)).1 ∧ t.2 i j.castSucc < t.2 i j.succ))
              (b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2)) := by
            simpa [Nat.card_fin] using Cost.piConst (ι := Fin b') (fun j => by
              have ha : Cost (.own (Table B (b' + 1) n w)) (fun t => (t.1 (i, j.castSucc)).1) 0 :=
                ((Cost.own _).fst.eval (i, j.castSucc)).fst
              have hb : Cost (.own (Table B (b' + 1) n w)) (fun t => (t.1 (i, j.succ)).1) 0 :=
                ((Cost.own _).fst.eval (i, j.succ)).fst
              have hlt1 := (ha.pair hb).map (Gates.fin_lt n)
              have heq1 := (ha.pair hb).map (Gates.eq_pin (α := Fin n))
              rw [width_fin] at heq1
              have hc : Cost (.own (Table B (b' + 1) n w)) (fun t => t.2 i j.castSucc) 0 :=
                ((Cost.own _).snd.eval i).eval j.castSucc
              have hd : Cost (.own (Table B (b' + 1) n w)) (fun t => t.2 i j.succ) 0 :=
                ((Cost.own _).snd.eval i).eval j.succ
              have hlt2 := (hc.pair hd).map (Gates.fin_lt (b' + 1))
              exact (hlt1.orProp (heq1.andProp hlt2)).le (by omega))
          simpa [Nat.card_fin] using hj.map (Gates.allFin (ι := Fin b')))
      simpa [Nat.card_fin] using hrows.map (Gates.allFin (ι := Fin B))
    have heqv : ∀ t : Table B (b' + 1) n w,
        (∀ i : Fin B, ∀ j : Fin b',
          (t.1 (i, j.castSucc)).1 < (t.1 (i, j.succ)).1 ∨
          ((t.1 (i, j.castSucc)).1 = (t.1 (i, j.succ)).1 ∧ t.2 i j.castSucc < t.2 i j.succ)) =
        check t := by
      intro t
      unfold check
      simp only [Fin.strictMono_iff_lt_succ, Prod.Lex.toLex_lt_toLex]
    have hbd : B * (b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2) + b') + B ≤
        2 ^ 40 * B * (b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1)) := by
      have hc : (100 : ℕ) ≤ 2 ^ 40 := by norm_num
      have h1 : b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2) + b' + 1 ≤
          100 * (b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1)) := by
        nlinarith
      have h2 := Nat.mul_le_mul_left B h1
      have h3 := Nat.mul_le_mul_right ((b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1)))
        (Nat.mul_le_mul_right B hc)
      have heq1 : B * (b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2) + b' + 1) =
          B * (b' * (10 * Nat.clog 2 n + 8 * Nat.clog 2 (b' + 1) + 2) + b') + B := by ring
      have heq2 : B * (100 * (b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1))) =
          100 * B * ((b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1))) := by ring
      have heq3 : 2 ^ 40 * B * ((b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1))) =
          2 ^ 40 * B * (b' + 1) * (1 + Nat.clog 2 n + Nat.clog 2 (b' + 1)) := by
        rw [← mul_assoc]
      rw [heq1, heq2] at h2
      exact h2.trans (h3.trans_eq heq3)
    exact (hstep.congr heqv).le hbd

end Local

end Conjectures.Bsd.ShaFlatsIndstepV1.Speed.Radix
