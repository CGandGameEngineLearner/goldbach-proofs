import Mathlib


namespace Ra05Graph

open Finset

section GraphCore

variable {n : ℕ} (G : Fin n → Fin n → Bool)

def gVal (i j : Fin n) : ℤ := if G i j then 1 else 0
def degZ (i : Fin n) : ℤ := ∑ j : Fin n, gVal G i j
def s2Z : ℤ := ∑ i : Fin n, degZ G i * (degZ G i - 1)
def D1Z (u : Fin n) : ℤ := ∑ x : Fin n, (2 * degZ G x - 1) * gVal G x u
def M2Z (u v : Fin n) : ℤ := ∑ x : Fin n, gVal G x u * gVal G x v
def dW (W : Finset (Fin n)) (u : Fin n) : ℕ := (W.filter (fun v => G u v = true)).card
def B (W : Finset (Fin n)) : ℕ := ∑ u ∈ W, dW G W u * (dW G W u - 1)
def dSZ (S : Finset (Fin n)) (u : Fin n) : ℤ := ∑ v ∈ S, gVal G u v

lemma dW_cast_eq (W : Finset (Fin n)) (u : Fin n) :
    (dW G W u : ℤ) = ∑ v ∈ W, gVal G u v := by
  simp only [dW, gVal, sum_boole]

lemma dW_compl_cast (S : Finset (Fin n)) (u : Fin n) :
    (dW G (univ \ S) u : ℤ) = degZ G u - dSZ G S u := by
  rw [dW_cast_eq, degZ, dSZ]
  have h := sum_sdiff (f := fun v => gVal G u v) (subset_univ S)
  linarith

lemma nat_mul_pred_cast (m : ℕ) : ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  cases m with
  | zero => simp
  | succ k => push_cast; ring

lemma B_univ_cast : (B G univ : ℤ) = s2Z G := by
  rw [B, Nat.cast_sum, s2Z]
  refine sum_congr rfl fun u _ => ?_
  rw [nat_mul_pred_cast, dW_cast_eq]
  rfl

lemma B_compl_eq (hSym : ∀ i j, G i j = G j i) (S : Finset (Fin n)) :
    (B G (univ \ S) : ℤ) =
      s2Z G - ∑ u ∈ S, D1Z G u + ∑ u ∈ S, ∑ v ∈ S, M2Z G u v -
      ∑ u ∈ S, (degZ G u - dSZ G S u) * (degZ G u - dSZ G S u - 1) := by
  have hB : (B G (univ \ S) : ℤ) =
      ∑ x ∈ univ \ S, (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1) := by
    rw [B, Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [nat_mul_pred_cast, dW_compl_cast G S x]
  rw [hB]
  have hsplit : (∑ x ∈ univ \ S, (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1)) =
      (∑ x : Fin n, (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1)) -
      (∑ x ∈ S, (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1)) := by
    have := sum_sdiff (f := fun x => (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1))
      (subset_univ S)
    linarith
  rw [hsplit]
  have hexp : ∀ x : Fin n,
      (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1) =
      degZ G x * (degZ G x - 1) - (2 * degZ G x - 1) * dSZ G S x + dSZ G S x * dSZ G S x := by
    intro x; ring
  have htop : (∑ x : Fin n, (degZ G x - dSZ G S x) * (degZ G x - dSZ G S x - 1)) =
      s2Z G - ∑ u ∈ S, D1Z G u + ∑ u ∈ S, ∑ v ∈ S, M2Z G u v := by
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
    have h1 : (∑ x : Fin n, (2 * degZ G x - 1) * dSZ G S x) = ∑ u ∈ S, D1Z G u := by
      simp only [dSZ, mul_sum, D1Z]
      rw [sum_comm]
    have h2 : (∑ x : Fin n, dSZ G S x * dSZ G S x) = ∑ u ∈ S, ∑ v ∈ S, M2Z G u v := by
      have h2a : ∀ x : Fin n, dSZ G S x * dSZ G S x = ∑ u ∈ S, ∑ v ∈ S, gVal G x u * gVal G x v := fun x => by
        rw [dSZ, sum_mul]
        refine sum_congr rfl fun u _ => mul_sum _ _ _
      simp_rw [h2a]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      rfl
    rw [h1, h2]
    rfl
  rw [htop]

lemma gVal_symm (hSym : ∀ i j, G i j = G j i) (i j : Fin n) : gVal G i j = gVal G j i := by
  simp only [gVal, hSym i j]

lemma gVal_self (hIrr : ∀ i, G i i = false) (i : Fin n) : gVal G i i = 0 := by
  simp only [gVal, hIrr i, Bool.false_eq_true, ↓reduceIte]

lemma gVal_sq (i j : Fin n) : gVal G i j * gVal G i j = gVal G i j := by
  unfold gVal; cases G i j <;> simp

lemma M2Z_self (hSym : ∀ i j, G i j = G j i) (u : Fin n) : M2Z G u u = degZ G u := by
  unfold M2Z degZ
  refine sum_congr rfl fun x _ => ?_
  rw [gVal_sq, gVal_symm G hSym x u]

lemma B_compl_triple_eq (hSym : ∀ i j, G i j = G j i) (hIrr : ∀ i, G i i = false)
    {u v w : Fin n} (huv : G u v = true) (huw : G u w = true) (hvw : v ≠ w) :
    (B G (univ \ ({u, v, w} : Finset (Fin n))) : ℤ) =
      (s2Z G - D1Z G u + degZ G u - (degZ G u - 2) * (degZ G u - 3)) +
      (degZ G v - D1Z G v + 2 * M2Z G u v - (degZ G v - 1) * (degZ G v - 2)) +
      (degZ G w - D1Z G w + 2 * M2Z G u w - (degZ G w - 1) * (degZ G w - 2)) +
      2 * (M2Z G v w + gVal G v w * (degZ G v + degZ G w - 4)) := by
  have hne_uv : u ≠ v := fun h => by subst h; rw [hIrr] at huv; cases huv
  have hne_uw : u ≠ w := fun h => by subst h; rw [hIrr] at huw; cases huw
  have hguv : gVal G u v = 1 := by simp [gVal, huv]
  have hguw : gVal G u w = 1 := by simp [gVal, huw]
  have hgvu : gVal G v u = 1 := by rw [gVal_symm G hSym]; exact hguv
  have hgwu : gVal G w u = 1 := by rw [gVal_symm G hSym]; exact hguw
  have hM2_sym : ∀ a b, M2Z G a b = M2Z G b a := fun a b => by
    unfold M2Z; refine sum_congr rfl fun x _ => mul_comm _ _
  rw [B_compl_eq G hSym {u, v, w}]
  have hs3 : ∀ f : Fin n → ℤ, ∑ x ∈ ({u, v, w} : Finset (Fin n)), f x = f u + f v + f w := by
    intro f; rw [sum_insert (by simp [hne_uv, hne_uw]), sum_pair hvw]; ring
  rw [hs3 (D1Z G)]
  have hMsum : (∑ a ∈ ({u, v, w} : Finset (Fin n)), ∑ b ∈ ({u, v, w} : Finset (Fin n)), M2Z G a b) =
      degZ G u + degZ G v + degZ G w + 2 * (M2Z G u v + M2Z G u w + M2Z G v w) := by
    simp_rw [hs3]
    rw [M2Z_self G hSym u, M2Z_self G hSym v, M2Z_self G hSym w,
      hM2_sym v u, hM2_sym w u, hM2_sym w v]; ring
  rw [hMsum, hs3 (fun x => (degZ G x - dSZ G {u, v, w} x) * (degZ G x - dSZ G {u, v, w} x - 1))]
  have hdu : dSZ G {u, v, w} u = 2 := by rw [dSZ, hs3, gVal_self G hIrr u, hguv, hguw]; ring
  have hdv : dSZ G {u, v, w} v = 1 + gVal G v w := by rw [dSZ, hs3, hgvu, gVal_self G hIrr v]; ring
  have hdw : dSZ G {u, v, w} w = 1 + gVal G v w := by
    rw [dSZ, hs3, hgwu, gVal_symm G hSym w v, gVal_self G hIrr w]; ring
  rw [hdu, hdv, hdw]
  have hgsq := gVal_sq G v w
  nlinarith

lemma sum_cherries_B_compl_eq_n2 (hSym : ∀ i j, G i j = G j i) (hIrr : ∀ i, G i i = false) :
    ((∑ t ∈ (univ ×ˢ (univ ×ˢ univ) : Finset (Fin n × Fin n × Fin n)).filter
        (fun t => t.2.1 ≠ t.2.2 ∧ G t.1 t.2.1 = true ∧ G t.1 t.2.2 = true),
        B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) : ℕ) : ℤ) =
      (∑ u : Fin n, degZ G u * (degZ G u - 1) * (s2Z G - D1Z G u + degZ G u - (degZ G u - 2) * (degZ G u - 3))) +
      2 * (∑ u : Fin n, ∑ v : Fin n, gVal G u v * (degZ G u - 1) *
        (degZ G v - D1Z G v + 2 * M2Z G u v - (degZ G v - 1) * (degZ G v - 2))) +
      2 * (∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else
        M2Z G v w * (M2Z G v w + gVal G v w * (degZ G v + degZ G w - 4))) := by
  let S3 := (univ ×ˢ (univ ×ˢ univ) : Finset (Fin n × Fin n × Fin n)).filter
    (fun t => t.2.1 ≠ t.2.2 ∧ G t.1 t.2.1 = true ∧ G t.1 t.2.2 = true)
  have hcast : ((∑ t ∈ S3, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) : ℕ) : ℤ) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if v ≠ w ∧ G u v = true ∧ G u w = true then
          (B G (univ \ ({u, v, w} : Finset (Fin n))) : ℤ)
        else 0 := by
    rw [Nat.cast_sum]
    rw [show S3 = (univ ×ˢ (univ ×ˢ univ)).filter _ from rfl, sum_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_product]
  rw [hcast]
  have hcongr : ∀ u v w : Fin n,
      (if v ≠ w ∧ G u v = true ∧ G u w = true then (B G (univ \ ({u, v, w} : Finset (Fin n))) : ℤ) else 0) =
      (if v = w then 0 else gVal G u v * gVal G u w *
        ((s2Z G - D1Z G u + degZ G u - (degZ G u - 2) * (degZ G u - 3)) +
         (degZ G v - D1Z G v + 2 * M2Z G u v - (degZ G v - 1) * (degZ G v - 2)) +
         (degZ G w - D1Z G w + 2 * M2Z G u w - (degZ G w - 1) * (degZ G w - 2)) +
         2 * (M2Z G v w + gVal G v w * (degZ G v + degZ G w - 4)))) := by
    intro u v w
    by_cases hvw : v = w
    · simp [hvw]
    · by_cases huv : G u v = true <;> by_cases huw : G u w = true
      · rw [if_pos ⟨hvw, huv, huw⟩, if_neg hvw]
        have hg1 : gVal G u v = 1 := by simp [gVal, huv]
        have hg2 : gVal G u w = 1 := by simp [gVal, huw]
        rw [hg1, hg2, one_mul, one_mul]
        exact B_compl_triple_eq G hSym hIrr huv huw hvw
      · simp [hvw, huv, huw, gVal]
      · simp [hvw, huv, huw, gVal]
      · simp [hvw, huv, huw, gVal]
  simp_rw [hcongr]
  have hsplit_inner : ∀ u : Fin n,
      (∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w) =
      degZ G u * (degZ G u - 1) := fun u => by
    have h1 : ∀ v w : Fin n, (if v = w then (0 : ℤ) else gVal G u v * gVal G u w) =
        gVal G u v * gVal G u w - if v = w then gVal G u v else 0 := fun v w => by
      by_cases h : v = w
      · subst h; rw [if_pos rfl, if_pos rfl, gVal_sq]; ring
      · rw [if_neg h, if_neg h]; ring
    simp_rw [h1, sum_sub_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    have h2 : ∑ v : Fin n, gVal G u v * degZ G u = degZ G u * degZ G u := by rw [← sum_mul]; rfl
    change (∑ v : Fin n, gVal G u v * degZ G u) - degZ G u = _
    rw [h2]; ring
  have hsplit_v : ∀ (u : Fin n) (F : Fin n → ℤ),
      (∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w * F v) =
      ∑ v : Fin n, gVal G u v * (degZ G u - 1) * F v := fun u F => by
    refine sum_congr rfl fun v _ => ?_
    have h1 : ∀ w : Fin n, (if v = w then 0 else gVal G u v * gVal G u w * F v) =
        gVal G u v * F v * gVal G u w - if v = w then gVal G u v * F v else 0 := fun w => by
      by_cases h : v = w
      · subst h; rw [if_pos rfl, if_pos rfl]
        have hsq := gVal_sq G u v
        calc (0 : ℤ) = (gVal G u v * gVal G u v - gVal G u v) * F v := by rw [hsq]; ring
          _ = gVal G u v * F v * gVal G u v - gVal G u v * F v := by ring
      · rw [if_neg h, if_neg h]; ring
    simp_rw [h1, sum_sub_distrib, ← mul_sum]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    change gVal G u v * F v * degZ G u - gVal G u v * F v = _
    ring
  let A : Fin n → ℤ := fun u => s2Z G - D1Z G u + degZ G u - (degZ G u - 2) * (degZ G u - 3)
  let F : Fin n → Fin n → ℤ := fun u v => degZ G v - D1Z G v + 2 * M2Z G u v - (degZ G v - 1) * (degZ G v - 2)
  let H : Fin n → Fin n → ℤ := fun v w => 2 * (M2Z G v w + gVal G v w * (degZ G v + degZ G w - 4))
  have hsep : ∀ u v w : Fin n,
      (if v = w then 0 else gVal G u v * gVal G u w * (A u + F u v + F u w + H v w)) =
      (if v = w then 0 else gVal G u v * gVal G u w) * A u +
      (if v = w then 0 else gVal G u v * gVal G u w * F u v) +
      (if v = w then 0 else gVal G u v * gVal G u w * F u w) +
      (if v = w then 0 else gVal G u v * gVal G u w * H v w) := fun u v w => by
    split_ifs <;> ring
  change (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
      if v = w then 0 else gVal G u v * gVal G u w * (A u + F u v + F u w + H v w)) = _
  simp_rw [hsep, sum_add_distrib]
  have hT1 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, (if v = w then 0 else gVal G u v * gVal G u w) * A u) =
      ∑ u : Fin n, degZ G u * (degZ G u - 1) * A u := by
    refine sum_congr rfl fun u _ => ?_
    have hpull : (∑ v : Fin n, ∑ w : Fin n, (if v = w then 0 else gVal G u v * gVal G u w) * A u) =
        (∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w) * A u := by
      rw [sum_mul]; refine sum_congr rfl fun v _ => (sum_mul _ _ _).symm
    rw [hpull, hsplit_inner u]
  have hT2 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w * F u v) =
      ∑ u : Fin n, ∑ v : Fin n, gVal G u v * (degZ G u - 1) * F u v :=
    sum_congr rfl fun u _ => hsplit_v u (F u)
  have hT3 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w * F u w) =
      ∑ u : Fin n, ∑ v : Fin n, gVal G u v * (degZ G u - 1) * F u v := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    have hsw : (∑ w : Fin n, ∑ v : Fin n, if v = w then 0 else gVal G u v * gVal G u w * F u w) =
        ∑ w : Fin n, ∑ v : Fin n, if w = v then 0 else gVal G u w * gVal G u v * F u w := by
      refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
      by_cases h : v = w
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    rw [hsw]
    exact hsplit_v u (F u)
  have hT4 : (∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w * H v w) =
      2 * ∑ v : Fin n, ∑ w : Fin n, if v = w then 0 else
        M2Z G v w * (M2Z G v w + gVal G v w * (degZ G v + degZ G w - 4)) := by
    rw [sum_comm]
    have hswap : (∑ v : Fin n, ∑ u : Fin n, ∑ w : Fin n, if v = w then 0 else gVal G u v * gVal G u w * H v w) =
        ∑ v : Fin n, ∑ w : Fin n, ∑ u : Fin n, if v = w then 0 else gVal G u v * gVal G u w * H v w :=
      sum_congr rfl fun v _ => sum_comm
    rw [hswap, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w _ => ?_
    by_cases hvw : v = w
    · subst hvw; simp
    · simp only [if_neg hvw, H]
      rw [← sum_mul]
      change M2Z G v w * (2 * _) = _
      ring
  rw [hT1, hT2, hT3, hT4]
  ring

lemma psd_of_cholesky_dd {M L : Fin n → Fin n → ℤ} {S_scale : ℤ}
    (hS : 0 < S_scale) (hSymM : ∀ i j, M i j = M j i)
    (hDD : ∀ i : Fin n,
      ∑ j ∈ univ.erase i, |S_scale * M i j - ∑ t : Fin n, L i t * L j t| ≤
      S_scale * M i i - ∑ t : Fin n, L i t * L i t) :
    ∀ z : Fin n → ℤ, 0 ≤ ∑ i : Fin n, ∑ j : Fin n, M i j * z i * z j := by
  intro z
  let R : Fin n → Fin n → ℤ := fun i j => S_scale * M i j - ∑ t : Fin n, L i t * L j t
  have hSymR : ∀ i j, R i j = R j i := fun i j => by
    simp only [R, hSymM i j]; congr 1; refine sum_congr rfl fun _ _ => mul_comm _ _
  have hdecomp : S_scale * (∑ i : Fin n, ∑ j : Fin n, M i j * z i * z j) =
      (∑ t : Fin n, (∑ i : Fin n, L i t * z i) ^ 2) +
      (∑ i : Fin n, ∑ j : Fin n, R i j * z i * z j) := by
    have hL : (∑ t : Fin n, (∑ i : Fin n, L i t * z i) ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n, (∑ t : Fin n, L i t * L j t) * z i * z j := by
      simp_rw [sq, sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun t _ => by ring
    rw [hL, mul_sum]
    simp_rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [R]; ring
  have hsq : 0 ≤ ∑ t : Fin n, (∑ i : Fin n, L i t * z i) ^ 2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hR : 0 ≤ 2 * (∑ i : Fin n, ∑ j : Fin n, R i j * z i * z j) := by
    have hsplit : ∀ i : Fin n, (∑ j : Fin n, R i j * z i * z j) =
        R i i * z i * z i + ∑ j ∈ univ.erase i, R i j * z i * z j := fun i => by
      rw [← add_sum_erase _ _ (mem_univ i)]
    simp_rw [hsplit, sum_add_distrib, mul_add]
    have hsym_abs : ∑ i : Fin n, ∑ j ∈ univ.erase i, |R i j| * z j ^ 2 =
        ∑ i : Fin n, ∑ j ∈ univ.erase i, |R i j| * z i ^ 2 := by
      have h1 : ∀ f : Fin n → Fin n → ℤ,
          ∑ i : Fin n, ∑ j ∈ univ.erase i, f i j =
          ∑ i : Fin n, ∑ j : Fin n, if j = i then 0 else f i j := fun f =>
        sum_congr rfl fun i _ => by rw [sum_ite, filter_ne', sum_const_zero, zero_add]
      rw [h1, h1, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij, hSymR j i]
    have hdiag : 2 * ∑ i : Fin n, R i i * z i * z i =
        2 * ∑ i : Fin n, (R i i - ∑ j ∈ univ.erase i, |R i j|) * z i ^ 2 +
        ∑ i : Fin n, ∑ j ∈ univ.erase i, (|R i j| * z i ^ 2 + |R i j| * z j ^ 2) := by
      simp_rw [sum_add_distrib]
      rw [hsym_abs]
      have h2 : ∑ i : Fin n, ∑ j ∈ univ.erase i, |R i j| * z i ^ 2 =
          ∑ i : Fin n, (∑ j ∈ univ.erase i, |R i j|) * z i ^ 2 :=
        sum_congr rfl fun i _ => (sum_mul _ _ _).symm
      rw [h2, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => by ring
    rw [hdiag, add_assoc]
    refine add_nonneg ?_ ?_
    · refine mul_nonneg (by norm_num) (sum_nonneg fun i _ => ?_)
      exact mul_nonneg (sub_nonneg.mpr (hDD i)) (sq_nonneg (z i))
    · rw [mul_sum, ← sum_add_distrib]
      refine sum_nonneg fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_nonneg fun j _ => ?_
      rcases le_total (R i j) 0 with hle | hge
      · rw [abs_of_nonpos hle]; nlinarith [sq_nonneg (z i - z j)]
      · rw [abs_of_nonneg hge]; nlinarith [sq_nonneg (z i + z j)]
  nlinarith

lemma B_quad_bound (hSym : ∀ i j, G i j = G j i) (hIrr : ∀ i, G i i = false)
    (α β : ℤ) (Q1 : Fin n → Fin n → ℤ)
    (hQ1 : ∀ i j, Q1 i j = if i = j then -β * degZ G i else M2Z G i j + (2 * α - 1) * gVal G i j)
    (S : Finset (Fin n)) :
    let x : Fin n → ℤ := fun i => if i ∈ S then 1 else 0
    let v1 : Fin n → ℤ := fun i => -D1Z G i + (1 - (2 * α - 1) + β) * degZ G i
    (B G (univ \ S) : ℤ) ≤
      s2Z G + (S.card : ℤ) * α ^ 2 + ∑ i : Fin n, v1 i * x i +
      ∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j := by
  intro x v1
  have hx_sq : ∀ i : Fin n, x i * x i = x i := fun i => by simp only [x]; split_ifs <;> simp
  rw [B_compl_eq G hSym S]
  have hlow : ∑ i ∈ S, ((2 * α - 1) * (degZ G i - dSZ G S i) - α ^ 2) ≤
      ∑ i ∈ S, (degZ G i - dSZ G S i) * (degZ G i - dSZ G S i - 1) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (degZ G i - dSZ G S i - α)]
  have hsum_x : ∀ f : Fin n → ℤ, ∑ i ∈ S, f i = ∑ i : Fin n, f i * x i := fun f => by
    simp only [x, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsum_xx : ∀ f : Fin n → Fin n → ℤ,
      ∑ i ∈ S, ∑ j ∈ S, f i j = ∑ i : Fin n, ∑ j : Fin n, f i j * x i * x j := fun f => by
    rw [hsum_x (fun i => ∑ j ∈ S, f i j)]
    refine sum_congr rfl fun i _ => ?_
    rw [hsum_x (fun j => f i j), sum_mul]
    refine sum_congr rfl fun j _ => by ring
  have hlin : (∑ i ∈ S, ((2 * α - 1) * (degZ G i - dSZ G S i) - α ^ 2)) =
      (2 * α - 1) * (∑ i : Fin n, degZ G i * x i) -
      (2 * α - 1) * (∑ i : Fin n, ∑ j : Fin n, gVal G i j * x i * x j) - (S.card : ℤ) * α ^ 2 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sub_distrib, mul_sub]
    rw [hsum_x (degZ G), show (∑ i ∈ S, dSZ G S i) = ∑ i ∈ S, ∑ j ∈ S, gVal G i j from rfl,
      hsum_xx (gVal G)]
  have hshift : (∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j) =
      (∑ i : Fin n, ∑ j : Fin n, M2Z G i j * x i * x j) +
      (2 * α - 1) * (∑ i : Fin n, ∑ j : Fin n, gVal G i j * x i * x j) -
      (1 + β) * (∑ i : Fin n, degZ G i * x i) := by
    have hterm : ∀ i j : Fin n, Q1 i j * x i * x j =
        M2Z G i j * x i * x j + (2 * α - 1) * (gVal G i j * x i * x j) -
        if i = j then (1 + β) * (degZ G i * x i) else 0 := by
      intro i j; rw [hQ1 i j]
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, if_pos rfl, M2Z_self G hSym i, gVal_self G hIrr i]
        have hx := hx_sq i
        have hxi : degZ G i * x i * x i = degZ G i * x i := by rw [mul_assoc, hx]
        have hxi2 : (-β * degZ G i) * x i * x i = (-β) * (degZ G i * x i) := by
          calc (-β * degZ G i) * x i * x i = (-β) * (degZ G i * x i * x i) := by ring
            _ = (-β) * (degZ G i * x i) := by rw [hxi]
        linarith
      · rw [if_neg hij, if_neg hij]; ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    congr 1
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]
  have hv1 : ∑ i : Fin n, v1 i * x i =
      -(∑ i : Fin n, D1Z G i * x i) + (1 - (2 * α - 1) + β) * ∑ i : Fin n, degZ G i * x i := by
    simp only [v1, add_mul, neg_mul, sum_add_distrib, sum_neg_distrib, ← mul_sum, mul_assoc]
  rw [hsum_x (D1Z G), hsum_xx (M2Z G)]
  linarith

lemma B_centered_eq (Q1 : Fin n → Fin n → ℤ) (hQ1_sym : ∀ i j, Q1 i j = Q1 j i)
    (v1 x : Fin n → ℤ) (k : ℤ) :
    let y : Fin n → ℤ := fun i => (n : ℤ) * x i - k
    (n : ℤ) ^ 2 * (∑ i : Fin n, v1 i * x i) +
      (n : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j) =
    (n : ℤ) * k * (∑ i : Fin n, v1 i) + k ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j) +
      (∑ i : Fin n, ((n : ℤ) * v1 i + 2 * k * (∑ j : Fin n, Q1 i j)) * y i) +
      (∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j) := by
  intro y
  have hnx : ∀ i, (n : ℤ) * x i = k + y i := fun i => by simp only [y]; ring
  have h1 : (n : ℤ) ^ 2 * (∑ i : Fin n, v1 i * x i) =
      (n : ℤ) * k * (∑ i : Fin n, v1 i) + ∑ i : Fin n, (n : ℤ) * v1 i * y i := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc (n : ℤ) ^ 2 * (v1 i * x i) = (n : ℤ) * v1 i * ((n : ℤ) * x i) := by ring
      _ = (n : ℤ) * v1 i * (k + y i) := by rw [hnx i]
      _ = (n : ℤ) * k * v1 i + (n : ℤ) * v1 i * y i := by ring
  have h2 : (n : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j) =
      k ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j) +
      (∑ i : Fin n, 2 * k * (∑ j : Fin n, Q1 i j) * y i) +
      (∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j) := by
    have hmul : (n : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j) =
        ∑ i : Fin n, ∑ j : Fin n, Q1 i j * (k + y i) * (k + y j) := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
      calc (n : ℤ) ^ 2 * (Q1 i j * x i * x j) = Q1 i j * ((n : ℤ) * x i) * ((n : ℤ) * x j) := by ring
        _ = Q1 i j * (k + y i) * (k + y j) := by rw [hnx i, hnx j]
    rw [hmul]
    have hexp : ∀ i j, Q1 i j * (k + y i) * (k + y j) =
        k ^ 2 * Q1 i j + k * Q1 i j * y i + k * Q1 i j * y j + Q1 i j * y i * y j := fun _ _ => by ring
    simp_rw [hexp, sum_add_distrib, ← mul_sum]
    have hcross : (∑ i : Fin n, ∑ j : Fin n, k * Q1 i j * y j) =
        ∑ i : Fin n, ∑ j : Fin n, k * Q1 i j * y i := by
      rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hQ1_sym j i]
    rw [hcross]
    have h2k : (∑ i : Fin n, ∑ j : Fin n, k * Q1 i j * y i) +
        (∑ i : Fin n, ∑ j : Fin n, k * Q1 i j * y i) =
        ∑ i : Fin n, 2 * k * (∑ j : Fin n, Q1 i j) * y i := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, mul_sum, sum_mul]; refine sum_congr rfl fun j _ => by ring
    linarith
  have hLk : (∑ i : Fin n, ((n : ℤ) * v1 i + 2 * k * (∑ j : Fin n, Q1 i j)) * y i) =
      (∑ i : Fin n, (n : ℤ) * v1 i * y i) + (∑ i : Fin n, 2 * k * (∑ j : Fin n, Q1 i j) * y i) := by
    simp only [add_mul, sum_add_distrib]
  linarith

lemma psd_expand_shift (Q1 : Fin n → Fin n → ℤ) (hQ1_sym : ∀ i j, Q1 i j = Q1 j i)
    (lam cJ Du : ℤ) (y u : Fin n → ℤ) (hy : ∑ i : Fin n, y i = 0) (hu : ∑ i : Fin n, u i = 0) :
    let z : Fin n → ℤ := fun i => Du * y i - u i
    let Mu : Fin n → ℤ := fun i => lam * u i - ∑ j : Fin n, Q1 i j * u j
    (∑ i : Fin n, ∑ j : Fin n, ((if i = j then lam else 0) - Q1 i j + cJ) * z i * z j) =
    Du ^ 2 * lam * (∑ i : Fin n, y i ^ 2) - Du ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j) -
      2 * Du * (∑ i : Fin n, Mu i * y i) + (∑ i : Fin n, u i * Mu i) := by
  intro z Mu
  have hz : ∑ i : Fin n, z i = 0 := by
    simp only [z, sum_sub_distrib, ← mul_sum, hy, hu, mul_zero, sub_zero]
  have hcJ : ∑ i : Fin n, ∑ j : Fin n, cJ * z i * z j = 0 := by
    have : (∑ i : Fin n, ∑ j : Fin n, cJ * z i * z j) = cJ * (∑ i : Fin n, z i) * (∑ j : Fin n, z j) := by
      calc (∑ i : Fin n, ∑ j : Fin n, cJ * z i * z j)
          = ∑ i : Fin n, cJ * z i * (∑ j : Fin n, z j) := sum_congr rfl fun i _ => (mul_sum _ _ _).symm
        _ = (∑ i : Fin n, cJ * z i) * (∑ j : Fin n, z j) := (sum_mul _ _ _).symm
        _ = cJ * (∑ i : Fin n, z i) * (∑ j : Fin n, z j) := by rw [← mul_sum]
    rw [this, hz]; ring
  have h1 : ∀ i j, ((if i = j then lam else 0) - Q1 i j + cJ) * z i * z j =
      (if i = j then lam * z i * z j else 0) - Q1 i j * z i * z j + cJ * z i * z j := fun _ _ => by
    split_ifs <;> ring
  simp_rw [h1, sum_add_distrib, sum_sub_distrib, hcJ, add_zero]
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then lam * z i * z j else 0) =
      Du ^ 2 * lam * (∑ i : Fin n, y i ^ 2) - 2 * Du * (∑ i : Fin n, lam * u i * y i) +
      ∑ i : Fin n, u i * (lam * u i) := by
    have hs : ∀ i : Fin n, (∑ j : Fin n, if i = j then lam * z i * z j else 0) = lam * z i * z i :=
      fun i => by simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    simp_rw [hs]
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => by simp only [z]; ring
  have hQ : (∑ i : Fin n, ∑ j : Fin n, Q1 i j * z i * z j) =
      Du ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j) -
      2 * Du * (∑ i : Fin n, (∑ j : Fin n, Q1 i j * u j) * y i) +
      ∑ i : Fin n, u i * (∑ j : Fin n, Q1 i j * u j) := by
    have hexp : ∀ i j, Q1 i j * z i * z j =
        Du ^ 2 * (Q1 i j * y i * y j) - Du * (Q1 i j * u j * y i) - Du * (Q1 i j * u i * y j) +
        u i * (Q1 i j * u j) := fun _ _ => by simp only [z]; ring
    have hcr : (∑ i : Fin n, ∑ j : Fin n, Q1 i j * u i * y j) =
        ∑ i : Fin n, ∑ j : Fin n, Q1 i j * u j * y i := by
      rw [sum_comm]; refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hQ1_sym j i]
    have hs1 : (∑ i : Fin n, ∑ j : Fin n, Q1 i j * u j * y i) =
        ∑ i : Fin n, (∑ j : Fin n, Q1 i j * u j) * y i :=
      sum_congr rfl fun i _ => (sum_mul _ _ _).symm
    have hs2 : (∑ i : Fin n, ∑ j : Fin n, u i * (Q1 i j * u j)) =
        ∑ i : Fin n, u i * (∑ j : Fin n, Q1 i j * u j) :=
      sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    have hmul_du2 : (∑ i : Fin n, ∑ j : Fin n, Du ^ 2 * (Q1 i j * y i * y j)) =
        Du ^ 2 * ∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    have hmul_du1 : (∑ i : Fin n, ∑ j : Fin n, Du * (Q1 i j * u j * y i)) =
        Du * ∑ i : Fin n, ∑ j : Fin n, Q1 i j * u j * y i := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    have hmul_du1' : (∑ i : Fin n, ∑ j : Fin n, Du * (Q1 i j * u i * y j)) =
        Du * ∑ i : Fin n, ∑ j : Fin n, Q1 i j * u i * y j := by
      rw [mul_sum]; refine sum_congr rfl fun i _ => (mul_sum _ _ _).symm
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib]
    rw [hmul_du2, hmul_du1, hmul_du1', hcr, hs1, hs2]; ring
  have hMu1 : ∑ i : Fin n, Mu i * y i =
      (∑ i : Fin n, lam * u i * y i) - (∑ i : Fin n, (∑ j : Fin n, Q1 i j * u j) * y i) := by
    simp only [Mu, sub_mul, sum_sub_distrib]
  have hMu2 : ∑ i : Fin n, u i * Mu i =
      (∑ i : Fin n, u i * (lam * u i)) - (∑ i : Fin n, u i * (∑ j : Fin n, Q1 i j * u j)) := by
    simp only [Mu, mul_sub, sum_sub_distrib]
  rw [hdiag, hQ, hMu1, hMu2]; ring

lemma algebra_combine {tErr Du nZ lam Bv C0 Ly Qy Muy uMu ysq errsq Bhat : ℤ}
    (htErr : 0 < tErr) (hDu : 0 < Du) (hnZ : 0 < nZ)
    (hBy : nZ ^ 2 * Bv ≤ C0 + Ly + Qy)
    (hP : 0 ≤ Du ^ 2 * lam * ysq - Du ^ 2 * Qy - 2 * Du * Muy + uMu)
    (hE : 2 * tErr * Du ^ 2 * Ly - 4 * tErr * Du * Muy ≤ tErr ^ 2 * ysq + Du ^ 2 * errsq)
    (hCert : 2 * tErr * Du ^ 2 * C0 + (2 * tErr * Du ^ 2 * lam + tErr ^ 2) * ysq +
      2 * tErr * uMu + Du ^ 2 * errsq < 2 * tErr * Du ^ 2 * nZ ^ 2 * (Bhat + 1)) :
    Bv < Bhat + 1 := by
  have h2t : 0 < 2 * tErr := by omega
  have hD2 : 0 < 2 * tErr * Du ^ 2 := mul_pos h2t (sq_pos_of_pos hDu)
  have h1 : 2 * tErr * Du ^ 2 * (nZ ^ 2 * Bv) ≤ 2 * tErr * Du ^ 2 * (C0 + Ly + Qy) :=
    mul_le_mul_of_nonneg_left hBy (le_of_lt hD2)
  have h2 : 0 ≤ 2 * tErr * (Du ^ 2 * lam * ysq - Du ^ 2 * Qy - 2 * Du * Muy + uMu) :=
    mul_nonneg (le_of_lt h2t) hP
  have h3 : 2 * tErr * Du ^ 2 * (nZ ^ 2 * Bv) < 2 * tErr * Du ^ 2 * nZ ^ 2 * (Bhat + 1) := by linarith
  have hpos : 0 < 2 * tErr * Du ^ 2 * nZ ^ 2 := mul_pos hD2 (sq_pos_of_pos hnZ)
  have h4 : 2 * tErr * Du ^ 2 * nZ ^ 2 * Bv < 2 * tErr * Du ^ 2 * nZ ^ 2 * (Bhat + 1) := by linarith
  exact lt_of_mul_lt_mul_left h4 (le_of_lt hpos)

lemma B_le_of_cert (hSym : ∀ i j, G i j = G j i) (hIrr : ∀ i, G i i = false)
    {α β lam cJ Du tErr cR : ℤ} {k w B_hat : ℕ} {u : Fin n → ℤ}
    (hkw : k + w = n) (hn : 0 < n) (hDu : 0 < Du) (htErr : 0 < tErr)
    (hu_sum : ∑ i : Fin n, u i = 0)
    (Q1 : Fin n → Fin n → ℤ)
    (hQ1 : ∀ i j, Q1 i j = if i = j then -β * degZ G i else M2Z G i j + (2 * α - 1) * gVal G i j)
    (hPSD : ∀ z : Fin n → ℤ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((if i = j then lam else 0) - Q1 i j + cJ) * z i * z j)
    (hCert :
      let v1 : Fin n → ℤ := fun i => -D1Z G i + (1 - (2 * α - 1) + β) * degZ G i
      let C0 : ℤ := (n : ℤ) ^ 2 * (s2Z G + (k : ℤ) * α ^ 2) +
        (n : ℤ) * (k : ℤ) * (∑ i : Fin n, v1 i) +
        (k : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j)
      let Lk : Fin n → ℤ := fun i => (n : ℤ) * v1 i + 2 * (k : ℤ) * (∑ j : Fin n, Q1 i j)
      let Mu : Fin n → ℤ := fun i => lam * u i - ∑ j : Fin n, Q1 i j * u j
      let err : Fin n → ℤ := fun i => Du * Lk i - 2 * Mu i - cR
      let ysq : ℤ := (n : ℤ) * (k : ℤ) * (w : ℤ)
      let uMu : ℤ := ∑ i : Fin n, u i * Mu i
      let errsq : ℤ := ∑ i : Fin n, err i ^ 2
      2 * tErr * Du ^ 2 * C0 + (2 * tErr * Du ^ 2 * lam + tErr ^ 2) * ysq +
        2 * tErr * uMu + Du ^ 2 * errsq <
      2 * tErr * Du ^ 2 * (n : ℤ) ^ 2 * ((B_hat : ℤ) + 1)) :
    ∀ W : Finset (Fin n), W.card = w → B G W ≤ B_hat := by
  intro W hW
  let S : Finset (Fin n) := univ \ W
  have hW_eq : W = univ \ S := by simp [S]
  have hScard : S.card = k := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ W)
    simp only [card_univ, Fintype.card_fin] at h1
    change S.card + W.card = n at h1
    omega
  rw [hW_eq]
  let x : Fin n → ℤ := fun i => if i ∈ S then 1 else 0
  let y : Fin n → ℤ := fun i => (n : ℤ) * x i - (k : ℤ)
  have hx_sum : ∑ i : Fin n, x i = (k : ℤ) := by
    simp only [x, sum_boole, filter_mem_eq_inter, univ_inter, hScard]
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    simp only [y, sum_sub_distrib, ← mul_sum, hx_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hy_sq : ∑ i : Fin n, y i ^ 2 = (n : ℤ) * (k : ℤ) * (w : ℤ) := by
    have h1 : ∀ i : Fin n, y i ^ 2 = ((n : ℤ) ^ 2 - 2 * (n : ℤ) * (k : ℤ)) * x i + (k : ℤ) ^ 2 := by
      intro i; simp only [y, x]; split_ifs <;> ring
    simp_rw [h1]
    rw [sum_add_distrib, ← mul_sum, hx_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hkwZ : (k : ℤ) + (w : ℤ) = (n : ℤ) := by exact_mod_cast hkw
    rw [← hkwZ]; ring
  have hQ1_sym : ∀ i j, Q1 i j = Q1 j i := fun i j => by
    rw [hQ1 i j, hQ1 j i]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte, gVal_symm G hSym i j]
      congr 1; unfold M2Z; refine sum_congr rfl fun _ _ => mul_comm _ _
  let v1 : Fin n → ℤ := fun i => -D1Z G i + (1 - (2 * α - 1) + β) * degZ G i
  let C0 : ℤ := (n : ℤ) ^ 2 * (s2Z G + (k : ℤ) * α ^ 2) +
    (n : ℤ) * (k : ℤ) * (∑ i : Fin n, v1 i) +
    (k : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j)
  let Lk : Fin n → ℤ := fun i => (n : ℤ) * v1 i + 2 * (k : ℤ) * (∑ j : Fin n, Q1 i j)
  let Mu : Fin n → ℤ := fun i => lam * u i - ∑ j : Fin n, Q1 i j * u j
  let err : Fin n → ℤ := fun i => Du * Lk i - 2 * Mu i - cR
  have hB_y : (n : ℤ) ^ 2 * (B G (univ \ S) : ℤ) ≤
      C0 + ∑ i : Fin n, Lk i * y i + ∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j := by
    have hB1 := B_quad_bound G hSym hIrr α β Q1 hQ1 S
    rw [hScard] at hB1
    have hB2 := B_centered_eq Q1 hQ1_sym v1 x (k : ℤ)
    have hmul := mul_le_mul_of_nonneg_left hB1 (sq_nonneg (n : ℤ))
    have hexp : (n : ℤ) ^ 2 * (s2Z G + (k : ℤ) * α ^ 2 + ∑ i : Fin n, v1 i * x i +
        ∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j) =
        (n : ℤ) ^ 2 * (s2Z G + (k : ℤ) * α ^ 2) +
        ((n : ℤ) ^ 2 * (∑ i : Fin n, v1 i * x i) +
         (n : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * x i * x j)) := by ring
    change (n : ℤ) ^ 2 * (B G (univ \ S) : ℤ) ≤ _ at hmul
    rw [hexp, hB2] at hmul
    have hC0 : (n : ℤ) ^ 2 * (s2Z G + (k : ℤ) * α ^ 2) +
        ((n : ℤ) * (k : ℤ) * (∑ i : Fin n, v1 i) + (k : ℤ) ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j) +
         (∑ i : Fin n, ((n : ℤ) * v1 i + 2 * (k : ℤ) * (∑ j : Fin n, Q1 i j)) * y i) +
         (∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j)) =
        C0 + ∑ i : Fin n, Lk i * y i + ∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j := by
      dsimp only [C0, Lk]; ring
    rw [hC0] at hmul
    exact hmul
  have hP : 0 ≤ Du ^ 2 * lam * ((n : ℤ) * (k : ℤ) * (w : ℤ)) -
      Du ^ 2 * (∑ i : Fin n, ∑ j : Fin n, Q1 i j * y i * y j) -
      2 * Du * (∑ i : Fin n, Mu i * y i) + (∑ i : Fin n, u i * Mu i) := by
    have hP1 := hPSD (fun i => Du * y i - u i)
    have hP2 := psd_expand_shift Q1 hQ1_sym lam cJ Du y u hy_sum hu_sum
    rw [hy_sq] at hP2; linarith
  have hE : 2 * tErr * Du ^ 2 * (∑ i : Fin n, Lk i * y i) -
      4 * tErr * Du * (∑ i : Fin n, Mu i * y i) ≤
      tErr ^ 2 * ((n : ℤ) * (k : ℤ) * (w : ℤ)) + Du ^ 2 * (∑ i : Fin n, err i ^ 2) := by
    have hE1 : 0 ≤ ∑ i : Fin n, (tErr * y i - Du * err i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have hE2 : (∑ i : Fin n, (tErr * y i - Du * err i) ^ 2) =
        tErr ^ 2 * (∑ i : Fin n, y i ^ 2) - 2 * tErr * Du * (∑ i : Fin n, err i * y i) +
        Du ^ 2 * (∑ i : Fin n, err i ^ 2) := by
      have h1 : ∀ i, (tErr * y i - Du * err i) ^ 2 =
          tErr ^ 2 * y i ^ 2 - 2 * tErr * Du * (err i * y i) + Du ^ 2 * err i ^ 2 := fun _ => by ring
      simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hE3 : ∑ i : Fin n, err i * y i =
        Du * (∑ i : Fin n, Lk i * y i) - 2 * (∑ i : Fin n, Mu i * y i) := by
      simp only [err, sub_mul, sum_sub_distrib, ← mul_sum, mul_assoc]
      rw [hy_sum, mul_zero, sub_zero]
    rw [hy_sq, hE3] at hE2; linarith
  have hlt := algebra_combine htErr hDu (Int.natCast_pos.mpr hn) hB_y hP hE hCert
  omega

-- ============================================================
-- Permutation & Cherry Counting Engine
-- ============================================================

def cherriesIn (W : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
  (W ×ˢ (W ×ˢ W)).filter fun t => t.2.1 ≠ t.2.2 ∧ G t.1 t.2.1 = true ∧ G t.1 t.2.2 = true

lemma card_cherriesIn (W : Finset (Fin n)) :
    (cherriesIn G W).card = B G W := by
  unfold cherriesIn B dW
  have hbij : (W ×ˢ (W ×ˢ W)).filter (fun t => t.2.1 ≠ t.2.2 ∧ G t.1 t.2.1 = true ∧ G t.1 t.2.2 = true) =
      W.biUnion (fun u => ((W.filter fun v => G u v = true).offDiag).image fun vw => (u, vw)) := by
    ext ⟨u, v, w⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_image, mem_offDiag, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hu, hv, hw⟩, hne, h1, h2⟩
      exact ⟨u, hu, (v, w), ⟨⟨hv, h1⟩, ⟨hw, h2⟩, hne⟩, rfl, rfl⟩
    · rintro ⟨u', hu', ⟨v', w'⟩, ⟨⟨hv', h1⟩, ⟨hw', h2⟩, hne⟩, rfl, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨⟨hu', hv', hw'⟩, hne, h1, h2⟩
  rw [hbij, card_biUnion]
  · refine sum_congr rfl fun u _ => ?_
    rw [card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), offDiag_card,
      Nat.mul_sub_left_distrib, mul_one]
  · intro u1 _ u2 _ hne
    change Disjoint _ _
    rw [disjoint_left]
    rintro ⟨u, vw⟩ h1 h2
    obtain ⟨_, _, h1'⟩ := mem_image.mp h1
    obtain ⟨_, _, h2'⟩ := mem_image.mp h2
    exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)

lemma card_perms_extending_inj (k : ℕ) (hk : k ≤ n) (f : Fin k ↪ Fin n) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
      ∀ i : Fin k, π ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = f i).card = (n - k).factorial := by
  let dom : Finset (Fin n) := univ.filter fun x => k ≤ x.1
  let cod : Finset (Fin n) := univ \ univ.image f
  have hdom_card : dom.card = n - k := by
    have hbij : dom.card = (Finset.Ico k n).card := by
      refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun a _ b _ h => Fin.ext h) (fun m hm => ?_)
      · simp only [dom, mem_filter, mem_univ, true_and] at hx; exact mem_Ico.mpr ⟨hx, x.2⟩
      · obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm; exact ⟨⟨m, hm2⟩, by simp [dom, hm1], rfl⟩
    rw [hbij, Nat.card_Ico]
  have hcod_card : cod.card = n - k := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (univ.image f))
    rw [card_univ, Fintype.card_fin, card_image_of_injective _ f.injective, card_univ,
      Fintype.card_fin] at h1
    change (univ \ univ.image f).card = n - k
    omega
  let S := (univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
    ∀ i : Fin k, π ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = f i
  have hEq : Nonempty (S ≃ ({x // x ∈ dom} ≃ {y // y ∈ cod})) := by
    refine ⟨{
      toFun := fun ⟨π, hπ⟩ => {
        toFun := fun ⟨x, hx⟩ => ⟨π x, by
          simp only [S, mem_filter, mem_univ, true_and] at hπ
          simp only [dom, mem_filter, mem_univ, true_and] at hx
          simp only [cod, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
          intro i hi
          have h1 : π ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = π x := (hπ i).trans hi
          have h3 : i.1 = x.1 := congrArg Fin.val (π.injective h1)
          omega⟩
        invFun := fun ⟨y, hy⟩ => ⟨π.symm y, by
          simp only [S, mem_filter, mem_univ, true_and] at hπ
          simp only [cod, mem_sdiff, mem_univ, true_and, mem_image, not_exists] at hy
          simp only [dom, mem_filter, mem_univ, true_and]
          by_contra hlt
          push_neg at hlt
          have h1 := hπ ⟨(π.symm y).1, hlt⟩
          have h2 : (⟨(π.symm y).1, Nat.lt_of_lt_of_le hlt hk⟩ : Fin n) = π.symm y := Fin.ext rfl
          rw [h2, π.apply_symm_apply] at h1
          exact hy ⟨(π.symm y).1, hlt⟩ h1.symm⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (π.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (π.apply_symm_apply y)
      }
      invFun := fun e => ⟨{
        toFun := fun x => if hx : x.1 < k then f ⟨x.1, hx⟩ else (e ⟨x, by simp [dom]; omega⟩).1
        invFun := fun y =>
          if hy : y ∈ univ.image f then
            let i := Classical.choose (mem_image.mp hy)
            ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
          else (e.symm ⟨y, by simp [cod, hy]⟩).1
        left_inv := fun x => by
          by_cases hx : x.1 < k
          · simp only [hx, ↓reduceDIte]
            have hmem : f ⟨x.1, hx⟩ ∈ univ.image f := mem_image_of_mem f (mem_univ _)
            simp only [hmem, ↓reduceDIte]
            have hinj := f.injective (Classical.choose_spec (mem_image.mp hmem)).2
            exact Fin.ext (show (Classical.choose (mem_image.mp hmem)).1 = x.1 from congrArg Fin.val hinj)
          · simp only [hx, ↓reduceDIte]
            have hnot : (e ⟨x, by simp [dom]; omega⟩).1 ∉ univ.image f := by
              have hc := (e ⟨x, by simp [dom]; omega⟩).2
              simp only [cod, mem_sdiff, mem_univ, true_and] at hc; exact hc
            simp only [hnot, ↓reduceDIte]
            exact congrArg Subtype.val (e.symm_apply_apply ⟨x, by simp [dom]; omega⟩)
        right_inv := fun y => by
          by_cases hy : y ∈ univ.image f
          · simp only [hy, ↓reduceDIte]
            have hlt := (Classical.choose (mem_image.mp hy)).2
            simp only [hlt, ↓reduceDIte]
            exact (Classical.choose_spec (mem_image.mp hy)).2
          · simp only [hy, ↓reduceDIte]
            have hdom_mem := (e.symm ⟨y, by simp [cod, hy]⟩).2
            simp only [dom, mem_filter, mem_univ, true_and] at hdom_mem
            have hnot : ¬ (e.symm ⟨y, by simp [cod, hy]⟩).1.1 < k := by omega
            simp only [hnot, ↓reduceDIte]
            exact congrArg Subtype.val (e.apply_symm_apply ⟨y, by simp [cod, hy]⟩)
      }, by
        simp only [S, mem_filter, mem_univ, true_and]; intro i; simp [i.2]⟩
      left_inv := fun ⟨π, hπ⟩ => by
        apply Subtype.ext; apply Equiv.ext; intro x
        simp only [S, mem_filter, mem_univ, true_and] at hπ
        by_cases hx : x.1 < k
        · simp only [Equiv.coe_fn_mk, hx, ↓reduceDIte]
          have hpx := hπ ⟨x.1, hx⟩
          have heqx : (⟨x.1, Nat.lt_of_lt_of_le hx hk⟩ : Fin n) = x := Fin.ext rfl
          rw [heqx] at hpx
          exact hpx.symm
        · simp [hx]
      right_inv := fun e => by
        ext ⟨x, hx⟩
        simp only [dom, mem_filter, mem_univ, true_and] at hx
        have hnot : ¬ x.1 < k := by omega
        simp [hnot]
    }⟩
  have h1 : S.card = Fintype.card S := (Fintype.card_coe S).symm
  rw [h1, Fintype.card_congr hEq.some]
  have hdom_eq : Fintype.card {x // x ∈ dom} = n - k := by rw [Fintype.card_coe, hdom_card]
  have hcod_eq : Fintype.card {y // y ∈ cod} = n - k := by rw [Fintype.card_coe, hcod_card]
  have heq_sub : Nonempty ({x // x ∈ dom} ≃ {y // y ∈ cod}) :=
    Fintype.card_eq.mp (hdom_eq.trans hcod_eq.symm)
  let e0 := heq_sub.some
  have hperm : Nonempty (({x // x ∈ dom} ≃ {y // y ∈ cod}) ≃ Equiv.Perm {x // x ∈ dom}) :=
    ⟨{ toFun := fun e => e.trans e0.symm
       invFun := fun p => p.trans e0
       left_inv := fun e => by ext x; simp
       right_inv := fun p => by ext x; simp }⟩
  rw [Fintype.card_congr hperm.some, Fintype.card_perm, hdom_eq]

def canonGoodPerms (r : ℕ) (hr : 3 * r ≤ n) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun π => ∀ j : Fin r,
    G (π ⟨3 * j.1, by omega⟩) (π ⟨3 * j.1 + 1, by omega⟩) = true ∧
    G (π ⟨3 * j.1, by omega⟩) (π ⟨3 * j.1 + 2, by omega⟩) = true

lemma canonGoodPerms_zero :
    (canonGoodPerms G 0 (Nat.zero_le n)).card = n.factorial := by
  have : canonGoodPerms G 0 (Nat.zero_le n) = univ := by ext π; simp [canonGoodPerms]
  rw [this, card_univ, Fintype.card_perm, Fintype.card_fin]

noncomputable def validInjSet (r : ℕ) (hr : 3 * r ≤ n) : Finset (Fin (3 * r) ↪ Fin n) :=
  univ.filter fun f => ∀ j : Fin r,
    G (f ⟨3 * j.1, by omega⟩) (f ⟨3 * j.1 + 1, by omega⟩) = true ∧
    G (f ⟨3 * j.1, by omega⟩) (f ⟨3 * j.1 + 2, by omega⟩) = true

lemma card_canonGoodPerms_eq_validInj (r : ℕ) (hr : 3 * r ≤ n) :
    (canonGoodPerms G r hr).card = (validInjSet G r hr).card * (n - 3 * r).factorial := by
  let restr : Equiv.Perm (Fin n) → (Fin (3 * r) ↪ Fin n) := fun π =>
    ⟨fun i => π ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩, fun a b h => Fin.ext (Fin.mk.inj (π.injective h))⟩
  rw [card_eq_sum_card_fiberwise (f := restr) (t := validInjSet G r hr) (fun π hπ => by
    rw [mem_coe] at hπ ⊢
    simp only [canonGoodPerms, mem_filter, mem_univ, true_and] at hπ
    simp only [validInjSet, mem_filter, mem_univ, true_and, restr, Function.Embedding.coeFn_mk]
    exact hπ)]
  rw [show (validInjSet G r hr).card * (n - 3 * r).factorial =
      ∑ _ ∈ validInjSet G r hr, (n - 3 * r).factorial from by rw [sum_const, smul_eq_mul]]
  refine sum_congr rfl fun f hf => ?_
  simp only [validInjSet, mem_filter, mem_univ, true_and] at hf
  have hfib : ((canonGoodPerms G r hr).filter fun π => restr π = f) =
      (univ.filter fun π : Equiv.Perm (Fin n) =>
        ∀ i : Fin (3 * r), π ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩ = f i) := by
    ext π
    simp only [canonGoodPerms, mem_filter, mem_univ, true_and, restr, DFunLike.ext_iff,
      Function.Embedding.coeFn_mk]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun j => ?_, h⟩
      rw [h ⟨3 * j.1, by omega⟩, h ⟨3 * j.1 + 1, by omega⟩, h ⟨3 * j.1 + 2, by omega⟩]
      exact hf j
  rw [hfib, card_perms_extending_inj (3 * r) hr f]

lemma card_validInj_succ (hIrr : ∀ i, G i i = false) (r : ℕ) (hr : 3 * (r + 1) ≤ n) :
    (validInjSet G (r + 1) hr).card =
      ∑ f ∈ validInjSet G r (by omega), B G (univ \ univ.image f) := by
  let proj : (Fin (3 * (r + 1)) ↪ Fin n) → (Fin (3 * r) ↪ Fin n) := fun g =>
    ⟨fun i => g ⟨i.1, by omega⟩, fun a b h => Fin.ext (Fin.mk.inj (g.injective h))⟩
  rw [card_eq_sum_card_fiberwise (f := proj) (t := validInjSet G r (by omega)) (fun g hg => by
    rw [mem_coe] at hg ⊢
    simp only [validInjSet, mem_filter, mem_univ, true_and] at hg
    simp only [validInjSet, mem_filter, mem_univ, true_and, proj, Function.Embedding.coeFn_mk]
    intro j; exact hg ⟨j.1, by omega⟩)]
  refine sum_congr rfl fun f hf => ?_
  rw [← card_cherriesIn G (univ \ univ.image f)]
  simp only [validInjSet, mem_filter, mem_univ, true_and] at hf
  refine card_bij
    (fun g _ => (g ⟨3 * r, by omega⟩, g ⟨3 * r + 1, by omega⟩, g ⟨3 * r + 2, by omega⟩))
    (fun g hg => ?_) (fun g1 hg1 g2 hg2 heq => ?_) (fun t ht => ?_)
  · simp only [validInjSet, mem_filter, mem_univ, true_and, proj, DFunLike.ext_iff,
      Function.Embedding.coeFn_mk] at hg
    obtain ⟨hgv, hgp⟩ := hg
    have hch := hgv ⟨r, by omega⟩
    have hne12 : g ⟨3 * r + 1, by omega⟩ ≠ g ⟨3 * r + 2, by omega⟩ :=
      fun h => by have := Fin.mk.inj (g.injective h); omega
    have hnot : ∀ (m : ℕ) (hm : 3 * r ≤ m) (hm2 : m < 3 * (r + 1)),
        g ⟨m, hm2⟩ ∈ univ \ univ.image f := by
      intro m hm hm2
      simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists]
      intro i hi
      rw [← hgp i] at hi
      have := Fin.mk.inj (g.injective hi)
      have := i.2
      omega
    simp only [cherriesIn, mem_filter, mem_product]
    exact ⟨⟨hnot (3 * r) (by omega) (by omega), hnot (3 * r + 1) (by omega) (by omega),
      hnot (3 * r + 2) (by omega) (by omega)⟩, hne12, hch.1, hch.2⟩
  · simp only [validInjSet, mem_filter, mem_univ, true_and, proj, DFunLike.ext_iff,
      Function.Embedding.coeFn_mk] at hg1 hg2
    have e0 := (Prod.mk.inj heq).1
    have e1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have e2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
    ext i
    by_cases hi : i.1 < 3 * r
    · exact congrArg Fin.val ((hg1.2 ⟨i.1, hi⟩).trans (hg2.2 ⟨i.1, hi⟩).symm)
    · have : i.1 = 3 * r ∨ i.1 = 3 * r + 1 ∨ i.1 = 3 * r + 2 := by have := i.2; omega
      rcases this with h | h | h
      · have hi' : i = ⟨3 * r, by omega⟩ := Fin.ext h; rw [hi']; exact congrArg Fin.val e0
      · have hi' : i = ⟨3 * r + 1, by omega⟩ := Fin.ext h; rw [hi']; exact congrArg Fin.val e1
      · have hi' : i = ⟨3 * r + 2, by omega⟩ := Fin.ext h; rw [hi']; exact congrArg Fin.val e2
  · obtain ⟨u, v, w⟩ := t
    simp only [cherriesIn, mem_filter, mem_product, mem_sdiff, mem_univ, true_and, mem_image,
      not_exists] at ht
    obtain ⟨⟨hu, hv, hw⟩, hvw, huv, huw⟩ := ht
    have huv_ne : u ≠ v := fun h => by subst h; rw [hIrr] at huv; cases huv
    have huw_ne : u ≠ w := fun h => by subst h; rw [hIrr] at huw; cases huw
    let gfun : Fin (3 * (r + 1)) → Fin n := fun i =>
      if hi : i.1 < 3 * r then f ⟨i.1, hi⟩
      else if i.1 = 3 * r then u
      else if i.1 = 3 * r + 1 then v
      else w
    have hginj : Function.Injective gfun := by
      intro a b hab
      by_cases ha : a.1 < 3 * r <;> by_cases hb : b.1 < 3 * r
      · simp only [gfun, ha, hb, ↓reduceDIte] at hab
        exact Fin.ext (Fin.mk.inj (f.injective hab))
      · simp only [gfun, ha, hb, ↓reduceDIte] at hab
        split_ifs at hab
        · exact absurd hab (hu ⟨a.1, ha⟩)
        · exact absurd hab (hv ⟨a.1, ha⟩)
        · exact absurd hab (hw ⟨a.1, ha⟩)
      · simp only [gfun, ha, hb, ↓reduceDIte] at hab
        split_ifs at hab
        · exact absurd hab.symm (hu ⟨b.1, hb⟩)
        · exact absurd hab.symm (hv ⟨b.1, hb⟩)
        · exact absurd hab.symm (hw ⟨b.1, hb⟩)
      · simp only [gfun, ha, hb, ↓reduceDIte] at hab
        have ha' : a.1 = 3 * r ∨ a.1 = 3 * r + 1 ∨ a.1 = 3 * r + 2 := by have := a.2; omega
        have hb' : b.1 = 3 * r ∨ b.1 = 3 * r + 1 ∨ b.1 = 3 * r + 2 := by have := b.2; omega
        rcases ha' with h1 | h1 | h1 <;> rcases hb' with h2 | h2 | h2
        · exact Fin.ext (by omega)
        · rw [if_pos h1, if_neg (by omega), if_pos h2] at hab; exact absurd hab huv_ne
        · rw [if_pos h1, if_neg (by omega), if_neg (by omega)] at hab; exact absurd hab huw_ne
        · rw [if_neg (by omega), if_pos h1, if_pos h2] at hab; exact absurd hab.symm huv_ne
        · exact Fin.ext (by omega)
        · rw [if_neg (by omega), if_pos h1, if_neg (by omega), if_neg (by omega)] at hab; exact absurd hab hvw
        · rw [if_neg (by omega), if_neg (by omega), if_pos h2] at hab; exact absurd hab.symm huw_ne
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h2] at hab; exact absurd hab.symm hvw
        · exact Fin.ext (by omega)
    refine ⟨⟨gfun, hginj⟩, ?_, ?_⟩
    · simp only [validInjSet, mem_filter, mem_univ, true_and, proj, DFunLike.ext_iff,
        Function.Embedding.coeFn_mk]
      refine ⟨fun j => ?_, fun i => by simp [gfun, i.2]⟩
      by_cases hj : j.1 < r
      · have h1 : 3 * j.1 < 3 * r := by omega
        have h2 : 3 * j.1 + 1 < 3 * r := by omega
        have h3 : 3 * j.1 + 2 < 3 * r := by omega
        simp only [gfun, h1, h2, h3, ↓reduceDIte]
        exact hf ⟨j.1, hj⟩
      · have hjr : j.1 = r := by have := j.2; omega
        have hn0 : ¬ 3 * r < 3 * r := by omega
        have hn1 : ¬ 3 * r + 1 < 3 * r := by omega
        have hn2 : ¬ 3 * r + 2 < 3 * r := by omega
        have he1 : 3 * r + 1 ≠ 3 * r := by omega
        have he2 : 3 * r + 2 ≠ 3 * r := by omega
        have he3 : 3 * r + 2 ≠ 3 * r + 1 := by omega
        simp only [gfun, hjr, hn0, hn1, hn2, he1, he2, he3, ↓reduceDIte, ↓reduceIte]
        exact ⟨huv, huw⟩
    · have hn0 : ¬ 3 * r < 3 * r := by omega
      have hn1 : ¬ 3 * r + 1 < 3 * r := by omega
      have hn2 : ¬ 3 * r + 2 < 3 * r := by omega
      have he1 : 3 * r + 1 ≠ 3 * r := by omega
      have he2 : 3 * r + 2 ≠ 3 * r := by omega
      have he3 : 3 * r + 2 ≠ 3 * r + 1 := by omega
      simp only [Function.Embedding.coeFn_mk, gfun, hn0, hn1, hn2, he1, he2, he3, ↓reduceDIte, ↓reduceIte]

lemma falling3_mul_fact (w : ℕ) (hw : 3 ≤ w) :
    w * (w - 1) * (w - 2) * (w - 3).factorial = w.factorial := by
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 3 := ⟨w - 3, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  have h1 : k + 3 - 1 = k + 2 := by omega
  have h2 : k + 3 - 2 = k + 1 := by omega
  rw [h1, h2]; ring

lemma canonGoodPerms_one (hIrr : ∀ i, G i i = false) (hn : 3 ≤ n) :
    n * (n - 1) * (n - 2) * (canonGoodPerms G 1 (by omega)).card =
      B G univ * n.factorial := by
  rw [card_canonGoodPerms_eq_validInj G 1 (by omega), card_validInj_succ G hIrr 0 (by omega)]
  let e0 : Fin (3 * 0) ↪ Fin n := ⟨fun x => absurd x.2 (by omega), fun x => absurd x.2 (by omega)⟩
  have hcard : validInjSet G 0 (by omega) = {e0} := by
    ext f; simp only [validInjSet, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; ext x; exact absurd x.2 (by omega)
    · intro _ j; exact Fin.elim0 j
  rw [hcard, sum_singleton]
  have him : univ \ univ.image e0 = univ := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_image, not_exists, iff_true]
    intro i; exact absurd i.2 (by omega)
  rw [him]
  have hf := falling3_mul_fact n hn
  calc n * (n - 1) * (n - 2) * (B G univ * (n - 3 * 1).factorial)
      = B G univ * (n * (n - 1) * (n - 2) * (n - 3).factorial) := by ring
    _ = B G univ * n.factorial := by rw [hf]

lemma canonGoodPerms_two (hIrr : ∀ i, G i i = false) (hn : 6 ≤ n) :
    n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) * (canonGoodPerms G 2 (by omega)).card =
      (∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n)))) * n.factorial := by
  rw [card_canonGoodPerms_eq_validInj G 2 (by omega), card_validInj_succ G hIrr 1 (by omega)]
  have hsum : (∑ f ∈ validInjSet G 1 (by omega), B G (univ \ univ.image f)) =
      ∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n))) := by
    refine sum_bij
      (fun f _ => (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩))
      (fun f hf => ?_) (fun f1 _ f2 _ heq => ?_) (fun t ht => ?_) (fun f _ => ?_)
    · simp only [validInjSet, mem_filter, mem_univ, true_and] at hf
      have h0 := hf ⟨0, by omega⟩
      have hne : f ⟨1, by omega⟩ ≠ f ⟨2, by omega⟩ :=
        fun h => by have := Fin.mk.inj (f.injective h); omega
      simp only [cherriesIn, mem_filter, mem_product, mem_univ, true_and]
      exact ⟨hne, h0.1, h0.2⟩
    · have e0 := (Prod.mk.inj heq).1
      have e1 := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have e2 := (Prod.mk.inj (Prod.mk.inj heq).2).2
      ext i
      have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
      rcases hi with h | h | h
      · have hi' : i = ⟨0, by omega⟩ := Fin.ext h; rw [hi']; exact congrArg Fin.val e0
      · have hi' : i = ⟨1, by omega⟩ := Fin.ext h; rw [hi']; exact congrArg Fin.val e1
      · have hi' : i = ⟨2, by omega⟩ := Fin.ext h; rw [hi']; exact congrArg Fin.val e2
    · obtain ⟨u, v, w⟩ := t
      simp only [cherriesIn, mem_filter, mem_product, mem_univ, true_and] at ht
      obtain ⟨hvw, huv, huw⟩ := ht
      have huv_ne : u ≠ v := fun h => by subst h; rw [hIrr] at huv; cases huv
      have huw_ne : u ≠ w := fun h => by subst h; rw [hIrr] at huw; cases huw
      let fn3 : Fin (3 * 1) → Fin n := fun i => if i.1 = 0 then u else if i.1 = 1 then v else w
      have hinj : Function.Injective fn3 := by
        intro a b hab
        have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by have := a.2; omega
        have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by have := b.2; omega
        rcases ha with h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2
        · exact Fin.ext (by omega)
        · simp only [fn3, h1, h2, ↓reduceIte, Nat.one_ne_zero] at hab; exact absurd hab huv_ne
        · simp only [fn3, h1, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab
          exact absurd hab huw_ne
        · simp only [fn3, h1, h2, ↓reduceIte, Nat.one_ne_zero] at hab; exact absurd hab.symm huv_ne
        · exact Fin.ext (by omega)
        · simp only [fn3, h1, h2, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab
          exact absurd hab hvw
        · simp only [fn3, h1, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab
          exact absurd hab.symm huw_ne
        · simp only [fn3, h1, h2, ↓reduceIte, Nat.one_ne_zero, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega] at hab
          exact absurd hab.symm hvw
        · exact Fin.ext (by omega)
      refine ⟨⟨fn3, hinj⟩, ?_, by simp [fn3]⟩
      simp only [validInjSet, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk]
      intro j
      have hj0 : j.1 = 0 := by have := j.2; omega
      simp [fn3, hj0, huv, huw]
    · congr 2; ext x
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        have hi : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by have := i.2; omega
        rcases hi with h | h | h
        · left; congr 1; exact Fin.ext h
        · right; left; congr 1; exact Fin.ext h
        · right; right; congr 1; exact Fin.ext h
      · rintro (rfl | rfl | rfl)
        · exact ⟨⟨0, by omega⟩, rfl⟩
        · exact ⟨⟨1, by omega⟩, rfl⟩
        · exact ⟨⟨2, by omega⟩, rfl⟩
  rw [hsum]
  have hf1 := falling3_mul_fact n (by omega)
  have hf2 := falling3_mul_fact (n - 3) (by omega)
  have hsub : n - 3 - 1 = n - 4 ∧ n - 3 - 2 = n - 5 ∧ n - 3 - 3 = n - 6 := by omega
  rw [hsub.1, hsub.2.1, hsub.2.2] at hf2
  calc n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5) *
        ((∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n)))) *
          (n - 3 * 2).factorial)
      = (∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n)))) *
        (n * (n - 1) * (n - 2) * ((n - 3) * (n - 4) * (n - 5) * (n - 6).factorial)) := by ring
    _ = (∑ t ∈ cherriesIn G univ, B G (univ \ ({t.1, t.2.1, t.2.2} : Finset (Fin n)))) * n.factorial := by
        rw [hf2, hf1]

lemma canonGoodPerms_succ (hIrr : ∀ i, G i i = false) (r : ℕ) (hr : 3 * (r + 1) ≤ n)
    {B_hat : ℕ} (hB : ∀ W : Finset (Fin n), W.card = n - 3 * r → B G W ≤ B_hat) :
    let w := n - 3 * r
    w * (w - 1) * (w - 2) * (canonGoodPerms G (r + 1) hr).card ≤
      B_hat * (canonGoodPerms G r (by omega)).card := by
  intro w
  rw [card_canonGoodPerms_eq_validInj G (r + 1) hr, card_validInj_succ G hIrr r hr,
    card_canonGoodPerms_eq_validInj G r (by omega)]
  have hw3 : 3 ≤ w := by omega
  have hsub : n - 3 * (r + 1) = w - 3 := by omega
  rw [hsub]
  have hsum : (∑ f ∈ validInjSet G r (by omega), B G (univ \ univ.image f)) ≤
      (validInjSet G r (by omega)).card * B_hat := by
    rw [show (validInjSet G r (by omega)).card * B_hat =
        ∑ _ ∈ validInjSet G r (by omega), B_hat from by rw [sum_const, smul_eq_mul]]
    refine sum_le_sum fun f _ => hB _ ?_
    have h1 := card_sdiff_add_card_eq_card (subset_univ (univ.image f))
    rw [card_univ, Fintype.card_fin, card_image_of_injective _ f.injective, card_univ,
      Fintype.card_fin] at h1
    omega
  have hf := falling3_mul_fact w hw3
  calc w * (w - 1) * (w - 2) * ((∑ f ∈ validInjSet G r (by omega), B G (univ \ univ.image f)) * (w - 3).factorial)
      = (∑ f ∈ validInjSet G r (by omega), B G (univ \ univ.image f)) * (w * (w - 1) * (w - 2) * (w - 3).factorial) := by ring
    _ = (∑ f ∈ validInjSet G r (by omega), B G (univ \ univ.image f)) * w.factorial := by rw [hf]
    _ ≤ ((validInjSet G r (by omega)).card * B_hat) * w.factorial := Nat.mul_le_mul_right _ hsum
    _ = B_hat * ((validInjSet G r (by omega)).card * w.factorial) := by ring

lemma exists_perm_extending {k : ℕ} (hk : k ≤ n) (f : Fin k → Fin n) (hf : Function.Injective f) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin k, σ ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = f i := by
  let dom : Finset (Fin n) := univ.filter fun x => k ≤ x.1
  let cod : Finset (Fin n) := univ \ univ.image f
  have hdom_card : dom.card = n - k := by
    have hbij : dom.card = (Finset.Ico k n).card := by
      refine card_bij (fun x _ => x.1) (fun x hx => ?_) (fun a _ b _ h => Fin.ext h) (fun m hm => ?_)
      · simp only [dom, mem_filter, mem_univ, true_and] at hx; exact mem_Ico.mpr ⟨hx, x.2⟩
      · obtain ⟨hm1, hm2⟩ := mem_Ico.mp hm; exact ⟨⟨m, hm2⟩, by simp [dom, hm1], rfl⟩
    rw [hbij, Nat.card_Ico]
  have hcod_card : cod.card = n - k := by
    have h1 := card_sdiff_add_card_eq_card (subset_univ (univ.image f))
    rw [card_univ, Fintype.card_fin, card_image_of_injective _ hf, card_univ,
      Fintype.card_fin] at h1
    change (univ \ univ.image f).card = n - k
    omega
  have hsub_eq : Nonempty ({x // x ∈ dom} ≃ {y // y ∈ cod}) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hdom_card, hcod_card])
  let eRest := hsub_eq.some
  refine ⟨{
    toFun := fun x => if hx : x.1 < k then f ⟨x.1, hx⟩ else (eRest ⟨x, by simp [dom]; omega⟩).1
    invFun := fun y =>
      if hy : y ∈ univ.image f then
        let i := Classical.choose (mem_image.mp hy)
        ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
      else (eRest.symm ⟨y, by simp [cod, hy]⟩).1
    left_inv := fun x => by
      by_cases hx : x.1 < k
      · simp only [hx, ↓reduceDIte]
        have hm : f ⟨x.1, hx⟩ ∈ univ.image f := mem_image_of_mem f (mem_univ _)
        simp only [hm, ↓reduceDIte]
        have hinj := hf (Classical.choose_spec (mem_image.mp hm)).2
        exact Fin.ext (show (Classical.choose (mem_image.mp hm)).1 = x.1 from congrArg Fin.val hinj)
      · simp only [hx, ↓reduceDIte]
        have hnot : (eRest ⟨x, by simp [dom]; omega⟩).1 ∉ univ.image f := by
          have hc := (eRest ⟨x, by simp [dom]; omega⟩).2
          simp only [cod, mem_sdiff, mem_univ, true_and] at hc; exact hc
        simp only [hnot, ↓reduceDIte]
        exact congrArg Subtype.val (eRest.symm_apply_apply ⟨x, by simp [dom]; omega⟩)
    right_inv := fun y => by
      by_cases hy : y ∈ univ.image f
      · simp only [hy, ↓reduceDIte]
        have hlt := (Classical.choose (mem_image.mp hy)).2
        simp only [hlt, ↓reduceDIte]
        exact (Classical.choose_spec (mem_image.mp hy)).2
      · simp only [hy, ↓reduceDIte]
        have hm := (eRest.symm ⟨y, by simp [cod, hy]⟩).2
        simp only [dom, mem_filter, mem_univ, true_and] at hm
        have hnot : ¬ (eRest.symm ⟨y, by simp [cod, hy]⟩).1.1 < k := by omega
        simp only [hnot, ↓reduceDIte]
        exact congrArg Subtype.val (eRest.apply_symm_apply ⟨y, by simp [cod, hy]⟩)
  }, fun i => by simp [i.2]⟩

lemma goodPerms_eq_canon {m : ℕ} (triples : Fin m → Fin n × Fin n × Fin n)
    (hdisj : ∀ a b : Fin m, a ≠ b →
      ({(triples a).1, (triples a).2.1, (triples a).2.2} : Finset (Fin n)) ∩
      {(triples b).1, (triples b).2.1, (triples b).2.2} = ∅)
    (hdist : ∀ a : Fin m, (triples a).1 ≠ (triples a).2.1 ∧
      (triples a).1 ≠ (triples a).2.2 ∧ (triples a).2.1 ≠ (triples a).2.2)
    (T : Finset (Fin m)) (hr : 3 * T.card ≤ n) :
    ((univ : Finset (Equiv.Perm (Fin n))).filter fun π =>
      ∀ j ∈ T, G (π (triples j).1) (π (triples j).2.1) = true ∧
               G (π (triples j).1) (π (triples j).2.2) = true).card =
    (canonGoodPerms G T.card hr).card := by
  let r := T.card
  let eT : Fin r ≃ {j // j ∈ T} := (Fintype.equivFinOfCardEq (by simp [r])).symm
  let ffun : Fin (3 * r) → Fin n := fun i =>
    let j := (eT ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1
    if i.1 % 3 = 0 then (triples j).1
    else if i.1 % 3 = 1 then (triples j).2.1
    else (triples j).2.2
  have hfinj : Function.Injective ffun := by
    intro a b hab
    let ja := eT ⟨a.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    let jb := eT ⟨b.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    have hmem : ∀ (i : Fin (3 * r)),
        ffun i ∈ ({(triples (eT ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1).1,
                   (triples (eT ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1).2.1,
                   (triples (eT ⟨i.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1).2.2} : Finset (Fin n)) := by
      intro i; dsimp only [ffun]; split_ifs <;> simp
    have hjeq : ja.1 = jb.1 := by
      by_contra hne
      have hd := hdisj ja.1 jb.1 hne
      have ha_m := hmem a
      have hb_m := hmem b
      rw [hab] at ha_m
      have : ffun b ∈ ({(triples ja.1).1, (triples ja.1).2.1, (triples ja.1).2.2} : Finset (Fin n)) ∩
          {(triples jb.1).1, (triples jb.1).2.1, (triples jb.1).2.2} := mem_inter.mpr ⟨ha_m, hb_m⟩
      rw [hd] at this; exact notMem_empty _ this
    have hqeq : a.1 / 3 = b.1 / 3 := congrArg Fin.val (eT.injective (Subtype.ext hjeq))
    have hreq : a.1 % 3 = b.1 % 3 := by
      have hd := hdist ja.1
      have h1 : a.1 % 3 = 0 ∨ a.1 % 3 = 1 ∨ a.1 % 3 = 2 := by omega
      have h2 : b.1 % 3 = 0 ∨ b.1 % 3 = 1 ∨ b.1 % 3 = 2 := by omega
      dsimp only [ffun] at hab
      have hjeq' : (eT ⟨b.1 / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1 = ja.1 := hjeq.symm
      rw [hjeq'] at hab
      rcases h1 with ha0 | ha1 | ha2 <;> rcases h2 with hb0 | hb1 | hb2
      · omega
      · rw [if_pos ha0, if_neg (by omega), if_pos hb1] at hab; exact absurd hab hd.1
      · rw [if_pos ha0, if_neg (by omega), if_neg (by omega)] at hab; exact absurd hab hd.2.1
      · rw [if_neg (by omega), if_pos ha1, if_pos hb0] at hab; exact absurd hab.symm hd.1
      · omega
      · rw [if_neg (by omega), if_pos ha1, if_neg (by omega), if_neg (by omega)] at hab; exact absurd hab hd.2.2
      · rw [if_neg (by omega), if_neg (by omega), if_pos hb0] at hab; exact absurd hab.symm hd.2.1
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hb1] at hab; exact absurd hab.symm hd.2.2
      · omega
    exact Fin.ext (by omega)
  obtain ⟨σ, hσ⟩ := exists_perm_extending hr ffun hfinj
  have hσ_j : ∀ j : Fin r,
      σ ⟨3 * j.1, by omega⟩ = (triples (eT j).1).1 ∧
      σ ⟨3 * j.1 + 1, by omega⟩ = (triples (eT j).1).2.1 ∧
      σ ⟨3 * j.1 + 2, by omega⟩ = (triples (eT j).1).2.2 := by
    intro j
    have hj := j.2
    have h0 := hσ ⟨3 * j.1, by omega⟩
    have h1 := hσ ⟨3 * j.1 + 1, by omega⟩
    have h2 := hσ ⟨3 * j.1 + 2, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [h0]; simp only [ffun, Nat.mul_mod_right, ↓reduceIte]
      have hd0 : (3 * j.1) / 3 = j.1 := Nat.mul_div_right j.1 (by norm_num)
      have he : (eT ⟨(3 * j.1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1 = (eT j).1 := by
        congr 1; exact congrArg eT (Fin.ext hd0)
      rw [he]
    · rw [h1]; simp only [ffun]
      rw [if_neg (by omega), if_pos (by omega)]
      have hd1 : (3 * j.1 + 1) / 3 = j.1 := by omega
      have he : (eT ⟨(3 * j.1 + 1) / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1 = (eT j).1 := by
        congr 1; exact congrArg eT (Fin.ext hd1)
      rw [he]
    · rw [h2]; simp only [ffun]
      rw [if_neg (by omega), if_neg (by omega)]
      have hd2 : (3 * j.1 + 2) / 3 = j.1 := by omega
      have he : (eT ⟨(3 * j.1 + 2) / 3, Nat.div_lt_of_lt_mul (by omega)⟩).1 = (eT j).1 := by
        congr 1; exact congrArg eT (Fin.ext hd2)
      rw [he]
  refine card_bij (fun π _ => π * σ) (fun π hπ => ?_) (fun a _ b _ h => mul_right_cancel h) (fun τ hτ => ?_)
  · simp only [mem_filter, mem_univ, true_and] at hπ
    simp only [canonGoodPerms, mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
    intro j
    obtain ⟨e0, e1, e2⟩ := hσ_j j
    rw [e0, e1, e2]
    exact hπ (eT j).1 (eT j).2
  · refine ⟨τ * σ⁻¹, ?_, by simp⟩
    simp only [canonGoodPerms, mem_filter, mem_univ, true_and] at hτ
    simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply]
    intro j hj
    let idx := eT.symm ⟨j, hj⟩
    have heq : (eT idx).1 = j := congrArg Subtype.val (eT.apply_symm_apply ⟨j, hj⟩)
    obtain ⟨e0, e1, e2⟩ := hσ_j idx
    rw [heq] at e0 e1 e2
    have hi0 : σ⁻¹ (triples j).1 = ⟨3 * idx.1, by omega⟩ := by rw [← e0]; exact σ.symm_apply_apply _
    have hi1 : σ⁻¹ (triples j).2.1 = ⟨3 * idx.1 + 1, by omega⟩ := by rw [← e1]; exact σ.symm_apply_apply _
    have hi2 : σ⁻¹ (triples j).2.2 = ⟨3 * idx.1 + 2, by omega⟩ := by rw [← e2]; exact σ.symm_apply_apply _
    rw [hi0, hi1, hi2]
    exact hτ idx

end GraphCore

-- ============================================================
-- Packed-Nat Pure-GMP Bridge Lemmas
-- ============================================================

def allFinAux (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => p k && allFinAux p k

lemma allFinAux_sound {p : ℕ → Bool} : ∀ {n : ℕ}, allFinAux p n = true → ∀ i < n, p i = true
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, h, i, hi => by
    simp only [allFinAux, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
    · exact allFinAux_sound h.2 i hlt
    · exact h.1

def unpackS (w : ℕ) : ℤ :=
  if w % 2 == 0 then ((w / 2 : ℕ) : ℤ) else -((w / 2 : ℕ) : ℤ)

def getS12 (row j : ℕ) : ℤ := unpackS ((row / 4096 ^ j) % 4096)
def getS16 (row j : ℕ) : ℤ := unpackS ((row / 65536 ^ j) % 65536)
def getU6 (row j : ℕ) : ℕ := (row / 64 ^ j) % 64

def dotP12Go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, p, q => (p, q)
  | k + 1, a, b, p, q =>
    let w1 := a % 4096
    let w2 := b % 4096
    let m := (w1 / 2) * (w2 / 2)
    if (w1 % 2) == (w2 % 2) then dotP12Go k (a / 4096) (b / 4096) (p + m) q
    else dotP12Go k (a / 4096) (b / 4096) p (q + m)

def dotP12 (n r1 r2 : ℕ) : ℕ × ℕ := dotP12Go n r1 r2 0 0

lemma unpackS_mul (w1 w2 : ℕ) :
    unpackS w1 * unpackS w2 =
      if (w1 % 2) == (w2 % 2) then (((w1 / 2) * (w2 / 2) : ℕ) : ℤ)
      else -(((w1 / 2) * (w2 / 2) : ℕ) : ℤ) := by
  have h1 : w1 % 2 = 0 ∨ w1 % 2 = 1 := Nat.mod_two_eq_zero_or_one w1
  have h2 : w2 % 2 = 0 ∨ w2 % 2 = 1 := Nat.mod_two_eq_zero_or_one w2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [unpackS, h1, h2]

lemma div_pow_succ (a B t : ℕ) : (a / B) / B ^ t = a / B ^ (t + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ']

lemma dotP12Go_eq : ∀ (k r1 r2 p q : ℕ),
    ((dotP12Go k r1 r2 p q).1 : ℤ) - ((dotP12Go k r1 r2 p q).2 : ℤ) =
      (p : ℤ) - (q : ℤ) + ∑ t : Fin k, getS12 r1 t.1 * getS12 r2 t.1
  | 0, r1, r2, p, q => by simp [dotP12Go]
  | k + 1, r1, r2, p, q => by
    rw [Fin.sum_univ_succ]
    have hsum : (∑ t : Fin k, getS12 (r1 / 4096) t.1 * getS12 (r2 / 4096) t.1) =
        ∑ t : Fin k, getS12 r1 (t.1 + 1) * getS12 r2 (t.1 + 1) :=
      sum_congr rfl fun t _ => by simp only [getS12, div_pow_succ]
    have h0 : getS12 r1 0 * getS12 r2 0 =
        if (r1 % 4096 % 2) == (r2 % 4096 % 2) then
          (((r1 % 4096 / 2) * (r2 % 4096 / 2) : ℕ) : ℤ)
        else -(((r1 % 4096 / 2) * (r2 % 4096 / 2) : ℕ) : ℤ) := by
      simpa only [getS12, pow_zero, Nat.div_one] using unpackS_mul (r1 % 4096) (r2 % 4096)
    unfold dotP12Go
    by_cases hs : ((r1 % 4096 % 2) == (r2 % 4096 % 2)) = true
    · simp only [hs, ↓reduceIte]
      rw [dotP12Go_eq k (r1 / 4096) (r2 / 4096), hsum]
      simp only [Fin.val_zero, Fin.val_succ, h0, hs, ↓reduceIte, Nat.cast_add]; ring
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      rw [dotP12Go_eq k (r1 / 4096) (r2 / 4096), hsum]
      simp only [Fin.val_zero, Fin.val_succ, h0, hs, Bool.false_eq_true, ↓reduceIte, Nat.cast_add]; ring

lemma dotP12_eq (n r1 r2 : ℕ) :
    ((dotP12 n r1 r2).1 : ℤ) - ((dotP12 n r1 r2).2 : ℤ) =
      ∑ t : Fin n, getS12 r1 t.1 * getS12 r2 t.1 := by
  simpa [dotP12] using dotP12Go_eq n r1 r2 0 0

def popXor2Go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, _, c1, c2 => (c1, c2)
  | n + 1, a, b, k, c1, c2 =>
    let x := if (a % 2) == (b % 2) then 0 else 1
    let y := if x == (k % 2) then 0 else 1
    popXor2Go n (a / 2) (b / 2) (k / 2) (c1 + x) (c2 + y)

lemma popXor2Go_eq : ∀ (n a b k c1 c2 : ℕ),
    (popXor2Go n a b k c1 c2).1 = c1 + ∑ i : Fin n, (if (a ^^^ b).testBit i.1 then 1 else 0) ∧
    (popXor2Go n a b k c1 c2).2 = c2 + ∑ i : Fin n, (if ((a ^^^ b) ^^^ k).testBit i.1 then 1 else 0)
  | 0, a, b, k, c1, c2 => by simp [popXor2Go]
  | n + 1, a, b, k, c1, c2 => by
    unfold popXor2Go
    obtain ⟨ih1, ih2⟩ := popXor2Go_eq n (a / 2) (b / 2) (k / 2)
      (c1 + if (a % 2) == (b % 2) then 0 else 1)
      (c2 + if (if (a % 2) == (b % 2) then 0 else 1) == (k % 2) then 0 else 1)
    have hdiv : ∀ (x y : ℕ) (i : ℕ), ((x / 2) ^^^ (y / 2)).testBit i = (x ^^^ y).testBit (i + 1) := by
      intro x y i
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ]
    have hdiv3 : ∀ (x y z : ℕ) (i : ℕ),
        (((x / 2) ^^^ (y / 2)) ^^^ (z / 2)).testBit i = ((x ^^^ y) ^^^ z).testBit (i + 1) := by
      intro x y z i
      rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
    have hb0 : ∀ u : ℕ, u.testBit 0 = decide (u % 2 = 1) := fun u => by
      rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [Nat.testBit_zero, h]
    have hx0 : (if (a % 2) == (b % 2) then 0 else 1) = if (a ^^^ b).testBit 0 then 1 else 0 := by
      rw [Nat.testBit_xor, hb0 a, hb0 b]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [ha, hb]
    have hy0 : (if (if (a % 2) == (b % 2) then 0 else 1) == (k % 2) then 0 else 1) =
        if ((a ^^^ b) ^^^ k).testBit 0 then 1 else 0 := by
      rw [Nat.testBit_xor, Nat.testBit_xor, hb0 a, hb0 b, hb0 k]
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [ha, hb, hk]
    constructor
    · rw [ih1, Fin.sum_univ_succ, hx0, add_assoc]
      congr 1; congr 1
      refine sum_congr rfl fun i _ => by simp only [Fin.val_succ, hdiv]
    · rw [ih2, Fin.sum_univ_succ, hy0, add_assoc]
      congr 1; congr 1
      refine sum_congr rfl fun i _ => by simp only [Fin.val_succ, hdiv3]

def notShortPairFast (a b k : ℕ) : Bool :=
  let (c1, c2) := popXor2Go 169 a b k 0 0
  (80 < c1) && (80 < c2)

def popMaskGo : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, m, acc => popMaskGo k (m / 2) (acc + m % 2)

lemma popMaskGo_eq : ∀ (k m acc : ℕ),
    popMaskGo k m acc = acc + ∑ i : Fin k, if m.testBit i.1 then 1 else 0
  | 0, _, acc => by simp [popMaskGo]
  | k + 1, m, acc => by
    rw [popMaskGo, popMaskGo_eq k (m / 2), Fin.sum_univ_succ]
    have h0 : m % 2 = if m.testBit 0 then 1 else 0 := by
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [Nat.testBit_zero, h]
    have hsh : ∀ i : Fin k, (m / 2).testBit i.1 = m.testBit (i.1 + 1) := fun i => (Nat.testBit_succ m i.1).symm
    rw [h0, add_assoc]
    congr 1; congr 1
    refine sum_congr rfl fun i _ => by simp only [Fin.val_succ, hsh]

def popMask (n m : ℕ) : ℕ := popMaskGo n m 0

lemma popMask_eq (n m : ℕ) : popMask n m = ∑ i : Fin n, if m.testBit i.1 then 1 else 0 := by
  simpa [popMask] using popMaskGo_eq n m 0

end Ra05Graph

