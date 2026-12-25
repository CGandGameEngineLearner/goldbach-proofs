import Mathlib

/-!
# Vandermonde divisibility, logarithmic comparison and label counts

Independent formalization of the assigned statements from the extended
Riemann hypothesis preprint (openai/math, Apache-2.0, revision
25d68c071b4859f800ddbe07a3d51f37830104d2). To count factors of p, rank
the indices within each residue class. Fewer than t earlier occurrences
are possible at no more than t*p indices. Sum the complementary counts.
-/

namespace HTwo
open Finset

private theorem ranks {N p : ℕ} [NeZero p] (a : Fin N → ZMod p) :
    (∑ j : Fin N, j.val / p) ≤
      ∑ j : Fin N, (univ.filter (fun i => i < j ∧ a i = a j)).card := by
  classical
  let S (j : Fin N) := univ.filter (fun i => i < j ∧ a i = a j)
  let r (j : Fin N) := (S j).card
  have strict (i j : Fin N) (h : i < j) (ha : a i = a j) : r i < r j := by
    apply card_lt_card
    refine ⟨fun k hk => ?_,fun hn => ?_⟩
    · have ht := (mem_filter.mp hk).2
      exact mem_filter.mpr ⟨mem_univ _,lt_trans ht.1 h,ht.2.trans ha⟩
    · exact lt_irrefl i (mem_filter.mp (hn (show i ∈ S j from
        mem_filter.mpr ⟨mem_univ _, h,ha⟩))).2.1
  have count (t : ℕ) :
      (univ.filter (fun i => r i < t)).card ≤ (univ.filter (fun i : Fin N => i.val/p < t)).card := by
    have e : (univ.filter (fun i => r i < t)).card ≤ t*p := by
      have h := card_le_card_of_injOn (s:=univ.filter (fun i => r i < t))
        (t:=range t ×ˢ (univ : Finset (ZMod p))) (fun i => (r i,a i))
        (fun i hi => mem_product.mpr ⟨mem_range.mpr (mem_filter.mp hi).2,mem_univ _⟩) (by
          intro i _ j _ hij
          obtain ⟨hr,ha⟩ := Prod.mk.inj hij
          rcases lt_trichotomy i j with h|h|h
          · exact ((strict i j h ha).ne hr).elim
          · exact h
          · exact ((strict j i h ha.symm).ne hr.symm).elim)
      simpa only [card_product,card_range,card_univ,ZMod.card] using h
    simp only [Nat.div_lt_iff_lt_mul (NeZero.pos p)]
    by_cases ht : t*p < N
    · have h : (univ.filter (fun i : Fin N => i.val < t*p)) =
          Iio (⟨t*p,ht⟩ : Fin N) := by ext i; simp [Fin.lt_def]
      rw [h, Fin.card_Iio]
      exact e
    · apply card_le_card
      intro i _
      exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le i.isLt (le_of_not_gt ht)⟩
  have calcSum (f : Fin N → ℕ) (hf : ∀ i, f i ≤ N) :
      (∑ i, f i) = ∑ k ∈ range N, (univ.filter (fun i => ¬ f i < k+1)).card := by
    simp only [card_filter]
    rw [sum_comm (s:=range N)]
    refine sum_congr rfl fun i _ => ?_
    rw [← card_filter,show (range N).filter (fun k => ¬ f i < k+1) = range (f i) from by
      ext k; simp only [mem_filter,mem_range]; have := hf i; omega,card_range]
  change _ ≤ ∑ j, r j
  rw [calcSum (fun i : Fin N => i.val/p) (fun i => (Nat.div_le_self ..).trans i.isLt.le),
    calcSum r (fun i => by simpa using (card_le_univ (S i)))]
  refine sum_le_sum fun k _ => ?_
  have hr := card_filter_add_card_filter_not (s:=univ) (fun i => r i < k+1)
  have hs := card_filter_add_card_filter_not (s:=univ) (fun i : Fin N => i.val/p < k+1)
  have := count (k+1)
  omega

theorem dvd : ∀ (M : ℕ) (y : Fin (M + 1) → ℤ), 2 ≤ M →
    let n : ℤ := ∏ i : Fin (M + 1), ∏ j ∈ univ.filter (fun j => i < j), (y j - y i)
    ∀ p : ℕ, Nat.Prime p → p ≤ M → ((p : ℤ) ^ (∑ j ∈ Icc 1 M, j / p)) ∣ n := by
  classical
  intro M y _ n p hp _
  let : NeZero p := ⟨hp.ne_zero⟩
  let a (i : Fin (M+1)) : ZMod p := y i
  have hr := ranks a
  rw [Fin.sum_univ_eq_sum_range (fun j => j/p),
    ← sum_range_add_sum_Ico (fun j => j/p) (show 1 ≤ M+1 by omega),
    show Ico 1 (M+1) = Icc 1 M from by ext; simp only [mem_Ico,mem_Icc]; omega] at hr
  simp only [range_one,sum_singleton, Nat.zero_div,zero_add] at hr
  refine dvd_trans (pow_dvd_pow (p:ℤ) hr) ?_
  simp only [card_filter]
  rw [sum_comm,← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  rw [← prod_pow_eq_pow_sum,prod_filter]
  refine prod_dvd_prod_of_dvd _ _ fun j _ => ?_
  by_cases hij : i < j
  · by_cases he : a i = a j
    · rw [if_pos (show i < j ∧ a i = a j from ⟨hij,he⟩),if_pos hij,pow_one]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp he
    · simp [he]
  · simp [hij]
end HTwo

namespace HTwo

open Finset

theorem logs (hp : ∀ (M : ℕ) (y : Fin (M + 1) → ℤ),
      2 ≤ M →
      let n : ℤ := ∏ i : Fin (M + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j), (y j - y i)
      ∀ p : ℕ, Nat.Prime p → p ≤ M →
        ((p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p)) ∣ n) :
      (∀ (M H : ℕ) (y : Fin (M + 1) → ℤ),
        2 ≤ M → 1 ≤ H → Function.Injective y → (∀ i, 0 ≤ y i ∧ y i ≤ (H : ℤ)) →
        let d : ℕ := M * (M + 1) / 2
        let n : ℤ := ∏ i : Fin (M + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j), (y j - y i)
        |(n : ℝ)| ≤ (H : ℝ) ^ d ∧
        (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
          ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) / (d : ℝ) * Real.log (p : ℝ)) ≤
          Real.log (H : ℝ)) := by
  intro M H y hM hH hy hyH d n
  let t (i : Fin (M + 1)) := Finset.univ.filter (fun j : Fin (M + 1) => i < j)
  have ct (i : Fin (M + 1)) : (t i).card = M - i.val := by
    have e : t i = Ioi i := by ext j; simp [t]
    rw [e, Fin.card_Ioi, Nat.add_sub_cancel]
  have ec : (∑ i, (t i).card) = d := by
    simp only [ct]
    rw [Fin.sum_univ_eq_sum_range (fun i => M - i)]
    have h := sum_range_reflect (fun i => i) (M + 1)
    simp only [Nat.add_sub_cancel, sum_range_id] at h
    simpa [d, mul_comm] using h
  have en : n.natAbs ≤ H ^ d := by
    unfold n
    simp only [Int.natAbs_prod]
    calc
      _ ≤ ∏ i : Fin (M + 1), ∏ _ ∈ t i, H := by
        refine prod_le_prod fun i _ => prod_le_prod fun j _ => ?_
        have h1 := hyH i
        have h2 := hyH j
        omega
      _ = _ := by simp only [prod_const, prod_pow_eq_pow_sum, ec]
  have en' : |(n : ℝ)| ≤ (H : ℝ) ^ d := by
    have ht : |n| ≤ (H : ℤ) ^ d := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast en
    exact_mod_cast ht
  refine ⟨en', ?_⟩
  have hn : n ≠ 0 := by
    unfold n
    refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (hy.ne (mem_filter.mp hj).2.ne')
  let A := (Icc 2 M).filter Nat.Prime
  let e (p : ℕ) := ∑ j ∈ Icc 1 M, j / p
  have hdv : (∏ p ∈ A, (p : ℤ) ^ e p) ∣ n := by
    refine prod_dvd_of_coprime ?_ (fun p hp' => hp M y hM p (mem_filter.mp hp').2
      (mem_Icc.mp (mem_filter.mp hp').1).2)
    intro p hp' q hq h
    simpa only [Function.onFun, Nat.cast_pow] using
      (Nat.coprime_pow_primes (e p) (e q) (mem_filter.mp hp').2 (mem_filter.mp hq).2 h).isCoprime
  have hv : (∏ p ∈ A, (p : ℝ) ^ e p) ≤ (H : ℝ) ^ d := by
    have hv' := (Int.natAbs_le_of_dvd_ne_zero hdv hn).trans en
    simp only [Int.natAbs_prod, Int.natAbs_pow, Int.natAbs_natCast] at hv'
    exact_mod_cast hv'
  have hpn (p : ℕ) (h : p ∈ A) : 0 < (p : ℝ) ^ e p :=
    pow_pos (by exact_mod_cast (mem_filter.mp h).2.pos) _
  have hl := Real.log_le_log (prod_pos hpn) hv
  rw [Real.log_prod (fun p h => (hpn p h).ne'), Real.log_pow] at hl
  simp only [Real.log_pow] at hl
  have hd : 0 < (d : ℝ) := by
    exact_mod_cast (Nat.div_pos (show 2 ≤ M * (M + 1) by nlinarith) (by decide))
  simp only [div_mul_eq_mul_div, ← sum_div]
  exact (div_le_iff₀' hd).mpr hl

end HTwo

namespace HTwo

theorem floors :
      (∀ M p : ℕ, 2 ≤ M → 2 ≤ p →
        let d : ℕ := M * (M + 1) / 2
        1 / (p : ℝ) - (M : ℝ) / (d : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) / (d : ℝ) ∧
        ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) / (d : ℝ) ≤ 1 / (p : ℝ))
    := by
  intro M p hM hp d
  have hs : (∑ i ∈ Finset.Icc 1 M, i) = d := by
    have h : Finset.Icc 1 M = (Finset.range (M + 1)).erase 0 := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    have he := Finset.add_sum_erase (Finset.range (M+1)) (fun i => i)
      (show 0 ∈ Finset.range (M+1) by simp)
    rw [zero_add, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm (M+1)] at he
    rw [h]
    exact he
  have hd : 0 < (d : ℝ) := by
    have : 0 < d := by
      rw [← hs]
      exact Finset.sum_pos (fun i hi => (Finset.mem_Icc.mp hi).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    exact_mod_cast this
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  let S := ∑ j ∈ Finset.Icc 1 M, j / p
  have hlo : d ≤ (S + M) * p := by
    calc
      d = ∑ i ∈ Finset.Icc 1 M, i := hs.symm
      _ ≤ ∑ i ∈ Finset.Icc 1 M, (i / p + 1) * p := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Nat.add_mul, one_mul, Nat.mul_comm (i / p)]
        have := Nat.mod_add_div i p
        have := Nat.mod_lt i (show 0 < p by omega)
        omega
      _ = _ := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp [Nat.card_Icc, S]
  have hhi : S * p ≤ d := by
    unfold S
    rw [Finset.sum_mul, ← hs]
    exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self i p
  have hlo' : (d : ℝ) ≤ ((S : ℝ) + M) * p := by exact_mod_cast hlo
  have hhi' : (S : ℝ) * p ≤ d := by exact_mod_cast hhi
  change 1 / (p : ℝ) - M / (d : ℝ) ≤ (S : ℝ) / d ∧ (S : ℝ) / d ≤ 1 / (p : ℝ)
  constructor <;> field_simp <;> linarith

theorem logiff :
    (∀ q m A eps : ℝ, 1 < q → 0 < m → 0 < A → 0 < eps →
      (m * (Real.log q + eps) ≤ (m + A) * Real.log q ↔ eps ≤ A * Real.log q / m)) := by
  intro q m A eps _ hm _ _
  rw [le_div_iff₀ hm]
  constructor <;> intro h <;> linarith

end HTwo

namespace HTwo

theorem labels :
    (∀ q m : ℕ, 2 ≤ q → 1 ≤ m →
      let T := Fin (q ^ m) × Fin q × Fin q
      let y : T → ℕ := fun t => t.1.val + q ^ m * t.2.1.val
      let c1 : T → ℕ := fun t => t.2.1.val
      let c2 : T → ℕ := fun t => (t.2.1.val + q - t.2.2.val) % q
      (Finset.univ.image (fun t : T => t.1.val)).card = q ^ m ∧
      (Finset.univ.image (fun t : T => (t.1.val, c1 t))).card = q ^ (m + 1) ∧
      (Finset.univ.image (fun t : T => (t.1.val, c1 t, y t))).card = q ^ (m + 1) ∧
      (Finset.univ.image (fun t : T => (t.1.val, c2 t))).card = q ^ (m + 1) ∧
      (Finset.univ.image (fun t : T => (t.1.val, c2 t, y t))).card = q ^ (m + 2)) := by
  classical
  intro q m hq _ T y c1 c2
  let : NeZero q := ⟨by omega⟩
  have him {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
      (u : T → α) (v : α → β) (hu : Function.Surjective u) (hv : Function.Injective v) :
      (Finset.univ.image (v ∘ u)).card = Fintype.card α := by
    rw [← Finset.image_image, Finset.image_univ_of_surjective hu,
      Finset.card_image_of_injective _ hv, Finset.card_univ]
  let u : T → Fin (q ^ m) × Fin q := fun t => (t.1,t.2.1)
  have hu : Function.Surjective u := by
    rintro ⟨i,j⟩
    exact ⟨(i,j,0), rfl⟩
  let v : Fin (q ^ m) × Fin q → ℕ × ℕ := fun a => (a.1.val, a.2.val)
  have hv : Function.Injective v := by
    rintro ⟨i,j⟩ ⟨i',j'⟩ h
    simp [v] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have hc (t : T) : c2 t = (t.2.1 - t.2.2).val := by
    dsimp only [c2]
    rw [Fin.val_sub]
    congr 1
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (him (fun t => t.1) Fin.val (fun i => ⟨(i,0,0),rfl⟩)
      Fin.val_injective).trans (Fintype.card_fin _)
  · exact (him u v hu hv).trans (by simp [pow_succ])
  · let w : Fin (q ^ m) × Fin q → ℕ × ℕ × ℕ :=
      fun a => (a.1.val, a.2.val, a.1.val + q ^ m * a.2.val)
    have hw : Function.Injective w := by
      intro a b h
      exact hv (congrArg (fun t : ℕ × ℕ × ℕ => (t.1,t.2.1)) h)
    exact (him u w hu hw).trans (by simp [pow_succ])
  · let u' : T → Fin (q ^ m) × Fin q := fun t => (t.1,t.2.1 - t.2.2)
    have hu' : Function.Surjective u' := by
      rintro ⟨i,j⟩
      exact ⟨(i,j,0), by simp [u']⟩
    simp only [hc]
    exact (him u' v hu' hv).trans (by simp [pow_succ])
  · have inj : Function.Injective (fun t : T => (t.1.val, c2 t, y t)) := by
      rintro ⟨i,j,k⟩ ⟨i',j',k'⟩ h
      simp only [Prod.mk.injEq, hc, y] at h
      have hi : i = i' := Fin.ext h.1
      subst i'
      have hj : j = j' := Fin.ext (mul_left_cancel₀ (by positivity : q ^ m ≠ 0)
        (Nat.add_left_cancel h.2.2))
      subst j'
      have hk : k = k' := sub_right_inj.mp (Fin.ext h.2.1 : j - k = j - k')
      subst k'
      rfl
    rw [Finset.card_image_of_injective _ inj, Finset.card_univ]
    simp [T, pow_succ, mul_assoc]

end HTwo

theorem Conjectures.Goldbach.RoughVandermondeFermatAndLabelRankJump : (by
  classical
  exact
    ((∀ (M : ℕ) (y : Fin (M + 1) → ℤ),
      2 ≤ M →
      let n : ℤ := ∏ i : Fin (M + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j), (y j - y i)
      ∀ p : ℕ, Nat.Prime p → p ≤ M →
        ((p : ℤ) ^ (∑ j ∈ Finset.Icc 1 M, j / p)) ∣ n) ∧
      (∀ (M H : ℕ) (y : Fin (M + 1) → ℤ),
        2 ≤ M → 1 ≤ H → Function.Injective y → (∀ i, 0 ≤ y i ∧ y i ≤ (H : ℤ)) →
        let d : ℕ := M * (M + 1) / 2
        let n : ℤ := ∏ i : Fin (M + 1), ∏ j ∈ Finset.univ.filter (fun j : Fin (M + 1) => i < j), (y j - y i)
        |(n : ℝ)| ≤ (H : ℝ) ^ d ∧
        (∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime,
          ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) / (d : ℝ) * Real.log (p : ℝ)) ≤
          Real.log (H : ℝ)) ∧
      (∀ M p : ℕ, 2 ≤ M → 2 ≤ p →
        let d : ℕ := M * (M + 1) / 2
        1 / (p : ℝ) - (M : ℝ) / (d : ℝ) ≤ ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) / (d : ℝ) ∧
        ((∑ j ∈ Finset.Icc 1 M, j / p : ℕ) : ℝ) / (d : ℝ) ≤ 1 / (p : ℝ))) ∧
    (∀ q m : ℕ, 2 ≤ q → 1 ≤ m →
      let T := Fin (q ^ m) × Fin q × Fin q
      let y : T → ℕ := fun t => t.1.val + q ^ m * t.2.1.val
      let c1 : T → ℕ := fun t => t.2.1.val
      let c2 : T → ℕ := fun t => (t.2.1.val + q - t.2.2.val) % q
      (Finset.univ.image (fun t : T => t.1.val)).card = q ^ m ∧
      (Finset.univ.image (fun t : T => (t.1.val, c1 t))).card = q ^ (m + 1) ∧
      (Finset.univ.image (fun t : T => (t.1.val, c1 t, y t))).card = q ^ (m + 1) ∧
      (Finset.univ.image (fun t : T => (t.1.val, c2 t))).card = q ^ (m + 1) ∧
      (Finset.univ.image (fun t : T => (t.1.val, c2 t, y t))).card = q ^ (m + 2)) ∧
    (∀ q m A eps : ℝ, 1 < q → 0 < m → 0 < A → 0 < eps →
      (m * (Real.log q + eps) ≤ (m + A) * Real.log q ↔ eps ≤ A * Real.log q / m))) := by
  exact ⟨⟨HTwo.dvd,HTwo.logs HTwo.dvd,HTwo.floors⟩,HTwo.labels,HTwo.logiff⟩
