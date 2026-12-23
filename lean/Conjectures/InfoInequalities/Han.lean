import Mathlib

/-!
Han 1978 (doi:10.1016/S0019-9958(78)90275-9).
The entropy-submodularity auxiliary arguments are collaborative original proofs;
we use the finite projection-fiber bound and elementary logarithm inequality,
then sum the erase differences by induction.
-/

open scoped BigOperators
namespace HanEntropyCore

noncomputable def mass {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) (x : Fin n → Fin k) : ℝ := by
  classical
  exact ∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y

noncomputable def entropy {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n)) : ℝ := by
  classical
  exact ∑ x : Fin n → Fin k, -(p x * Real.log (mass p S x))

theorem entropy_submod_of_ratio_bound {n k : ℕ} (p : (Fin n → Fin k) → ℝ)
    (S T : Finset (Fin n)) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1)
    (hbound : ∑ x, p x * ((mass p S x * mass p T x) /
      (mass p (S ∪ T) x * mass p (S ∩ T) x)) ≤ 1) :
    entropy p (S ∪ T) + entropy p (S ∩ T) ≤ entropy p S + entropy p T := by
  classical
  have mass_ge (R : Finset (Fin n)) (x : Fin n → Fin k) : p x ≤ mass p R x := by
    unfold mass
    apply Finset.single_le_sum (fun y _ => hp y)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩
  let f (x : Fin n → Fin k) (R : Finset (Fin n)) := -(p x * Real.log (mass p R x))
  let rat (x : Fin n → Fin k) :=
    (mass p S x * mass p T x) / (mass p (S ∪ T) x * mass p (S ∩ T) x)
  have hpt (x : Fin n → Fin k) :
      (f x (S ∪ T) + f x (S ∩ T)) - (f x S + f x T) ≤ p x * rat x - p x := by
    by_cases hx : p x = 0
    · simp [f, hx]
    · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hx)
      have hR (R : Finset (Fin n)) : 0 < mass p R x := hpos.trans_le (mass_ge R x)
      have hrat : 0 < rat x := div_pos (mul_pos (hR S) (hR T)) (mul_pos (hR _) (hR _))
      have hl := Real.log_le_sub_one_of_pos hrat
      have hmul := mul_le_mul_of_nonneg_left hl (hp x)
      have hlRat : Real.log (rat x) = Real.log (mass p S x) + Real.log (mass p T x) -
          (Real.log (mass p (S ∪ T) x) + Real.log (mass p (S ∩ T) x)) := by
        unfold rat
        rw [Real.log_div (ne_of_gt (mul_pos (hR S) (hR T))) (ne_of_gt (mul_pos (hR _) (hR _))),
          Real.log_mul (ne_of_gt (hR S)) (ne_of_gt (hR T)),
          Real.log_mul (ne_of_gt (hR _)) (ne_of_gt (hR _))]
      rw [hlRat] at hmul
      dsimp [f]
      linarith only [hmul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => hpt x)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  unfold entropy
  change ∑ x, p x * rat x ≤ 1 at hbound
  change (∑ x, f x (S ∪ T)) + (∑ x, f x (S ∩ T)) ≤
    (∑ x, f x S) + (∑ x, f x T)
  linarith only [hsum, hbound, hm]

end HanEntropyCore


namespace HanEntropyCore

noncomputable section
open Finset

variable {n k : ℕ}

private theorem mass_nonneg (p : (Fin n → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S : Finset (Fin n)) (x : Fin n → Fin k) : 0 ≤ mass p S x := by
  classical
  unfold mass
  exact Finset.sum_nonneg fun y _ => hp y

private theorem mass_eq (p : (Fin n → Fin k) → ℝ) (S : Finset (Fin n))
    (x y : Fin n → Fin k) (h : ∀ i ∈ S, x i = y i) :
    mass p S x = mass p S y := by
  classical
  unfold mass
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hz i hi
    exact (hz i hi).trans (h i hi)
  · intro hz i hi
    exact (hz i hi).trans (h i hi).symm

private theorem pair_fiber_bound (p : (Fin n → Fin k) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (S T : Finset (Fin n)) (a b : Fin n → Fin k) :
    (∑ x : Fin n → Fin k, if (∀ i ∈ S, a i = x i) ∧ (∀ i ∈ T, b i = x i)
      then p x * ((p a * p b) / (mass p (S ∪ T) x * mass p (S ∩ T) x)) else 0)
      ≤ (if ∀ i ∈ S ∩ T, b i = a i then p a * (p b / mass p (S ∩ T) a) else 0) := by
  classical
  rw [← sum_filter]
  let F := (univ : Finset (Fin n → Fin k)).filter
    (fun x => (∀ i ∈ S, a i = x i) ∧ (∀ i ∈ T, b i = x i))
  change (∑ x ∈ F, p x * ((p a * p b) / (mass p (S ∪ T) x * mass p (S ∩ T) x))) ≤ _
  by_cases hF : F.Nonempty
  · obtain ⟨u, hu⟩ := hF
    have hu' : (∀ i ∈ S, a i = u i) ∧ (∀ i ∈ T, b i = u i) := (mem_filter.mp hu).2
    have hw : ∀ i ∈ S ∩ T, b i = a i := fun i hi =>
      (hu'.2 i (mem_inter.mp hi).2).trans (hu'.1 i (mem_inter.mp hi).1).symm
    rw [ite_eq_left hw]
    have hU : F = univ.filter (fun x : Fin n → Fin k => ∀ i ∈ S ∪ T, x i = u i) := by
      ext x
      simp only [F, mem_filter, mem_univ, true_and]
      constructor
      · intro hx i hi
        rcases mem_union.mp hi with hs | ht
        · exact (hx.1 i hs).symm.trans (hu'.1 i hs)
        · exact (hx.2 i ht).symm.trans (hu'.2 i ht)
      · intro hx
        exact ⟨fun i hi => (hu'.1 i hi).trans (hx i (mem_union_left T hi)).symm,
          fun i hi => (hu'.2 i hi).trans (hx i (mem_union_right S hi)).symm⟩
    have hmassU : ∀ x ∈ F, mass p (S ∪ T) x = mass p (S ∪ T) u := by
      intro x hx
      rw [hU] at hx
      exact mass_eq p _ x u (mem_filter.mp hx).2
    have hmassW : ∀ x ∈ F, mass p (S ∩ T) x = mass p (S ∩ T) a := by
      intro x hx
      exact mass_eq p _ x a fun i hi => ((mem_filter.mp hx).2.1 i (mem_inter.mp hi).1).symm
    calc
      _ = ∑ x ∈ F, p x * ((p a * p b) / (mass p (S ∪ T) u * mass p (S ∩ T) a)) := by
        apply sum_congr rfl
        intro x hx
        rw [hmassU x hx, hmassW x hx]
      _ = mass p (S ∪ T) u * ((p a * p b) / (mass p (S ∪ T) u * mass p (S ∩ T) a)) := by
        rw [← sum_mul, hU]
        rfl
      _ ≤ _ := by
        by_cases h0 : mass p (S ∪ T) u = 0
        · rw [h0, zero_mul]
          exact mul_nonneg (hp a) (div_nonneg (hp b) (mass_nonneg p hp _ _))
        by_cases hw0 : mass p (S ∩ T) a = 0
        · simp [hw0]
        · apply le_of_eq
          field_simp
  · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
    split_ifs
    · exact mul_nonneg (hp a) (div_nonneg (hp b) (mass_nonneg p hp _ _))
    · exact le_rfl

theorem submod_ratio_le (p : (Fin n → Fin k) → ℝ)
    (S T : Finset (Fin n)) (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) :
    ∑ x, p x * ((mass p S x * mass p T x) /
      (mass p (S ∪ T) x * mass p (S ∩ T) x)) ≤ 1 := by
  classical
  let U := S ∪ T
  let W := S ∩ T
  let F (x a b : Fin n → Fin k) :=
    if (∀ i ∈ S, a i = x i) ∧ (∀ i ∈ T, b i = x i)
      then p x * ((p a * p b) / (mass p U x * mass p W x)) else 0
  have hexpand (x : Fin n → Fin k) :
      p x * ((mass p S x * mass p T x) / (mass p U x * mass p W x)) =
        ∑ a, ∑ b, F x a b := by
    rw [show mass p S x = ∑ a ∈ univ.filter (fun a : Fin n → Fin k => ∀ i ∈ S, a i = x i), p a from rfl,
      show mass p T x = ∑ b ∈ univ.filter (fun b : Fin n → Fin k => ∀ i ∈ T, b i = x i), p b from rfl,
      sum_mul_sum]
    simp only [div_eq_mul_inv, sum_mul, mul_sum]
    simp only [sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases hsa : ∀ i ∈ S, a i = x i
    · rw [ite_eq_left hsa]
      apply sum_congr rfl
      intro b hb
      by_cases htb : ∀ i ∈ T, b i = x i
      · dsimp only [F]
        rw [ite_eq_left htb, ite_eq_left (And.intro hsa htb)]
        simp [div_eq_mul_inv]
      · simp [F, htb]
    · simp [F, hsa]
  calc
    _ = ∑ x, ∑ a, ∑ b, F x a b := sum_congr rfl fun x _ => hexpand x
    _ = ∑ a, ∑ b, ∑ x, F x a b := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ a, ∑ b, if ∀ i ∈ W, b i = a i then p a * (p b / mass p W a) else 0 := by
      apply sum_le_sum; intro a _
      apply sum_le_sum; intro b _
      exact pair_fiber_bound p hp S T a b
    _ ≤ ∑ a, p a := by
      apply sum_le_sum
      intro a ha
      rw [← sum_filter]
      simp only [div_eq_mul_inv, ← mul_sum, ← sum_mul]
      change p a * (mass p W a * (mass p W a)⁻¹) ≤ p a
      by_cases h0 : mass p W a = 0
      · simpa [h0] using hp a
      · simp [h0]
    _ = 1 := hm

end

end HanEntropyCore


open Finset
namespace HanProof

theorem differences {α : Type*} [DecidableEq α] (H : Finset α → ℝ)
    (h0 : H ∅ = 0)
    (sub : ∀ S T, H (S ∪ T) + H (S ∩ T) ≤ H S + H T)
    (s : Finset α) :
    ∑ i ∈ s, (H s - H (s.erase i)) ≤ H s := by
  induction s using Finset.induction_on with
  | empty => simp [h0]
  | @insert a s ha ih =>
    have each (i : α) (hi : i ∈ s) :
        H (insert a s) - H ((insert a s).erase i) ≤ H s - H (s.erase i) := by
      have hne : i ≠ a := fun e => ha (e ▸ hi)
      have he : (insert a s).erase i = insert a (s.erase i) := Finset.erase_insert_of_ne hne.symm
      have hu : s ∪ insert a (s.erase i) = insert a s := by
        ext z
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        tauto
      have hn : s ∩ insert a (s.erase i) = s.erase i := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hz, e | hz'⟩
          · exact (ha (e ▸ hz)).elim
          · exact hz'
        · intro hz
          exact ⟨hz.2,Or.inr hz⟩
      have h := sub s (insert a (s.erase i))
      rw [hu, hn] at h
      rw [he]
      linarith
    have hsum := Finset.sum_le_sum each
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    linarith

theorem han_submod {α : Type*} [Fintype α] [DecidableEq α] (H : Finset α → ℝ)
    (h0 : H ∅ = 0)
    (sub : ∀ S T, H (S ∪ T) + H (S ∩ T) ≤ H S + H T) :
    ((Fintype.card α : ℝ) - 1) * H Finset.univ ≤ ∑ i : α, H (Finset.univ.erase i) := by
  have h := differences H h0 sub Finset.univ
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

end HanProof

open Finset
namespace HanProof
open HanEntropyCore

theorem han_of_submod {n k : ℕ} (p : (Fin n → Fin k) → ℝ) (hm : ∑ x, p x = 1)
    (sub : ∀ S T, entropy p (S ∪ T) + entropy p (S ∩ T) ≤ entropy p S + entropy p T) :
    ((n : ℝ) - 1) * entropy p univ ≤ ∑ i : Fin n, entropy p (univ.erase i) := by
  classical
  have h0 : entropy p ∅ = 0 := by
    simp [entropy, mass, hm]
  simpa only [Fintype.card_fin] using han_submod (entropy p) h0 sub
end HanProof

theorem Conjectures.InfoInequalities.Han : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    ∀ (n k : ℕ) (p : (Fin n → Fin k) → ℝ), Dist n k p → ((n : ℝ) - 1) * H n k p Finset.univ ≤ ∑ i : Fin n, H n k p (Finset.univ.erase i)) := by
  classical
  dsimp only
  intro n k p hp
  change ((n : ℝ) - 1) * HanEntropyCore.entropy p Finset.univ ≤
    ∑ i : Fin n, HanEntropyCore.entropy p (Finset.univ.erase i)
  exact HanProof.han_of_submod p hp.2 fun S T =>
    HanEntropyCore.entropy_submod_of_ratio_bound p S T hp.1 hp.2
      (HanEntropyCore.submod_ratio_le p S T hp.1 hp.2)
