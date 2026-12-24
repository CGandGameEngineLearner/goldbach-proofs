import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.CSS2008
import Conjectures.CaccettaHaggkvist.HknFlagAlgebraTriangleThreshold.Port.GraphCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
MIT License

Copyright (c) 2026 Anders Houlberg
Copyright (c) 2026 Chucheng Xiang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Source: Houlberg–Xiang v1.0.1, commit 8e45dce68bef02c196f1c9ee8a7b311cd7a301df.
https://github.com/joangorting/ainders-caccetta-haggkvist-96a-palomar
Basis/certificate adaptations attributed to Chucheng Xiang, CC-BY-4.0:
https://github.com/xccElephant/caccetta-haggkvist-f6
commit 9e7d378a9abc53816c71663adf40506f0a810d36.
https://creativecommons.org/licenses/by/4.0/ . No endorsement.
Full provenance and port modification disclosure in the entry theorem.
-/

namespace HknPort.CH96a

open scoped BigOperators

section PullbackBasic

variable {X : Type*}

 
def pullback {n : ℕ} (E : X → X → Prop) [DecidableRel E] (φ : Fin n → X) : Fin n → Fin n → Bool :=
  fun u v => decide (E (φ u) (φ v))

theorem pullback_asymm {n : ℕ} (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u) (φ : Fin n → X) (u v : Fin n) :
    pullback E φ u v = true → pullback E φ v u = false := by
  simp only [pullback, decide_eq_true_eq, decide_eq_false_iff_not]
  exact hE (φ u) (φ v)

theorem pullback_c3free {n : ℕ} (E : X → X → Prop) [DecidableRel E]
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u) (φ : Fin n → X) (u v w : Fin n) :
    pullback E φ u v = true → pullback E φ v w = true → pullback E φ w u = false := by
  simp only [pullback, decide_eq_true_eq, decide_eq_false_iff_not]
  exact h3 (φ u) (φ v) (φ w)

 
def isF0 {k : ℕ} (E : X → X → Prop) (θ : Fin k → X) (y : X) : Prop :=
  ∀ r : Fin k, E (θ r) y

 
def isS2 {k : ℕ} (E : X → X → Prop) (θ : Fin k → X) (y : X) : Prop :=
  (∀ r : Fin k, ¬ E y (θ r)) ∧ ¬ (∀ r : Fin k, E (θ r) y)

instance instDecidableIsF0 {k : ℕ} (E : X → X → Prop) [DecidableRel E] (θ : Fin k → X) (y : X) :
    Decidable (isF0 E θ y) := by unfold isF0; infer_instance

instance instDecidableIsS2 {k : ℕ} (E : X → X → Prop) [DecidableRel E] (θ : Fin k → X) (y : X) :
    Decidable (isS2 E θ y) := by unfold isS2; infer_instance

end PullbackBasic

section FinitePullback

variable {X : Type*} [Fintype X]

 
theorem sum_pullback_comp_perm (E : X → X → Prop) [DecidableRel E]
    (F : (Fin 6 → Fin 6 → Bool) → ℤ) (π : Equiv.Perm (Fin 6)) :
    ∑ φ : Fin 6 → X, F (fun u v => pullback E φ (π u) (π v)) =
      ∑ φ : Fin 6 → X, F (pullback E φ) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl X)) _ _ fun φ => ?_
  rfl

 
theorem sum_symmetrized_nonneg (E : X → X → Prop) [DecidableRel E]
    (F : (Fin 6 → Fin 6 → Bool) → ℤ)
    (hF : 0 ≤ ∑ φ : Fin 6 → X, F (pullback E φ)) :
    0 ≤ ∑ φ : Fin 6 → X, ∑ π : Equiv.Perm (Fin 6), F (fun u v => pullback E φ (π u) (π v)) := by
  rw [Finset.sum_comm]
  refine Finset.sum_nonneg fun π _ => ?_
  rw [sum_pullback_comp_perm E F π]
  exact hF



 
theorem sum_outReg_eq_zero
    (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (w : (Fin 5 → X) → ℤ) :
    ∑ φ : Fin 6 → X, w (fun i : Fin 5 => φ i.castSucc) *
      ((if E (φ 0) (φ 5) then (m : ℤ) else 0) - (d : ℤ)) = 0 := by
  let e : (Fin 6 → X) ≃ (Fin 5 → X) × X :=
    { toFun := fun φ => (fun i => φ i.castSucc, φ 5)
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun φ => by
        funext i
        cases i using Fin.lastCases with
        | last => simp [Fin.snoc]
        | cast j => simp [Fin.snoc]
      right_inv := fun ⟨f, y⟩ => by
        apply Prod.ext
        · funext i; simp [Fin.snoc]
        · simp [Fin.snoc] }
  rw [Fintype.sum_equiv e _ (fun p : (Fin 5 → X) × X =>
      w p.1 * ((if E (p.1 0) p.2 then (m : ℤ) else 0) - (d : ℤ)))
      (fun φ => by rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun f _ => ?_
  dsimp only
  rw [← Finset.mul_sum]
  have hinner : ∑ y : X, ((if E (f 0) y then (m : ℤ) else 0) - (d : ℤ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ, hm,
      hreg (f 0)]
    ring
  rw [hinner, mul_zero]




 
theorem sum_wsos_nonneg {k s t M r : ℕ}
    (eIdx : Fin 6 ≃ (Fin k ⊕ Fin s) ⊕ (Fin s ⊕ Fin t))
    (W : (Fin k → X) → ℤ) (hW : ∀ θ, 0 ≤ W θ)
    (f : (Fin k → X) → (Fin s → X) → Fin M)
    (V : Fin M → Fin r → ℤ) :
    0 ≤ ∑ φ : Fin 6 → X,
      let θ : Fin k → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inl i)))
      let u1 : Fin s → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inr i)))
      let u2 : Fin s → X := fun i => φ (eIdx.symm (Sum.inr (Sum.inl i)))
      W θ * ∑ c : Fin r, V (f θ u1) c * V (f θ u2) c := by
  let e : (Fin 6 → X) ≃ ((Fin k → X) × (Fin s → X)) × ((Fin s → X) × (Fin t → X)) :=
    (Equiv.arrowCongr eIdx (Equiv.refl X)).trans
      ((Equiv.sumArrowEquivProdArrow _ _ X).trans
        (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ X) (Equiv.sumArrowEquivProdArrow _ _ X)))
  have hrew :
      (∑ φ : Fin 6 → X,
        let θ : Fin k → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inl i)))
        let u1 : Fin s → X := fun i => φ (eIdx.symm (Sum.inl (Sum.inr i)))
        let u2 : Fin s → X := fun i => φ (eIdx.symm (Sum.inr (Sum.inl i)))
        W θ * ∑ c : Fin r, V (f θ u1) c * V (f θ u2) c) =
      ∑ p : ((Fin k → X) × (Fin s → X)) × ((Fin s → X) × (Fin t → X)),
        W p.1.1 * ∑ c : Fin r, V (f p.1.1 p.1.2) c * V (f p.1.1 p.2.1) c :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hrew, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hreord :
      (∑ b : Fin k → X, ∑ a : Fin s → X, ∑ c : Fin s → X, ∑ _d : Fin t → X,
        W b * ∑ l : Fin r, V (f b a) l * V (f b c) l) =
      ∑ b : Fin k → X, W b * ∑ _d : Fin t → X, ∑ l : Fin r,
        (∑ a : Fin s → X, V (f b a) l) * (∑ c : Fin s → X, V (f b c) l) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp_rw [← Finset.mul_sum]
    congr 1
    calc ∑ a : Fin s → X, ∑ c : Fin s → X, ∑ _d : Fin t → X, ∑ l : Fin r, V (f b a) l * V (f b c) l
        = ∑ a : Fin s → X, ∑ _d : Fin t → X, ∑ c : Fin s → X, ∑ l : Fin r, V (f b a) l * V (f b c) l := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ _d : Fin t → X, ∑ a : Fin s → X, ∑ c : Fin s → X, ∑ l : Fin r, V (f b a) l * V (f b c) l :=
          Finset.sum_comm
      _ = ∑ _d : Fin t → X, ∑ l : Fin r, (∑ a : Fin s → X, V (f b a) l) * (∑ c : Fin s → X, V (f b c) l) := by
          refine Finset.sum_congr rfl fun _d _ => ?_
          have hsq : ∀ l : Fin r,
              (∑ a : Fin s → X, V (f b a) l) * (∑ c : Fin s → X, V (f b c) l) =
              ∑ a : Fin s → X, ∑ c : Fin s → X, V (f b a) l * V (f b c) l := fun l => by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
          have hswap : (∑ a : Fin s → X, ∑ c : Fin s → X, ∑ l : Fin r, V (f b a) l * V (f b c) l) =
              ∑ l : Fin r, ∑ a : Fin s → X, ∑ c : Fin s → X, V (f b a) l * V (f b c) l := by
            calc ∑ a : Fin s → X, ∑ c : Fin s → X, ∑ l : Fin r, V (f b a) l * V (f b c) l
                = ∑ a : Fin s → X, ∑ l : Fin r, ∑ c : Fin s → X, V (f b a) l * V (f b c) l :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ l : Fin r, ∑ a : Fin s → X, ∑ c : Fin s → X, V (f b a) l * V (f b c) l :=
                  Finset.sum_comm
          simp_rw [hsq]
          exact hswap
  rw [hreord]
  refine Finset.sum_nonneg fun b _ => mul_nonneg (hW b) ?_
  refine Finset.sum_nonneg fun _d _ => Finset.sum_nonneg fun l _ => mul_self_nonneg _


 
theorem sink_sum_nonneg {k : ℕ} (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card)
    (θ : Fin (k + 1) → X)
    (hsink : ∀ r : Fin (k + 1), r ≠ 0 → E (θ r) (θ 0)) :
    0 ≤ ∑ y : X,
      ((if isS2 E θ y then (m : ℤ) else 0) - (if ¬ isF0 E θ y then (d : ℤ) else 0)) := by
  classical
  let F0 : Finset X := Finset.univ.filter (fun y => isF0 E θ y)
  let S2 : Finset X := Finset.univ.filter (fun y => isS2 E θ y)
  have hsum :
      (∑ y : X, ((if isS2 E θ y then (m : ℤ) else 0) - (if ¬ isF0 E θ y then (d : ℤ) else 0))) =
      (m : ℤ) * (S2.card : ℤ) + (d : ℤ) * (F0.card : ℤ) - (m : ℤ) * (d : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hcomp : (Finset.univ.filter (fun y : X => ¬ isF0 E θ y)).card + F0.card = m := by
      have hdisj : Disjoint (Finset.univ.filter (fun y : X => ¬ isF0 E θ y)) F0 := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hun : (Finset.univ.filter (fun y : X => ¬ isF0 E θ y)) ∪ F0 = Finset.univ := by
        ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, F0]; tauto
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, hm]
    have hcompZ : ((Finset.univ.filter (fun y : X => ¬ isF0 E θ y)).card : ℤ) =
        (m : ℤ) - (F0.card : ℤ) := by omega
    change (S2.card : ℤ) * (m : ℤ) - ((Finset.univ.filter (fun y : X => ¬ isF0 E θ y)).card : ℤ) * (d : ℤ) = _
    rw [hcompZ]
    ring
  rw [hsum]
  by_cases hF0 : F0.Nonempty
  · obtain ⟨x, hxF0, hxext⟩ := hext F0 hF0
    have hx_all : ∀ r : Fin (k + 1), E (θ r) x := (Finset.mem_filter.mp hxF0).2
    have hsub : Finset.univ.filter (fun y => E x y) ⊆ F0 ∪ S2 := by
      intro y hy
      have hExy : E x y := (Finset.mem_filter.mp hy).2
      have hno_in : ∀ r : Fin (k + 1), ¬ E y (θ r) := fun r h => h3 (θ r) x y (hx_all r) hExy h
      by_cases hyF0 : isF0 E θ y
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyF0⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in, hyF0⟩)
    have hsub2 : Finset.univ.filter (fun y => E x y) ⊆ (F0.filter (fun y => E x y)) ∪ S2 := by
      intro y hy
      have hExy : E x y := (Finset.mem_filter.mp hy).2
      rcases Finset.mem_union.mp (hsub hy) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hExy⟩)
      · exact Finset.mem_union_right _ h2
    have hcard : d ≤ (F0.filter (fun y => E x y)).card + S2.card := by
      rw [← hreg x]
      exact (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
    have hnat : m * d ≤ d * F0.card + m * S2.card := by
      calc m * d ≤ m * ((F0.filter (fun y => E x y)).card + S2.card) := Nat.mul_le_mul_left m hcard
        _ = m * (F0.filter (fun y => E x y)).card + m * S2.card := Nat.mul_add _ _ _
        _ ≤ d * F0.card + m * S2.card := Nat.add_le_add_right hxext _
    have hZ : ((m * d : ℕ) : ℤ) ≤ ((d * F0.card + m * S2.card : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hZ
    linarith
  · have hF0_empty : ∀ y : X, ¬ isF0 E θ y := fun y hy =>
      hF0 ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    have hsub : Finset.univ.filter (fun y => E (θ 0) y) ⊆ S2 := by
      intro y hy
      have hE0y : E (θ 0) y := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hF0_empty y⟩
      intro r hEyr
      by_cases hr0 : r = 0
      · rw [hr0] at hEyr; exact hE (θ 0) y hE0y hEyr
      · exact h3 (θ r) (θ 0) y (hsink r hr0) hE0y hEyr
    have hd_le : d ≤ S2.card := by
      rw [← hreg (θ 0)]
      exact Finset.card_le_card hsub
    have hnat : m * d ≤ m * S2.card := Nat.mul_le_mul_left m hd_le
    have hZ : ((m * d : ℕ) : ℤ) ≤ ((m * S2.card : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hZ
    have hF0_nn : (0 : ℤ) ≤ (d : ℤ) * (F0.card : ℤ) := by positivity
    linarith



 
theorem cond3_sum_nonneg (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (hext : ∀ Y : Finset X, Y.Nonempty → ∃ x ∈ Y, m * (Y.filter (fun y => E x y)).card ≤ d * Y.card)
    (T R hP : X → Prop) [DecidablePred T] [DecidablePred R] [DecidablePred hP]
    (hhT : ∀ x, hP x → T x)
    (hTR : ∀ x y, T x → E x y → T y ∨ R y) :
    0 ≤ (∑ x : X, if hP x then (1 : ℤ) else 0) *
      ∑ y : X, ((if R y then (m : ℤ) else 0) - (if ¬ T y then (d : ℤ) else 0)) := by
  classical
  let TS : Finset X := Finset.univ.filter T
  let RS : Finset X := Finset.univ.filter R
  by_cases hTne : TS.Nonempty
  · have hleft : 0 ≤ ∑ x : X, if hP x then (1 : ℤ) else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> omega
    refine mul_nonneg hleft ?_
    obtain ⟨x, hxT, hxext⟩ := hext TS hTne
    have hTx : T x := (Finset.mem_filter.mp hxT).2
    have hsub : Finset.univ.filter (fun y => E x y) ⊆ (TS.filter (fun y => E x y)) ∪ RS := by
      intro y hy
      have hExy : E x y := (Finset.mem_filter.mp hy).2
      rcases hTR x y hTx hExy with hTy | hRy
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTy⟩, hExy⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRy⟩)
    have hcard : d ≤ (TS.filter (fun y => E x y)).card + RS.card := by
      rw [← hreg x]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hnat : m * d ≤ d * TS.card + m * RS.card := by
      calc m * d ≤ m * ((TS.filter (fun y => E x y)).card + RS.card) := Nat.mul_le_mul_left m hcard
        _ = m * (TS.filter (fun y => E x y)).card + m * RS.card := Nat.mul_add _ _ _
        _ ≤ d * TS.card + m * RS.card := Nat.add_le_add_right hxext _
    have hsum :
        (∑ y : X, ((if R y then (m : ℤ) else 0) - (if ¬ T y then (d : ℤ) else 0))) =
        (m : ℤ) * (RS.card : ℤ) + (d : ℤ) * (TS.card : ℤ) - (m : ℤ) * (d : ℤ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcomp : (Finset.univ.filter (fun y : X => ¬ T y)).card + TS.card = m := by
        have hdisj : Disjoint (Finset.univ.filter (fun y : X => ¬ T y)) TS := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hun : (Finset.univ.filter (fun y : X => ¬ T y)) ∪ TS = Finset.univ := by
          ext y; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, TS]; tauto
        rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, hm]
      have hcompZ : ((Finset.univ.filter (fun y : X => ¬ T y)).card : ℤ) =
          (m : ℤ) - (TS.card : ℤ) := by omega
      change (RS.card : ℤ) * (m : ℤ) - ((Finset.univ.filter (fun y : X => ¬ T y)).card : ℤ) * (d : ℤ) = _
      rw [hcompZ]
      ring
    rw [hsum]
    have hZ : ((m * d : ℕ) : ℤ) ≤ ((d * TS.card + m * RS.card : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast at hZ
    linarith
  · have hzero : (∑ x : X, if hP x then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hnh : ¬ hP x := fun hx => hTne ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhT x hx⟩⟩
      simp [hnh]
    rw [hzero, zero_mul]



 
theorem css_cone_sum_nonneg [DecidableEq X] {k : ℕ} (m d : ℕ) (hm : Fintype.card X = m)
    (E : X → X → Prop) [DecidableRel E]
    (hE : ∀ u v, E u v → ¬ E v u)
    (h3 : ∀ u v w, E u v → E v w → ¬ E w u)
    (hreg : ∀ x : X, (Finset.univ.filter (fun y => E x y)).card = d)
    (θ : Fin (k + 1) → X)
    (hsink : ∀ r : Fin (k + 1), r ≠ 0 → E (θ r) (θ 0))
    (p w μ : ℕ) (hamgm : μ * μ ≤ 4 * p * w) :
    0 ≤ ∑ a : X, ∑ b : X,
      ((p : ℤ) * (m : ℤ) +
       (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
       (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))) := by
  classical
  let F0 : Finset X := Finset.univ.filter (fun y => isF0 E θ y)
  let S2 : Finset X := Finset.univ.filter (fun y => isS2 E θ y)
  let Chi : Finset (X × X) := (F0 ×ˢ F0).filter (fun q => ¬ E q.1 q.2 ∧ ¬ E q.2 q.1)
  have hsum :
      (∑ a : X, ∑ b : X,
        ((p : ℤ) * (m : ℤ) +
         (if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) +
         (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ)))) =
      (m : ℤ) * ((p : ℤ) * (m : ℤ) * (m : ℤ) + (w : ℤ) * (Chi.card : ℤ) +
        (μ : ℤ) * (m : ℤ) * (S2.card : ℤ) - (μ : ℤ) * (m : ℤ) * (d : ℤ)) := by
    have h1 : (∑ _a : X, ∑ _b : X, (p : ℤ) * (m : ℤ)) = (p : ℤ) * (m : ℤ) * (m : ℤ) * (m : ℤ) := by
      simp only [Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]; ring
    have h2 : (∑ a : X, ∑ b : X,
        if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0) =
        (Chi.card : ℤ) * ((w : ℤ) * (m : ℤ)) := by
      rw [← Fintype.sum_prod_type' (fun a b =>
        if isF0 E θ a ∧ isF0 E θ b ∧ ¬ E a b ∧ ¬ E b a then (w : ℤ) * (m : ℤ) else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun x : X × X =>
          isF0 E θ x.1 ∧ isF0 E θ x.2 ∧ ¬ E x.1 x.2 ∧ ¬ E x.2 x.1)) = Chi := by
        ext ⟨a, b⟩
        simp only [Chi, F0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        tauto
      rw [hfilt]
    have h3s : (∑ a : X, ∑ _b : X, (μ : ℤ) * ((if isS2 E θ a then (m : ℤ) else 0) - (d : ℤ))) =
        (m : ℤ) * (μ : ℤ) * ((S2.card : ℤ) * (m : ℤ) - (m : ℤ) * (d : ℤ)) := by
      simp only [Finset.sum_const, Finset.card_univ, hm, nsmul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
        Finset.card_univ, hm, nsmul_eq_mul, nsmul_eq_mul]
      change (m : ℤ) * ((μ : ℤ) * ((S2.card : ℤ) * (m : ℤ) - (m : ℤ) * (d : ℤ))) = _
      ring
    simp only [Finset.sum_add_distrib, h1, h2, h3s]
    ring
  rw [hsum]
  refine mul_nonneg (Nat.cast_nonneg m) ?_
  by_cases hdle : d ≤ S2.card
  · have hS2 : (d : ℤ) ≤ (S2.card : ℤ) := by exact_mod_cast hdle
    have h1 : (0 : ℤ) ≤ (p : ℤ) * (m : ℤ) * (m : ℤ) := by positivity
    have h2 : (0 : ℤ) ≤ (w : ℤ) * (Chi.card : ℤ) := by positivity
    have h3' : (0 : ℤ) ≤ (μ : ℤ) * (m : ℤ) * ((S2.card : ℤ) - (d : ℤ)) := by
      have : (0 : ℤ) ≤ (S2.card : ℤ) - (d : ℤ) := by linarith
      positivity
    linarith
  · push Not at hdle
    let s : ℕ := d - S2.card
    have hs_pos : 0 < s := by omega
    have hF0_ne : F0.Nonempty := by
      by_contra hempty
      have hF0_none : ∀ y : X, ¬ isF0 E θ y := fun y hy =>
        hempty ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
      have hsub : Finset.univ.filter (fun y => E (θ 0) y) ⊆ S2 := by
        intro y hy
        have hE0y : E (θ 0) y := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hF0_none y⟩
        intro r hEyr
        by_cases hr0 : r = 0
        · rw [hr0] at hEyr; exact hE (θ 0) y hE0y hEyr
        · exact h3 (θ r) (θ 0) y (hsink r hr0) hE0y hEyr
      have : d ≤ S2.card := by rw [← hreg (θ 0)]; exact Finset.card_le_card hsub
      omega
    have hdeg_F0 : ∀ u ∈ F0, s ≤ (F0.filter (fun y => E u y)).card := by
      intro u huF0
      have hu_all : ∀ r : Fin (k + 1), E (θ r) u := (Finset.mem_filter.mp huF0).2
      have hsub : Finset.univ.filter (fun y => E u y) ⊆ (F0.filter (fun y => E u y)) ∪ S2 := by
        intro y hy
        have hEuy : E u y := (Finset.mem_filter.mp hy).2
        have hno_in : ∀ r : Fin (k + 1), ¬ E y (θ r) := fun r h => h3 (θ r) u y (hu_all r) hEuy h
        by_cases hyF0 : isF0 E θ y
        · exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyF0⟩, hEuy⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hno_in, hyF0⟩)
      have hcard : d ≤ (F0.filter (fun y => E u y)).card + S2.card := by
        rw [← hreg u]
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    have hcss : s * s ≤ Chi.card :=
      minOutDeg_sq_le_with_replacement E hE h3 F0 hF0_ne s hdeg_F0
    have hcssZ : (s : ℤ) * (s : ℤ) ≤ (Chi.card : ℤ) := by exact_mod_cast hcss
    have hamgmZ : (μ : ℤ) * (μ : ℤ) ≤ 4 * (p : ℤ) * (w : ℤ) := by exact_mod_cast hamgm
    have hsZ : (s : ℤ) = (d : ℤ) - (S2.card : ℤ) := by omega
    have hw_nn : (0 : ℤ) ≤ (w : ℤ) := Nat.cast_nonneg w
    have hquad : (μ : ℤ) * (m : ℤ) * (s : ℤ) ≤ (p : ℤ) * (m : ℤ) * (m : ℤ) + (w : ℤ) * (s : ℤ) * (s : ℤ) := by
      by_cases hw0 : w = 0
      · subst hw0
        have hmu0 : μ = 0 := by
          have : μ * μ = 0 := by omega
          exact Nat.mul_eq_zero.mp this |>.elim id id
        subst hmu0
        simp; positivity
      · have hw_pos : (0 : ℤ) < 4 * (w : ℤ) := by omega
        have h4 : 0 ≤ 4 * (w : ℤ) * ((p : ℤ) * (m : ℤ) * (m : ℤ) + (w : ℤ) * (s : ℤ) * (s : ℤ) - (μ : ℤ) * (m : ℤ) * (s : ℤ)) := by
          have hid : 4 * (w : ℤ) * ((p : ℤ) * (m : ℤ) * (m : ℤ) + (w : ℤ) * (s : ℤ) * (s : ℤ) - (μ : ℤ) * (m : ℤ) * (s : ℤ)) =
              (2 * (w : ℤ) * (s : ℤ) - (μ : ℤ) * (m : ℤ)) ^ 2 + (4 * (p : ℤ) * (w : ℤ) - (μ : ℤ) * (μ : ℤ)) * (m : ℤ) ^ 2 := by
            ring
          rw [hid]
          nlinarith [sq_nonneg (2 * (w : ℤ) * (s : ℤ) - (μ : ℤ) * (m : ℤ)), sq_nonneg (m : ℤ)]
        nlinarith
    have hwChi : (w : ℤ) * (s : ℤ) * (s : ℤ) ≤ (w : ℤ) * (Chi.card : ℤ) := by
      have : (w : ℤ) * ((s : ℤ) * (s : ℤ)) ≤ (w : ℤ) * (Chi.card : ℤ) :=
        mul_le_mul_of_nonneg_left hcssZ hw_nn
      linarith
    rw [hsZ] at hquad hwChi
    linarith

end FinitePullback
end HknPort.CH96a
