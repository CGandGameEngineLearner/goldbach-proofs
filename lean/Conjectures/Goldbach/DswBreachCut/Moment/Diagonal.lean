import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.DswBreachCut.Moment.Ramanujan
import Conjectures.Goldbach.DswBreachCut.Moment.Weak

-- SPDX-License-Identifier: Apache-2.0
-- Source by jj0826, revision fd8f59286b. Adapted below with renamed namespaces
-- and consolidated modules for the polynomial fourth moment.
-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.DiagonalCore
namespace BreachPort
section
-- Conjectures.Goldbach.DswFourthDiagonal
open scoped BigOperators Polynomial
open Polynomial

namespace DswFourthDiagonal


theorem one_order (b c : Fin 4 → ℕ) (a H D : ℕ) (hh : H ≤ a)
    (hb : ∑ i, b i = D) (hc : ∑ i, c i = D) (h : ∀ i, b i + c i ≤ a) :
    D ≤ (∑ i, min (b i) H) + 2*(a-H) ∨ D ≤ (∑ i, min (c i) H) + 2*(a-H) := by
  have hl (i : Fin 4) : b i - H + (c i - H) ≤ a-H := by
    have := h i
    omega
  have hs : ∑ i : Fin 4, (b i - H + (c i - H)) ≤ 4*(a-H) := by
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hl i))
  have hsplit (e : Fin 4 → ℕ) :
      (∑ i, min (e i) H) + (∑ i, (e i - H)) = ∑ i, e i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [Finset.sum_add_distrib] at hs
  have := hsplit b
  have := hsplit c
  omega



theorem quotient_mem {K : Type*} [Field K] {t U : K[X]} {H : ℕ}
    (ht : t ∈ degreeLT K H) (hu : U.Monic) :
    t /ₘ U ∈ degreeLT K (H - U.natDegree) := by
  rw [mem_degreeLT] at ht ⊢
  by_cases hq : t /ₘ U = 0
  · simp [hq]
  have htn : t ≠ 0 := by rintro rfl; simp at hq
  have hub : U.natDegree ≤ t.natDegree := by
    by_contra! hx
    apply hq
    exact (divByMonic_eq_zero_iff hu).2 (degree_lt_degree hx)
  rw [degree_eq_natDegree htn] at ht
  have hlt : t.natDegree < H := WithBot.coe_lt_coe.mp ht
  rw [degree_eq_natDegree hq, natDegree_divByMonic _ hu]
  have hs : t.natDegree - U.natDegree < H - U.natDegree := by omega
  exact_mod_cast hs



theorem triangular_injective {K : Type*} [Field K] {k : ℕ}
    (U W : Fin k → K[X]) (hu : ∀ i, (U i).Monic)
    (hc : ∀ i, IsCoprime (U i) (W i)) (he : ∀ i j, j < i → U i ∣ W j)
    {t v : Fin k → K[X]}
    (hZ : (∑ i, W i * t i) = ∑ i, W i * v i)
    (hquot : ∀ i, t i /ₘ U i = v i /ₘ U i) : t=v := by
  classical
  by_contra hn
  let S := Finset.univ.filter (fun i : Fin k => t i ≠ v i)
  have hS : S.Nonempty := by
    by_contra! hem
    apply hn
    funext i
    by_contra hi
    have hiS : i ∈ S := by simpa [S] using hi
    simp [hem] at hiS
  let i := S.max' hS
  have hiS : i ∈ S := Finset.max'_mem _ _
  have hsum : (∑ j, W j * (t j - v j)) = 0 := by
    simpa [mul_sub, Finset.sum_sub_distrib] using sub_eq_zero.mpr hZ
  have hdiv : U i ∣ (∑ j ∈ Finset.univ.erase i, W j * (t j - v j)) := by
    apply Finset.dvd_sum
    intro j hj
    have hjn : j ≠ i := (Finset.mem_erase.mp hj).1
    rcases lt_or_gt_of_ne hjn with hjlt|hjgt
    · exact dvd_mul_of_dvd_left (he i j hjlt) _
    · have htv : t j = v j := by
        by_contra neq
        have hm : j ∈ S := by simpa [S] using neq
        exact (not_lt_of_ge (Finset.le_max' S j hm)) hjgt
      simp [htv]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hs : U i ∣ W i * (t i - v i) := by
    have hh := dvd_sub (a := U i) (dvd_zero _) hdiv
    convert hh using 1; linear_combination hsum
  have htmod := (modByMonic_eq_zero_iff_dvd (hu i)).mpr
    ((hc i).dvd_of_dvd_mul_left hs)
  have hr : Polynomial.modByMonic (t i) (U i) = Polynomial.modByMonic (v i) (U i) := by
    apply sub_eq_zero.mp
    have hh := map_sub (modByMonicHom (U i)) (t i) (v i)
    change Polynomial.modByMonic ((t i - v i)) (U i) = Polynomial.modByMonic (t i) (U i) - Polynomial.modByMonic (v i) (U i) at hh
    exact hh.symm.trans htmod
  have eqi : t i = v i := by
    rw [← modByMonic_add_div (t i) (U i), ← modByMonic_add_div (v i) (U i), hr, hquot i]
  exact (Finset.mem_filter.mp hiS).2 eqi

end DswFourthDiagonal

namespace DswFourthDiagonal

theorem card_numerator_fiber {K : Type*} [Field K] [Fintype K] {k H : ℕ}
    (U W : Fin k → K[X]) (hu : ∀ i, (U i).Monic)
    (hc : ∀ i, IsCoprime (U i) (W i)) (he : ∀ i j, j < i → U i ∣ W j)
    (S : Finset (Fin k → K[X])) (z : K[X])
    (hZ : ∀ t ∈ S, (∑ i, W i * t i) = z)
    (hb : ∀ t ∈ S, ∀ i, t i ∈ degreeLT K H) :
    S.card ≤ (Fintype.card K)^(∑ i : Fin k, (H - (U i).natDegree)) := by
  classical
  let code (t : ↥S) (i : Fin k) : (Fin (H-(U i).natDegree) → K) :=
    degreeLTEquiv K _ ⟨t.val i /ₘ U i, quotient_mem (hb _ t.property i) (hu i)⟩
  have hi : Function.Injective code := by
    intro t v htv
    apply Subtype.ext
    apply triangular_injective U W hu hc he ((hZ _ t.property).trans (hZ _ v.property).symm)
    intro i
    exact congrArg Subtype.val ((degreeLTEquiv K _).injective (congrFun htv i))
  simpa [Fintype.card_pi, Fintype.card_fun, Finset.prod_pow_eq_pow_sum] using
    (Fintype.card_le_of_injective _ hi)



theorem endpoint_order {P : Type*} [Fintype P] (w : P → ℕ)
    (first last : P → Fin 4) (a H : ℕ) (hH : H ≤ a)
    (hneq : ∀ p, first p ≠ last p)
    (hrow : ∀ i, ∑ p, (if first p = i ∨ last p = i then w p else 0) ≤ a) :
    let b := fun i => ∑ p, if first p = i then w p else 0
    let c := fun i => ∑ p, if last p = i then w p else 0
    (∑ p, w p) ≤ (∑ i, min (b i) H) + 2*(a-H) ∨
    (∑ p, w p) ≤ (∑ i, min (c i) H) + 2*(a-H) := by
  classical
  dsimp only
  apply one_order _ _ _ _ _ hH
  · rw [Finset.sum_comm]; simp
  · rw [Finset.sum_comm]; simp
  · intro i
    rw [← Finset.sum_add_distrib]
    apply le_trans (Finset.sum_le_sum (s := Finset.univ) (f := fun p => (if first p=i then w p else 0) + (if last p=i then w p else 0)) (g := fun p => if first p=i ∨ last p=i then w p else 0) ?_) (hrow i)
    intro p _
    have := hneq p
    split_ifs <;> grind

end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthDiagonalBridge

open Polynomial Finset
open scoped BigOperators Polynomial

namespace DswFourthDiagonal

theorem exclude_single_pole {K : Type*} [Field K] {k : ℕ} (p : K[X]) (i : Fin k)
    (W t : Fin k → K[X]) (hw : IsCoprime p (W i))
    (hothers : ∀ j, j ≠ i → p ∣ W j) (hprimitive : ¬ p ∣ t i)
    (hz : (∑ j, W j * t j) = 0) : False := by
  classical
  have hd : p ∣ ∑ j ∈ univ.erase i, W j*t j :=
    Finset.dvd_sum (fun j hj => dvd_mul_of_dvd_left (hothers j (Finset.mem_erase.mp hj).1) _)
  have hsum := hz
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hsum
  have hp : p ∣ W i*t i := by
    have hh := dvd_sub (a := p) (dvd_zero _) hd
    convert hh using 1; linear_combination hsum
  exact hprimitive (hw.dvd_of_dvd_mul_left hp)



theorem real_fiber_count {K : Type} [Field K] [Fintype K] [DecidableEq K] {a H d : ℕ}
    (U W : Fin 4 → K[X]) (hu : ∀ i, (U i).Monic) (hha : H ≤ a)
    (hc : ∀ i, IsCoprime (U i) (W i)) (he : ∀ i j, j < i → U i ∣ W j)
    (gain : d ≤ (∑ i, min ((U i).natDegree) H) + 2*(a-H))
    (S : Finset (Fin 4 → K[X])) (hz : ∀ t ∈ S, (∑ i, W i * t i) = 0)
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H) :
    (Fintype.card K)^d * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  have h := card_numerator_fiber U W hu hc he S 0 hz (fun t ht i =>
    mem_degreeLT.mpr (Mi.memV.mp (hb t ht i)))
  have hsum : (∑ i : Fin 4, (H-(U i).natDegree)) + (∑ i : Fin 4, min (U i).natDegree H) = 4*H := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i : Fin 4, ((H-(U i).natDegree) + min (U i).natDegree H)) = ∑ _i : Fin 4, H :=
        Finset.sum_congr rfl (fun i _ => by omega)
      _ = _ := by simp
  calc (Fintype.card K)^d * S.card ≤
      (Fintype.card K)^d * (Fintype.card K)^(∑ i : Fin 4, (H-(U i).natDegree)) :=
        Nat.mul_le_mul_left _ h
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right Fintype.card_pos
      omega
end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthDiagonalSum

open Polynomial Finset
open scoped BigOperators Polynomial

namespace DswFourthDiagonal


theorem perm_fiber_count {K : Type} [Field K] [Fintype K] [DecidableEq K] {a H d : ℕ}
    (π : Equiv.Perm (Fin 4)) (U W : Fin 4 → K[X]) (hu : ∀ i, (U i).Monic)
    (hha : H ≤ a) (hc : ∀ i, IsCoprime (U i) (W (π i)))
    (he : ∀ i j, j < i → U i ∣ W (π j))
    (gain : d ≤ (∑ i, min ((U i).natDegree) H) + 2*(a-H))
    (S : Finset (Fin 4 → K[X])) (hz : ∀ t ∈ S, (∑ i, W i * t i) = 0)
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H) :
    (Fintype.card K)^d * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  let e : (Fin 4 → K[X]) ↪ (Fin 4 → K[X]) :=
    ⟨fun t i => t (π i), by
      intro t v h
      funext i
      simpa using congrFun h (π.symm i)⟩
  have hzero (t) (ht : t ∈ S.map e) : (∑ i, W (π i) * t i) = 0 := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
    exact (Equiv.sum_comp π (fun i => W i * v i)).trans (hz v hv)
  have hbound (t) (ht : t ∈ S.map e) (i) : t i ∈ Mi.V K H := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp ht
    exact hb v hv (π i)
  simpa using real_fiber_count U (W ∘ π) hu hha hc he gain (S.map e) hzero hbound



theorem sum_lcm_fibers {K : Type} [Field K] [Fintype K] [DecidableEq K]
    {I : Type*} {a H κrows : ℕ} (A : K[X] → Finset I)
    (S : K[X] → I → Finset (Fin 4 → K[X]))
    (had : ∀ d ≤ 2*a, ∀ D ∈ Mi.M K d, (A D).card ≤ 16^κrows)
    (hf : ∀ d ≤ 2*a, ∀ D ∈ Mi.M K d, ∀ i ∈ A D,
      (Fintype.card K)^d * (S D i).card ≤ (Fintype.card K)^(2*(a+H))) :
    (∑ d ∈ Finset.range (2*a+1), ∑ D ∈ Mi.M K d, ∑ i ∈ A D, (S D i).card)
      ≤ (2*a+1) * 16^κrows * (Fintype.card K)^(2*(a+H)) := by
  classical
  let q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  have hd (d : ℕ) (hd' : d ≤ 2*a) (D) (hm : D ∈ Mi.M K d) (i) (hi : i ∈ A D) :
      (S D i).card ≤ q^(2*(a+H)-d) := by
    apply Nat.le_of_mul_le_mul_left (c := q^d)
    · calc
        q^d * (S D i).card ≤ q^(2*(a+H)) := hf d hd' D hm i hi
        _ = q^d * q^(2*(a+H)-d) := by
          rw [← pow_add]; congr 1; omega
    · positivity
  have hrow (d : ℕ) (hd' : d ≤ 2*a) :
      (∑ D ∈ Mi.M K d, ∑ i ∈ A D, (S D i).card) ≤ 16^κrows * q^(2*(a+H)) := by
    calc
      _ ≤ ∑ _D ∈ Mi.M K d, 16^κrows * q^(2*(a+H)-d) := by
        apply Finset.sum_le_sum
        intro D hD
        calc
          _ ≤ ∑ _i ∈ A D, q^(2*(a+H)-d) := Finset.sum_le_sum (fun i hi => hd d hd' D hD i hi)
          _ ≤ _ := by simp only [Finset.sum_const, nsmul_eq_mul]; gcongr; exact had d hd' D hD
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Mi.cardM]
        change q^d * (16^κrows * q^(2*(a+H)-d)) = _
        rw [mul_left_comm, ← pow_add]
        congr 2
        omega
  calc
    _ ≤ ∑ _d ∈ Finset.range (2*a+1), 16^κrows * q^(2*(a+H)) :=
      Finset.sum_le_sum (fun d hd => hrow d (by have := Finset.mem_range.mp hd; omega))
    _ = _ := by simp [mul_assoc, q]

end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthPoleProducts
open Polynomial Finset
open scoped BigOperators Polynomial
namespace DswFourthDiagonal



theorem pole_products {K P : Type*} [Field K] [Fintype P] [DecidableEq P]
    (g : P → K[X]) (gm : ∀ p, (g p).Monic)
    (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r))
    (s : Fin 4 → Finset P) (earliest : P → Fin 4)
    (hmem : ∀ p, p ∈ s (earliest p)) (hmin : ∀ p i, p ∈ s i → earliest p ≤ i) :
    let U := fun i => ∏ p ∈ (univ.filter (fun p => earliest p = i)), g p
    let W := fun i => ∏ p ∈ (univ \ s i), g p
    (∀ i, (U i).Monic) ∧
    (∀ i, IsCoprime (U i) (W i)) ∧
    (∀ i j, j < i → U i ∣ W j) ∧
    (∀ i, (U i).natDegree = ∑ p, if earliest p=i then (g p).natDegree else 0) := by
  classical
  dsimp only
  refine ⟨fun i => monic_prod_of_monic _ _ (fun p _ => gm p), ?_, ?_, ?_⟩
  · intro i
    apply IsCoprime.prod_left
    intro p hp
    apply IsCoprime.prod_right
    intro r hr
    apply gc
    intro e
    subst r
    have hpi := (mem_filter.mp hp).2
    exact (mem_sdiff.mp hr).2 (hpi ▸ hmem p)
  · intro i j hj
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    apply mem_sdiff.mpr
    refine ⟨mem_univ _, ?_⟩
    intro h
    have hh := hmin p j h
    have hi := (mem_filter.mp hp).2
    exact (not_lt_of_ge (hi ▸ hh)) hj
  · intro i
    rw [natDegree_prod_of_monic _ _ (fun p _ => gm p), Finset.sum_filter]


theorem assignment_count {P : Type*} [Fintype P] (T : Finset (Fin 4 → Finset P)) :
    T.card ≤ 16 ^ Fintype.card P := by
  calc
    T.card ≤ Fintype.card (Fin 4 → Finset P) := Finset.card_le_univ _
    _ = 16 ^ Fintype.card P := by
      rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin, ← pow_mul,
          Nat.mul_comm, pow_mul]
      norm_num

end DswFourthDiagonal

namespace DswFourthDiagonal

theorem pole_complement_eq_div {K P : Type*} [Field K] [Fintype P] [DecidableEq P]
    (g : P → K[X]) (gm : ∀ p, (g p).Monic) (s : Finset P) :
    (∏ p ∈ (Finset.univ \ s), g p) = (∏ p, g p)/(∏ p ∈ s, g p) := by
  apply EuclideanDomain.eq_div_of_mul_eq_left
  · exact (monic_prod_of_monic _ _ (fun p _ => gm p)).ne_zero
  · exact Finset.prod_sdiff (f := g) (Finset.subset_univ s)
end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthNoSingle

open Polynomial Finset
open scoped BigOperators Polynomial
namespace DswFourthDiagonal



theorem second_occurrence {K P : Type} [Field K] [Fintype P] [DecidableEq P]
    (g : P → K[X]) (gm : ∀ p, (g p).Monic) (gnu : ∀ p, ¬ IsUnit (g p))
    (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r))
    (s : Fin 4 → Finset P) (neg : Fin 4 → Bool) (t : Fin 4 → K[X])
    (ht : ∀ i, IsCoprime (∏ p ∈ s i, g p) (t i))
    (hz : (∑ i, (if neg i then -((∏ p, g p)/(∏ p ∈ s i, g p)) else
        (∏ p, g p)/(∏ p ∈ s i, g p)) * t i) = 0)
    (p : P) (i : Fin 4) (hpi : p ∈ s i) : ∃ j, j ≠ i ∧ p ∈ s j := by
  classical
  by_contra! hu
  let m := fun i => ∏ x ∈ (univ \ s i), g x
  let W := fun i => if neg i then -(m i) else m i
  have hn : ¬ g p ∣ t i := fun h => gnu p ((ht i).of_isCoprime_of_dvd_left
    (Finset.dvd_prod_of_mem g hpi) |>.isUnit_of_dvd h)
  have hi : IsCoprime (g p) (m i) := by
    apply IsCoprime.prod_right
    intro x hx
    apply gc
    intro hpx; subst x
    exact (mem_sdiff.mp hx).2 hpi
  apply exclude_single_pole (g p) i W t _ _ hn _
  · by_cases hn : neg i <;> simp [W, hn, hi, hi.neg_right]
  · intro j hij
    have hv : g p ∣ m j := Finset.dvd_prod_of_mem g
      (mem_sdiff.mpr ⟨mem_univ _, hu j hij⟩)
    by_cases hn : neg j <;> simp [W, hn, hv]
  · simpa [W, m, pole_complement_eq_div g gm] using hz

end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthActualZeros
open Polynomial Finset
open scoped BigOperators Polynomial
namespace DswFourthDiagonal



theorem signed_actual_zero_fiber {K P : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] (g : P → K[X]) (gm : ∀ p, (g p).Monic)
    (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r)) (s : Fin 4 → Finset P)
    (f l : P → Fin 4) (hf : ∀ p, p ∈ s (f p)) (hl : ∀ p, p ∈ s (l p))
    (hfl : ∀ p, f p ≠ l p) (hlo : ∀ p i, p ∈ s i → f p ≤ i) (hhi : ∀ p i, p ∈ s i → i ≤ l p)
    {a H : ℕ} (hha : H ≤ a) (ha : ∀ i, (∑ p ∈ s i, (g p).natDegree) ≤ a)
    (neg : Fin 4 → Bool) (S : Finset (Fin 4 → K[X]))
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H)
    (hz : ∀ t ∈ S, (∑ i, (if neg i then -((∏ p, g p)/(∏ p ∈ s i, g p)) else
      (∏ p, g p)/(∏ p ∈ s i, g p)) * t i) = 0) :
    (Fintype.card K)^(∏ p, g p).natDegree * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  let d := ∑ p, (g p).natDegree
  let m := fun i => ∏ p ∈ (univ \ s i), g p
  let W := fun i => if neg i then -(m i) else m i
  have hp : ∀ t ∈ S, (∑ i, W i * t i) = 0 := by
    simpa [W, m, pole_complement_eq_div g gm] using hz
  have hbudget (i : Fin 4) : (∑ p, if f p = i ∨ l p = i then (g p).natDegree else 0) ≤ a := by
    apply le_trans _ (ha i)
    calc _ ≤ ∑ p, if p ∈ s i then (g p).natDegree else 0 := by
             apply sum_le_sum; intro p _
             by_cases h : f p = i ∨ l p = i
             · have hx : p ∈ s i := h.elim (fun z => z ▸ hf p) (fun z => z ▸ hl p)
               simp [h,hx]
             · simp [h]
         _ = _ := by rw [← Finset.sum_filter]; simp
  have orden (π : Equiv.Perm (Fin 4)) (e : P → Fin 4)
      (he : ∀ p, p ∈ s (π (e p))) (hem : ∀ p i, p ∈ s (π i) → e p ≤ i)
      (Hgain : d ≤ (∑ i, min (∑ p, if e p=i then (g p).natDegree else 0) H)+2*(a-H)) :
      (Fintype.card K)^d * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
    let U := fun i => ∏ p ∈ (univ.filter (fun p => e p=i)), g p
    obtain ⟨hum,huc,hue,hud⟩ := pole_products g gm gc (s ∘ π) e he hem
    apply perm_fiber_count π U W hum hha _ _ _ S hp hb
    · intro i
      by_cases h : neg (π i)
      · simpa [W,m,h,U] using (huc i).neg_right
      · simpa [W,m,h,U] using huc i
    · intro i j hij
      by_cases h : neg (π j) <;> simpa [W,m,h,U] using hue i j hij
    · simpa [U, hud] using Hgain
  rw [natDegree_prod_of_monic _ _ (fun p _ => gm p)]
  rcases endpoint_order (fun p => (g p).natDegree) f l a H hha hfl hbudget with h|h
  · exact orden (Equiv.refl _) f hf hlo h
  · apply orden Fin.revPerm (fun p => (l p).rev)
    · intro p; simpa using hl p
    · intro p i hpi; exact Fin.rev_le_iff.mpr (hhi p _ hpi)
    · let F : Fin 4 → ℕ := fun i => min (∑ p, if l p = i then (g p).natDegree else 0) H
      have heq := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin 4)) F
      change (∑ i : Fin 4, F i.rev) = ∑ i, F i at heq
      simp only [Fin.rev_eq_iff]
      change d ≤ (∑ i : Fin 4, F i.rev) + 2*(a-H)
      rw [heq]
      exact h



theorem primitive_actual_zero_fiber {K P : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype P] [DecidableEq P] (g : P → K[X]) (gm : ∀ p, (g p).Monic)
    (gnu : ∀ p, ¬IsUnit (g p)) (gc : ∀ p r, p ≠ r → IsCoprime (g p) (g r))
    (s : Fin 4 → Finset P) (used : ∀ p, ∃ i, p ∈ s i)
    {a H : ℕ} (hha : H ≤ a) (ha : ∀ i, (∑ p ∈ s i, (g p).natDegree) ≤ a)
    (neg : Fin 4 → Bool) (S : Finset (Fin 4 → K[X]))
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H)
    (hp : ∀ t ∈ S, ∀ i, IsCoprime (∏ p ∈ s i, g p) (t i))
    (hz : ∀ t ∈ S, (∑ i, (if neg i then -((∏ p, g p)/(∏ p ∈ s i, g p)) else
      (∏ p, g p)/(∏ p ∈ s i, g p)) * t i) = 0) :
    (Fintype.card K)^(∏ p, g p).natDegree * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  rcases S.eq_empty_or_nonempty with hs|⟨t,ht⟩
  · simp [hs]
  let J (p : P) := Finset.univ.filter (fun i : Fin 4 => p ∈ s i)
  have hJ (p : P) : (J p).Nonempty := by
    obtain ⟨i, hi⟩ := used p
    exact ⟨i, by simpa [J] using hi⟩
  let f := fun p => (J p).min' (hJ p)
  let l := fun p => (J p).max' (hJ p)
  have hf (p : P) : p ∈ s (f p) := (Finset.mem_filter.mp (Finset.min'_mem _ (hJ p))).2
  have hl (p : P) : p ∈ s (l p) := (Finset.mem_filter.mp (Finset.max'_mem _ (hJ p))).2
  have hlo (p : P) (i : Fin 4) (hi : p ∈ s i) : f p ≤ i :=
    Finset.min'_le _ _ (by simpa [J] using hi)
  have hhi (p : P) (i : Fin 4) (hi : p ∈ s i) : i ≤ l p :=
    Finset.le_max' _ _ (by simpa [J] using hi)
  apply signed_actual_zero_fiber g gm gc s f l hf hl _ hlo hhi hha ha neg S hb hz
  intro p eq
  obtain ⟨j,hj,hsj⟩ := second_occurrence g gm gnu gc s neg t (hp _ ht) (hz _ ht) p (f p) (hf p)
  apply hj
  exact le_antisymm (by simpa [eq] using hhi p j hsj) (hlo p j hsj)
end DswFourthDiagonal
end
section
-- Conjectures.Goldbach.DswFourthFrozenRows
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Polynomial
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
set_option maxHeartbeats 650000 in
def rowFactors (A : K[X]) := (normalizedFactors A).toFinset
set_option maxHeartbeats 650000 in
def allFactors (A : Fin 4 → K[X]) := Finset.univ.biUnion fun i => rowFactors (A i)
set_option maxHeartbeats 650000 in
def actualD (A : Fin 4 → K[X]) := ∏ p ∈ allFactors A, p

set_option maxHeartbeats 650000 in
theorem prod_rowFactors (A : K[X]) (hA : A.Monic) (hs : Squarefree A) :
    (∏ p ∈ rowFactors A,p) = A := by
  classical
  have hn := (squarefree_iff_nodup_normalizedFactors hA.ne_zero).mp hs
  rw [rowFactors, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
  simpa using (prod_normalizedFactors_eq hA.ne_zero).trans ((normalize_eq_self_iff_monic hA.ne_zero).2 hA)

set_option maxHeartbeats 650000 in
theorem factor_props {A : Fin 4 → K[X]} (hA : ∀ i, (A i).Monic) {p : K[X]}
    (hp : p ∈ allFactors A) : Irreducible p ∧ p.Monic := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  have h := (Polynomial.mem_normalizedFactors_iff (hA i).ne_zero).mp (Multiset.mem_toFinset.mp hi)
  exact ⟨h.1,h.2.1⟩

set_option maxHeartbeats 650000 in
theorem factors_coprime {p r : K[X]} (hp : Irreducible p ∧ p.Monic)
    (hr : Irreducible r ∧ r.Monic) (hne : p ≠ r) : IsCoprime p r := by
  apply (hp.1.isCoprime_or_dvd r).resolve_right
  intro hd
  exact hne (eq_of_monic_of_associated hp.2 hr.2 (hp.1.associated_of_dvd hr.1 hd))



set_option maxHeartbeats 650000 in
theorem frozen_zero_fiber (A : Fin 4 → K[X]) {a H : ℕ} (ha : ∀ i, A i ∈ Mi.M K a)
    (hs : ∀ i, Squarefree (A i)) (hha : H ≤ a)
    (neg : Fin 4 → Bool) (S : Finset (Fin 4 → K[X]))
    (hb : ∀ t ∈ S, ∀ i, t i ∈ Mi.V K H)
    (hp : ∀ t ∈ S, ∀ i, IsCoprime (A i) (t i))
    (hz : ∀ t ∈ S, (∑ i, (if neg i then -(actualD A / A i) else actualD A / A i) * t i) = 0) :
    (Fintype.card K)^(actualD A).natDegree * S.card ≤ (Fintype.card K)^(2*(a+H)) := by
  classical
  let P := ↥(allFactors A)
  let g : P → K[X] := Subtype.val
  let s (i : Fin 4) := (rowFactors (A i)).subtype (· ∈ allFactors A)
  have sub (i : Fin 4) : rowFactors (A i) ⊆ allFactors A := fun _ h =>
    mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  have hm (i : Fin 4) := (Mi.miff.mp (ha i)).1
  have gps (p : P) : Irreducible (g p) ∧ (g p).Monic := factor_props hm p.property
  have hg (i : Fin 4) : (∏ p ∈ s i,g p) = A i := by
    calc _ = ∏ p ∈ rowFactors (A i), p := Finset.prod_subtype_of_mem id (sub i)
         _ = _ := prod_rowFactors _ (hm i) (hs i)
  have hd : (∏ p, g p) = actualD A := Finset.prod_coe_sort (s := allFactors A) (f := id)
  have used (p : P) : ∃ i, p ∈ s i := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp p.property
    exact ⟨i, Finset.mem_subtype.mpr hi⟩
  rw [← hd]
  refine primitive_actual_zero_fiber g (fun p => (gps p).2) (fun p => (gps p).1.not_isUnit)
    (fun p r h => factors_coprime (gps p) (gps r) (fun eq => h (Subtype.ext eq))) s used hha ?_ neg S hb ?_ ?_
  · intro i
    rw [← natDegree_prod_of_monic _ _ (fun p _ => (gps p).2), hg i, (Mi.miff.mp (ha i)).2]
  · intro t ht i
    rw [hg i]
    exact hp t ht i
  · intro t ht
    calc
      _ = ∑ i, (if neg i then -(actualD A / A i) else actualD A / A i) * t i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hd,hg i]
      _ = 0 := hz t ht

set_option maxHeartbeats 650000 in
theorem factors_actualD (A : Fin 4 → K[X]) (hm : ∀ i, (A i).Monic) :
    rowFactors (actualD A) = allFactors A := by
  classical
  let U := allFactors A
  have hD : actualD A = U.val.prod := by
    change (U.val.map id).prod = U.val.prod
    rw [Multiset.map_id]
  have hmap : U.val.map normalize = U.val.map id :=
    Multiset.map_congr rfl (fun p hp =>
      (normalize_eq_self_iff_monic (factor_props hm hp).1.ne_zero).2 (factor_props hm hp).2)
  rw [rowFactors,hD, normalizedFactors_prod_eq U.val (fun p hp => (factor_props hm hp).1),
      hmap,Multiset.map_id]
  simp [U]

set_option maxHeartbeats 650000 in
theorem den_assign_bound (D : K[X]) (T : Finset (Fin 4 → K[X]))
    (hD : ∀ A ∈ T, actualD A = D) (hm : ∀ A ∈ T, ∀ i, (A i).Monic)
    (hs : ∀ A ∈ T, ∀ i, Squarefree (A i)) :
    T.card ≤ 16^(rowFactors D).card := by
  classical
  let F (A : Fin 4 → K[X]) (i : Fin 4) :=
    (rowFactors (A i)).subtype (· ∈ rowFactors D)
  have sub (A) (h : A ∈ T) (i) : rowFactors (A i) ⊆ rowFactors D := by
    rw [← hD A h, factors_actualD A (hm A h)]
    exact fun p hp => mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have recov (A) (h : A ∈ T) (i) : (∏ p ∈ F A i, (p : K[X])) = A i :=
    (Finset.prod_subtype_of_mem id (sub A h i)).trans (prod_rowFactors _ (hm A h i) (hs A h i))
  have inj : (T : Set (Fin 4 → K[X])).InjOn F := by
    intro A hA B hB eq
    funext i
    simpa only [← recov A hA i, ← recov B hB i] using
      congrArg (fun v : Finset ↥(rowFactors D) => ∏ p ∈ v, (p : K[X])) (congrFun eq i)
  calc
    T.card ≤ (T.image F).card := (Finset.card_image_of_injOn inj).symm.le
    _ ≤ 16^(rowFactors D).card := by simpa using assignment_count (T.image F)

set_option maxHeartbeats 650000 in
theorem den_roots_cap (A : Fin 4 → K[X]) (m : ℕ)
    (h : ∀ i, (rowFactors (A i)).card ≤ m) :
    (allFactors A).card ≤ 4*m := by
  simpa [allFactors] using Finset.card_biUnion_le_card_mul (univ : Finset (Fin 4))
    (fun i => rowFactors (A i)) m (fun i _ => h i)

end DswFourthDiagonal
end
end
section
-- Conjectures.Goldbach.DswFourthAllZeros
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Polynomial
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem all_zero_count {a H : ℕ} (hha : H ≤ a) (ds : Multiset ℕ) (neg : Fin 4 → Bool)
    (T : Finset (Fin 4 → K[X])) (S : (Fin 4 → K[X]) → Finset (Fin 4 → K[X]))
    (ha : ∀ A ∈ T, ∀ i, A i ∈ Mi.M K a)
    (hs : ∀ A ∈ T, ∀ i, Squarefree (A i))
    (hds : ∀ A ∈ T, ∀ i, (normalizedFactors (A i)).map Polynomial.natDegree = ds)
    (hb : ∀ A ∈ T, ∀ t ∈ S A, ∀ i, t i ∈ Mi.V K H)
    (hp : ∀ A ∈ T, ∀ t ∈ S A, ∀ i, IsCoprime (A i) (t i))
    (hz : ∀ A ∈ T, ∀ t ∈ S A, (∑ i, (if neg i then -(actualD A / A i) else
        actualD A / A i) * t i) = 0) :
    (∑ A ∈ T, (S A).card) ≤ (2*(a+H)+1) * 16^(4*ds.card) * (Fintype.card K)^(2*(a+H)) := by
  classical
  let q := Fintype.card K
  let B := 2*(a+H)
  let m := 4*ds.card
  have hf (A) (h : A ∈ T) : q^(actualD A).natDegree * (S A).card ≤ q^B :=
    frozen_zero_fiber A (ha A h) (hs A h) hha neg (S A) (hb A h) (hp A h) (hz A h)
  let NN := T.filter (fun A => (S A).Nonempty)
  have re : (∑ A ∈ NN, (S A).card) = ∑ A ∈ T, (S A).card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro A hT hn
    rw [Finset.card_eq_zero]
    by_contra! he
    exact hn (mem_filter.mpr ⟨hT, he⟩)
  rw [← re]
  have hdegree (A) (h : A ∈ NN) : (actualD A).natDegree ≤ B := by
    have h0 := mem_filter.mp h
    apply (Nat.pow_le_pow_iff_right (show 1 < q from Fintype.one_lt_card)).mp
    exact (Nat.le_mul_of_pos_right _ (Finset.card_pos.mpr h0.2)).trans (hf A h0.1)
  have hsum := Finset.sum_fiberwise_of_maps_to (fun A (h : A ∈ NN) =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hdegree A h))) (fun A => (S A).card)
  rw [← hsum]
  have hm (A) (h : A ∈ T) : ∀ i, (A i).Monic := fun i => (Mi.miff.mp (ha A h i)).1
  have hmon (A) (h : A ∈ T) : (actualD A).Monic :=
    monic_prod_of_monic _ _ (fun p hp => (factor_props (hm A h) hp).2)
  have hroots (A) (hA : A ∈ T) : (allFactors A).card ≤ m := by
    apply den_roots_cap
    intro i
    have hn := (squarefree_iff_nodup_normalizedFactors (hm A hA i).ne_zero).mp (hs A hA i)
    rw [rowFactors, Multiset.toFinset_card_of_nodup hn, ← hds A hA i,Multiset.card_map]
  change _ ≤ (B+1)*16^m*q^B
  calc
    _ ≤ ∑ _d ∈ Finset.range (B+1), 16^m*q^B := by
      apply Finset.sum_le_sum
      intro d _
      let U := NN.filter fun A => (actualD A).natDegree = d
      have hT (A) (hA : A ∈ U) : A ∈ T := (mem_filter.mp (mem_filter.mp hA).1).1
      have hmaps (A) (hA : A ∈ U) : actualD A ∈ Mi.M K d :=
        Mi.miff.mpr ⟨hmon A (hT A hA), (mem_filter.mp hA).2⟩
      change (∑ A ∈ U, (S A).card) ≤ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun A => (S A).card)]
      apply Nat.le_of_mul_le_mul_left (c := q^d)
      · rw [Finset.mul_sum]
        calc
          _ ≤ ∑ _D ∈ Mi.M K d, 16^m*q^B := by
            apply Finset.sum_le_sum
            intro D hM
            let F := U.filter fun A => actualD A = D
            change q^d * (∑ A ∈ F, (S A).card) ≤ _
            have hc : F.card ≤ 16^m := by
              rcases F.eq_empty_or_nonempty with h|⟨v,hv⟩
              · simp [h]
              have sub (A) (h : A ∈ F) := hT A (mem_filter.mp h).1
              have eqD (A) (h : A ∈ F) : actualD A = D := (mem_filter.mp h).2
              apply (den_assign_bound D F eqD (fun A h => hm A (sub A h)) (fun A h => hs A (sub A h))).trans
              apply Nat.pow_le_pow_right (by decide)
              rw [← eqD v hv,factors_actualD v (hm v (sub v hv))]
              exact hroots v (sub v hv)
            rw [Finset.mul_sum]
            calc
              _ ≤ ∑ _A ∈ F, q^B := by
                apply Finset.sum_le_sum
                intro A h
                have hu := (mem_filter.mp h).1
                simpa only [(mem_filter.mp hu).2] using hf A (hT A hu)
              _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right _ hc
          _ = _ := by simp [Mi.cardM,q]
      · exact pow_pos (show 0 < q from Fintype.card_pos) d
    _ = _ := by simp [mul_assoc]
end DswFourthDiagonal
end
end
section
-- Conjectures.Goldbach.DswFourthTrueTuples
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Polynomial
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem prod_zero_to_lcm (A t : Fin 4 → K[X]) (hm : ∀ i, (A i).Monic)
    (hs : ∀ i, Squarefree (A i))
    (hz : (∑ i, (if i.val < 2 then t i else -t i) * ∏ k ∈ univ.erase i, A k) = 0) :
    (∑ i, (if decide (¬ i.val < 2) then -(actualD A/A i) else actualD A/A i) * t i) = 0 := by
  classical
  let V := ∏ i, A i
  let D := actualD A
  have hv : V ≠ 0 := (monic_prod_of_monic _ _ (fun i _ => hm i)).ne_zero
  have hd (i : Fin 4) : A i ∣ D := by
    rw [← prod_rowFactors _ (hm i) (hs i)]
    apply Finset.prod_dvd_prod_of_subset
    exact fun p hp => mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
  have key (i : Fin 4) : V*(D/A i) = D*(∏ k ∈ univ.erase i, A k) := by
    have h1 := EuclideanDomain.mul_div_cancel' (hm i).ne_zero (hd i)
    have h2 : (∏ k ∈ univ.erase i, A k)*A i=V := prod_erase_mul _ _ (mem_univ i)
    calc V*(D/A i) = (∏ k ∈ univ.erase i, A k)*(A i*(D/A i)) := by rw [←h2];ring
         _ = _ := by rw [h1];ring
  apply (mul_left_cancel₀ hv)
  rw [mul_zero,Finset.mul_sum,← mul_zero D,← hz, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val < 2 <;> simp [hi]
  all_goals first | linear_combination t i * key i | linear_combination -(t i) * key i

theorem true_zero_tuples {a H : ℕ} (hha : H ≤ a) (ds : Multiset ℕ)
    (Z : Finset (Fin 4 → K[X] × K[X]))
    (ha : ∀ x ∈ Z, ∀ i, (x i).1 ∈ Mi.M K a) (hs : ∀ x ∈ Z, ∀ i, Squarefree (x i).1)
    (hds : ∀ x ∈ Z, ∀ i, (normalizedFactors (x i).1).map Polynomial.natDegree = ds)
    (hb : ∀ x ∈ Z, ∀ i, (x i).2 ∈ Mi.V K H)
    (hp : ∀ x ∈ Z, ∀ i, IsCoprime (x i).1 (x i).2)
    (hz : ∀ x ∈ Z, (∑ i, (if i.val < 2 then (x i).2 else -(x i).2) *
      ∏ k ∈ univ.erase i, (x k).1) = 0) :
    Z.card ≤ (2*(a+H)+1)*16^(4*ds.card)*(Fintype.card K)^(2*(a+H)) := by
  classical
  let A (x : Fin 4 → K[X] × K[X]) := fun i => (x i).1
  let t (x : Fin 4 → K[X] × K[X]) := fun i => (x i).2
  let T := Z.image A
  let U (r : Fin 4 → K[X]) := Z.filter fun x => A x = r
  let S (r : Fin 4 → K[X]) := (U r).image t
  have rep (r) (v) (hv : v ∈ S r) : ∃ x ∈ Z, A x=r ∧ t x=v := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,rfl⟩
  have eq (r) : (S r).card = (U r).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    have hA := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    funext i
    exact Prod.ext (congrFun hA i) (congrFun hxy i)
  rw [Finset.card_eq_sum_card_image A Z]
  change (∑ r ∈ T, (U r).card) ≤ _
  simp_rw [← eq]
  apply all_zero_count hha ds (fun i => decide (¬i.val<2)) T S
  · intro r hr; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact ha x hx
  · intro r hr; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact hs x hx
  · intro r hr; obtain ⟨x,hx,rfl⟩ := mem_image.mp hr; exact hds x hx
  · intro r _ v hv; obtain ⟨x,hx,rfl,rfl⟩ := rep r v hv; exact hb x hx
  · intro r _ v hv; obtain ⟨x,hx,rfl,rfl⟩ := rep r v hv; exact hp x hx
  · intro r _ v hv; obtain ⟨x,hx,rfl,rfl⟩ := rep r v hv
    exact prod_zero_to_lcm _ _ (fun i => (Mi.miff.mp (ha x hx i)).1) (hs x hx) (hz x hx)
end DswFourthDiagonal
end
end
section
-- Conjectures.Goldbach.DswFourthZeroWeight
open Finset Polynomial UniqueFactorizationMonoid
open scoped BigOperators Polynomial Classical
noncomputable section
namespace DswFourthDiagonal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



set_option maxHeartbeats 650000 in
theorem kernel_abs (ψ : K → ℂ) (hn : ∀ x, ‖ψ x‖=1) (r : ℕ) (D z : K[X]) :
    ‖∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
      ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*z)‖ ≤
    (Fintype.card K:ℝ)^r * (Fintype.card K:ℝ)^r := by
  classical
  let q : ℝ := Fintype.card K
  have hq : 0≤q := by dsimp [q]; positivity
  have a (c : K[X]) : ‖∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*z)‖ ≤ q^r := by
    calc
      _ ≤ ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), ‖Mi.E ψ c (w*z)‖ := norm_sum_le _ _
      _ = (((Mi.V K r).filter (fun w => IsCoprime w c)).card:ℝ) := by simp [Mi.E,hn]
      _ ≤ ((Mi.V K r).card:ℝ) := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
      _ = q^r := by simp [Mi.cardV,q]
  calc
    _ ≤ ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
        ‖∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*z)‖ := norm_sum_le _ _
    _ ≤ ∑ _c ∈ (Mi.M K r).filter (fun c => IsCoprime c D), q^r := sum_le_sum (fun c _ => a c)
    _ ≤ ((Mi.M K r).card:ℝ)*q^r := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (pow_nonneg hq _)
    _ = _ := by simp [Mi.cardM,q]



set_option maxHeartbeats 650000 in
theorem weighted_zero_terminal {a H r j : ℕ} (hha : H ≤ a) (ds : Multiset ℕ)
    (ψ : K→ℂ) (hn : ∀ x, ‖ψ x‖=1)
    (Z : Finset (Fin 4 → K[X] × K[X])) (W : (Fin 4 → K[X] × K[X]) → ℂ)
    (hW : ∀ x ∈ Z, ‖W x‖≤1)
    (ha : ∀ x ∈ Z, ∀ i, (x i).1 ∈ Mi.M K a) (hs : ∀ x ∈ Z, ∀ i, Squarefree (x i).1)
    (hds : ∀ x ∈ Z, ∀ i, (normalizedFactors (x i).1).map Polynomial.natDegree = ds)
    (hb : ∀ x ∈ Z, ∀ i, (x i).2 ∈ Mi.V K H)
    (hp : ∀ x ∈ Z, ∀ i, IsCoprime (x i).1 (x i).2)
    (hz : ∀ x ∈ Z, (∑ i, (if i.val < 2 then (x i).2 else -(x i).2) *
      ∏ k ∈ univ.erase i, (x k).1) = 0) :
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ Z, W x * (∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (∏ i, (x i).1)),
      ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*(0:K[X])))‖ *
      q^j / q^(4*(a+H)+r+j) ≤ (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ) * q^r / q^(2*(a+H)) := by
  classical
  let q : ℝ := Fintype.card K
  let L := 2*(a+H)
  let C := ((L+1)*16^(4*ds.card):ℕ)
  have hq : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  let k (x : Fin 4 → K[X] × K[X]) := ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (∏ i, (x i).1)),
      ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*(0:K[X]))
  have bound := true_zero_tuples hha ds Z ha hs hds hb hp hz
  have hcard : (Z.card:ℝ) ≤ (C:ℝ)*q^L := by dsimp [C,L,q];exact_mod_cast bound
  have sumle : ‖∑ x ∈ Z, W x*k x‖ ≤ (C:ℝ)*q^L*(q^r*q^r) := by
    calc
      _ ≤ ∑ x ∈ Z, ‖W x*k x‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ Z, q^r*q^r := by
        apply Finset.sum_le_sum
        intro x hx
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hW x hx)).trans (kernel_abs ψ hn r _ 0)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
  change ‖∑ x ∈ Z, W x*k x‖ * q^j / q^(4*(a+H)+r+j) ≤ (C:ℝ)*q^r/q^L
  calc
    _ ≤ ((C:ℝ)*q^L*(q^r*q^r))*q^j/q^(4*(a+H)+r+j) := by gcongr
    _ = _ := by
      rw [show 4*(a+H)+r+j=L+L+r+j by dsimp[L]; omega]
      simp only [pow_add]
      field_simp
end DswFourthDiagonal
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedElementary
namespace BreachPort
section
-- SharedSupport4
open Polynomial
noncomputable section
namespace Score4DSW
variable {K : Type} [Field K] [DecidableEq K]




theorem residue_support (M C P W U R L k y b : K[X]) {h : ℕ}
   (hM : M ≠ 0) (hP : P ≠ 0) (hW : W.natDegree < M.natDegree)
   (hR : R = 0 ∨ R.natDegree < P.natDegree)
   (hb : b.natDegree=0) (hy : C*y=W+M*L)
   (hcut : (X^h*(W*P+M*R+(M*P)*(L+U-k*C)) + b*(M*C*P)).natDegree
       < M.natDegree+C.natDegree+P.natDegree) : (L+U-k*C=0 ∨ h+(L+U-k*C).natDegree ≤ C.natDegree) ∧
     C ∣ W+M*((L+U-k*C)-U) := by
  constructor
  · by_contra! hf
    obtain ⟨hs, hhi⟩ := hf
    have hmP := natDegree_mul hM hP
    have hlead : ((M*P)*(L+U-k*C)).natDegree = M.natDegree+P.natDegree+(L+U-k*C).natDegree := by
      rw [natDegree_mul (mul_ne_zero hM hP) hs, hmP]
    have hW' : (W*P).natDegree < M.natDegree + P.natDegree := lt_of_le_of_lt natDegree_mul_le (by omega)
    have hR' : (M*R).natDegree < M.natDegree + P.natDegree := by
      rcases hR with rfl|hr
      · simp; omega
      · exact lt_of_le_of_lt natDegree_mul_le (by omega)
    have hl : (W*P+M*R).natDegree < ((M*P)*(L+U-k*C)).natDegree :=
      (natDegree_add_le _ _).trans_lt (max_lt (by omega) (by omega))
    have htotal : (W*P+M*R+(M*P)*(L+U-k*C)).natDegree = ((M*P)*(L+U-k*C)).natDegree :=
      natDegree_add_eq_right_of_natDegree_lt hl
    have hpnon : W*P+M*R+(M*P)*(L+U-k*C) ≠ 0 := by
      intro hz; rw [hz,natDegree_zero] at htotal; omega
    have ht : (X^h*(W*P+M*R+(M*P)*(L+U-k*C))).natDegree =
      h+M.natDegree+P.natDegree+(L+U-k*C).natDegree := by
      rw [natDegree_X_pow_mul h hpnon,htotal,hlead]; omega
    have hsmall : (b*(M*C*P)).natDegree ≤ M.natDegree+C.natDegree+P.natDegree := by
      have := natDegree_mul_le (p:=M) (q:=C)
      have := natDegree_mul_le (p:=M*C) (q:=P)
      have := natDegree_mul_le (p:=b) (q:=M*C*P)
      omega
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), ht] at hcut; omega
  · refine ⟨y-M*k, ?_⟩
    linear_combination -hy

theorem long_support (M C P W U R L k y b : K[X]) {h : ℕ}
   (hM : M ≠ 0) (hP : P ≠ 0) (hW : W.natDegree < M.natDegree)
   (hR : R = 0 ∨ R.natDegree < P.natDegree) (hc : C.natDegree < h)
   (hb : b.natDegree=0) (hy : C*y=W+M*L)
   (hcut : (X^h*(W*P+M*R+(M*P)*(L+U-k*C)) + b*(M*C*P)).natDegree
       < M.natDegree+C.natDegree+P.natDegree) : C ∣ W-M*U := by
  obtain ⟨hh, hv⟩ := residue_support M C P W U R L k y b hM hP hW hR hb hy hcut
  have hs : L+U-k*C=0 := hh.resolve_right (by omega)
  simpa [hs,sub_eq_add_neg] using hv
end Score4DSW
end
end
section
-- SharedNorm4

open Finset

namespace Score4DSW


def avg {α : Type*} (s : Finset α) (w f : α → ℝ) : ℝ := ∑ x ∈ s, w x * f x

theorem wcs {α : Type*} (s : Finset α) (w f g h : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hh : ∀ x ∈ s, h x ^ 2 ≤ f x * g x) :
    avg s w h ^ 2 ≤ avg s w f * avg s w g := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
  · exact fun x hx => mul_nonneg (hw x hx) (hf x hx)
  · exact fun x hx => mul_nonneg (hw x hx) (hg x hx)
  · intro x hx
    calc (w x * h x) ^ 2 = w x ^ 2 * h x ^ 2 := by ring
         _ ≤ w x ^ 2 * (f x * g x) := mul_le_mul_of_nonneg_left (hh x hx) (sq_nonneg _)
         _ = (w x * f x) * (w x * g x) := by ring


theorem four_row {α β : Type*} (s : Finset α) (p : Finset β) (w : α → ℝ)
    (l r : α → β → ℂ) (u v : α → ℂ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    let X := fun x => ∑ i ∈ p, ‖l x i‖ * ‖r x i‖
    let A := fun x => ∑ i ∈ p, ‖l x i‖ ^ 2
    let B := fun x => ∑ i ∈ p, ‖r x i‖ ^ 2
    (avg s w (fun x => X x * (‖u x‖ * ‖v x‖))) ^ 4 ≤
      (avg s w (fun x => A x ^ 2) * avg s w (fun x => B x ^ 2)) *
      (avg s w (fun x => ‖u x‖ ^ 4) * avg s w (fun x => ‖v x‖ ^ 4)) := by
  intro X A B
  let UV := fun x => ‖u x‖ * ‖v x‖
  have hX (x : α) : X x ^ 2 ≤ A x * B x :=
    Finset.sum_mul_sq_le_sq_mul_sq p _ _
  have h1 := wcs s w (fun x => X x^2) (fun x => UV x^2) (fun x => X x*UV x) hw
    (fun x _ => sq_nonneg _) (fun x _ => sq_nonneg _) (fun x _ => (mul_pow ..).le)
  have h2 := wcs s w (fun x => A x^2) (fun x => B x^2) (fun x => X x^2) hw
    (fun x _ => sq_nonneg _) (fun x _ => sq_nonneg _) (by
      intro x hx
      calc (X x ^ 2)^2 ≤ (A x * B x)^2 := by gcongr; exact hX x
           _ = A x ^ 2 * B x ^ 2 := by ring)
  have h3 := wcs s w (fun x => ‖u x‖^4) (fun x => ‖v x‖^4) (fun x => UV x^2) hw
    (fun x _ => by positivity) (fun x _ => by positivity) (by intro x hx; dsimp [UV]; ring_nf; rfl)
  calc _ = ((avg s w (fun x => X x * UV x))^2)^2 := by ring
       _ ≤ (avg s w (fun x => X x^2) * avg s w (fun x => UV x^2)) ^ 2 := by gcongr
       _ = (avg s w (fun x => X x^2))^2 * (avg s w (fun x => UV x^2))^2 := by ring
       _ ≤ _ := mul_le_mul h2 h3 (sq_nonneg _) (le_trans (sq_nonneg _) h2)

theorem large_mark_sup_mean {α : Type*} (s : Finset α) (w S : α → ℝ) {U V : ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (hU : 0 ≤ U)
    (hs : ∀ x ∈ s, 0 ≤ S x ∧ S x ≤ U) (hm : avg s w S ≤ V) :
    avg s w (fun x => S x ^ 2) ≤ U * V := by
  calc _ ≤ ∑ x ∈ s, U * (w x * S x) := by
         apply Finset.sum_le_sum
         intro x hx
         have hh := mul_le_mul_of_nonneg_right (hs x hx).2 (hs x hx).1
         calc w x * S x ^ 2 ≤ w x * (U * S x) := mul_le_mul_of_nonneg_left (by simpa [sq] using hh) (hw x hx)
              _ = _ := by ring
       _ = U * avg s w S := by simp [avg, Finset.mul_sum]
       _ ≤ _ := mul_le_mul_of_nonneg_left hm hU

theorem short_mark_card {α β : Type*} (s : Finset α) (p : Finset β) (w : α → ℝ)
    (z : α → β → ℂ) (hw : ∀ x ∈ s, 0 ≤ w x) :
    avg s w (fun x => (∑ i ∈ p, ‖z x i‖ ^ 2)^2) ≤
      p.card * avg s w (fun x => ∑ i ∈ p, ‖z x i‖ ^ 4) := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have h := Finset.sum_mul_sq_le_sq_mul_sq p (fun _ => (1:ℝ)) (fun i => ‖z x i‖^2)
  have hi : (∑ i ∈ p, ‖z x i‖ ^ 2)^2 ≤ (p.card : ℝ) * ∑ i ∈ p, ‖z x i‖ ^ 4 := by
    simpa [← pow_mul] using h
  calc _ ≤ w x * ((p.card : ℝ) * ∑ i ∈ p, ‖z x i‖ ^ 4) := mul_le_mul_of_nonneg_left hi (hw x hx)
       _ = _ := by ring

def tau (a H r j : ℝ) : ℝ := min (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))

theorem short_den_savings (a H r j d : ℝ) (hd : 0 ≤ d) :
    tau a H r j - 2*d ≤ tau (a-d) H r j ∧
    tau a H r j - 4*d ≤ tau (a-d) (H-d) r j := by
  unfold tau
  constructor <;> apply le_min
  · have h := min_le_left (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j))); linarith
  · apply le_min
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_left _ _); linarith
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_right _ _)
      have h' : max 0 (r+H-a+j) ≤ max 0 (r+H-(a-d)+j) := by apply max_le_max_left; linarith
      linarith
  · have h := min_le_left (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j))); linarith
  · apply le_min
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_left _ _); linarith
    · have h := (min_le_right (4*H) (min (2*(a+H)-r) (max 0 (r+H-a+j)))).trans (min_le_right _ _)
      have he : r+(H-d)-(a-d)+j = r+H-a+j := by ring
      rw [he]; linarith

end Score4DSW
end
section
-- FiberSlim4

open Polynomial

theorem Score4Replay.shared_fiber_count : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K] (b H j : ℕ) (U V : Polynomial K),
    b < H → U.Monic → V.Monic → U.natDegree = b → V.natDegree = b → IsCoprime U V →
    let W := fun (k : ℕ) (P : Polynomial K) => P = 0 ∨ P.natDegree < k
    let m := H + b - j
    let S := {p : Polynomial K × Polynomial K | W H p.1 ∧ W H p.2 ∧
      p.1 * V - p.2 * U ≠ 0 ∧ W m (p.1 * V - p.2 * U)}
    S.Finite ∧ S.ncard = Fintype.card K ^ (H - b) * (Fintype.card K ^ m - 1)) := by
  classical
  intro K _ _ b H j U V hb hU hV du dv hc W m S
  let D (n : ℕ) := {p : K[X] | W n p}
  have he (n : ℕ) : D n = ↑(degreeLT K n) := by
    ext p
    change (p = 0 ∨ p.natDegree < n) ↔ p ∈ degreeLT K n
    rw [mem_degreeLT]
    by_cases hp : p = 0
    · simp [hp]
    simp [degree_eq_natDegree hp, hp]
  have hf (n : ℕ) : (D n).Finite := by
    rw [he]
    exact Finite.of_injective _ (degreeLTEquiv K n).injective
  have hn (n : ℕ) : (D n).ncard = Fintype.card K ^ n := by
    rw [he, ← Nat.card_coe_set_eq]
    change Nat.card (degreeLT K n) = _
    rw [Nat.card_congr (degreeLTEquiv K n).toEquiv, Nat.card_fun]
    simp [Nat.card_eq_fintype_card]
  let f (p : K[X] × K[X]) := (p.1 /ₘ U, p.1 * V - p.2 * U)
  have hi : Function.Injective f := by
    intro p q hp
    have heq : p.1 * V - p.2 * U = q.1 * V - q.2 * U := congrArg Prod.snd hp
    have hd : U ∣ (p.1 - q.1) * V := by
      refine ⟨p.2 - q.2, ?_⟩
      linear_combination heq
    obtain ⟨z, hz⟩ := hc.dvd_of_dvd_mul_right hd
    have hq : p.1 /ₘ U = q.1 /ₘ U := congrArg Prod.fst hp
    rw [← sub_eq_zero, ← sub_divByMonic, hz, mul_divByMonic_cancel_left _ hU] at hq
    rw [hq, mul_zero, sub_eq_zero] at hz
    rw [hz] at heq
    exact Prod.ext hz (mul_right_cancel₀ hU.ne_zero (by linear_combination -heq))
  have hdeg {p : K[X]} (hp : W H p) : p.natDegree < H := by
    rcases hp with rfl|h
    · rw [natDegree_zero]; omega
    exact h
  have im : f '' (D H ×ˢ D H) = D (H-b) ×ˢ D (H+b) := by
    apply Set.eq_of_subset_of_ncard_le _ _ ((hf _).prod (hf _))
    · rintro _ ⟨⟨p,q⟩, ⟨hp,hq⟩, rfl⟩
      have hp' : p.natDegree < H := hdeg hp
      have hq' : q.natDegree < H := hdeg hq
      constructor
      · right
        change (p /ₘ U).natDegree < _
        rw [natDegree_divByMonic _ hU]
        omega
      · right
        apply lt_of_le_of_lt (natDegree_sub_le (p * V) (q * U))
        exact max_lt (natDegree_mul_le.trans_lt (by omega))
          (natDegree_mul_le.trans_lt (by omega))
    · rw [(hi.injOn).ncard_image, Set.ncard_prod, Set.ncard_prod, hn, hn, hn,
        ← pow_add, ← pow_add, show H-b+(H+b) = H+H by omega]
  have hs : S ⊆ D H ×ˢ D H := fun _ hp => ⟨hp.1,hp.2.1⟩
  refine ⟨((hf H).prod (hf H)).subset hs, ?_⟩
  have im' : f '' S = D (H-b) ×ˢ (D m \ {0}) := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(show f q ∈ D (H-b) ×ˢ D (H+b) from im ▸ Set.mem_image_of_mem f (hs hq)).1,
        hq.2.2.2, hq.2.2.1⟩
    · rintro ⟨hp,hp',hnz⟩
      have hm : p.2 ∈ D (H+b) := Or.imp_right (fun h => lt_of_lt_of_le h
        (Nat.sub_le _ _)) hp'
      obtain ⟨q,hq,rfl⟩ := (show p ∈ f '' (D H ×ˢ D H) from im.symm ▸ ⟨hp,hm⟩)
      exact ⟨q,⟨hq.1,hq.2,hnz,hp'⟩,rfl⟩
  rw [← (hi.injOn (s := S)).ncard_image, im', Set.ncard_prod, Set.ncard_sdiff
    (Set.singleton_subset_iff.mpr (show (0 : K[X]) ∈ D m from Or.inl rfl)), hn, hn,
    Set.ncard_singleton]
end
section
-- ShortShared4
open Polynomial
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [DecidableEq K]


theorem short_quotient_phase (ψ : K → ℂ) (P C u t : K[X]) {a H d : ℕ}
    (hP : P.Monic) (hC : C.Monic) (hp : P.natDegree = d) (hc : C.natDegree = a-d)
    (hd : 0 < d) (hH : 0 < H) (ha : H+d ≤ a) (ht : t.natDegree < H) :
    Mi.E ψ (P*C) (X^(a-H)*u*t) =
      Mi.E ψ C (X^(a-d-H)*((X^d*u)/P)*t) := by
  let Y : K[X] := X^d*u
  let Q := Y/P
  let R := Y % P
  let L : K[X] := X^(a-d-H)*R*t
  have hr : R.natDegree < d := by
    rw [← hp]; apply Polynomial.natDegree_mod_lt; omega
  have hg : (P*C).natDegree = a := by rw [natDegree_mul hP.ne_zero hC.ne_zero,hp,hc]; omega
  have hb : L.natDegree < a-1 := by
    have h1 := natDegree_mul_le (p := (X : K[X])^(a-d-H)*R) (q := t)
    have h2 := natDegree_mul_le (p := (X : K[X])^(a-d-H)) (q := R)
    rw [natDegree_X_pow] at h2
    dsimp only [L]; omega
  have hm : L % (P*C) = L := by
    by_cases h : L=0
    · simp [h]
    · apply (Polynomial.mod_eq_self_iff (mul_ne_zero hP.ne_zero hC.ne_zero)).mpr
      rw [degree_eq_natDegree h,degree_eq_natDegree (mul_ne_zero hP.ne_zero hC.ne_zero),hg]
      exact_mod_cast (show L.natDegree < a by omega)
  have hy : P*Q+R = Y := EuclideanDomain.div_add_mod Y P
  have harg : X^(a-H)*u*t = P*(X^(a-d-H)*Q*t)+L := by
    calc X^(a-H)*u*t = X^(a-d-H)*Y*t := by
           dsimp [Y]; rw [← mul_assoc,← pow_add,show a-d-H+d = a-H by omega]
         _ = _ := by rw [←hy]; dsimp [L]; ring
  rw [harg]
  calc Mi.E ψ (P*C) (P*(X^(a-d-H)*Q*t)+L) = Mi.E ψ (P*C) (P*(X^(a-d-H)*Q*t)) := by
         unfold Mi.E; rw [Polynomial.add_mod,hm,coeff_add, hg,coeff_eq_zero_of_natDegree_lt hb,add_zero]
       _ = _ := Mi.liftE ψ P C _ hP hC
end
end Score4DSW
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.FrequencySupport4
namespace BreachPort
section
-- FrequencySupport4
open Polynomial Finset
namespace Score4DSW
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]


theorem support_of_sum_ne (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
   (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1) (D F : K[X]) (h : ℕ)
   (hD : D.Monic) (hd : h≤D.natDegree) (hp : 0<h) (hs : (∑ t ∈ Mi.V K h, Mi.E ψ D (t*F)) ≠ 0) :
   F % D = 0 ∨ (F % D).natDegree+h < D.natDegree := by
  by_cases hz : F % D=0
  · exact Or.inl hz
  right
  by_contra! bad
  have hlarge : ¬ (F % D).degree < ((D.natDegree-h : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hz]; intro hlt
    have hx : (F % D).natDegree < D.natDegree-h := by exact_mod_cast hlt
    omega
  apply hs
  simpa only [mul_comm F] using (DSWWeak.short_cancel ψ ha hnt hD rfl hd hp (θ:=F) hlarge)



theorem fixed_divisor_of_sum_ne (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hc : C.natDegree<h) (hb : b.natDegree=0) (hy : C*y=W+M*L) :
    let D := X^h*(M*C*P)
    let F := X^h*(C*y*P+M*(P*U+R))+b*(M*C*P)
    (∑ t ∈ Mi.V K h, Mi.E ψ D (t*F)) ≠ 0 → C ∣ W-M*U := by
  intro D F hs
  have hg : D.natDegree = h + M.natDegree + C.natDegree + P.natDegree := by
    dsimp [D]; rw [natDegree_X_pow_mul h (mul_ne_zero (mul_ne_zero hM.ne_zero hC.ne_zero) hP.ne_zero),natDegree_mul (mul_ne_zero hM.ne_zero hC.ne_zero) hP.ne_zero,natDegree_mul hM.ne_zero hC.ne_zero]; omega
  have hd : 0 < D.natDegree := by omega
  have hD : D.Monic := (monic_X_pow h).mul ((hM.mul hC).mul hP)
  have cut := support_of_sum_ne ψ ha hn hnt D F h hD (by omega) (by omega) hs
  have hh : (F % D).natDegree < M.natDegree+C.natDegree+P.natDegree := by
    rcases cut with hz|hu
    · rw [hz,natDegree_zero]; omega
    · omega
  have hrem : X^h*(W*P+M*R+(M*P)*(L+U-(F/D)*C))+b*(M*C*P)=F % D := by
    set k := F/D
    calc _ = F-D*k := by dsimp only [F,D]; rw [hy]; ring
         _ = _ := by have hz : D*k+F % D=F := EuclideanDomain.div_add_mod F D; linear_combination -hz
  exact long_support M C P W U R L (F/D) y b hM.ne_zero hP.ne_zero hw hr hc hb hy (by rwa [hrem])


theorem combine3 (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (A B C x y z : K[X]) (hA : A.Monic) (hB : B.Monic) (hC : C.Monic) :
    Mi.E ψ A x * Mi.E ψ B y * Mi.E ψ C z =
      Mi.E ψ (A*B*C) ((B*C)*x+(A*C)*y+(A*B)*z) := by
  rw [Mi.eadd ψ ha,Mi.eadd ψ ha]
  have e1 : Mi.E ψ (A*B*C) ((B*C)*x)=Mi.E ψ A x := by
    rw [show A*B*C=(B*C)*A by ring]; exact Mi.liftE ψ (B*C) A x (hB.mul hC) hA
  have e2 : Mi.E ψ (A*B*C) ((A*C)*y)=Mi.E ψ B y := by
    rw [show A*B*C=(A*C)*B by ring]; exact Mi.liftE ψ (A*C) B y (hA.mul hC) hB
  rw [e1,e2,Mi.liftE ψ (A*B) C z (hA.mul hB) hC]

theorem fixed_divisor_three_phases (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hnt : ∃ x, ψ x ≠ 1)
    (M C P W U R L y b : K[X]) (h : ℕ) (hM : M.Monic) (hC : C.Monic) (hP : P.Monic)
    (hw : W.natDegree<M.natDegree) (hr : R=0 ∨ R.natDegree<P.natDegree)
    (hc : C.natDegree<h) (hb : b.natDegree=0) (hy : C*y=W+M*L)
    (nonzero : (∑ t ∈ Mi.V K h, Mi.E ψ M (y*t)*Mi.E ψ (C*P) ((P*U+R)*t)*Mi.E ψ (X^h) (b*t)) ≠ 0) :
    C ∣ W-M*U := by
  apply fixed_divisor_of_sum_ne ψ ha hn hnt M C P W U R L y b h hM hC hP hw hr hc hb hy
  convert nonzero using 2
  rename_i t ht
  rw [combine3 ψ ha M (C*P) (X^h) (y*t) ((P*U+R)*t) (b*t) hM (hC.mul hP) (monic_X_pow h)]
  congr 1 <;> ring
end
end Score4DSW
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.MainAssembly
namespace BreachPort
section
-- MainAssembly
open Polynomial Finset
namespace DSWMain
noncomputable section
open scoped Classical
variable {K:Type} [Field K] [Fintype K] [DecidableEq K]


def K4 (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) : ℝ :=
    (∑ u∈Mi.V K j, ∑ c∈Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
       ‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4) / (Fintype.card K:ℝ)^(4*(a+H)+r+j)
theorem K4_nonneg (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
    0 ≤ K4 ψ f b a H ds r j := by
  unfold K4
  apply div_nonneg _ (pow_nonneg (Nat.cast_nonneg _) _)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity


theorem moving_terminal (F:ℕ→ℕ→ℝ) (hF:∀r j, 0≤F r j)
    (I:ℕ→Finset ℕ) (J B R:ℕ) (hR:R∈I J)
    (grow:∀ k<B, I (J+k)⊆I (J+(k+1)))
    (cost:ℕ→ℝ)
    (hstep:∀ k<B, ∑ r∈I (J+k), (F r (J+k)-F r (J+(k+1))) ≤ cost k) :
    F R J ≤ (∑ r∈I (J+B), F r (J+B)) + ∑ k∈range B, cost k := by
  have h : ∀ m≤B, (∑ r∈I J, F r J) ≤
      (∑ r∈I (J+m), F r (J+m)) + ∑ k∈range m, cost k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      have hmb : m<B := Nat.lt_of_succ_le hm
      have H := ih hmb.le
      have H' := hstep m hmb
      rw [Finset.sum_sub_distrib] at H'
      have H'' := Finset.sum_le_sum_of_subset_of_nonneg (grow m hmb)
        (fun i _ _ => hF i (J+(m+1)))
      rw [Finset.sum_range_succ]
      linarith
  exact (Finset.single_le_sum (fun r _ => hF r J) hR).trans (h B le_rfl)




theorem K4_from_shells (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ)
    (J B R:ℕ) (I:ℕ→Finset ℕ) (hR:R∈I J) (grow:∀ k<B,I (J+k)⊆I (J+(k+1)))
    (shared coprime e1 e2:ℕ→ℝ) (terminal:ℝ)
    (endcase:∑ r∈I (J+B),K4 ψ f b a H ds r (J+B)≤terminal)
    (expansion:∀k<B, ∑r∈I (J+k),(K4 ψ f b a H ds r (J+k)-K4 ψ f b a H ds r (J+(k+1))) = shared k+coprime k)
    (hshared:∀k<B, shared k≤e1 k) (hcoprime:∀k<B,coprime k≤e2 k) :
    K4 ψ f b a H ds R J ≤ terminal+∑ k∈range B,(e1 k+e2 k) := by
  apply (moving_terminal _ (K4_nonneg ψ f b a H ds) I J B R hR grow
    (fun k => e1 k+e2 k) (fun k hk=> ?_)).trans (add_le_add endcase le_rfl)
  rw [expansion k hk]
  exact add_le_add (hshared k hk) (hcoprime k hk)
end
end DSWMain
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.SharedK4Rows
namespace BreachPort
section
-- SharedK4Rows
open Finset Polynomial
open scoped ComplexConjugate Classical
noncomputable section
namespace DSWSharedReal
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Quad (K : Type) [Field K] := Fin 4 → (K[X] × K[X])
def pairwise (x : Quad K) : Prop := ∀ i l : Fin 4, i≠l → IsCoprime (x i).1 (x l).1


def atom (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) (v:K[X]×K[X]) :=
  if IsCoprime v.2 v.1 then Seat6PrimitiveRow.term ψ f b a H r ds u c w v.1 v.2 else 0

def quadTerm (T : K[X]×K[X]→ℂ) (x : Quad K) : ℂ :=
  ∏ i, if i.val<2 then T (x i) else conj (T (x i))

def piece (p : Quad K → Prop) (T : K[X]×K[X]→ℂ) (a H : ℕ) : ℝ :=
  (∑ x ∈ (Fintype.piFinset (fun _ : Fin 4 => Seat6Partition.rows K a H)).filter p, quadTerm T x).re

theorem trueRowSplit (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H r:ℕ) (ds:Multiset ℕ) (u c w:K[X]) :
   let T := atom ψ f b a H r ds u c w
   ‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4 = piece (fun x => ¬pairwise x) T a H + piece pairwise T a H := by
  intro T
  let U := Seat6Partition.rows K a H
  let A := Fintype.piFinset (fun _ : Fin 4 => U)
  let S := ∑ v ∈ U, T v
  have he : S=Seat6ExactRow.prim ψ f b a H r ds u c w := by
    simp only [S,U,T,atom,Seat6Partition.rows,Finset.sum_product,Seat6ExactRow.prim]
  have hp : (∑ x ∈ A, quadTerm T x)=((‖S‖^4:ℝ):ℂ) := by
    have hi (i : Fin 4) : (∑ v ∈ U, if i.val<2 then T v else conj (T v))=if i.val<2 then S else conj S := by
      by_cases h:i.val<2 <;> simp [h,S,map_sum]
    unfold quadTerm
    rw [←Finset.prod_univ_sum (fun _ : Fin 4=>U) (fun i v=>if i.val<2 then T v else conj (T v))]
    simp_rw [hi]
    rw [Fin.prod_univ_four]
    simp only [show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
      show ¬((2:Fin 4):ℕ)<2 by decide,show ¬((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false]
    push_cast
    calc _=(S*conj S)^2 := by ring
         _=_ := by rw [Complex.mul_conj'];ring
  have hp' : (∑ x ∈ A,quadTerm T x).re=‖S‖^4 := by rw [hp]; rfl
  rw [←he,←hp']
  unfold piece
  rw [← Complex.add_re, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro x _;by_cases h:pairwise x <;>simp [h]

def sample (p : Quad K→Prop) (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) : ℝ :=
   (∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w∈(Mi.V K r).filter (fun w=>IsCoprime w c),
     piece p (atom ψ f b a H r ds u c w) a H)/(Fintype.card K:ℝ)^(4*(a+H)+r+j)
theorem K4_split (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (r j:ℕ) :
   DSWMain.K4 ψ f b a H ds r j = sample (fun x=>¬pairwise x) ψ f b a H ds r j + sample pairwise ψ f b a H ds r j := by
  unfold DSWMain.K4 sample
  simp only [trueRowSplit,Finset.sum_add_distrib,add_div]

def shell (p:Quad K→Prop) (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (I:Finset ℕ) (j:ℕ) : ℝ :=
  ∑ r∈I,(sample p ψ f b a H ds r j-sample p ψ f b a H ds r (j+1))



theorem shell_split (ψ:K→ℂ) (f:K[X]→ℂ) (b:K→ℂ) (a H:ℕ) (ds:Multiset ℕ) (I:Finset ℕ) (j:ℕ) :
  (∑ r∈I,(DSWMain.K4 ψ f b a H ds r j-DSWMain.K4 ψ f b a H ds r (j+1))) =
   shell (fun x=>¬pairwise x) ψ f b a H ds I j+shell pairwise ψ f b a H ds I j := by
  unfold shell
  rw [← sum_add_distrib]
  apply sum_congr rfl;intro r _;rw [K4_split,K4_split];ring
end DSWSharedReal
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakUnits
namespace BreachPort
section
-- WeakUnits
open Finset Polynomial
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]




theorem residue_numerator (ψ : K→ℂ) (c D U Z : Polynomial K)
    (hc : c ≠ 0) (hD : IsCoprime D c) (h : c ∣ D*U-Z) :
    let s := (Mi.V K c.natDegree).filter (fun w => IsCoprime w c)
    (∑ w ∈ s, Mi.E ψ c (w*U)) = ∑ w ∈ s, Mi.E ψ c (w*Z) := by
  classical
  obtain ⟨B,W,hBW⟩ := hD
  have hB : IsCoprime B c := ⟨D,W,by simpa [mul_comm] using hBW⟩
  have hD' : IsCoprime D c := ⟨B,W,hBW⟩
  have e : c ∣ B*D-1 := Seat6ReducedResidue.div_bezout B D W c hBW
  have hr (t : Polynomial K) : IsCoprime (t % c) c ↔ IsCoprime t c := by
    rw [EuclideanDomain.mod_eq_sub_mul_div]
    simp
  have mem (v w : Polynomial K) (hv : IsCoprime v c)
      (hw : w ∈ (Mi.V K c.natDegree).filter (fun w => IsCoprime w c)) :
      (v*w) % c ∈ (Mi.V K c.natDegree).filter (fun w => IsCoprime w c) := by
    apply mem_filter.mpr
    exact ⟨Mi.memV.mpr (by rw [←degree_eq_natDegree hc];exact degree_mod_lt _ hc),
      (hr _).mpr (hv.mul_left (mem_filter.mp hw).2)⟩
  have deg (w : Polynomial K) (hw : w ∈ (Mi.V K c.natDegree).filter (fun w => IsCoprime w c)) :
      w.degree < c.degree := by
    rw [degree_eq_natDegree hc];exact Mi.memV.mp (mem_filter.mp hw).1
  dsimp only
  symm
  refine sum_bij' (fun w _ => (D*w) % c) (fun w _ => (B*w) % c)
    (fun w hw => mem D w hD' hw) (fun w hw => mem B w hB hw)
    (fun w hw => Seat6ReducedResidue.mul_rem_cancel B D w c hc (deg _ hw) e)
    (fun w hw => Seat6ReducedResidue.mul_rem_cancel D B w c hc (deg _ hw) (mul_comm B D ▸ e)) ?_
  intro w _
  unfold Mi.E
  have h1 : ((D*w) % c*U) % c=((D*w)*U) % c := by
    symm; apply Polynomial.mod_eq_of_dvd_sub
    convert dvd_mul_of_dvd_left (Seat6ReducedResidue.remainder_diff (D*w) c) U using 1 <;> ring
  rw [h1]
  have h2 : ((D*w)*U) % c=(w*Z) % c := by
    apply Polynomial.mod_eq_of_dvd_sub
    convert dvd_mul_of_dvd_right h w using 1 <;> ring
  rw [h2]

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakRealRow
namespace BreachPort
section
-- WeakRealRow
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def invC (A c : Polynomial K) : Polynomial K :=
  if h : IsCoprime A c then (Classical.choose h) % c else 0

theorem invC_ok {A c : Polynomial K} (h : IsCoprime A c) : c ∣ A*invC A c-1 := by
  let B := Classical.choose h
  let W := Classical.choose (Classical.choose_spec h)
  have hBW : B*A+W*c=1 := Classical.choose_spec (Classical.choose_spec h)
  have h1 : c ∣ A*B-1 := Seat6ReducedResidue.div_bezout A B W c (by simpa only [mul_comm B A] using hBW)
  have h2 := dvd_mul_of_dvd_right (Seat6ReducedResidue.remainder_diff B c) A
  rw [invC,dif_pos h]
  convert dvd_sub h1 h2 using 1 <;> dsimp [B] <;> ring

theorem inverse_selection (A c : Polynomial K) (r : ℕ) (hm : c.Monic) (hd : c.natDegree=r)
    (F : Polynomial K→ℂ) :
    (∑ z ∈ (Mi.V K r).filter (fun z => c ∣ A*z-1), F z) =
       if IsCoprime A c then F (invC A c) else 0 := by
  classical
  by_cases h : IsCoprime A c
  · rw [if_pos h]
    have hi : invC A c ∈ Mi.V K r := by
      rw [←hd,Mi.memV,←degree_eq_natDegree hm.ne_zero,invC,dif_pos h]
      exact degree_mod_lt _ hm.ne_zero
    have he : (Mi.V K r).filter (fun z => c ∣ A*z-1) = {invC A c} := by
      ext z
      rw [mem_singleton,mem_filter]
      constructor
      · rintro ⟨hz,he⟩
        have h0 : c ∣ A*(z-invC A c) := by
          convert dvd_sub he (invC_ok h) using 1 <;> ring
        have eq := Polynomial.mod_eq_of_dvd_sub (h.symm.dvd_of_dvd_mul_left h0)
        have H (y : Polynomial K) (hy : y∈Mi.V K r) : y % c=y := by
          apply (Polynomial.mod_eq_self_iff hm.ne_zero).mpr
          simpa [degree_eq_natDegree hm.ne_zero,hd] using Mi.memV.mp hy
        simpa only [H _ hz,H _ hi] using eq
      · rintro rfl; exact ⟨hi,invC_ok h⟩
    rw [he,sum_singleton]
  · rw [if_neg h]
    apply sum_eq_zero
    intro z hz
    obtain ⟨w,hw⟩ := (mem_filter.mp hz).2
    exfalso
    apply h
    exact ⟨z,-w,by linear_combination hw⟩

def rowweight (f : Polynomial K→ℂ) (b : K→ℂ) (H : ℕ) (ds : Multiset ℕ)
    (v : Polynomial K×Polynomial K) : ℂ :=
  if IsCoprime v.2 v.1 ∧ Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1 = ds
    then Seat6PrimitiveRow.W f v.1 * b (v.2.coeff (H-1)) else 0

def rowphase (ψ : K→ℂ) (θ u c w : Polynomial K) (v : Polynomial K×Polynomial K) :=
  if IsCoprime v.1 c then
    Mi.E ψ v.1 (θ*u*v.2) * Mi.E ψ c (w*v.2*invC v.1 c) else 0

theorem primitive_row (ψ : K→ℂ) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : Polynomial K) (hc : c∈Mi.M K r) :
    Seat6ExactRow.prim ψ f b a H r ds u c w =
    ∑ v ∈ (Mi.M K a) ×ˢ (Mi.V K H).erase 0,
       rowweight f b H ds v * rowphase ψ (X^(a-H)) u c w v := by
  obtain ⟨hm,hd⟩ := Mi.miff.mp hc
  rw [sum_product]
  unfold Seat6ExactRow.prim
  apply sum_congr rfl;intro A _
  apply sum_congr rfl;intro t _
  simp only [Seat6PrimitiveRow.term, rowweight, rowphase,
    inverse_selection A c r hm hd]
  by_cases h : IsCoprime t A <;> by_cases h' : Squarefree A ∧ Seat6PrimitiveRow.dt A = ds <;>
      by_cases h'' : IsCoprime A c <;> simp [h,h',h'',mul_assoc]

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakScale
namespace BreachPort
section
-- WeakScale
open Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak

theorem scale (q Z A T L : ℝ) (a H r j : ℕ) (hq : 1≤q) (hA : 0≤A) (hT : 0≤T)
    (hL : 2≤L) (hA' : A≤L^2) (hT' : T≤L)
    (h : Z*q^(min j (4*H)) ≤ (q^(4*(a+H)) + q^(min j (4*H))*(q^a*T)^4)*(q^r*A)) :
    Z/q^(4*(a+H)+r) ≤ L^7*(1/q^j + 1/q^(4*H)) := by
  let l := min j (4*H)
  have qp : 0<q := by linarith
  have lp : 0<L := by linarith
  have h1 : (1:ℝ)≤L^4 := one_le_pow₀ (show 1≤L by linarith)
  have h2 : L^2≤L^6 := by
    calc L^2 ≤ L^2 * L^4 := le_mul_of_one_le_right (by positivity) h1
         _ = _ := by ring
  have h3 : 2*L^6 ≤ L^7 := by
    calc _ ≤ L*L^6 := by gcongr
         _ = _ := by ring
  have hq0 := pow_pos qp l
  have hb : 1/q^l ≤ 1/q^j+1/q^(4*H) := by
    dsimp [l]
    rcases le_total j (4*H) with hh|hh
    · rw [min_eq_left hh]; exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ (((q^(4*(a+H)) + q^l*(q^a*T)^4)*(q^r*A))/q^l)/q^(4*(a+H)+r) :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hq0).mpr h) (by positivity)
    _ = A*(1/q^l+T^4/q^(4*H)) := by
      rw [pow_add,show 4*(a+H)=a*4+4*H by omega,pow_add,pow_mul]
      field_simp
      <;> ring
    _ = A*(1/q^l) + (A*T^4)*(1/q^(4*H)) := by ring
    _ ≤ L^6*(1/q^l) + L^6*(1/q^(4*H)) := by
      gcongr
      · exact hA'.trans h2
      · calc
          _ ≤ L^2*L^4 := by gcongr
          _ = _ := by ring
    _ ≤ L^6*(1/q^j+1/q^(4*H)) + L^6*(1/q^j+1/q^(4*H)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    _ = (2*L^6)*(1/q^j+1/q^(4*H)) := by ring
    _ ≤ _ := by gcongr



theorem choose_loss {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (m : ℕ) (ε : ℝ) (hε : 0<ε) :
    let q : ℝ := Fintype.card K
    ∃ k : ℕ, 0<k ∧ ∀ᶠ n : ℕ in atTop,
      let L : ℝ := q ^ (ε/7*(n:ℝ))
      2 ≤ L ∧ 2 * primeConstant m ≤ L ∧ L^7=q^(ε*(n:ℝ)) ∧
      ∀ d : ℕ, d≤ 5*n → ((d:ℝ)+1)^(Fintype.card K^k)*(2:ℝ)^(d/k) ≤ L := by
  let q : ℝ := Fintype.card K
  let c : ℝ := ε/7
  have hcp : 0<c := by dsimp [c];positivity
  have hqn : 2≤Fintype.card K := Fintype.one_lt_card
  have hq : 1<q := by dsimp [q];exact_mod_cast (show 1<Fintype.card K from hqn)
  obtain ⟨k,hk,hk'⟩ := tau_uniform (K:=K) c hcp 5
  have grows : Tendsto (fun n :ℕ => q^(c*(n:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one q hq).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hcp)
  refine ⟨k,hk,?_⟩
  filter_upwards [hk',grows.eventually_ge_atTop 2,grows.eventually_ge_atTop (2*primeConstant m)] with n h h1 h2
  refine ⟨h1,h2,?_,h⟩
  change (q^(c*(n:ℝ)))^7 = q^(ε*(n:ℝ))
  rw [←Real.rpow_natCast (q^(c*(n:ℝ))) 7,←Real.rpow_mul (by linarith : 0≤q)]
  congr 1
  dsimp [c]
  ring
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakWindowOrth
namespace BreachPort
section
-- WeakWindowOrth





open Finset Polynomial
namespace WeakWindowOrth
noncomputable section
variable {K : Type} [Field K] [Fintype K]
def val {k : ℕ} (x : Fin k → K) := ∑ i, C (x i) * X ^ i.val

lemma val_inj (k : ℕ) : Function.Injective (val (K:=K) (k:=k)) := by
  have ha (x : Fin k → K) (i : Fin k) : (val x).coeff i.val = x i := by
    rw [val, finsetSum_coeff, sum_eq_single i]
    · simp [coeff_C_mul_X_pow]
    · intro b _ hb
      exact (coeff_C_mul_X_pow _ _ _).trans (if_neg fun h => hb (Fin.ext h.symm))
    · simp
  intro x y h
  funext i
  rw [← ha x i, h, ha]

lemma free (D p : Polynomial K) (hD : D.Monic) (hp : p.natDegree < D.natDegree) :
    p % D = p := by
  apply (Polynomial.mod_eq_self_iff hD.ne_zero).mpr
  rw [degree_eq_natDegree hD.ne_zero]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)

lemma avg (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hn : ∀ x, ‖ψ x‖ = 1) (hex : ∃ x, ψ x ≠ 1)
    (D P : Polynomial K) (hD : D.Monic) (hP : P ≠ 0) (hdeg : P.natDegree < D.natDegree)
    (k : ℕ) :
    (∑ x : Fin k → K, ψ (((val x * P) % D).coeff (D.natDegree-1))) /
      (Fintype.card K : ℂ)^k =
      if P.natDegree + k < D.natDegree then 1 else 0 := by
  classical
  have hz : ψ 0 = 1 := by
    have h : ψ 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    exact mul_left_cancel₀ h (by simpa only [add_zero, mul_one] using (ha 0 0).symm)
  split_ifs with hk
  · have hv (x : Fin k → K) : ψ (((val x * P) % D).coeff (D.natDegree-1)) = 1 := by
      by_cases hk0 : k = 0
      · subst k
        simp [val,hz]
      have hl : (val x).natDegree ≤ k-1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans ?_
        rw [natDegree_X_pow]
        omega
      have hl' := natDegree_mul_le (p:=val x) (q:=P)
      rw [free _ _ hD (by omega), coeff_eq_zero_of_natDegree_lt (by omega), hz]
    simp only [hv, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_pow]
    exact div_self (pow_ne_zero k (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
  · obtain ⟨z,hz'⟩ := hex
    let i : Fin k := ⟨D.natDegree - 1 - P.natDegree, by omega⟩
    let c := z / P.leadingCoeff
    let y : Fin k → K := fun b => if b = i then c else 0
    have hy : val y = C c * X ^ i.val := by
      rw [val, sum_eq_single i]
      · simp [y]
      · intro b _ hb
        simp [y,hb]
      · simp
    have hi : (X ^ i.val * P).natDegree = D.natDegree - 1 := by
      rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hP, natDegree_X_pow]
      dsimp [i]
      omega
    have htop : ((val y * P % D).coeff (D.natDegree-1)) = z := by
      rw [hy, mul_assoc, free _ _ hD ((natDegree_C_mul_le _ _).trans_lt (by omega)),
        coeff_C_mul, ← hi, coeff_natDegree, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]
      exact div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hP)
    let f := fun x : Fin k → K => ψ (((val x * P) % D).coeff (D.natDegree-1))
    have hf (x : Fin k → K) : f (x + y) = f x * ψ z := by
      have hval : val (x+y) = val x + val y := by
        simp only [val, Pi.add_apply, map_add, add_mul, sum_add_distrib]
      unfold f
      rw [hval, add_mul, Polynomial.add_mod, coeff_add, htop, ha]
    have hsum : (∑ x, f x) * ψ z = ∑ x, f x := by
      rw [sum_mul]
      simp only [← hf]
      exact Equiv.sum_comp (Equiv.addRight y) f
    have hzero : (∑ x, f x) = 0 := by
      by_contra h
      exact hz' (mul_left_cancel₀ h (by rw [hsum, mul_one]))
    exact (congrArg (fun u : ℂ => u / (Fintype.card K : ℂ)^k) hzero).trans (zero_div _)
end
end WeakWindowOrth
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTuple
namespace BreachPort
section
-- WeakTuple
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
abbrev Rows (K : Type) [Field K] := Fin 4 → (Polynomial K × Polynomial K)
def signed (i : Fin 4) (t : Polynomial K) := if i.val < 2 then t else -t
def prodD (x : Rows K) := ∏ i, (x i).1
def num4 (x : Rows K) := ∑ i, signed i (x i).2 * ∏ k ∈ univ.erase i, (x k).1
def window (D Z : Polynomial K) (j : ℕ) : Prop :=
  Z % D = 0 ∨ (Z % D).natDegree + j < D.natDegree

theorem avg_window (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (D P : Polynomial K) (hD : D.Monic) (j : ℕ) :
    (∑ u ∈ Mi.V K j, Mi.E ψ D (u*P)) =
      if window D P j then (Fintype.card K : ℂ)^j else 0 := by
  classical
  have eq (u : Polynomial K) : Mi.E ψ D (u*P)=Mi.E ψ D (u*(P % D)) := by
    unfold Mi.E
    rw [Polynomial.mul_mod u P D,Polynomial.mul_mod u (P % D) D,(Polynomial.mod_eq_self_iff hD.ne_zero).mpr (degree_mod_lt P hD.ne_zero)]
  simp_rw [eq]
  by_cases hp : P % D=0
  · simp [window,hp,Mi.E,char_zero ψ ha hn,Mi.cardV]
  · have hdeg : (P % D).natDegree<D.natDegree := by
      have h := degree_mod_lt P hD.ne_zero
      rw [degree_eq_natDegree hp,degree_eq_natDegree hD.ne_zero] at h
      exact WithBot.coe_lt_coe.mp h
    have G := WeakWindowOrth.avg ψ ha hn hne D (P % D) hD hp hdeg j
    have hq : (Fintype.card K:ℂ)^j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    have ge := (div_eq_iff hq).mp G
    change (∑ u ∈ (univ : Finset (Fin j → K)).image WeakWindowOrth.val, _) = _
    rw [sum_image (WeakWindowOrth.val_inj j).injOn]
    simpa [window,hp,Mi.E,ite_mul] using ge

lemma E_neg (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (D P : Polynomial K) :
    Mi.E ψ D (-P) = conj (Mi.E ψ D P) := by
  apply mul_left_cancel₀ (a:=Mi.E ψ D P) (norm_ne_zero_iff.mp (by unfold Mi.E;rw [hn];norm_num))
  rw [← Mi.eadd ψ ha,add_neg_cancel,Complex.mul_conj']
  simp [Mi.E,char_zero ψ ha hn,hn]

theorem four_expand (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (s : Finset (Polynomial K × Polynomial K))
    (hm : ∀ v∈s, v.1.Monic) (θ : Polynomial K) :
    (∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s), Mi.E ψ (prodD x) (θ*num4 x)) =
      ((‖∑ v ∈ s, Mi.E ψ v.1 (θ*v.2)‖^4:ℝ):ℂ) := by
  classical
  let S : ℂ := ∑ v ∈ s, Mi.E ψ v.1 (θ*v.2)
  have f (i : Fin 4) : (∑ v ∈ s, Mi.E ψ v.1 (θ*signed i v.2)) =
      if i.val<2 then S else conj S := by
    by_cases hi : i.val<2
    · simp [signed,hi,S]
    · simp only [signed,hi,if_false,mul_neg,E_neg ψ ha hn,map_sum,S]
  calc
    _ = ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s),
         ∏ i, Mi.E ψ (x i).1 (θ*signed i (x i).2) := by
      apply sum_congr rfl
      intro x hx
      exact (common_phase ψ ha hn (fun i => (x i).1) (fun i => signed i (x i).2)
        (fun i => hm _ (Fintype.mem_piFinset.mp hx i)) θ).symm
    _ = ∏ i : Fin 4, (if i.val<2 then S else conj S) := by
      rw [← Finset.prod_univ_sum (fun _ : Fin 4 => s) (fun i (v : Polynomial K × Polynomial K) => Mi.E ψ v.1 (θ*signed i v.2))]; simp_rw [f]
    _ = _ := by
      change _ = ((‖S‖^4:ℝ):ℂ)
      rw [Fin.prod_univ_four]
      simp only [show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
        show ¬((2:Fin 4):ℕ)<2 by decide, show ¬((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false]
      push_cast
      calc
        _ = (S*conj S)^2 := by ring
        _ = _ := by rw [Complex.mul_conj'];ring

theorem four_count (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (s : Finset (Polynomial K × Polynomial K))
    (hm : ∀ v∈s, v.1.Monic) (θ : Polynomial K) (j : ℕ) :
    let B := Fintype.piFinset (fun _ : Fin 4 => s)
    let q : ℝ := Fintype.card K
    ((B.filter (fun x => window (prodD x) (θ*num4 x) j)).card:ℝ)*q^j =
      ∑ u ∈ Mi.V K j, ‖∑ v ∈ s, Mi.E ψ v.1 (θ*u*v.2)‖^4 := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 4 => s)
  have hD (x : Rows K) (hx : x∈B) : (prodD x).Monic :=
    monic_prod_of_monic _ _ (fun i _ => hm _ (Fintype.mem_piFinset.mp hx i))
  have hc : (((B.filter (fun x => window (prodD x) (θ*num4 x) j)).card : ℂ) *
      (Fintype.card K:ℂ)^j) =
      ∑ u ∈ Mi.V K j, ((‖∑ v ∈ s, Mi.E ψ v.1 (θ*u*v.2)‖^4:ℝ):ℂ) := by
    calc
      _ = ∑ x ∈ B, (if window (prodD x) (θ*num4 x) j then (Fintype.card K:ℂ)^j else 0) := by
        rw [←Finset.sum_filter]; simp
      _ = ∑ x ∈ B, ∑ u ∈ Mi.V K j, Mi.E ψ (prodD x) (u*(θ*num4 x)) :=
        sum_congr rfl (fun x hx => (avg_window ψ ha hn hne _ _ (hD x hx) j).symm)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        simpa only [mul_assoc,mul_left_comm, mul_comm] using four_expand ψ ha hn s hm (θ*u)
  dsimp only
  change ((B.filter (fun x => window (prodD x) (θ*num4 x) j)).card : ℝ) * (Fintype.card K:ℝ)^j = _
  norm_cast at hc ⊢

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakTerminal
namespace BreachPort
section
-- WeakTerminal
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def tauN (q d k : ℕ) := (d+1)^(q^k)*2^(d/k)

def kernel (ψ : K→ℂ) (r : ℕ) (D Z : Polynomial K) :=
  ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
     ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*Z)



theorem nonzero_terminal (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (a H r j k m d : ℕ)
    (hH : 0<H) (hle : H≤a) (hk : 0<k)
    (den : Finset (Polynomial K)) (hden : den ⊆ Mi.M K a)
    (W : Rows K→ℂ) (hW : ∀ x, ‖W x‖≤1)
    (hm : ∀ x ∈ Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H),
      (normalizedFactors (prodD x)).toFinset.card ≤ m)
    (hd : ∀ x ∈ Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H), (num4 x).natDegree ≤ d) :
    let B := Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)
    let q : ℝ := Fintype.card K
    let θ : Polynomial K := X^(a-H)
    let j' := min j (4*H)
    let T : ℝ := tauN (Fintype.card K) d k
    let T' : ℝ := tauN (Fintype.card K) (a-H+j') k
    ‖∑ x ∈ B.filter (fun x => num4 x ≠ 0 ∧ window (prodD x) (θ*num4 x) j),
        W x * kernel ψ r (prodD x) (num4 x)‖ * q^j' ≤
       (q^(4*(a+H))+q^j'*(q^a*T')^4) * (q^r*(2*T)*primeConstant m) := by
  classical
  let q : ℝ := Fintype.card K
  let s := den ×ˢ Mi.V K H
  let B := Fintype.piFinset (fun _ : Fin 4 => s)
  let θ : Polynomial K := X^(a-H)
  let l := min j (4*H)
  let T : ℝ := tauN (Fintype.card K) d k
  let T' : ℝ := tauN (Fintype.card K) (a-H+l) k
  let C := q^r*(2*T)*primeConstant m
  let G := B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j)
  let F := B.filter (fun x => window (prodD x) (θ*num4 x) l)
  have hp : ∀ v ∈ s, v.1.Monic := fun v hv => (Mi.miff.mp (hden (mem_product.mp hv).1)).1
  have hh (x : Rows K) (hx : x∈B) : (prodD x).Monic :=
    monic_prod_of_monic _ _ (fun i _ => hp _ (Fintype.mem_piFinset.mp hx i))
  have hc : 0≤C := by
    have hpc : 0≤primeConstant m := tsum_nonneg (fun i => by positivity)
    dsimp [C,T,q];positivity
  have sub : G⊆F := by
    intro x hx
    obtain ⟨mem,_,hw⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem,?_⟩
    exact hw.elim Or.inl fun h => Or.inr ((Nat.add_le_add_left (min_le_left _ _) _).trans_lt h)
  have point (x : Rows K) (hx : x∈G) : ‖W x*kernel ψ r (prodD x) (num4 x)‖ ≤ C := by
    obtain ⟨mem,h0,_⟩ := mem_filter.mp hx
    have hz := ramanujan_bound ψ ha hn hne _ _ (hh x mem).ne_zero h0 r k m hk (hm x mem)
    have hτ : tauN (Fintype.card K) (num4 x).natDegree k ≤ tauN (Fintype.card K) d k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.succ_le_succ (hd x mem)) _)
        (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_right (hd x mem)))
    have hpc : 0≤primeConstant m := tsum_nonneg (fun i => by positivity)
    rw [norm_mul]
    calc
      _ ≤ ‖kernel ψ r (prodD x) (num4 x)‖ := mul_le_of_le_one_left (norm_nonneg _) (hW x)
      _ ≤ _ := hz.trans (by
        change q^r*(2*(tauN (Fintype.card K) (num4 x).natDegree k:ℝ))*primeConstant m ≤ C
        dsimp [C,T]
        gcongr)
  have sumle : ‖∑ x ∈ G, W x*kernel ψ r (prodD x) (num4 x)‖ ≤ (F.card:ℝ)*C := by
    calc
      _ ≤ ∑ x ∈ G, ‖W x*kernel ψ r (prodD x) (num4 x)‖ := norm_sum_le _ _
      _ ≤ ∑ _x ∈ G, C := sum_le_sum point
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) hc
  have c4 := four_count ψ ha hn hne s hp θ l
  have shell := fourth_infinity_bound ψ ha hn hne a H l k hH hle hk den hden
  have cnt : (F.card:ℝ)*q^l ≤ q^(4*(a+H))+q^l*(q^a*T')^4 := by
    change (F.card:ℝ)*q^l = _ at c4
    rw [c4]
    simpa only [s,θ,sum_product,q,T',tauN] using shell
  change _*q^l ≤ _*C
  calc
    _ ≤ ((F.card:ℝ)*C)*q^l := mul_le_mul_of_nonneg_right sumle (by dsimp[q];positivity)
    _ = ((F.card:ℝ)*q^l)*C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right cnt hc

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakFinal
namespace BreachPort
section
-- WeakFinal
open Polynomial Finset UniqueFactorizationMonoid Filter
open scoped Classical Topology
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem true_polydegree (den : Finset (Polynomial K)) (a H n : ℕ) (h : den ⊆ Mi.M K a)
    (ha : a≤n) (hH : H≤a) (x : Rows K)
    (hx : x ∈ Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)) : (num4 x).natDegree≤4*n := by
  classical
  apply natDegree_sum_le_of_forall_le
  intro i _
  have hrow (u : Fin 4) := mem_product.mp (Fintype.mem_piFinset.mp hx u)
  have hA (u : Fin 4) : (x u).1.natDegree≤n := (Mi.miff.mp (h (hrow u).1)).2.trans_le ha
  have ht : (signed i (x i).2).natDegree≤n := by
    have ht0 := Mi.memV.mp (hrow i).2
    by_cases hz : (x i).2=0
    · simp [signed,hz]
    · rw [degree_eq_natDegree hz] at ht0
      have h' : (x i).2.natDegree<H := WithBot.coe_lt_coe.mp ht0
      by_cases si : i.val<2 <;> simp only [signed,si,ite_true,ite_false,natDegree_neg] <;> omega
  have hpr : (∏ k ∈ univ.erase i, (x k).1).natDegree≤3*n := by
    refine (natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ (univ.erase i), n := sum_le_sum (fun k _ => hA k)
      _ = 3*n := by simp [card_erase_of_mem (mem_univ i)]
  exact (natDegree_mul_le ..).trans (by omega)

theorem weak_offdiag_uniform (ψ : K→ℂ) (hadd : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hnorm : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (κ ε : ℝ) (hκ : 0<κ) (hε : 0<ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a H r j : ℕ, 0<H → H≤a → a≤n →
    ∀ ds : Multiset ℕ, (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    let den := (Mi.M K a).filter (fun A => Squarefree A ∧ Seat6PrimitiveRow.dt A=ds)
    let B := Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)
    let q : ℝ := Fintype.card K
    ∀ W : Rows K→ℂ, (∀ x, ‖W x‖≤1) →
     ‖∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (X^(a-H)*num4 x) j),
       W x*kernel ψ r (prodD x) (num4 x)‖ / q^(4*(a+H)+r)
       ≤ q^(ε*(n:ℝ))*(1/q^j+1/q^(4*H)) := by
  classical
  let q : ℝ := Fintype.card K
  obtain ⟨M,hM⟩ := exists_nat_gt (1/κ)
  have hM' : 1≤κ*(M:ℝ) := by have g:=(div_lt_iff₀ hκ).mp hM;nlinarith
  obtain ⟨k,hk,hev⟩ := choose_loss (K:=K) (4*M) ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N,hN⟩ := hev
  refine ⟨max N 1,?_⟩
  intro n hn a H r j hH hHa han ds hd
  dsimp only
  intro W hW
  let den := (Mi.M K a).filter (fun A => Squarefree A ∧ Seat6PrimitiveRow.dt A=ds)
  let B := Fintype.piFinset (fun _ : Fin 4 => den ×ˢ Mi.V K H)
  let L := q^(ε/7*(n:ℝ))
  let d := 4*n
  let l := min j (4*H)
  let T : ℝ := tauN (Fintype.card K) d k
  let T' : ℝ := tauN (Fintype.card K) (a-H+l) k
  obtain ⟨hL,hC,hleq,hτ⟩ := hN n (le_trans (le_max_left _ _) hn)
  have hden : den ⊆ Mi.M K a := filter_subset _ _
  have hz := nonzero_terminal ψ hadd hnorm hne a H r j k (4*M) d hH hHa hk den hden W hW
  have hsup (x : Rows K) (hx : x ∈ B) : (normalizedFactors (prodD x)).toFinset.card ≤ 4*M := by
    have g (i : Fin 4) := mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1
    have hh (i : Fin 4) := Mi.miff.mp (g i).1
    apply prod_factors_length (fun i => (x i).1) (fun i => (hh i).1.ne_zero)
    intro i
    have de : (normalizedFactors (x i).1).map natDegree=ds := (g i).2.2
    have e : ds.sum=(x i).1.natDegree := by rw [←de,sum_natDegree_normalizedFactors]
    have hc := length_bound ds κ n M (by omega) hκ hM' hd (e.trans_le ((hh i).2.trans_le han))
    rwa [←de,Multiset.card_map] at hc
  specialize hz hsup (true_polydegree den a H n hden han hHa)
  have hT (e : ℕ) (he : e≤5*n) : (tauN (Fintype.card K) e k:ℝ) ≤ L := by
    simpa [tauN,L,q] using hτ e he
  have hT' : T'≤L := hT _ (by dsimp [l];omega)
  have hT0 : 0≤T := by dsimp [T];positivity
  have hT1 : T≤L := hT _ (by dsimp [d];omega)
  have cp : 0≤primeConstant (4*M) := tsum_nonneg fun i => by positivity
  have hA : 2*T*primeConstant (4*M) ≤ L^2 := by
    calc _ = T*(2*primeConstant (4*M)) := by ring
         _ ≤ L*L := mul_le_mul hT1 hC (by positivity) (by linarith)
         _ = _ := by ring
  have hqn : 1≤Fintype.card K := Fintype.card_pos
  have hq : 1≤q := by dsimp [q]; exact_mod_cast hqn
  have hg := scale q _ (2*T*primeConstant (4*M)) T' L a H r j hq (by positivity) (by dsimp[T'];positivity)
    hL hA hT' (by simpa only [mul_assoc] using hz)
  rw [hleq] at hg
  exact hg
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakWeighted
namespace BreachPort
section
-- WeakWeighted
open Finset Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def pick4 (i : Fin 4) (z : ℂ) := if i.val<2 then z else conj z
def wt4 (wt : Polynomial K×Polynomial K → ℂ) (x : Rows K) := ∏ i, pick4 i (wt (x i))
def invNum (c : Polynomial K) (x : Rows K) :=
    ∑ i, signed i (x i).2 * invC (x i).1 c

lemma pick_mul (i : Fin 4) (z t : ℂ) : pick4 i (z*t)=pick4 i z*pick4 i t := by
  by_cases h : i.val<2 <;> simp [pick4,h]

theorem weighted_four (s : Finset (Polynomial K×Polynomial K)) (v : Polynomial K×Polynomial K→ℂ) :
    ((‖∑ z ∈ s, v z‖^4:ℝ):ℂ) =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s), ∏ i, pick4 i (v (x i)) := by
  classical
  let S := ∑ z ∈ s,v z
  have f (i : Fin 4) : (∑ z ∈ s,pick4 i (v z))=pick4 i S := by
    by_cases h : i.val<2 <;> simp [pick4,h,S,map_sum]
  rw [←Finset.prod_univ_sum (fun _ : Fin 4 => s) (fun i z => pick4 i (v z))]
  simp_rw [f]
  rw [Fin.prod_univ_four]
  simp only [pick4, show ((0:Fin 4):ℕ)<2 by decide, show ((1:Fin 4):ℕ)<2 by decide,
     show ¬ ((2:Fin 4):ℕ)<2 by decide, show ¬ ((3:Fin 4):ℕ)<2 by decide,ite_true,ite_false]
  change ((‖S‖^4:ℝ):ℂ)=_
  push_cast
  calc
    _ = (S*conj S)^2 := by rw [Complex.mul_conj'];ring
    _ = _ := by ring

theorem finite_char_sum (ψ : K → ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) {ι : Type*} (s : Finset ι) (v : ι → Polynomial K) (D : Polynomial K) :
    (∏ i ∈ s, Mi.E ψ D (v i)) = Mi.E ψ D (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Mi.E,char_zero ψ ha hn]
  | insert i s hi ih => simp [sum_insert hi,prod_insert hi,Mi.eadd ψ ha,ih]

theorem four_phase (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y) (hn : ∀ x, ‖ψ x‖=1)
    (wt : Polynomial K×Polynomial K → ℂ) (x : Rows K)
    (hm : ∀ i, (x i).1.Monic) (θ u c w : Polynomial K) :
    (∏ i, pick4 i (wt (x i)*rowphase ψ θ u c w (x i))) =
     if IsCoprime c (prodD x) then wt4 wt x *
       Mi.E ψ (prodD x) (θ*u*num4 x) * Mi.E ψ c (w*invNum c x) else 0 := by
  classical
  have all : IsCoprime c (prodD x) ↔ ∀ i, IsCoprime (x i).1 c := by
    rw [prodD,Fin.prod_univ_four]
    simp only [IsCoprime.mul_right_iff]
    constructor
    · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ i; fin_cases i <;> first | exact h0.symm | exact h1.symm | exact h2.symm | exact h3.symm
    · intro h;exact ⟨⟨⟨(h 0).symm,(h 1).symm⟩,(h 2).symm⟩,(h 3).symm⟩
  by_cases h : ∀ i, IsCoprime (x i).1 c
  · rw [if_pos (all.mpr h)]
    have hfac (i : Fin 4) :
        pick4 i (wt (x i)*rowphase ψ θ u c w (x i)) =
          pick4 i (wt (x i)) *
            Mi.E ψ (x i).1 (θ*u*signed i (x i).2) *
              Mi.E ψ c (w*(signed i (x i).2*invC (x i).1 c)) := by
      simp only [rowphase,if_pos (h i),pick_mul]
      by_cases hi : i.val<2
      · simp [signed,pick4,hi,mul_assoc]
      · simp [signed,pick4,hi,mul_neg,neg_mul,mul_assoc,E_neg ψ ha hn]
    simp_rw [hfac]
    rw [prod_mul_distrib,prod_mul_distrib,common_phase ψ ha hn _ _ hm,
      finite_char_sum ψ ha hn]
    simp only [wt4,num4,prodD,invNum,mul_sum]
  · rw [if_neg (fun h' => h (all.mp h'))]
    obtain ⟨i,hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (mem_univ i)
    simp [rowphase,hi,pick4]

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakMomentLink
namespace BreachPort
section
-- WeakMomentLink
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
def denA (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : ℕ) (ds : Multiset ℕ) :=
  (Mi.M K a).filter (fun A => Squarefree A ∧ Seat6PrimitiveRow.dt A=ds)
def wtA (f : Polynomial K → ℂ) (b : K→ℂ) (H : ℕ) (ds : Multiset ℕ) (v : Polynomial K×Polynomial K) :=
  if v.2=0 then 0 else rowweight f b H ds v

theorem prim_actual (ψ : K→ℂ) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r : ℕ)
    (ds : Multiset ℕ) (u c w : Polynomial K) (hc : c∈Mi.M K r) :
    Seat6ExactRow.prim ψ f b a H r ds u c w =
    ∑ v ∈ (denA K a ds) ×ˢ Mi.V K H,
       wtA f b H ds v * rowphase ψ (X^(a-H)) u c w v := by
  classical
  rw [primitive_row ψ f b a H r ds u c w hc]
  simp only [sum_product]
  rw [denA,Finset.sum_filter]
  apply sum_congr rfl; intro A hA
  by_cases h : Squarefree A ∧ Seat6PrimitiveRow.dt A = ds
  · rw [if_pos h]
    let g (t : Polynomial K) := wtA f b H ds (A,t) * rowphase ψ (X^(a-H)) u c w (A,t)
    have e := add_sum_erase (Mi.V K H) g (Mi.memV.mpr (show (0:Polynomial K).degree<H by simp))
    calc
      _ = ∑ t ∈ (Mi.V K H).erase 0, g t := by
        apply sum_congr rfl;intro t ht;simp [g,wtA,(mem_erase.mp ht).1]
      _ = _ := by simpa [g,wtA] using e
  · rw [if_neg h]
    apply sum_eq_zero; intro t _
    simp [rowweight,h]

def cfreq (ψ : K→ℂ) (r : ℕ) (D Z : Polynomial K) :=
  ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c D),
    ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*Z)

set_option maxHeartbeats 800000 in
theorem fixed_tuple (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1)
    (W : ℂ) (x : Rows K) (hm : ∀ i,(x i).1.Monic) (θ : Polynomial K) (r j : ℕ) :
    (∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
      if IsCoprime c (prodD x) then W * Mi.E ψ (prodD x) (θ*u*num4 x) * Mi.E ψ c (w*invNum c x) else 0) =
     (Fintype.card K:ℂ)^j *
       (if window (prodD x) (θ*num4 x) j then W*cfreq ψ r (prodD x) (num4 x) else 0) := by
  classical
  have hD : (prodD x).Monic := monic_prod_of_monic _ _ (fun i _ => hm i)
  have hc (u : Polynomial K) :
    (∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
      if IsCoprime c (prodD x) then W * Mi.E ψ (prodD x) (θ*u*num4 x) * Mi.E ψ c (w*invNum c x) else 0) =
       (W*Mi.E ψ (prodD x) (u*(θ*num4 x))) * cfreq ψ r (prodD x) (num4 x) := by
    rw [cfreq,mul_sum,sum_filter]
    apply sum_congr rfl;intro c cm
    by_cases g : IsCoprime c (prodD x)
    · simp only [g,ite_true,←mul_sum]
      rw [show θ*u*num4 x=u*(θ*num4 x) by ring]
      apply congrArg ((W*Mi.E ψ (prodD x) (u*(θ*num4 x))) * ·)
      have hi (i : Fin 4) : IsCoprime (x i).1 c :=
        (g.symm.of_isCoprime_of_dvd_left (Finset.dvd_prod_of_mem (fun t : Fin 4 => (x t).1) (Finset.mem_univ i)))
      have hz := numerator_congr (fun i => (x i).1) (fun i => invC (x i).1 c)
        (fun i => signed i (x i).2) c (fun i => invC_ok (hi i))
      have he := residue_numerator ψ c (prodD x) (invNum c x) (num4 x)
        (Mi.miff.mp cm).1.ne_zero g.symm hz
      simpa only [(Mi.miff.mp cm).2] using he
    · simp [g]
  simp_rw [hc, mul_right_comm W _ (cfreq ψ r (prodD x) (num4 x)),←mul_sum]
  rw [avg_window ψ ha hn hne _ _ hD j]
  split <;> simp [mul_comm]

set_option maxHeartbeats 800000 in
theorem primitive_expansion (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r j : ℕ)
    (ds : Multiset ℕ) :
    let s := denA K a ds ×ˢ Mi.V K H
    let W := wt4 (wtA f b H ds)
    let θ : Polynomial K := X^(a-H)
    (∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
       ((‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4:ℝ):ℂ)) =
       (Fintype.card K:ℂ)^j * ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s),
         if window (prodD x) (θ*num4 x) j then W x*cfreq ψ r (prodD x) (num4 x) else 0 := by
  classical
  let s := denA K a ds ×ˢ Mi.V K H
  let W := wt4 (wtA f b H ds)
  let θ : Polynomial K := X^(a-H)
  let B := Fintype.piFinset (fun _ : Fin 4 => s)
  have hm (x : Rows K) (hx : x∈B) (i : Fin 4) : (x i).1.Monic :=
    (Mi.miff.mp (mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp hx i)).1).1).1
  let V := Mi.V K j
  let M := Mi.M K r
  let U := fun c : Polynomial K => (Mi.V K r).filter (fun w => IsCoprime w c)
  let G := fun (x : Rows K) (u c w : Polynomial K) => if IsCoprime c (prodD x) then
    W x*Mi.E ψ (prodD x) (θ*u*num4 x)*Mi.E ψ c (w*invNum c x) else 0
  have hstep (u c w : Polynomial K) (hc : c∈M) :
      ((‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4:ℝ):ℂ) = ∑ x ∈ B, G x u c w := by
    rw [prim_actual ψ f b a H r ds u c w hc,weighted_four]
    apply sum_congr rfl;intro x hx
    exact four_phase ψ ha hn (wtA f b H ds) x (hm x hx) θ u c w
  calc
    _ = ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, ∑ x ∈ B, G x u c w :=
      sum_congr rfl (fun u _ => sum_congr rfl (fun c hc => sum_congr rfl (fun w _ => hstep u c w hc)))
    _ = ∑ x ∈ B, ∑ u ∈ V, ∑ c ∈ M, ∑ w ∈ U c, G x u c w := by
      simp_rw [sum_comm (s:=U _) (t:=B)]
      simp_rw [sum_comm (s:=M) (t:=B)]
      rw [sum_comm]
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl;intro x hx
      exact fixed_tuple ψ ha hn hne _ x (hm x hx) θ r j
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.WeakPass
namespace BreachPort
section
-- WeakPass
open Polynomial Finset
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem weight_abs (f : Polynomial K→ℂ) (b : K→ℂ) (H : ℕ) (ds : Multiset ℕ)
    (hf : ∀ v, ‖f v‖≤1) (hb : ∀ z, ‖b z‖≤1) (x : Rows K) : ‖wt4 (wtA f b H ds) x‖≤1 := by
  classical
  have hm (m : Multiset (Polynomial K)) : ‖(m.map f).prod‖ ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons v m ih =>
      simp only [Multiset.map_cons,Multiset.prod_cons,norm_mul]
      exact mul_le_one₀ (hf v) (norm_nonneg _) ih
  unfold wt4
  rw [norm_prod]
  apply Finset.prod_le_one₀
  · intro i _; exact norm_nonneg _
  · intro i _
    have ht : ‖wtA f b H ds (x i)‖ ≤ 1 := by
      unfold wtA rowweight
      split
      · simp
      · split
        · rw [norm_mul];exact mul_le_one₀ (hm _) (norm_nonneg _) (hb _)
        · simp
    by_cases hi : i.val<2 <;> simpa [pick4,hi] using ht

theorem exact_split (ψ : K→ℂ) (ha : ∀ x y, ψ (x+y)=ψ x*ψ y)
    (hn : ∀ x, ‖ψ x‖=1) (hne : ∃ x, ψ x≠1) (f : Polynomial K→ℂ) (b : K→ℂ) (a H r j : ℕ)
    (ds : Multiset ℕ) :
    let B := Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)
    let W := wt4 (wtA f b H ds)
    let θ : Polynomial K := X^(a-H)
    let V := fun (x : Rows K) => W x*kernel ψ r (prodD x) (num4 x)
    let q : ℝ := Fintype.card K
    (((∑ u ∈ Mi.V K j, ∑ c ∈ Mi.M K r, ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c),
       ‖Seat6ExactRow.prim ψ f b a H r ds u c w‖^4) / q^(4*(a+H)+r+j) : ℝ):ℂ) =
       ((∑ x ∈ B.filter (fun x => num4 x=0), V x) +
        (∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j), V x)) /
          (Fintype.card K:ℂ)^(4*(a+H)+r) := by
  classical
  let B := Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)
  let W := wt4 (wtA f b H ds)
  let θ : Polynomial K := X^(a-H)
  let V := fun x : Rows K => W x*kernel ψ r (prodD x) (num4 x)
  have hpiece :
      (∑ x ∈ B, if window (prodD x) (θ*num4 x) j then V x else 0) =
      (∑ x ∈ B.filter (fun x => num4 x=0), V x) +
      (∑ x ∈ B.filter (fun x => num4 x≠0 ∧ window (prodD x) (θ*num4 x) j), V x) := by
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_congr rfl;intro x hx
    by_cases hz : num4 x=0
    · simp [hz,window]
    · by_cases hw : window (prodD x) (θ*num4 x) j <;> simp [hz,hw]
  have h := primitive_expansion ψ ha hn hne f b a H r j ds
  change _ = (Fintype.card K:ℂ)^j*(∑ x ∈ B, if window (prodD x) (θ*num4 x) j then V x else 0) at h
  rw [hpiece] at h
  dsimp only
  push_cast at h ⊢
  rw [h, pow_add (Fintype.card K:ℂ) (4*(a+H)+r) j]
  have hq : (Fintype.card K:ℂ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp <;> rfl

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.FrozenZeroMain
namespace BreachPort
section
-- FrozenZeroMain
open Finset Polynomial UniqueFactorizationMonoid
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def zeroPick4 (i : Fin 4) (z : ℂ) := if i.val<2 then z else conj z
def zeroWt4 (wt : Polynomial K×Polynomial K → ℂ) (x : Rows K) := ∏ i, zeroPick4 i (wt (x i))

def zeroSet (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => (Mi.M K a) ×ˢ (Mi.V K H).erase 0)).filter (fun x => num4 x = 0)

def zeroKern (ψ : K→ℂ) (r : ℕ) (x : Rows K) :=
  ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (prodD x)),
    ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*num4 x)

theorem actual_zero_parameters (ψ : K→ℂ) (hn : ∀ z, ‖ψ z‖=1)
    (f : K[X]→ℂ) (b : K→ℂ) (hf : ∀ p, ‖f p‖≤1) (hb : ∀ s, ‖b s‖≤1)
    (a H r j : ℕ) (hha : H≤a) (ds : Multiset ℕ) :
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ zeroSet K a H, zeroWt4 (rowweight f b H ds) x * zeroKern ψ r x‖ *
      q^j / q^(4*(a+H)+r+j) ≤ (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ)*q^r/q^(2*(a+H)) := by
  classical
  let Z := zeroSet K a H
  let R (v : K[X] × K[X]) : Prop := IsCoprime v.2 v.1 ∧ Squarefree v.1 ∧ Seat6PrimitiveRow.dt v.1 = ds
  let Z' := Z.filter (fun x => ∀ i, R (x i))
  let W := zeroWt4 (rowweight f b H ds)
  have idx (x : Rows K) (h : x ∈ Z') (i : Fin 4) :
      (x i).1 ∈ Mi.M K a ∧ (x i).2 ∈ (Mi.V K H).erase 0 := by
    exact mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp h).1).1 i)
  have good (x) (h : x ∈ Z') (i) := (mem_filter.mp h).2 i
  have nul (x) (h : x ∈ Z') : num4 x = 0 := (mem_filter.mp (mem_filter.mp h).1).2
  have same : (∑ x ∈ Z', W x * zeroKern ψ r x) = ∑ x ∈ Z, W x * zeroKern ψ r x := by
    apply sum_subset (filter_subset _ _)
    intro x hx hnot
    have ng : ¬∀ i, R (x i) := fun hp => hnot (mem_filter.mpr ⟨hx,hp⟩)
    push_neg at ng
    obtain ⟨i,hi⟩ := ng
    have he : rowweight f b H ds (x i)=0 := if_neg hi
    have hzero : W x=0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      by_cases hc : i.val<2 <;> simp [zeroPick4,hc,he]
    rw [hzero,zero_mul]
  have bound (x) (hx : x ∈ Z') : ‖W x‖ ≤ 1 := by
    apply (Finset.norm_prod_le _ _).trans
    apply Finset.prod_le_one₀ (fun i _ => norm_nonneg _)
    intro i _
    have ww : ‖rowweight f b H ds (x i)‖≤1 := by
      rw [rowweight,if_pos (good x hx i),norm_mul]
      exact mul_le_one₀ (Seat6Terminal.coef_bound f hf _) (norm_nonneg _) (hb _)
    by_cases hi : i.val<2 <;> simpa only [zeroPick4,hi,ite_true,ite_false,Complex.norm_conj] using ww
  let v (x : Rows K) := ∑ c ∈ (Mi.M K r).filter (fun c => IsCoprime c (∏ i, (x i).1)),
     ∑ w ∈ (Mi.V K r).filter (fun w => IsCoprime w c), Mi.E ψ c (w*(0:K[X]))
  have keq (x) (hx : x∈Z') : zeroKern ψ r x = v x := by
    simp only [zeroKern,prodD,nul x hx,v] <;> congr! <;> first | exact Subsingleton.elim _ _ | rfl
  change ‖∑ x ∈ Z, W x * zeroKern ψ r x‖ * _ / _ ≤ _
  rw [← same]
  have sw : (∑ x ∈ Z', W x*zeroKern ψ r x) = ∑ x ∈ Z', W x*v x :=
    sum_congr rfl (fun x hx => by rw [keq x hx])
  rw [sw]
  exact DswFourthDiagonal.weighted_zero_terminal hha ds ψ hn Z' W bound
    (fun x hx i => (idx x hx i).1) (fun x hx i => (good x hx i).2.1)
    (fun x hx i => (good x hx i).2.2) (fun x hx i => (mem_erase.mp (idx x hx i).2).2)
    (fun x hx i => (good x hx i).1.symm) nul

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.FrozenZeroUniform
namespace BreachPort
section
-- FrozenZeroUniform
open Finset Polynomial UniqueFactorizationMonoid Filter
open scoped Classical
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]



theorem actual_zero_uniform (κ δ : ℝ) (hκ : 0<κ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a H r j : ℕ), H≤a → a≤n → ∀ ds : Multiset ℕ,
    (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (ψ : K→ℂ) (_hn : ∀ z, ‖ψ z‖=1) (f : K[X]→ℂ) (b : K→ℂ),
    (∀ p, ‖f p‖≤1) → (∀ s, ‖b s‖≤1) →
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ zeroSet K a H, zeroWt4 (rowweight f b H ds) x * zeroKern ψ r x‖ *
      q^j / q^(4*(a+H)+r+j) ≤ q^((δ*n+(r:ℝ))-2*((a:ℝ)+H)) := by
  let q : ℝ := Fintype.card K
  have hq : 1<q := by dsimp[q];exact_mod_cast (Fintype.one_lt_card (α:=K))
  have pos := zero_lt_one.trans hq
  filter_upwards [absorb_zero_coeff q κ δ hq hκ hδ] with n loss
  intro a H r j hha han ds hd ψ hn f b hf hb
  change _ ≤ q^_
  by_cases hs : ds.sum ≤ n
  · have t := actual_zero_parameters ψ hn f b hf hb a H r j hha ds
    have ll := loss a H hha han ds hs hd
    calc
      _ ≤ (((2*(a+H)+1)*16^(4*ds.card):ℕ):ℝ)*q^r/q^(2*(a+H)) := t
      _ ≤ q^(δ*(n:ℝ))*q^r/q^(2*(a+H)) := by gcongr
      _ = _ := by
        rw [←Real.rpow_natCast q r, ←Real.rpow_natCast q (2*(a+H)),← Real.rpow_add pos, ← Real.rpow_sub pos]
        congr 1
        push_cast
        ring
  · have van (x : Rows K) (hx : x ∈ zeroSet K a H) : zeroWt4 (rowweight f b H ds) x=0 := by
      let i : Fin 4 := 0
      have hm := (Mi.miff.mp (mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)).1).2
      have nog : ¬(IsCoprime (x i).2 (x i).1 ∧ Squarefree (x i).1 ∧ Seat6PrimitiveRow.dt (x i).1=ds) := by
        intro hg
        have z := hg.2.2
        apply hs
        rw [←z,Seat6PrimitiveRow.dt,sum_natDegree_normalizedFactors,hm]
        exact han
      apply Finset.prod_eq_zero (mem_univ i)
      have hzero : rowweight f b H ds (x i)=0 := if_neg nog
      simp only [zeroPick4,hzero]; split_ifs <;> simp
    rw [Finset.sum_eq_zero (fun x hx => by rw [van x hx,zero_mul])]
    simp [Real.rpow_nonneg pos.le]
end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroDomains
namespace BreachPort
section
-- ZeroDomains
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

def passZeroSet (K : Type) [Field K] [Fintype K] [DecidableEq K] (a H : ℕ) (ds : Multiset ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => denA K a ds ×ˢ Mi.V K H)).filter (fun x => num4 x=0)

theorem zero_domains (ψ : K→ℂ) (f : K[X]→ℂ) (b : K→ℂ) (a H r : ℕ) (ds : Multiset ℕ) :
    (∑ x ∈ passZeroSet K a H ds, wt4 (wtA f b H ds) x*kernel ψ r (prodD x) (num4 x)) =
    ∑ x ∈ zeroSet K a H, zeroWt4 (rowweight f b H ds) x*zeroKern ψ r x := by
  classical
  let U := passZeroSet K a H ds
  let E := zeroSet K a H
  let ker (x : Rows K) := zeroKern ψ r x
  let F (x : Rows K) := wt4 (wtA f b H ds) x*ker x
  let G (x : Rows K) := zeroWt4 (rowweight f b H ds) x*ker x
  change (∑ x ∈ U, F x) = ∑ x ∈ E, G x
  have de (x : Rows K) (hx : x ∈ E) (i : Fin 4) :=
    mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  have du (x : Rows K) (hx : x ∈ U) (i : Fin 4) :=
    mem_product.mp (Fintype.mem_piFinset.mp (mem_filter.mp hx).1 i)
  have ru : (∑ x ∈ U ∩ E, F x) = ∑ x ∈ U, F x := by
    apply sum_subset (inter_subset_left)
    intro x hx hn
    have bad : ∃ i, (x i).2=0 := by
      by_contra! hh
      apply hn
      refine mem_inter.mpr ⟨hx,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,(mem_filter.mp hx).2⟩⟩
      intro i
      exact mem_product.mpr ⟨(mem_filter.mp (du x hx i).1).1,mem_erase.mpr ⟨hh i,(du x hx i).2⟩⟩
    obtain ⟨i,hi⟩ := bad
    have z : wt4 (wtA f b H ds) x=0 := by
      apply prod_eq_zero (mem_univ i)
      by_cases hh : i.val<2 <;> simp [pick4,wtA,hi,hh]
    simp [F,z]
  have re : (∑ x ∈ U ∩ E, G x) = ∑ x ∈ E, G x := by
    apply sum_subset (inter_subset_right)
    intro x hx hn
    have bad : ∃ i, ¬(Squarefree (x i).1 ∧ Seat6PrimitiveRow.dt (x i).1=ds) := by
      by_contra! hh
      apply hn
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,(mem_filter.mp hx).2⟩,hx⟩
      intro i
      exact mem_product.mpr ⟨mem_filter.mpr ⟨(de x hx i).1,hh i⟩,(mem_erase.mp (de x hx i).2).2⟩
    obtain ⟨i,hi⟩ := bad
    have z : zeroWt4 (rowweight f b H ds) x=0 := by
      apply prod_eq_zero (mem_univ i)
      have h : rowweight f b H ds (x i)=0 := if_neg (fun h => hi h.2)
      by_cases hh : i.val<2 <;> simp [zeroPick4,h,hh]
    simp [G,z]
  rw [←ru,←re]
  apply sum_congr rfl
  intro x hx
  apply congrArg (·*ker x)
  apply prod_congr rfl
  intro i _
  have hn := (mem_erase.mp (de x (mem_inter.mp hx).2 i).2).1
  simp [wtA,hn,pick4,zeroPick4]

end DSWWeak
end
end
end BreachPort

-- Adapted from Conjectures.Goldbach.DswStepRoughFourthMoment.ZeroToWeakPass
namespace BreachPort
section
-- ZeroToWeakPass
open Finset Polynomial Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace DSWWeak
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem exact_split_zero_bound (κ δ : ℝ) (hκ : 0<κ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a H r : ℕ), H≤a → a≤n → ∀ ds : Multiset ℕ,
    (∀ d∈ds, κ*(n:ℝ)<(d:ℝ)) →
    ∀ (ψ : K→ℂ) (_hn : ∀ z, ‖ψ z‖=1) (f : K[X]→ℂ) (b : K→ℂ),
    (∀ p, ‖f p‖≤1) → (∀ s, ‖b s‖≤1) →
    let q : ℝ := Fintype.card K
    ‖∑ x ∈ passZeroSet K a H ds, wt4 (wtA f b H ds) x*kernel ψ r (prodD x) (num4 x)‖ /
       q^(4*(a+H)+r) ≤ q^(δ*n+(r:ℝ)-2*((a:ℝ)+H)) := by
  filter_upwards [actual_zero_uniform (K:=K) κ δ hκ hδ] with n h
  intro a H r hha han ds hd ψ hn f b hf hb
  rw [zero_domains]
  simpa only [pow_zero,mul_one,Nat.add_zero] using h a H r 0 hha han ds hd ψ hn f b hf hb
end DSWWeak
end
end
end BreachPort
