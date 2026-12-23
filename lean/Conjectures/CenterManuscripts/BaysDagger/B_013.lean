import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_001

section BaysSec_116



















 

open Height Real Polynomial NumberField

namespace Matveev.Baker.AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} (A : AlgData K N)

theorem logHeight₁_γ_le (j : Idx N) (r : Fin N) :
    logHeight₁ (A.γ j r) ≤ totalWeight K * log 2 + totalWeight K * log (j.2.1 r) +
      (totalWeight K * log j.2.2 + logHeight₁ (A.β r)) := by
  unfold γ
  refine (logHeight₁_add_le _ _).trans ?_
  gcongr
  · exact logHeight₁_natCast_le _
  · exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_natCast_le _) _)

theorem logHeight₁_τ_le (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.τ j m₀ m l) ≤ logHeight₁ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) +
      ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) +
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) +
      ((l * j.2.2 : ℕ) : ℝ) * logHeight₁ A.αn := by
  unfold τ
  have h1 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * ∏ r, A.γ j r ^ m r)
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))
  have h2 := logHeight₁_mul_le ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) (∏ r, A.γ j r ^ m r)
  have h3 := logHeight₁_mul_le (∏ r, A.α r ^ (l * j.2.1 r)) (A.αn ^ (l * j.2.2))
  have h4 : logHeight₁ (∏ r, A.γ j r ^ m r) ≤ ∑ r, (m r : ℝ) * logHeight₁ (A.γ j r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h5 : logHeight₁ (∏ r, A.α r ^ (l * j.2.1 r)) ≤
      ∑ r, ((l * j.2.1 r : ℕ) : ℝ) * logHeight₁ (A.α r) :=
    (logHeight₁_prod_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ logHeight₁_pow _ _)
  have h6 := logHeight₁_pow A.αn (l * j.2.2)
  linarith

omit A in


 
theorem logHeight₁_Qsum_le (c x : K) (k m : ℕ) :
    logHeight₁ (∑ μ ∈ Finset.range (m + 1),
        ((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ)) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
  gcongr with μ hμ
  calc logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ) * x ^ (k - μ))
      ≤ logHeight₁ (((m.choose μ * k.descFactorial μ : ℕ) : K) * c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := logHeight₁_mul_le _ _
    _ ≤ logHeight₁ ((m.choose μ * k.descFactorial μ : ℕ) : K) + logHeight₁ (c ^ (m - μ)) +
          logHeight₁ (x ^ (k - μ)) := by gcongr; exact logHeight₁_mul_le _ _
    _ ≤ _ := by
        rw [logHeight₁_pow, logHeight₁_pow]
        gcongr
        exact logHeight₁_natCast_le _

omit A in
 
theorem logHeight₁_eval_Q_le (c x : K) (k m : ℕ) :
    logHeight₁ ((Q c k m).eval x) ≤
      totalWeight K * log (m + 1) + ∑ μ ∈ Finset.range (m + 1),
        (totalWeight K * log (m.choose μ * k.descFactorial μ : ℕ) +
          ((m - μ : ℕ) : ℝ) * logHeight₁ c + ((k - μ : ℕ) : ℝ) * logHeight₁ x) := by
  rw [eval_Q]
  exact logHeight₁_Qsum_le c x k m

theorem logHeight₁_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    logHeight₁ (A.ξ S p m₀ m l) ≤ totalWeight K * log S.card +
      ∑ j ∈ S, (totalWeight K * log (p j).natAbs + logHeight₁ (A.τ j m₀ m l)) := by
  refine (logHeight₁_sum_le _ _).trans ?_
  gcongr with j hj
  exact (logHeight₁_mul_le _ _).trans (add_le_add_left (logHeight₁_intCast_le _) _)

variable {A} {σ : K →+* ℂ} {ℓ : Fin N → ℂ} {ℓn : ℂ}


 
theorem log_norm_f_natCast_ge (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ)
    (hf : (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l ≠ 0) :
    ∑ r, (m r : ℝ) * log ‖ℓ r‖ - logHeight₁ (A.ξ S p m₀ m l) ≤
      log ‖(A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l‖ := by
  rw [f_natCast hℓ hℓn hrel] at hf ⊢
  have hP : ∏ r, ℓ r ^ m r ≠ 0 := left_ne_zero_of_mul hf
  have hξ : σ (A.ξ S p m₀ m l) ≠ 0 := right_ne_zero_of_mul hf
  have hfac : ∀ r, ℓ r ^ m r ≠ 0 := fun r ↦ Finset.prod_ne_zero_iff.mp hP r (Finset.mem_univ r)
  rw [norm_mul, log_mul (norm_ne_zero_iff.mpr hP) (norm_ne_zero_iff.mpr hξ), norm_prod,
    log_prod (fun r _ ↦ norm_ne_zero_iff.mpr (hfac r))]
  simp only [norm_pow, log_pow]
  linarith [neg_logHeight₁_le_log_norm σ (A.ξ S p m₀ m l)]

end Matveev.Baker.AlgData
end BaysSec_116

section BaysSec_117






















 

open Height Real Polynomial NumberField AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K]


 
structure IsSumBound (v : AbsoluteValue K ℝ) (κ : ℕ → ℝ) : Prop where
  mono : Monotone κ
  natCast_le : ∀ n : ℕ, v n ≤ κ n
  sum_le : ∀ {α : Type} (s : Finset α) (y : α → K) {B : ℝ}, 0 ≤ B →
    (∀ j ∈ s, v (y j) ≤ B) → v (∑ j ∈ s, y j) ≤ κ s.card * B

namespace IsSumBound

variable {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ}

lemma nonneg (h : IsSumBound v κ) (n : ℕ) : 0 ≤ κ n := (v.nonneg _).trans (h.natCast_le n)

 
lemma natCast (v : AbsoluteValue K ℝ) : IsSumBound v (fun n ↦ (n : ℝ)) where
  mono := fun _ _ h ↦ Nat.cast_le.mpr h
  natCast_le := v.apply_nat_le_self
  sum_le s y B _ hy := (v.sum_le s y).trans <| by
    simpa using Finset.sum_le_card_nsmul s (fun j ↦ v (y j)) B hy

 
lemma one (hv : IsNonarchimedean v) : IsSumBound v (fun _ ↦ 1) where
  mono := fun _ _ _ ↦ le_rfl
  natCast_le n := IsNonarchimedean.apply_natCast_le_one (by simp) v.map_one hv
  sum_le s y B hB hy := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa using hB
    obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty y hs
    simpa using hle.trans (hy d hd)

end IsSumBound

section Places

variable {ι : Type*} [Fintype ι] [NumberField K]



 
theorem mulHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    mulHeight₁ y ≤ C ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ e i := by
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ e i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hC) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · 
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ C * M w.val := fun w ↦
      max_le (harch w) (one_le_mul_of_one_le_of_one_le hC (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (C * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = C ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ e i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · 
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ e i).HasFiniteMulSupport := fun i ↦ by fun_prop
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ max_le (hnon v) (hM _)
          simp only [hM_def]
          fun_prop
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ e i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm


 
theorem logHeight₁_le_of_abv_le {y : K} (x : ι → K) (e : ι → ℕ) {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ w : InfinitePlace K, w.val y ≤ C * ∏ i, max (w.val (x i)) 1 ^ e i)
    (hnon : ∀ v : nonarchAbsVal (K := K), v.val y ≤ ∏ i, max (v.val (x i)) 1 ^ e i) :
    logHeight₁ y ≤ Module.finrank ℚ K * log C + ∑ i, (e i : ℝ) * logHeight₁ (x i) := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have h := log_le_log (by positivity) (mulHeight₁_le_of_abv_le x e hC harch hnon)
  rw [log_mul (pow_pos hC0 _).ne' (by positivity), log_pow, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

end Places

namespace Baker.AlgData

variable {N : ℕ} (A : AlgData K N)


 
def vars : Option (Fin N) ⊕ Option (Fin N) → K
  | .inl (some r) => A.α r
  | .inl none => A.αn
  | .inr (some r) => A.β r
  | .inr none => A.β₀

 
def expo (L l m₀ : ℕ) (m : Fin N → ℕ) : Option (Fin N) ⊕ Option (Fin N) → ℕ
  | .inl _ => l * L
  | .inr (some r) => m r
  | .inr none => m₀


 
def qBound (L l m₀ : ℕ) : ℕ := 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L

variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

lemma abv_γ_le {L : ℕ} {j : Idx N} (hj : (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) (r : Fin N) :
    v (A.γ j r) ≤ κ 2 * (κ L * max (v (A.β r)) 1) := by
  have h := hκ.sum_le Finset.univ ![(j.2.1 r : K), j.2.2 * A.β r]
    (B := κ L * max (v (A.β r)) 1) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa [Fin.sum_univ_two, γ] using h
  intro i _
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    calc v (j.2.1 r : K) ≤ κ L := (hκ.natCast_le _).trans (hκ.mono (hj.1 r))
      _ ≤ κ L * max (v (A.β r)) 1 := le_mul_of_one_le_right (hκ.nonneg _) (le_max_right _ _)
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, v.map_mul]
    exact mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hj.2)) (le_max_left _ _) (v.nonneg _)
      (hκ.nonneg _)

lemma abv_eval_Q_le {L l m₀ : ℕ} {j : Idx N} (hj : j.1 ≤ L ∧ j.2.2 ≤ L) :
    v ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) ≤
      κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) := by
  rw [eval_Q]
  have h := hκ.sum_le (Finset.range (m₀ + 1))
    (fun μ ↦ ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ))
    (B := κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) (mul_nonneg (hκ.nonneg _) (by positivity)) ?_
  · simpa using h
  intro μ hμ
  rw [Finset.mem_range] at hμ
  have hN : m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) ≤
      qBound L l m₀ := by
    unfold qBound
    have h1 : m₀.choose μ ≤ 2 ^ m₀ := Nat.choose_le_two_pow m₀ μ
    have h2 : j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ m₀ := by
      calc j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) ≤ L ^ μ * L ^ (m₀ - μ) :=
            Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hj.1 _))
              (Nat.pow_le_pow_left hj.2 _)
        _ = L ^ m₀ := by rw [← pow_add]; congr 1; omega
    have h3 : l ^ (j.1 - μ) ≤ (l + 1) ^ L :=
      (Nat.pow_le_pow_left (Nat.le_succ l) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos l) (by omega))
    calc m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ)
        = m₀.choose μ * (j.1.descFactorial μ * j.2.2 ^ (m₀ - μ)) * l ^ (j.1 - μ) := by ring
      _ ≤ 2 ^ m₀ * L ^ m₀ * (l + 1) ^ L := by gcongr
  have heq : ((m₀.choose μ * j.1.descFactorial μ : ℕ) : K) * (j.2.2 * A.β₀) ^ (m₀ - μ) *
      (l : K) ^ (j.1 - μ) =
      ((m₀.choose μ * j.1.descFactorial μ * j.2.2 ^ (m₀ - μ) * l ^ (j.1 - μ) : ℕ) : K) *
        A.β₀ ^ (m₀ - μ) := by
    push_cast; ring
  rw [heq, v.map_mul, v.map_pow]
  refine mul_le_mul ((hκ.natCast_le _).trans (hκ.mono hN)) ?_ (by positivity) (hκ.nonneg _)
  calc v A.β₀ ^ (m₀ - μ) ≤ max (v A.β₀) 1 ^ (m₀ - μ) :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v A.β₀) 1 ^ m₀ := pow_le_pow_right₀ (le_max_right _ _) (by omega)

end Baker.AlgData
end Matveev
section BaysRootTmp_117_206
open Matveev Matveev.Baker Matveev.Baker.AlgData
variable {K : Type*} [Field K]
variable {N : ℕ} (A : AlgData K N)
variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ
omit hκ in
lemma Matveev.IsSumBound.abv_intCast_le (hκ : IsSumBound v κ) (z : ℤ) :
    v (z : K) ≤ κ z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z <;> simpa using hκ.natCast_le n

end BaysRootTmp_117_206
namespace Matveev
variable {K : Type*} [Field K]
namespace Baker.AlgData
variable {N : ℕ} (A : AlgData K N)
variable {A} {v : AbsoluteValue K ℝ} {κ : ℕ → ℝ} (hκ : IsSumBound v κ)
include hκ

omit hκ in
 
lemma prod_vars_expo (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i =
      (max (v A.αn) 1 ^ (l * L) * ∏ r, max (v (A.α r)) 1 ^ (l * L)) *
        (max (v A.β₀) 1 ^ m₀ * ∏ r, max (v (A.β r)) 1 ^ m r) := by
  simp [Fintype.prod_sum_type, Fintype.prod_option, vars, expo]

lemma abv_τ_le {L l m₀ : ℕ} (m : Fin N → ℕ) {j : Idx N}
    (hj : j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L) :
    v (A.τ j m₀ m l) ≤ κ (m₀ + 1) * κ (qBound L l m₀) * (κ 2 * κ L) ^ (∑ r, m r) *
      ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i := by
  have hQ := abv_eval_Q_le (A := A) (l := l) (m₀ := m₀) hκ ⟨hj.1, hj.2.2⟩
  have hγ : v (∏ r, A.γ j r ^ m r) ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r := by
    rw [v.map_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ by
      rw [v.map_pow]
      exact pow_le_pow_left₀ (v.nonneg _) (abv_γ_le hκ ⟨hj.2.1, hj.2.2⟩ r) _
  have hpow : ∀ (x : K) (e : ℕ), e ≤ L → v (x ^ (l * e)) ≤ max (v x) 1 ^ (l * L) := fun x e he ↦ by
    rw [v.map_pow]
    exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (Nat.mul_le_mul_left l he))
  have hα : v ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) ≤
      (∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L) := by
    rw [v.map_mul, v.map_prod]
    exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun r _ ↦ hpow _ _ (hj.2.1 r))
      (hpow _ _ hj.2.2) (v.nonneg _) (by positivity)
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  have hQnn : 0 ≤ κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀) :=
    mul_nonneg (h0 _) (mul_nonneg (h0 _) (pow_nonneg (hmax _) _))
  have hΓnn : 0 ≤ ∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r :=
    Finset.prod_nonneg fun r _ ↦ pow_nonneg (mul_nonneg (h0 _) (mul_nonneg (h0 _) (hmax _))) _
  calc v (A.τ j m₀ m l)
      ≤ (κ (m₀ + 1) * (κ (qBound L l m₀) * max (v A.β₀) 1 ^ m₀)) *
          (∏ r, (κ 2 * (κ L * max (v (A.β r)) 1)) ^ m r) *
          ((∏ r, max (v (A.α r)) 1 ^ (l * L)) * max (v A.αn) 1 ^ (l * L)) := by
        unfold τ
        rw [v.map_mul, v.map_mul]
        exact mul_le_mul (mul_le_mul hQ hγ (v.nonneg _) hQnn) hα (v.nonneg _)
          (mul_nonneg hQnn hΓnn)
    _ = _ := by
        rw [prod_vars_expo]
        simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        ring



 
theorem abv_ξ_le (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ} (m : Fin N → ℕ)
    (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    v (A.ξ S p m₀ m l) ≤ κ S.card * (κ P * (κ (m₀ + 1) * κ (qBound L l m₀) *
      (κ 2 * κ L) ^ (∑ r, m r) * ∏ i, max (v (A.vars i)) 1 ^ expo L l m₀ m i)) := by
  have h0 := hκ.nonneg
  have hmax : ∀ x : K, 0 ≤ max (v x) 1 := fun x ↦ zero_le_one.trans (le_max_right _ _)
  refine hκ.sum_le S _ (mul_nonneg (h0 _) (mul_nonneg (mul_nonneg (mul_nonneg (h0 _) (h0 _))
    (pow_nonneg (mul_nonneg (h0 _) (h0 _)) _))
    (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax _) _))) fun j hj ↦ ?_
  rw [v.map_mul]
  exact mul_le_mul ((hκ.abv_intCast_le _).trans (hκ.mono (hp j hj))) (abv_τ_le hκ m (hS j hj))
    (v.nonneg _) (h0 _)

omit hκ

variable [NumberField K]

 
lemma sum_expo_logHeight₁ (L l m₀ : ℕ) (m : Fin N → ℕ) :
    ∑ i, (expo L l m₀ m i : ℝ) * logHeight₁ (A.vars i) =
      ((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r)) := by
  simp [Fintype.sum_sum_type, Fintype.sum_option, vars, expo, Finset.mul_sum, mul_add]




 
theorem logHeight₁_ξ_le_places (S : Finset (Idx N)) (p : Idx N → ℤ) {L l m₀ P : ℕ}
    (m : Fin N → ℕ) (hS : ∀ j ∈ S, j.1 ≤ L ∧ (∀ r, j.2.1 r ≤ L) ∧ j.2.2 ≤ L)
    (hp : ∀ j ∈ S, (p j).natAbs ≤ P) :
    logHeight₁ (A.ξ S p m₀ m l) ≤
      Module.finrank ℚ K * log (max ((S.card * P * (m₀ + 1) * qBound L l m₀ *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) +
      (((l * L : ℕ) : ℝ) * (logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r)) +
        ((m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r))) := by
  rw [← sum_expo_logHeight₁]
  refine logHeight₁_le_of_abv_le A.vars (expo L l m₀ m) (le_max_right _ _) (fun w ↦ ?_)
    fun v ↦ ?_
  · refine (abv_ξ_le (IsSumBound.natCast w.val) S p m hS hp).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (le_max_left _ _))
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (zero_le_one.trans (le_max_right _ _)) _)
    push_cast
    ring
  · simpa using abv_ξ_le (IsSumBound.one (isNonarchimedean _ v.prop)) S p m hS hp (A := A)

end Baker.AlgData

end Matveev
end BaysSec_117

section BaysSec_118

namespace Q475



 
theorem laurent_support_bound (H : LaurentLog) {n r s : ℕ}
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ) (L : Submodule ℤ (Fin n → ℤ))
    (g : Fin s → Fin n → ℤ) (hg : L = Submodule.span ℤ (Set.range g))
    (u : Fin n → ℤ) (hu : u ∈ L) (j : Fin r)
    (S : Finset (Fin n → ℤ)) (hS : S.Nonempty) (hL : ∀ v ∈ S, v ∈ L)
    (p : (Fin n → ℤ) → Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ),
      (∑ v ∈ S, (p v).eval (m u j : ℂ) * (ζ v * ∏ t, α t ^ (m v t))) = 0 →
      (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
        (∑ v ∈ R, (p v).eval (m u j : ℂ) * (ζ v * ∏ t, α t ^ (m v t))) ≠ 0) →
      ∀ v ∈ S, ∀ w ∈ S, ‖m (v - w)‖ ≤ C * Real.log (2 + ‖fun k => m (g k)‖) := by
  classical
  obtain ⟨f, K, hf, hK, hbound⟩ := laurent_rows (r := r) L g hg
  let χ := fun (a : Fin n → ℤ) (b : Fin s → Fin r → ℤ) => laurentCharacter α (f a b)
  let d : (Fin s → Fin r → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun b => f u b j
      map_add' := by intro b c; rw [map_add]; rfl
      map_smul' := by intro z b; rw [map_smul]; rfl }
  let q := fun a => p a * Polynomial.C (ζ a)
  have hzero (a) : χ a 0 = 1 := by
    unfold χ
    rw [map_zero, laurentCharacter_zero]
  have hadd (a b c) : χ a (b + c) = χ a b * χ a c := by
    unfold χ
    rw [map_add, laurentCharacter_add α hα]
  obtain ⟨C, hC, hLaurent⟩ := H S hS q d χ hzero hadd
  have hsum : 0 ≤ ∑ a ∈ S, K a := Finset.sum_nonneg fun a _ => hK a
  refine ⟨((∑ a ∈ S, K a) + ∑ a ∈ S, K a) * C,
    mul_nonneg (add_nonneg hsum hsum) hC, ?_⟩
  intro m he hmin v hv w hw
  let x := fun k => m (g k)
  have hd : d x = m u j := congrFun (hf u hu m) j
  have hrel (R : Finset (Fin n → ℤ)) (hR : R ⊆ S) :
      (∑ a ∈ R, (q a).eval (d x : ℂ) * χ a x) =
      ∑ a ∈ R, (p a).eval (m u j : ℂ) * (ζ a * ∏ t, α t ^ (m a t)) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hrow : f a x = m a := hf a (hL a (hR ha)) m
    unfold q χ
    rw [hd, Polynomial.eval_mul, Polynomial.eval_C, hrow, mul_assoc]
    rfl
  obtain ⟨b, hb, heq⟩ := hLaurent x ((hrel S (Finset.Subset.refl S)).trans he)
    (fun R hR hne => (hrel R hR.1).symm ▸ hmin R hR hne)
  have hfix : f v (x - b) = f w (x - b) :=
    laurentCharacter_injective α hα hi (heq v hv w hw)
  have hdiff : m (v - w) = f v b - f w b := by
    rw [map_sub, ← hf v (hL v hv) m, ← hf w (hL w hw) m]
    change f v x - f w x = _
    rw [map_sub, map_sub] at hfix
    calc
      _ = (f v x - f v b) - (f w x - f w b) + (f v b - f w b) := by abel
      _ = _ := by rw [hfix, sub_self, zero_add]
  have hterm (a) (ha : a ∈ S) : ‖f a b‖ ≤ (∑ c ∈ S, K c) * ‖b‖ :=
    (hbound a b).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun c _ => hK c) ha) (norm_nonneg b))
  rw [hdiff, mul_assoc]
  exact (norm_sub_le _ _).trans ((add_le_add (hterm v hv) (hterm w hw)).trans
    (by rw [← add_mul]; exact mul_le_mul_of_nonneg_left hb (add_nonneg hsum hsum)))

end Q475
end BaysSec_118

section BaysSec_119

namespace Q475

variable {F : Type*} [Field F] [Algebra ℂ F]


 
theorem isAlgebraic_conjugate_adjoin (S : Set F)
    (σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ) (τ : F ≃+* F)
    (hσ : ∀ z : ℂ, τ (algebraMap ℂ F z) = algebraMap ℂ F (σ z))
    (hS : ∀ x ∈ S, τ x = x)
    {x : F} (hx : IsAlgebraic (IntermediateField.adjoin ℂ S) x) :
    IsAlgebraic (IntermediateField.adjoin ℂ S) (τ x) := by
  let K := IntermediateField.adjoin ℂ S
  have hK : ∀ z ∈ K, τ z ∈ K := by
    intro z hz
    refine IntermediateField.adjoin_induction ℂ
      (motive := fun w _ => τ w ∈ K) ?_ ?_ ?_ ?_ ?_ hz
    · intro w hw
      rw [hS w hw]
      exact IntermediateField.subset_adjoin ℂ S hw
    · intro w
      rw [hσ w]
      exact K.algebraMap_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact K.add_mem ha hb
    · intro a _ ha
      rw [map_inv₀]
      exact K.inv_mem ha
    · intro a b _ _ ha hb
      rw [map_mul]
      exact K.mul_mem ha hb
  let f : K →+* K :=
    { toFun := fun z => ⟨τ z, hK z z.property⟩
      map_zero' := Subtype.ext (map_zero τ)
      map_one' := Subtype.ext (map_one τ)
      map_add' := fun a b => Subtype.ext (map_add τ (a : F) (b : F))
      map_mul' := fun a b => Subtype.ext (map_mul τ (a : F) (b : F)) }
  exact hx.ringHom_of_comp_eq f τ.toRingHom f.injective (RingHom.ext fun _ => rfl)

set_option maxHeartbeats 800000 in


 
theorem isAlgebraic_of_conjugate_sum {r : ℕ} (S : Set F)
    (β : Fin r → ℂ) (γ : Fin r → F)
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β)
    (hext : ∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ, ∃ τ : F ≃+* F,
      (∀ z : ℂ, τ (algebraMap ℂ F z) = algebraMap ℂ F (σ z)) ∧
      (∀ j, τ (γ j) = γ j) ∧ (∀ x ∈ S, τ x = x))
    (halg : IsAlgebraic (IntermediateField.adjoin ℂ S)
      (∑ j, algebraMap ℂ F (β j) * γ j)) (j : Fin r) :
    IsAlgebraic (IntermediateField.adjoin ℂ S) (γ j) := by
  classical
  let K := IntermediateField.adjoin ℂ S
  have lin : ∀ v ∈ Submodule.span ℂ (Set.range
      (fun σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ => fun l => σ (β l))),
      IsAlgebraic K (∑ l, algebraMap ℂ F (v l) * γ l) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨σ, rfl⟩ := hw
      obtain ⟨τ, hσ, hγ, hS⟩ := hext σ
      have h := isAlgebraic_conjugate_adjoin S σ τ hσ hS halg
      simpa only [map_sum, map_mul, hσ, hγ] using h
    | zero => simpa only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero]
        using (isAlgebraic_zero : IsAlgebraic K (0 : F))
    | add v w _ _ hv hw =>
      simpa only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] using hv.add hw
    | smul a v _ hv =>
      have ha : IsAlgebraic K (algebraMap ℂ F a) := by
        exact isAlgebraic_algebraMap (A := F) (⟨algebraMap ℂ F a, K.algebraMap_mem a⟩ : K)
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum] using ha.mul hv
  have h := lin _ (single_mem_span_conjugates β hβ j)
  simpa [Pi.single_apply, apply_ite] using h

end Q475
end BaysSec_119

section BaysSec_120

noncomputable section
namespace Q475

structure ExpBlock (n : ℕ) where
  support : Finset (Fin n → ℤ)
  coeff : (Fin n → ℤ) → MvPolynomial (Fin n) ℂ

variable {n r : ℕ}

def ExpBlock.term (b : ExpBlock n) (p : Point n) (u : Fin n → ℤ) : ℂ :=
  MvPolynomial.eval p.1 (b.coeff u) * character u p.2

def ExpBlock.total (b : ExpBlock n) (p : Point n) : ℂ :=
  ∑ u ∈ b.support, b.term p u

def ExpBlock.Minimal (b : ExpBlock n) (p : Point n) : Prop :=
  b.support.Nonempty ∧ (∀ u ∈ b.support, b.term p u ≠ 0) ∧
    (∑ u ∈ b.support, b.term p u) = 0 ∧
    ∀ R : Finset (Fin n → ℤ), R ⊂ b.support → R.Nonempty →
      (∑ u ∈ R, b.term p u) ≠ 0

def ExpBlock.MinimalOn (b : ExpBlock n) (V : Set (Point n)) : Prop :=
  b.support.Nonempty ∧ (∀ u ∈ b.support, (fun p : V => b.term p.val u) ≠ 0) ∧
    (∀ p : V, (∑ u ∈ b.support, b.term p.val u) = 0) ∧
    ∀ R : Finset (Fin n → ℤ), R ⊂ b.support → R.Nonempty →
      (fun p : V => ∑ u ∈ R, b.term p.val u) ≠ 0

def ExpClosed (V : Set (Point n)) : Prop :=
  ∃ E : Finset (ExpBlock n), ∀ p : Point n, (∀ i, p.2 i ≠ 0) →
    (p ∈ V ↔ ∀ b ∈ E, b.total p = 0)

def pureStabilizer (V : Set (Point n)) : Set (Fin n → ℂ) :=
  {z | (∀ i, z i ≠ 0) ∧ ∀ p : Point n, p ∈ V ↔ (p.1, z * p.2) ∈ V}

def blockDifferences (B : Finset (ExpBlock n)) : Set (Fin n → ℚ) :=
  {v | ∃ b ∈ B, ∃ u ∈ b.support, ∃ w ∈ b.support, v = fun i => ((u i - w i : ℤ) : ℚ)}

def rationalPoint (β : Fin r → ℂ) (Q : Fin n → Fin r → ℚ) : Fin n → ℂ :=
  fun i => ∑ j, Q i j • β j

end Q475

end
end BaysSec_120

section BaysSec_121
noncomputable section
open Filter
namespace Q475
variable {n : ℕ} (V : Set (Point n)) (Λ : AddSubgroup (Fin n → ℂ)) (U : Ultrafilter (Hits V Λ))
def genericEval : (V → ℂ) →ₐ[ℂ] Ultra U where
  toFun f := germHom U (fun a => f (hit V Λ a))
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
def expColumn (i : Fin n) : Ultra U :=
  germHom U (fun a => Complex.exp (a.val i))
theorem dim_to_algebraic (hd : DimLE V n) (ha : AlgebraicIndependent ℂ (expColumn V Λ U)) (i : Fin n) :
    IsAlgebraic (IntermediateField.adjoin ℂ (Set.range (expColumn V Λ U))) (germHom U (fun a => a.val i)) := by
  let f : Option (Fin n) → V → ℂ :=
    fun o => o.elim (fun p : V => p.val.1 i) (fun j p => p.val.2 j)
  have hf (o) : f o ∈ coord V := by
    apply Algebra.subset_adjoin
    cases o with
    | none => exact Or.inl (Or.inl ⟨i,rfl⟩)
    | some j => exact Or.inl (Or.inr ⟨j,rfl⟩)
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra h
  apply hd f hf
  apply AlgebraicIndependent.of_comp (genericEval V Λ U)
  have he : (genericEval V Λ U) ∘ f =
      fun o : Option (Fin n) => o.elim (germHom U (fun a => a.val i)) (expColumn V Λ U) := by
    funext o
    cases o <;> rfl
  rw [he]
  exact (ha.option_iff_transcendental _).mpr h
theorem generic_free (hfree : MultFree V)
    (hU : ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0)
    (v : Fin n → ℤ) (hv : v ≠ 0) (c : ℂ) :
    (∏ i, expColumn V Λ U i ^ v i) ≠ algebraMap ℂ (Ultra U) c := by
  let f : V → ℂ := fun p => character v p.val.2
  have hf : f ∈ coord V := Algebra.subset_adjoin (Or.inr ⟨v,rfl⟩)
  have hne : f - algebraMap ℂ (V → ℂ) c ≠ 0 := by
    obtain ⟨p,hp⟩ := hfree v hv c
    exact fun e => hp (congrFun (sub_eq_zero.mp e) p)
  have h := hU _ ((coord V).sub_mem hf ((coord V).algebraMap_mem c)) hne
  have hp : (∏ i, expColumn V Λ U i ^ v i) =
      germHom U (fun a => f (hit V Λ a)) := by
    have hh (i : Fin n) : expColumn V Λ U i ^ v i =
        germHom U (fun a => Complex.exp (a.val i) ^ v i) := rfl
    simp only [hh, ← map_prod]
    apply congrArg (germHom U)
    funext a
    simp only [Finset.prod_apply, f, hit, character, graph]
  rw [hp, ← germHom_const, ne_eq, germHom_eq]
  intro he
  obtain ⟨a,ha,hb⟩ := (h.and he).exists
  exact ha (sub_eq_zero.mpr hb)
end Q475
end
end BaysSec_121

section BaysSec_122

noncomputable section

namespace Q475

variable {n : ℕ}

def evalPoint (p : Point n) (P : MvPolynomial (Fin n ⊕ Fin n) ℂ) : ℂ :=
  MvPolynomial.aeval (Sum.elim p.1 p.2) P

def TorusClosed (V : Set (Point n)) : Prop :=
  ∃ F : Finset (MvPolynomial (Fin n ⊕ Fin n) ℂ),
    ∀ p : Point n, p ∈ V ↔ (∀ i, p.2 i ≠ 0) ∧ ∀ P ∈ F, evalPoint p P = 0

def addForm (u : Fin n → ℤ) (x : Fin n → ℂ) : ℂ :=
  ∑ i, (u i : ℂ) * x i

def AddFree (V : Set (Point n)) : Prop :=
  ∀ u : Fin n → ℤ, u ≠ 0 → ∀ c : ℂ, ∃ p : V, addForm u p.val.1 ≠ c


 
def rowCoord (V : Set (Point n)) {m : ℕ} (A : Fin m → Fin n → ℤ) :
    Subalgebra ℂ (V → ℂ) :=
  Algebra.adjoin ℂ
    ((fun u => fun p : V => addForm u p.val.1) '' Submodule.span ℤ (Set.range A) ∪
     (fun u => fun p : V => character u p.val.2) '' Submodule.span ℤ (Set.range A))

def RowDimGE (V : Set (Point n)) {m : ℕ} (A : Fin m → Fin n → ℤ) (d : ℕ) : Prop :=
  ∃ g : Fin d → V → ℂ, (∀ i, g i ∈ rowCoord V A) ∧ AlgebraicIndependent ℂ g

def Rotund (V : Set (Point n)) : Prop :=
  ∀ (m : ℕ) (A : Fin m → Fin n → ℤ), LinearIndependent ℤ A → RowDimGE V A m

def StrictRotund (V : Set (Point n)) : Prop :=
  ∀ (m : ℕ) (A : Fin m → Fin n → ℤ), 0 < m → m < n →
    LinearIndependent ℤ A → RowDimGE V A (m+1)

def EAC : Prop :=
  ∀ {n : ℕ} (V : Set (Point n)), Toric V → TorusClosed V → Irred V →
    AddFree V → MultFree V → Rotund V → ∃ x, graph x ∈ V

def tailPoint (p : Point (n+1)) : Point n :=
  (fun i => p.1 i.succ, fun i => p.2 i.succ)

 
def rab (V : Set (Point n)) (f : V → ℂ) : Set (Point (n+1)) :=
  {p | ∃ h : tailPoint p ∈ V, p.2 0 ≠ 0 ∧ p.2 0 = p.1 0 * f ⟨tailPoint p, h⟩}

def rabProj (V : Set (Point n)) (f : V → ℂ) (p : rab V f) : V :=
  ⟨tailPoint p.val, p.property.choose⟩

end Q475
end
end BaysSec_122

section BaysSec_123

noncomputable section
namespace Q475

variable {n : ℕ} (V : Set (Point n)) (c : Fin n → ℂ)

 
def translateV : Set (Point n) :=
  (fun p : Point n => (p.1 - c, p.2 / (fun i => Complex.exp (c i)))) '' V

theorem translateV_graph_iff (x : Fin n → ℂ) :
    graph x ∈ translateV V c ↔ graph (x + c) ∈ V := by
  constructor
  · rintro ⟨⟨y, z⟩, hp, he⟩
    have hy : y - c = x := congrArg Prod.fst he
    have hz : z / (fun i => Complex.exp (c i)) = fun i => Complex.exp (x i) :=
      congrArg Prod.snd he
    have eq : (y, z) = graph (x + c) := by
      refine Prod.ext (sub_eq_iff_eq_add.mp hy) ?_
      funext i
      change z i = Complex.exp (x i + c i)
      rw [Complex.exp_add]
      exact (div_eq_iff (Complex.exp_ne_zero _)).mp (congrFun hz i)
    rw [← eq]
    exact hp
  · intro hx
    refine ⟨graph (x + c), hx, Prod.ext (add_sub_cancel_right x c) ?_⟩
    funext i
    change Complex.exp (x i + c i) / Complex.exp (c i) = Complex.exp (x i)
    rw [Complex.exp_add, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

def translatePoint (p : V) : translateV V c :=
  ⟨(p.val.1 - c, p.val.2 / (fun i => Complex.exp (c i))), p.val, p.property, rfl⟩

private theorem bp123_translateCharacter (u : Fin n → ℤ) (p : V) :
    character u (translatePoint V c p).val.2 =
      character u p.val.2 / character u (fun i => Complex.exp (c i)) := by
  simp only [translatePoint, character, Pi.div_apply, div_zpow, Finset.prod_div_distrib]

theorem translateV_free (h : MultFree V) : MultFree (translateV V c) := by
  intro u hu a
  have hn : character u (fun i => Complex.exp (c i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (Complex.exp_ne_zero _)
  obtain ⟨p, hp⟩ := h u hu (a * character u (fun i => Complex.exp (c i)))
  refine ⟨translatePoint V c p, ?_⟩
  rw [bp123_translateCharacter, ne_eq, div_eq_iff hn]
  exact hp

def translatePull : (translateV V c → ℂ) →ₐ[ℂ] (V → ℂ) where
  toFun f := f ∘ translatePoint V c
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem translatePull_injective : Function.Injective (translatePull V c) := by
  intro f g he
  funext q
  rcases q with ⟨_, p, hp, rfl⟩
  exact congrFun he (⟨p, hp⟩ : V)

theorem translatePull_mem (f : translateV V c → ℂ) (hf : f ∈ coord (translateV V c)) :
    translatePull V c f ∈ coord V := by
  suffices coord (translateV V c) ≤ (coord V).comap (translatePull V c) from this hf
  apply Algebra.adjoin_le
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨u, rfl⟩)
  · have hx : (fun p : V => p.val.1 i) ∈ coord V :=
      Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
    exact (coord V).sub_mem hx ((coord V).algebraMap_mem (c i))
  · have hy : (fun p : V => p.val.2 i) ∈ coord V :=
      Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    change (fun p : V => p.val.2 i / Complex.exp (c i)) ∈ coord V
    simp only [div_eq_mul_inv]
    exact (coord V).mul_mem hy ((coord V).algebraMap_mem (Complex.exp (c i))⁻¹)
  · have hu : (fun p : V => character u p.val.2) ∈ coord V :=
      Algebra.subset_adjoin (Or.inr ⟨u, rfl⟩)
    change (fun p : V => character u (translatePoint V c p).val.2) ∈ coord V
    simp only [bp123_translateCharacter, div_eq_mul_inv]
    exact (coord V).mul_mem hu
      ((coord V).algebraMap_mem (character u (fun i => Complex.exp (c i)))⁻¹)

theorem translateV_irred (h : Irred V) : Irred (translateV V c) := by
  refine ⟨h.1.image _, ?_⟩
  intro f g hf hg hfn hgn he
  have hn (a : translateV V c → ℂ) (ha : a ≠ 0) : translatePull V c a ≠ 0 :=
    fun e => ha (translatePull_injective V c (e.trans (map_zero (translatePull V c)).symm))
  apply h.2 _ _ (translatePull_mem V c f hf) (translatePull_mem V c g hg) (hn f hfn) (hn g hgn)
  rw [← map_mul, he, map_zero]

theorem translateV_dim (h : DimLE V n) : DimLE (translateV V c) n := by
  intro f hf hi
  exact h (translatePull V c ∘ f) (fun i => translatePull_mem V c _ (hf i))
    (hi.map' (translatePull_injective V c))

end Q475
end
end BaysSec_123

section BaysSec_124

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

 
theorem wronskian_difference_bound (ι : Type*) [Fintype ι]
    (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    (V W : Submodule K F) (hV : V.FG) (hW : W.FG)
    (ν : F → ℤ)
    (hsep : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y → x+y ≠ 0 ∧ ν (x+y) = ν x)
    (hsc : ∀ (a : K) (x : F), a ≠ 0 → x ≠ 0 → ν (a • x) = ν x)
    (hdiv : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν (x/y) = ν x - ν y) :
    ∃ B : ℤ, 0 ≤ B ∧ ∀ a y : ι → F, (∀ i, a i ≠ 0) → (∀ i, y i ≠ 0) →
      (∀ i, a i ∈ V) → (∀ i, D (y i) / y i ∈ W) →
      (∑ i, a i * y i) = 0 →
      (∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, a i * y i ≠ 0) →
      ∀ i j, |ν (y i) - ν (y j)| ≤ B := by
  obtain ⟨P, hP, hder⟩ := wronskianSpaces D V W hV hW (Fintype.card ι)
  obtain ⟨T, hT, hdet⟩ := fg_determinants P hP (Fintype.card ι)
  haveI : Module.Finite K T := Module.Finite.iff_fg.mpr hT
  obtain ⟨C, hC⟩ := ((finite_valuation_image ν hsep hsc T).image (fun z => |z|)).bddAbove
  have hv (z : F) (hz : z ∈ T) (hnz : z ≠ 0) : |ν z| ≤ max C 0 :=
    (hC (Set.mem_image_of_mem _ (Set.mem_image_of_mem ν
      (show z ∈ {x : F | x ∈ T ∧ x ≠ 0} from ⟨hz, hnz⟩)))).trans (le_max_left _ _)
  let B : ℤ := max C 0 + max C 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨2 * (Fintype.card ι : ℤ) * (B + 1), by positivity, ?_⟩
  intro a y ha hy haV hyW hz hmin
  refine circuit_bound (K := K) (fun i => a i * y i) (fun i => mul_ne_zero (ha i) (hy i))
    hz hmin (fun i => ν (y i)) B hB ?_
  intro n e c hinj hc he hli j
  have hn := Fintype.card_le_of_injective e hinj
  rw [Fintype.card_fin] at hn
  let x := fun k => a (e k) * y (e k)
  let z := fun k => y (e k)
  let M := normalizedDerivatives D x z
  have hM (σ : Fin n → Fin (n+1)) : (M.submatrix id σ).det ∈ T := by
    refine hdet n (by omega) _ ?_
    intro i k
    exact hder _ _ (hy (e (σ k))) (haV _) (hyW _) i.val (by omega)
  obtain ⟨σ, hσ, hs, hr⟩ := wronskian_circuit_ratio D hconst x z c
    (fun k => hy (e k)) hc he hli j
  have hratio : z j.succ / z 0 = (-(c 0 / c j.succ)) •
      ((M.submatrix id σ).det / (M.submatrix id Fin.succ).det) := by
    rw [Algebra.smul_def, map_neg, map_div₀]
    exact hr
  change |ν (z j.succ) - ν (z 0)| ≤ B
  rw [← hdiv _ _ (hy _) (hy _), hratio, hsc _ _ (neg_ne_zero.mpr
    (div_ne_zero (hc _) (hc _))) (div_ne_zero hσ hs), hdiv _ _ hσ hs]
  exact (abs_sub _ _).trans (add_le_add (hv _ (hM σ) hσ) (hv _ (hM Fin.succ) hs))

end Q475
end BaysSec_124

section BaysSec_125




 














































































 

public section

open Module








 

namespace Set.powersetCard



 
theorem subsingleton_iff {α : Type*} [Finite α] {n : ℕ} :
    Subsingleton (Set.powersetCard α n) ↔ n = 0 ∨ Nat.card α ≤ n := by
  rw [← not_nontrivial_iff_subsingleton, nontrivial_iff]
  omega

end Set.powersetCard

namespace Projectivization

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]


 
@[simp]
theorem mulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    mulHeight x = 1 := by
  rw [← x.mk_rep, mulHeight_mk]
  exact Height.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_eq_zero_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    logHeight x = 0 := by
  simp [logHeight_eq_log_mulHeight]

end Projectivization

namespace Submodule

open exteriorPower

section Degenerate

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {V : Submodule K (ι → K)}


 
private lemma bp125_subsingleton_powersetCard_finrank
    (h : finrank K V = 0 ∨ Fintype.card ι ≤ finrank K V) :
    Subsingleton (Set.powersetCard ι (finrank K V)) :=
  Set.powersetCard.subsingleton_iff.2 (by rwa [Nat.card_eq_fintype_card])

end Degenerate

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}



 

section Relative

variable [Height.AdmissibleAbsValues K]



 
noncomputable def mulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.mulHeight (V.pluckerPoint rfl)

 
noncomputable def logHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.logHeight (V.pluckerPoint rfl)


 
theorem mulHeight_eq_mulHeight_pluckerPoint (hV : finrank K V = k) :
    V.mulHeight = Projectivization.mulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

 
theorem logHeight_eq_logHeight_pluckerPoint (hV : finrank K V = k) :
    V.logHeight = Projectivization.logHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem logHeight_eq_log_mulHeight (V : Submodule K (ι → K)) :
    V.logHeight = Real.log V.mulHeight :=
  Projectivization.logHeight_eq_log_mulHeight _

 
theorem one_le_mulHeight (V : Submodule K (ι → K)) : 1 ≤ V.mulHeight :=
  Projectivization.one_le_mulHeight _

theorem mulHeight_pos (V : Submodule K (ι → K)) : 0 < V.mulHeight :=
  Projectivization.mulHeight_pos _

theorem mulHeight_ne_zero (V : Submodule K (ι → K)) : V.mulHeight ≠ 0 :=
  Projectivization.mulHeight_ne_zero _

theorem logHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.logHeight :=
  Projectivization.logHeight_nonneg _


 
@[simp]
theorem mulHeight_bot : (⊥ : Submodule K (ι → K)).mulHeight = 1 :=
  have := bp125_subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_bot : (⊥ : Submodule K (ι → K)).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_bot, Real.log_one]


 
@[simp]
theorem mulHeight_top : (⊤ : Submodule K (ι → K)).mulHeight = 1 :=
  have := bp125_subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.mulHeight_eq_one_of_subsingleton _

@[simp]
theorem logHeight_top : (⊤ : Submodule K (ι → K)).logHeight = 0 := by
  rw [logHeight_eq_log_mulHeight, mulHeight_top, Real.log_one]




 
theorem mulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).mulHeight = Height.mulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.mulHeight_mk,
    ← Height.mulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]), plucker_one_comp]

 
theorem logHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).logHeight = Height.logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_singleton hx,
    Height.logHeight_eq_log_mulHeight]



 
theorem mulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).mulHeight = Height.mulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.mulHeight_mk]

 
theorem logHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).logHeight = Height.logHeight (plucker k v) := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_range hv, Height.logHeight_eq_log_mulHeight]

end Relative






 

section Arakelov

variable [NumberField K]


 
noncomputable def arakelovMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovMulHeight (V.pluckerPoint rfl)

 
noncomputable def arakelovLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovLogHeight (V.pluckerPoint rfl)

theorem arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovMulHeight = Projectivization.arakelovMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem arakelovLogHeight_eq_arakelovLogHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovLogHeight = Projectivization.arakelovLogHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem arakelovLogHeight_eq_log_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.arakelovLogHeight = Real.log V.arakelovMulHeight :=
  Projectivization.arakelovLogHeight_eq_log_arakelovMulHeight _

theorem one_le_arakelovMulHeight (V : Submodule K (ι → K)) : 1 ≤ V.arakelovMulHeight :=
  Projectivization.one_le_arakelovMulHeight _

theorem arakelovMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.arakelovMulHeight :=
  Projectivization.arakelovMulHeight_pos _

theorem arakelovMulHeight_ne_zero (V : Submodule K (ι → K)) : V.arakelovMulHeight ≠ 0 :=
  Projectivization.arakelovMulHeight_ne_zero _

theorem arakelovLogHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.arakelovLogHeight :=
  Projectivization.arakelovLogHeight_nonneg _

@[simp]
theorem arakelovMulHeight_bot : (⊥ : Submodule K (ι → K)).arakelovMulHeight = 1 :=
  have := bp125_subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
theorem arakelovLogHeight_bot : (⊥ : Submodule K (ι → K)).arakelovLogHeight = 0 := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_bot, Real.log_one]

@[simp]
theorem arakelovMulHeight_top : (⊤ : Submodule K (ι → K)).arakelovMulHeight = 1 :=
  have := bp125_subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.arakelovMulHeight_eq_one_of_subsingleton _

@[simp]
theorem arakelovLogHeight_top : (⊤ : Submodule K (ι → K)).arakelovLogHeight = 0 := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_top, Real.log_one]

 
theorem arakelovMulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).arakelovMulHeight = NumberField.arakelovMulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.arakelovMulHeight_mk,
    ← NumberField.arakelovMulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]),
    plucker_one_comp]

 
theorem arakelovLogHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).arakelovLogHeight = NumberField.arakelovLogHeight x := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_span_singleton hx,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]


 
theorem arakelovMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovMulHeight = NumberField.arakelovMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.arakelovMulHeight_mk]

 
theorem arakelovLogHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovLogHeight = NumberField.arakelovLogHeight (plucker k v) := by
  rw [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_span_range hv,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]








 
theorem mulHeight_le_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.mulHeight ≤ V.arakelovMulHeight := by
  rw [mulHeight_eq_mulHeight_pluckerPoint (k := finrank K V) rfl,
    arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (k := finrank K V) rfl]
  exact Projectivization.mulHeight_le_arakelovMulHeight _

 
theorem logHeight_le_arakelovLogHeight (V : Submodule K (ι → K)) :
    V.logHeight ≤ V.arakelovLogHeight := by
  rw [logHeight_eq_log_mulHeight, arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Real.log_le_log (mulHeight_pos V) (mulHeight_le_arakelovMulHeight V)

end Arakelov






 

section Absolute

variable [CharZero K] [Algebra.IsAlgebraic ℚ K]


 
noncomputable def absMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absMulHeight (V.pluckerPoint rfl)

 
noncomputable def absLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absLogHeight (V.pluckerPoint rfl)

theorem absMulHeight_eq_absMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.absMulHeight = Projectivization.absMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem absLogHeight_eq_absLogHeight_pluckerPoint (hV : finrank K V = k) :
    V.absLogHeight = Projectivization.absLogHeight (V.pluckerPoint hV) := by
  subst hV
  rfl

theorem absLogHeight_eq_log_absMulHeight (V : Submodule K (ι → K)) :
    V.absLogHeight = Real.log V.absMulHeight :=
  Projectivization.absLogHeight_eq_log_absMulHeight _

theorem one_le_absMulHeight (V : Submodule K (ι → K)) : 1 ≤ V.absMulHeight :=
  Projectivization.one_le_absMulHeight _

theorem absMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.absMulHeight :=
  Projectivization.absMulHeight_pos _

theorem absMulHeight_ne_zero (V : Submodule K (ι → K)) : V.absMulHeight ≠ 0 :=
  Projectivization.absMulHeight_ne_zero _

theorem absLogHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.absLogHeight :=
  Projectivization.absLogHeight_nonneg _

@[simp]
theorem absMulHeight_bot : (⊥ : Submodule K (ι → K)).absMulHeight = 1 :=
  have := bp125_subsingleton_powersetCard_finrank (.inl (finrank_bot K (ι → K)))
  Projectivization.absMulHeight_eq_one_of_subsingleton _

@[simp]
theorem absLogHeight_bot : (⊥ : Submodule K (ι → K)).absLogHeight = 0 := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_bot, Real.log_one]

@[simp]
theorem absMulHeight_top : (⊤ : Submodule K (ι → K)).absMulHeight = 1 :=
  have := bp125_subsingleton_powersetCard_finrank (V := (⊤ : Submodule K (ι → K)))
    (.inr (by rw [finrank_top, finrank_fintype_fun_eq_card]))
  Projectivization.absMulHeight_eq_one_of_subsingleton _

@[simp]
theorem absLogHeight_top : (⊤ : Submodule K (ι → K)).absLogHeight = 0 := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_top, Real.log_one]

 
theorem absMulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).absMulHeight = NumberField.absMulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [absMulHeight_eq_absMulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.absMulHeight_mk,
    ← NumberField.absMulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]),
    plucker_one_comp]

 
theorem absLogHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).absLogHeight = NumberField.absLogHeight x := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_span_singleton hx,
    NumberField.absLogHeight_eq_log_absMulHeight]


 
theorem absMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).absMulHeight = NumberField.absMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [absMulHeight_eq_absMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.absMulHeight_mk]

 
theorem absLogHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).absLogHeight = NumberField.absLogHeight (plucker k v) := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_span_range hv,
    NumberField.absLogHeight_eq_log_absMulHeight]


 
theorem absMulHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absMulHeight = V.mulHeight ^ ((finrank ℚ K : ℝ))⁻¹ :=
  Projectivization.absMulHeight_eq _

 
theorem absLogHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absLogHeight = ((finrank ℚ K : ℝ))⁻¹ * V.logHeight := by
  rw [absLogHeight_eq_log_absMulHeight, absMulHeight_eq, Real.log_rpow (mulHeight_pos V),
    logHeight_eq_log_mulHeight, mul_comm]

end Absolute

end Submodule



 

section Examples

open Submodule



 
example : (span ℚ {![(1 : ℚ), 3]}).mulHeight = 3 := by
  rw [mulHeight_span_singleton (by simp), Height.mulHeight_swap,
    ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
  norm_num





 
example : (⊤ : Submodule ℚ (Fin 2 → ℚ)).mulHeight = 1 ∧
    (⊤ : Submodule ℚ (Fin 2 → ℚ)).mulHeight < (span ℚ {![(1 : ℚ), 3]}).mulHeight := by
  refine ⟨mulHeight_top, ?_⟩
  rw [mulHeight_top]
  rw [show (span ℚ {![(1 : ℚ), 3]}).mulHeight = 3 from by
    rw [mulHeight_span_singleton (by simp), Height.mulHeight_swap,
      ← Height.mulHeight₁_eq_mulHeight, Rat.mulHeight₁_eq_max]
    norm_num]
  norm_num


 
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {x : ι → K} (hx : x ≠ 0) :
    (⊥ : Submodule K (ι → K)).mulHeight = 1 ∧ (⊤ : Submodule K (ι → K)).mulHeight = 1 ∧
      (span K {x}).mulHeight = Height.mulHeight x :=
  ⟨mulHeight_bot, mulHeight_top, mulHeight_span_singleton hx⟩

end Examples

end
end BaysSec_125
