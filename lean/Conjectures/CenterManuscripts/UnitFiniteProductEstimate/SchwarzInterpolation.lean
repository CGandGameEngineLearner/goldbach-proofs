import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.LocalAnalysis
import Mathlib.Algebra.FiniteSupport.Basic

-- Moments

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K}
  {ι κ : Type} [Fintype ι]

def direction (t : ι → ℤ) (j : ι) (a : ι → ℤ) (i : ι) : ℤ :=
  t j * a i - a j * t i

def Moments (A : Finset κ) (c : κ → K) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (m : ℕ) : Prop :=
  ∀ k : ℕ, k < m → ∀ w : Fin k → ι,
    ∑ b ∈ A, c b * ∏ i, (direction t j (a b) (w i) : K) = 0

lemma frequency_on_kernel {l : ι → Kv v} {t : ι → ℤ} (hl : ∑ i, (t i:Kv v) * l i = 0)
    (j : ι) (a : ι → ℤ) :
    (t j:Kv v) * frequency a l = frequency (direction t j a) l := by
  unfold frequency direction
  simp only [Int.cast_sub,Int.cast_mul,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,hl,mul_zero,
    sub_zero]

lemma frequency_power (l : ι → Kv v) (a : ι → ℤ) (k : ℕ) :
    frequency a l ^ k =
      ∑ w : Fin k → ι, (∏ i, (a (w i):Kv v)) * ∏ i, l (w i) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k ↦ ι)
    (fun (_ : Fin k) i ↦ (a i : Kv v) * l i)
  simpa only [prod_const, card_univ, Fintype.card_fin,prod_mul_distrib,frequency] using h

theorem Moments.vanish {A : Finset κ} {c : κ → K} {a : κ → ι → ℤ} {t : ι → ℤ}
    {j : ι} {m : ℕ} (h : Moments A c a t j m) {l : ι → Kv v}
    (hl : ∑ i, (t i:Kv v) * l i = 0) (hj : (t j : Kv v) ≠ 0) (k : ℕ) (hk : k < m) :
    jet A (fun b ↦ FinitePlace.embedding v.maximalIdeal (c b)) a l k = 0 := by
  let f := FinitePlace.embedding (K := K) v.maximalIdeal
  have hv (w : Fin k → ι) :
      ∑ b ∈ A, f (c b) * ∏ i, (direction t j (a b) (w i) : Kv v) = 0 := by
    have he := congrArg f (h k hk w)
    simpa only [map_sum,map_mul,map_prod,map_intCast,map_zero] using he
  have he : ∑ b ∈ A, f (c b) * frequency (direction t j (a b)) l ^ k = 0 := by
    simp only [frequency_power, mul_sum, ← mul_assoc]
    rw [sum_comm]
    exact sum_eq_zero fun w _ ↦ by rw [← sum_mul,hv,zero_mul]
  have hs : ∑ b ∈ A, f (c b) * frequency (a b) l ^ k = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero k hj)
    rw [mul_zero,mul_sum]
    refine (sum_congr rfl fun b _ ↦ ?_).trans he
    rw [mul_left_comm,← mul_pow,frequency_on_kernel hl]
  unfold jet
  simp only [← mul_div_assoc,← sum_div]
  exact (congrArg (· / (k.factorial:Kv v)) hs).trans (zero_div _)

variable {p r s : ℕ} {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}

theorem LocalForm.moment_extrapolation (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B)) :
    ∃ j : Fin (s-1), ‖(t j:Kv v)‖ = 1 ∧
      ∀ {I : Type} (A : Finset I) (c : I → K) (a : I → Fin (s-1) → ℤ)
        (m n : ℕ), (∀ b ∈ A, v (c b) ≤ 1) → Moments A c a t j m →
        logHeight₁ (algebraicValue v p r u A c a n) < m * (log (normQ v)/2) →
        logHeight₁ (algebraicValue v p r u A c a n) + loss v p ≤
          T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B →
        algebraicValue v p r u A c a n = 0 := by
  obtain ⟨j,l,hj,hl,_,herr,hbound⟩ := h.project
  refine ⟨j,hj,?_⟩
  intro I A c a m n hc hm hh ht
  exact h.extrapolate_zero hsmall herr hbound hc
    (hm.vanish hl (norm_ne_zero_iff.mp (hj.trans_ne one_ne_zero))) n hh ht

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- BoxHeight

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Matveev/PolynomialHeight.lean in lean-matveev-theorem v0.2.0
by Javier Cobos del Álamo and the lean-matveev-theorem contributors.
https://github.com/jcobosmeta/lean-matveev-theorem
We work directly with indexed sums, allowing repeated monomials.
-/


namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open Height Real Finset AdmissibleAbsValues NumberField
variable {ι κ : Type} [Fintype ι] {K : Type} [Field K]

lemma abv_intCast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ c.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n

lemma one_le_prod_max_pow (v : AbsoluteValue K ℝ) (x : ι → K) (e : ι → ℕ) :
    1 ≤ ∏ i, max (v (x i)) 1 ^ e i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        (fun i _ ↦ one_le_pow₀ (le_max_right _ _))


variable (A : Finset κ) (c : κ → ℤ) (a : κ → ι → ℕ) (x : ι → K) (L : ι → ℕ)

def polyVal : K := ∑ b ∈ A, (c b : K) * ∏ i, x i ^ a b i

lemma abv_term_le (v : AbsoluteValue K ℝ) {b : κ} (hb : ∀ i, a b i ≤ L i) :
    v (∏ i, x i ^ a b i) ≤ ∏ i, max (v (x i)) 1 ^ L i := by
  rw [v.map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun i _ ↦ ?_
  rw [v.map_pow]
  exact (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ 1) _).trans
    (pow_le_pow_right₀ (le_max_right _ _) (hb i))

lemma box_arch (v : AbsoluteValue K ℝ) (ha : ∀ b ∈ A, ∀ i, a b i ≤ L i) :
    v (polyVal A c a x) ≤ (∑ b ∈ A, (c b).natAbs : ℕ) * ∏ i, max (v (x i)) 1 ^ L i := by
  rw [polyVal, Nat.cast_sum, Finset.sum_mul]
  grw [AbsoluteValue.sum_le]
  refine Finset.sum_le_sum fun b hb ↦ ?_
  rw [v.map_mul]
  exact mul_le_mul (abv_intCast_le v _) (abv_term_le a x L v (ha b hb)) (v.nonneg _)
    (Nat.cast_nonneg _)

lemma box_nonarch {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (ha : ∀ b ∈ A, ∀ i, a b i ≤ L i) :
    v (polyVal A c a x) ≤ ∏ i, max (v (x i)) 1 ^ L i := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa [polyVal] using zero_le_one.trans (one_le_prod_max_pow v x L)
  obtain ⟨b, hb, hle⟩ := hv.finset_image_add_of_nonempty
    (fun b ↦ (c b : K) * ∏ i, x i ^ a b i) hA
  refine hle.trans ?_
  rw [v.map_mul]
  exact (mul_le_mul (IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg hv)
    (abv_term_le a x L v (ha b hb)) (v.nonneg _) zero_le_one).trans_eq (one_mul _)

variable [NumberField K]
lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1).HasFiniteMulSupport := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  exact .max (by fun_prop (disch := assumption)) (by fun_prop)


variable (ha : ∀ b ∈ A, ∀ i, a b i ≤ L i)
include ha

theorem mulHeight₁_box :
    mulHeight₁ (polyVal A c a x) ≤
      max ((∑ b ∈ A, (c b).natAbs : ℕ) : ℝ) 1 ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ L i := by
  set R : ℝ := max ((∑ b ∈ A, (c b).natAbs : ℕ) : ℝ) 1 with hL_def
  have hL : 1 ≤ R := le_max_right _ _
  set y := polyVal A c a x
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ L i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  -- Unfold all heights into archimedean and nonarchimedean parts.
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · -- archimedean part
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ R * M w.val := fun w ↦
      max_le ((box_arch A c a x L w.val ha).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hM _))))
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (R * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = R ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ L i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · -- nonarchimedean part
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ L i).HasFiniteMulSupport := fun i ↦
      (hasFiniteMulSupport_max_one (x i)).fun_pow _
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            exact .prod hfin _
          · exact max_le (box_nonarch A c a x L (isNonarchimedean _ v.prop) ha)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ L i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

/-- **Height of a polynomial value**: `D h(P(x)) ≤ D log L(P) + Σᵢ deg_{Xᵢ}(P) · D h(xᵢ)`. -/
theorem logHeight₁_box :
    logHeight₁ (polyVal A c a x) ≤
      Module.finrank ℚ K * log ((∑ b ∈ A, (c b).natAbs : ℕ)) + ∑ i, L i * logHeight₁ (x i) := by
  have hlog : log (max ((∑ b ∈ A, (c b).natAbs : ℕ) : ℝ) 1) = log ((∑ b ∈ A, (c b).natAbs : ℕ)) := by
    rcases Nat.eq_zero_or_pos ((∑ b ∈ A, (c b).natAbs : ℕ)) with h | h
    · simp [h]
    · rw [max_eq_left (by exact_mod_cast Nat.succ_le_of_lt h)]
  have h := log_le_log (by positivity) (mulHeight₁_box A c a x L ha)
  rw [log_mul (by positivity) (by positivity), log_pow, hlog, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- LaurentHeight

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {ι κ : Type} [Fintype ι]
    {v : FinitePlace K} {p r : ℕ} {u : ι → K} {a : κ → ι → ℤ} {A : Finset κ}

def boxCost (u : ι → K) (L R : ι → ℕ) : ℝ :=
  ∑ i, ((L i:ℝ) + (R i:ℝ)) * logHeight₁ (u i)

omit [NumberField K] in
lemma split_zpow {x : K} (hx : x ≠ 0) (e : ℤ) (n : ℕ) :
    (x ^ e) ^ n = (x ^ n) ^ e.toNat * ((x ^ n)⁻¹) ^ (-e).toNat := by
  conv_lhs => rw [← Int.toNat_sub_toNat_neg e, zpow_sub₀ hx, zpow_natCast, zpow_natCast,
    div_pow, pow_right_comm, pow_right_comm x (-e).toNat]
  rw [inv_pow, div_eq_mul_inv]

def rawValue (u : ι → K) (A : Finset κ) (c : κ → ℤ) (a : κ → ι → ℤ) (N : ℕ) :=
  ∑ b ∈ A, (c b : K) * (∏ i, u i ^ a b i) ^ N

lemma algebraic_eq_raw (hu : ∀ i, u i ≠ 0) (hv : ∀ b ∈ A, v (∏ i, u i ^ a b i) = 1)
    (c : κ → ℤ) (p r n : ℕ) :
    algebraicValue v p r u A (fun b ↦ (c b : K)) a n = rawValue u A c a (liftExp v p r * n) := by
  refine sum_congr rfl fun b hb ↦ ?_
  rw [localUnit_prod v hu (hv b hb)]

theorem raw_height
    (hu : ∀ i, u i ≠ 0)
    (c : κ → ℤ) (L R : ι → ℕ) (ha : ∀ b ∈ A, ∀ i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (N : ℕ) :
    logHeight₁ (rawValue u A c a N) ≤
      Module.finrank ℚ K * log (∑ b ∈ A, (c b).natAbs : ℕ) +
      (N:ℝ) * boxCost u L R := by
  let x : ι ⊕ ι → K := Sum.elim (fun i ↦ u i ^ N) (fun i ↦ (u i ^ N)⁻¹)
  let d : κ → ι ⊕ ι → ℕ := fun b ↦
    Sum.elim (fun i ↦ (a b i).toNat) (fun i ↦ (-a b i).toNat)
  have hd : ∀ b ∈ A, ∀ i, d b i ≤ Sum.elim L R i := by
    intro b hb i
    cases i with
    | inl i => exact Int.toNat_le.mpr (ha b hb i).2
    | inr i => exact Int.toNat_le.mpr (neg_le.mp (ha b hb i).1)
  have he : rawValue u A c a N = polyVal A c d x := by
    unfold rawValue polyVal
    refine sum_congr rfl fun b hb ↦ congrArg ((c b:K) * ·) ?_
    rw [← prod_pow, Fintype.prod_sum_type, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ ↦ split_zpow (hu i) (a b i) N
  rw [he]
  refine (logHeight₁_box A c d x _ hd).trans_eq (congrArg (fun z : ℝ ↦ Module.finrank ℚ K * log (∑ b ∈ A, (c b).natAbs : ℕ) + z) ?_)
  rw [Fintype.sum_sum_type,boxCost, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [x, Sum.elim_inl, Sum.elim_inr, logHeight₁_inv, logHeight₁_pow]
  ring

theorem algebraic_height (v : FinitePlace K) (p r : ℕ)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ b ∈ A, v (∏ i, u i ^ a b i) = 1)
    (c : κ → ℤ) (L R : ι → ℕ) (ha : ∀ b ∈ A, ∀ i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (n : ℕ) :
    logHeight₁ (algebraicValue v p r u A (fun b ↦ (c b : K)) a n) ≤
      Module.finrank ℚ K * log (∑ b ∈ A, (c b).natAbs : ℕ) +
      (liftExp v p r * n : ℕ) * boxCost u L R := by
  rw [algebraic_eq_raw hu hv]
  exact raw_height hu c L R ha _

lemma log_sum_coeff_le {c : κ → ℤ} {C : ℝ} (hA : A.Nonempty) (hC : 1 ≤ C)
    (hc : ∀ b ∈ A, |(c b:ℝ)| ≤ C) :
    log (∑ b ∈ A, (c b).natAbs : ℕ) ≤ log (A.card : ℝ) + log C := by
  have h1 := hA.card_pos
  have h2 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [← Real.log_mul (by positivity) h2.ne']
  rcases Nat.eq_zero_or_pos (∑ b ∈ A, (c b).natAbs) with h | h
  · rw [h,Nat.cast_zero,log_zero]
    exact log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast h1) hC)
  apply log_le_log (by positivity)
  rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun b hb ↦ ?_
  simpa using hc b hb

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Weights

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] {ι κ : Type} {k m : ℕ}
  {a : κ → ι → ℤ} {A : Finset κ} {c : κ → ℤ} {t : ι → ℤ} {j : ι}

def weights (c : κ → ℤ) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (w : Fin k → ι)
    (b : κ) : ℤ := c b * ∏ l, direction t j (a b) (w l)

lemma Moments.weights (h : Moments A (fun b ↦ (c b:K)) a t j m) (w : Fin k → ι) :
    Moments A (fun b ↦ (weights c a t j w b:K)) a t j (m-k) := by
  intro d hd z
  have he := h (k+d) (by omega) (Fin.append w z)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] at he
  simpa only [UnitFiniteProductEstimate.weights, Int.cast_mul, Int.cast_prod, mul_assoc] using he

variable {B D C : ℝ}

lemma direction_abs_le (ht : ∀ i, |(t i:ℝ)| ≤ B) {b : κ}
    (ha : ∀ i, |(a b i:ℝ)| ≤ D) (j i : ι) :
    |(direction t j (a b) i:ℝ)| ≤ 2 * B * D := by
  have hB := (abs_nonneg _).trans (ht j)
  have hD := (abs_nonneg _).trans (ha i)
  simp only [direction, Int.cast_sub, Int.cast_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,show 2 * B * D = B*D+D*B by ring]
  exact add_le_add (mul_le_mul (ht j) (ha i) (abs_nonneg _) hB)
    (mul_le_mul (ha j) (ht i) (abs_nonneg _) hD)

lemma weights_abs_le (ht : ∀ i, |(t i:ℝ)| ≤ B) {b : κ}
    (hc : |(c b:ℝ)| ≤ C) (ha : ∀ i, |(a b i:ℝ)| ≤ D) (j : ι) (w : Fin k → ι) :
    |(weights c a t j w b:ℝ)| ≤ C * (2 * B * D)^k := by
  simp only [weights, Int.cast_mul, Int.cast_prod, abs_mul, abs_prod]
  refine mul_le_mul hc ?_ (prod_nonneg fun _ _ ↦ abs_nonneg _) ((abs_nonneg _).trans hc)
  exact (prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun l _ ↦ direction_abs_le ht ha j (w l)).trans_eq
    (by simp)

def weightCost (d N : ℕ) (C B D : ℝ) (k : ℕ) :=
  d * (log (N:ℝ) + (log C + k * log (2*B*D)))

variable [Fintype ι] [NumberField K] {u : ι → K} {v : FinitePlace K}

theorem weighted_raw_height (hu : ∀ i, u i ≠ 0)
    (L R : ι → ℕ) (ha : ∀ b ∈ A, ∀ i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (hA : A.Nonempty) (hC : 1 ≤ C) (hc : ∀ b ∈ A, |(c b:ℝ)| ≤ C)
    (hD : 1 ≤ D) (ha' : ∀ b ∈ A, ∀ i, |(a b i:ℝ)| ≤ D)
    (hB : 1 ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ B) (j : ι) (w : Fin k → ι) (n : ℕ) :
    logHeight₁ (rawValue u A (weights c a t j w) a n) ≤
      weightCost (Module.finrank ℚ K) A.card C B D k +
      (n:ℝ) * boxCost u L R := by
  refine (raw_height hu _ L R ha n).trans (add_le_add ?_ le_rfl)
  have h1 : 1 ≤ 2*B*D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hB) hD
  have he := log_sum_coeff_le hA (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ h1 (n := k)))
    (c := weights c a t j w) (fun b hb ↦ weights_abs_le ht (hc b hb) (ha' b hb) j w)
  rw [log_mul (by linarith : C ≠ 0) (pow_ne_zero _ (by linarith)),log_pow] at he
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

theorem weighted_height (p r : ℕ) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ b ∈ A, v (∏ i, u i ^ a b i) = 1)
    (L R : ι → ℕ) (ha : ∀ b ∈ A, ∀ i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ))
    (hA : A.Nonempty) (hC : 1 ≤ C) (hc : ∀ b ∈ A, |(c b:ℝ)| ≤ C)
    (hD : 1 ≤ D) (ha' : ∀ b ∈ A, ∀ i, |(a b i:ℝ)| ≤ D)
    (hB : 1 ≤ B) (ht : ∀ i, |(t i:ℝ)| ≤ B) (j : ι) (w : Fin k → ι) (n : ℕ) :
    logHeight₁ (algebraicValue v p r u A (fun b ↦ (weights c a t j w b:K)) a n) ≤
      weightCost (Module.finrank ℚ K) A.card C B D k +
      (liftExp v p r * n : ℕ) * boxCost u L R := by
  rw [algebraic_eq_raw hu hv]
  exact weighted_raw_height hu L R ha hA hC hc hD ha' hB ht j w _

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Propagation

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}

def node {ι : Type} [Fintype ι] (u : ι → K) (a : ι → ℤ) (n : ℕ) : K :=
  (∏ i, u i ^ a i) ^ n

def atNode {ι κ : Type} [Fintype ι] (u : ι → K) (c : κ → ℤ) (a : κ → ι → ℤ)
    (n : ℕ) (b : κ) : K := (c b:K) * node u (a b) n

lemma eval_weights {ι κ : Type} [Fintype ι] {A : Finset κ} {u : ι → K} {a : κ → ι → ℤ}
    {t : ι → ℤ} {j : ι} {k : ℕ} (c : κ → ℤ) (w : Fin k → ι)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ b ∈ A, v (∏ i, u i ^ a b i) = 1) (n : ℕ) :
    algebraicValue v p r u A (fun b ↦ (weights c a t j w b:K)) a n =
    ∑ b ∈ A, atNode u c a (liftExp v p r * n) b * ∏ i, (direction t j (a b) (w i):K) := by
  unfold algebraicValue atNode node weights
  refine sum_congr rfl fun b hb ↦ ?_
  dsimp only
  rw [localUnit_prod v hu (hv b hb),Int.cast_mul,Int.cast_prod,mul_right_comm]

theorem LocalForm.propagate (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B)) :
    ∃ j : Fin (s-1), ‖(t j:Kv v)‖ = 1 ∧
      ∀ {I : Type} (A : Finset I) (c : I → ℤ) (a : I → Fin (s-1) → ℤ)
        (L R : Fin (s-1) → ℕ) (C D : ℝ) (m n l : ℕ),
        A.Nonempty → (∀ b ∈ A, v (∏ i, u i ^ a b i) = 1) →
        (∀ b ∈ A, ∀ i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ)) →
        1 ≤ C → (∀ b ∈ A, |(c b:ℝ)| ≤ C) → 1 ≤ D →
        (∀ b ∈ A, ∀ i, |(a b i:ℝ)| ≤ D) →
        Moments A (fun b ↦ (c b:K)) a t j m →
        (∀ k < l, let H := weightCost (Module.finrank ℚ K) A.card C B D k +
            (liftExp v p r * n : ℕ) * boxCost u L R
          H < (m-k:ℕ) * (log (normQ v)/2) ∧
          H + loss v p ≤ T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) →
        Moments A (atNode u c a (liftExp v p r * n)) a t j l := by
  obtain ⟨j,hj,he⟩ := h.moment_extrapolation hsmall
  refine ⟨j,hj,?_⟩
  intro I A c a L R C D m n l hA hv ha hC hc hD ha' hm hcost k hk w
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  have hh := weighted_height p r h.nonzero hv L R ha hA hC hc hD ha' hB h.coeff j w n
  rw [← eval_weights (p := p) (r := r) c w h.nonzero hv n]
  apply he _ _ _ (m-k) n _ (hm.weights w) (hh.trans_lt (hcost k hk).1)
    ((add_le_add hh le_rfl).trans (hcost k hk).2)
  exact fun b _ ↦ IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (v_neg v)
    (FinitePlace.add_le v)

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Step

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Finset
variable {K : Type} [Field K] [NumberField K] {p r : ℕ} (v : FinitePlace K)

theorem principal_deep (hp : p.Prime) (hvp : v (p:K) < 1) (hpq : p ≤ normQ v)
    {r : ℕ} (hr : Module.finrank ℚ K < p^r * (p-1)) {x : K} (hx : v (1-x) < 1) :
    let m := p^r
    v (1-x^m) < 1 ∧ v (1-x^m)^(p-1) < v (p:K) := by
  dsimp only
  have h := power_progress v hp hvp hx r
  refine ⟨h.1, h.2.elim id fun hle ↦ ?_⟩
  have hp' : 0 < v (p:K) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  refine (pow_le_pow_left₀ (apply_nonneg _ _) hle _).trans_lt ?_
  rw [← pow_mul]
  by_cases hz : 1-x = 0
  · rw [hz, map_zero, zero_pow (by omega : p^r * (p-1) ≠ 0)]
    exact hp'
  have hl := discrete v hz hx
  have ha : 0 < v (1-x) := FinitePlace.pos_iff.mpr hz
  rw [← Real.log_lt_log_iff (by positivity) hp', log_pow]
  have hq := logQ_pos v
  have h2 := mul_lt_mul_of_pos_right (Nat.cast_lt (α := ℝ) |>.mpr hr) hq
  have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log
    (by exact_mod_cast hp.pos : 0 < (p:ℝ)) (Nat.cast_le.mpr hpq))
    (Nat.cast_nonneg (Module.finrank ℚ K) (α := ℝ))
  linarith only [h2,h3,nat_local v hp.ne_zero, mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (p^r * (p-1)) (α := ℝ))]

structure Step (v : FinitePlace K) (p r M d : ℕ) (x : K) : Prop where
  unit : v x = 1
  close : v (1-x^M) < 1
  deep : v (1-x^M)^(p-1) < v (p:K)
  scale : M*d = liftExp v p r
  coprime : ‖(d:Kv v)‖ = 1

variable {v}

theorem Step.full (h : Depth v p r) {x : K} (hx : v x = 1) :
    Step v p r (liftExp v p r) 1 x := by
  have h1 := all_units_deep v h.prime h.small h.le h.deep hx
  exact ⟨hx,h1.1,h1.2,mul_one _,by simp⟩

theorem Step.reduced (h : Depth v p r) (hq : ∃ f : ℕ, 0 < f ∧ normQ v = p^f)
    {x : K} (hx : v (1-x) < 1) :
    Step v p r (p^r) (normQ v-1) x := by
  have h1 := principal_deep v h.prime h.small h.le h.deep hx
  refine ⟨unit_of_close v hx,h1.1,h1.2,mul_comm _ _,?_⟩
  obtain ⟨f,hf,he⟩ := hq
  have hn : ¬ (p:ℤ) ∣ ((normQ v-1:ℕ):ℤ) := by
    intro hd
    have h2 := Nat.dvd_sub (show p ∣ normQ v by rw [he]; exact dvd_pow_self _ hf.ne')
      (Int.natCast_dvd_natCast.mp hd)
    rw [Nat.sub_sub_self (normQ_gt v).le] at h2
    exact h.prime.not_dvd_one h2
  simpa only [Int.cast_natCast] using unit_coeff h.prime h.small hn

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- ScaledLog

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r M d : ℕ}
    {ι κ : Type} [Fintype ι]

theorem Step.exp_log {x : K} (h : Step v p r M d x) (D : Depth v p r)
    (hr : 2 * Module.finrank ℚ K < p^r*(p-1)) :
    expKv (localLog v p r x / (d:Kv v)) = FinitePlace.embedding v.maximalIdeal (x^M) := by
  let y := FinitePlace.embedding v.maximalIdeal (x^M)
  let z := expKv (localLog v p r x / (d:Kv v))
  have hd : (d:Kv v) ≠ 0 := norm_ne_zero_iff.mp (h.coprime.trans_ne one_ne_zero)
  have hd' : v (d:K) = 1 := (Depth.cast_norm (v := v) (p := d)).symm.trans h.coprime
  have hy : ‖y‖ = 1 := by unfold y; rw [FinitePlace.norm_embedding_eq,map_pow,h.unit,one_pow]
  have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have hx : ‖localLog v p r x / (d:Kv v)‖ ≤ rad v p := by
    rw [norm_div,h.coprime,div_one]
    exact D.radius hr h.unit
  have he : z^d = y^d := by
    rw [show z = _ from rfl,← D.exp_nat hx d,mul_div_cancel₀ _ hd,D.exp_log hr h.unit,
      ← h.scale,pow_mul,map_pow]
  have hnorm : ‖localLog v p r x / (d:Kv v)‖ = v (1-x^M) := by
    rw [norm_div,h.coprime,div_one,D.log_norm h.unit,← h.scale,pow_mul,
      lifting v D.prime D.small d h.close h.deep,hd',mul_one]
  have hy' : ‖y-1‖ = v (1-x^M) := by
    rw [← FinitePlace.norm_embedding_eq v, map_sub, map_one, norm_sub_rev]
  have hq : ‖1-z/y‖ ≤ v (1-x^M) := by
    rw [norm_sub_rev, div_sub_one hy0, norm_div,hy,div_one,
      show z-y = (z-1)+ -(y-1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((D.exp_close hx).trans_eq hnorm) ?_)
    rw [norm_neg,hy']
  have ht := D.completion_lifting (hq.trans_lt h.close)
    ((pow_le_pow_left₀ (norm_nonneg _) hq (p-1)).trans_lt h.deep) d
  rw [div_pow,he,div_self (pow_ne_zero _ hy0),sub_self,norm_zero,hd',mul_one] at ht
  exact (div_eq_one_iff_eq hy0).mp (sub_eq_zero.mp (norm_eq_zero.mp ht.symm)).symm

def rescale (d : ℕ) (l : ι → Kv v) (i : ι) := l i / (d:Kv v)

lemma frequency_rescale (a : ι → ℤ) (d : ℕ) (l : ι → Kv v) :
    frequency a (rescale d l) = frequency a l / (d:Kv v) := by
  simp only [frequency,rescale,← mul_div_assoc,← sum_div]

lemma jet_rescale (A : Finset κ) (c : κ → Kv v) (a : κ → ι → ℤ)
    (l : ι → Kv v) (d k : ℕ) :
    jet A c a (rescale d l) k = jet A c a l k / (d:Kv v)^k := by
  rw [jet,jet,sum_div]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [frequency_rescale,div_pow]
  ring

lemma Step.exp_frequency {u : ι → K} {a : ι → ℤ} (h : Step v p r M d (∏ i, u i ^ a i))
    (D : Depth v p r) (hr : 2 * Module.finrank ℚ K < p^r*(p-1))
    (hu : ∀ i, u i ≠ 0) (n : ℕ) :
    expKv ((n:Kv v) * frequency a (rescale d (fun i ↦ localLog v p r (localUnit v (u i))))) =
      FinitePlace.embedding v.maximalIdeal (node u a (M*n)) := by
  have hi (i) : v (localUnit v (u i)^a i) = 1 := by
    rw [map_zpow₀,localUnit_val v (hu i),one_zpow]
  have he : frequency a (fun i ↦ localLog v p r (localUnit v (u i))) =
      localLog v p r (∏ i, u i^a i) := by
    rw [← localUnit_prod v hu h.unit,D.log_prod hi]
    exact sum_congr rfl fun i _ ↦ (D.log_zpow (localUnit_val v (hu i)) _).symm
  have hb : ‖localLog v p r (∏ i, u i^a i) / (d:Kv v)‖ ≤ rad v p := by
    rw [norm_div,h.coprime,div_one]
    exact D.radius hr h.unit
  rw [frequency_rescale,he,D.exp_nat hb,h.exp_log D hr,node,pow_mul,map_pow,map_pow,map_pow]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- Division

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
namespace Interpolation
noncomputable section
variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {c : ℕ → F} {A ρ : ℝ} {a b : F}

structure Decay (c : ℕ → F) (A ρ : ℝ) : Prop where
  nonneg : 0 ≤ A
  rate : 0 ≤ ρ
  lt : ρ < 1
  bound : ∀ k, ‖c k‖ ≤ A * ρ^k

def series (c : ℕ → F) (a : F) (k : ℕ) := ∑' n, a^n * c (n+k)
def quotient (c : ℕ → F) (a : F) (k : ℕ) := series c a (k+1)
def term (c : ℕ → F) (a : F) (k n : ℕ) :=
  ((n+k).choose k:F) * (a^n * c (n+k))
def coeff (c : ℕ → F) (a : F) (k : ℕ) := ∑' n, term c a k n

omit [CompleteSpace F] in
lemma nat_norm (n : ℕ) : ‖(n : F)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n h =>
    rw [Nat.cast_succ]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (norm_one.le))

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma coeff_zero (c : ℕ → F) (a : F) : coeff c a 0 = series c a 0 := by
  simp [coeff, term, series]

namespace Decay
variable (h : Decay c A ρ) (ha : ‖a‖ ≤ 1)
include h ha

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma summand_le (k n : ℕ) : ‖a^n * c (n+k)‖ ≤ A * ρ^k * ρ^n := by
  rw [norm_mul, norm_pow]
  refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)).trans
    ((h.bound _).trans_eq ?_)
  rw [pow_add]
  ring

lemma summable (k : ℕ) : Summable fun n ↦ a^n * c (n+k) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one h.rate h.lt).mul_left _)
    (h.summand_le ha k)

lemma terms (k : ℕ) : Summable (term c a k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one h.rate h.lt).mul_left (A * ρ^k)) fun n ↦ ?_
  rw [term,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (nat_norm _)).trans (h.summand_le ha k n)

lemma series_le (k : ℕ) : ‖series c a k‖ ≤ A * ρ^k := by
  refine (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le fun n ↦ ?_)
  exact (h.summand_le ha k n).trans (mul_le_of_le_one_right
    (mul_nonneg h.nonneg (pow_nonneg h.rate _)) (pow_le_one₀ h.rate h.lt.le))

lemma divide : Decay (quotient c a) (A * ρ) ρ := by
  refine ⟨mul_nonneg h.nonneg h.rate,h.rate,h.lt,fun k ↦ ?_⟩
  rw [quotient, mul_assoc, ← pow_succ']
  exact h.series_le ha _

lemma series_step (k : ℕ) :
    series c a k = c k + a * quotient c a k := by
  unfold quotient series
  rw [(h.summable ha k).tsum_eq_zero_add, ← (h.summable ha (k+1)).tsum_mul_left]
  simp only [pow_zero,one_mul,zero_add]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [pow_succ',mul_assoc,show n + 1 + k = n + (k+1) by omega]

lemma reconstruct (k : ℕ) :
    quotient c a k = c (k+1) + a * quotient c a (k+1) := h.series_step ha _

lemma eval_division (hb : ‖b‖ ≤ 1) :
    coeff c b 0 = coeff c a 0 + (b-a)*coeff (quotient c a) b 0 := by
  have hq := h.divide ha
  have he : series (quotient c a) b 0 = series c b 1 + a * series (quotient c a) b 1 := by
    unfold series
    rw [← (hq.summable hb 1).tsum_mul_left,← (h.summable hb 1).tsum_add
      ((hq.summable hb 1).mul_left _)]
    refine tsum_congr fun n ↦ ?_
    rw [Nat.add_zero,h.reconstruct ha n]
    ring
  rw [coeff_zero,coeff_zero,coeff_zero,h.series_step hb 0,h.series_step ha 0]
  rw [quotient,quotient]
  rw [hq.series_step hb 0] at he
  rw [hq.series_step hb 0]
  unfold quotient at he ⊢
  linear_combination -b * he

end Decay
end
end Interpolation
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- DividedJets

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
noncomputable section
variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {c : ℕ → F} {A ρ : ℝ} {a b : F}

namespace Decay
variable (h : Decay c A ρ) (ha : ‖a‖ ≤ 1)
include h ha

lemma div_succ_term (b : F) (k n : ℕ) :
    term c b (k+1) (n+1) + a * term (quotient c a) b (k+1) (n+1) =
      term (quotient c a) b k (n+1) + b * term (quotient c a) b (k+1) n := by
  simp only [term,show n + 1 + (k+1) = (n+1+k).succ by omega, Nat.choose_succ_succ,
    Nat.cast_add,show n + (k+1) = n+1+k by omega]
  have he := h.reconstruct ha (n+1+k)
  rw [pow_succ]
  linear_combination -(((n + 1 + k).choose k : F) + ((n + 1 + k).choose (k+1) : F)) *
    b^n * b * he

lemma coeff_division (hb : ‖b‖ ≤ 1) (k : ℕ) :
    coeff c b (k+1) = coeff (quotient c a) b k + (b-a)*coeff (quotient c a) b (k+1) := by
  let q := quotient c a
  have hq := h.divide ha
  let f : ℕ → F := fun n ↦ term c b (k+1) n + a * term q b (k+1) n - term q b k n
  have hf : HasSum f (coeff c b (k+1) + a * coeff q b (k+1) - coeff q b k) :=
    ((h.terms hb (k+1)).hasSum.add ((hq.terms hb (k+1)).hasSum.mul_left a)).sub
      (hq.terms hb k).hasSum
  have hf0 : f 0 = 0 := by
    simp only [f,term,Nat.zero_add,Nat.choose_self,Nat.cast_one,one_mul,pow_zero,q]
    exact sub_eq_zero.mpr (h.reconstruct ha k).symm
  have hf' : HasSum f (b * coeff q b (k+1)) := by
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,hf0,sub_zero]
    refine ((hq.terms hb (k+1)).hasSum.mul_left b).congr_fun fun n ↦ ?_
    change term c b (k+1) (n+1) + a * term (quotient c a) b (k+1) (n+1) -
      term (quotient c a) b k (n+1) = _
    rw [h.div_succ_term ha b k n,add_sub_cancel_left]
  have he := hf.unique hf'
  unfold q at he
  linear_combination he

lemma coeff_at_root (k : ℕ) :
    coeff (quotient c a) a k = coeff c a (k+1) := by
  simpa using (h.coeff_division ha ha k).symm

end Decay
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation

-- JetLoss

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
noncomputable section
variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {c : ℕ → F} {A ρ D E : ℝ} {a b : F} {m : ℕ}

omit [IsUltrametricDist F] [CompleteSpace F] in
lemma norm_times_le {x y : F} {X : ℝ} (h : ‖x * y‖ ≤ ‖x‖ * X) (hx : 0 < ‖x‖) :
    ‖y‖ ≤ X := by
  rw [norm_mul] at h
  exact le_of_mul_le_mul_left h hx

omit [CompleteSpace F] in
lemma sub_le {x y : F} {X : ℝ} (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) : ‖x-y‖ ≤ X := by
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
  rwa [norm_neg]

lemma Decay.other_jet (h : Decay c A ρ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hD : 1 ≤ D) (hd : 1 ≤ ‖b-a‖ * D) (hE : 0 ≤ E)
    (h0 : ‖coeff c a 0‖ ≤ E * ‖b-a‖)
    (hj : ∀ k < m, ‖coeff c b k‖ ≤ E * ‖b-a‖ * D^k) :
    ∀ k < m, ‖coeff (quotient c a) b k‖ ≤ E * D^k := by
  have hp : 0 < ‖b-a‖ := lt_of_le_of_ne (norm_nonneg _) fun he ↦ by
    rw [← he,zero_mul] at hd
    linarith
  intro k
  induction k with
  | zero =>
    intro hk
    apply norm_times_le _ hp
    rw [eq_sub_of_add_eq' (h.eval_division ha hb).symm, pow_zero,mul_one,mul_comm]
    exact sub_le (by simpa using hj 0 hk) h0
  | succ k ih =>
    intro hk
    apply norm_times_le _ hp
    rw [eq_sub_of_add_eq' (h.coeff_division ha hb k).symm,
      show ‖b-a‖ * (E * D^(k+1)) = E * ‖b-a‖ * D^(k+1) by ring]
    refine sub_le (hj _ hk) ((ih (by omega)).trans ?_)
    rw [show E * ‖b-a‖ * D^(k+1) = E * D^k * (‖b-a‖ * D) by ring]
    exact le_mul_of_one_le_right (mul_nonneg hE (pow_nonneg (zero_le_one.trans hD) _)) hd

lemma Decay.same_jet (h : Decay c A ρ) (ha : ‖a‖ ≤ 1) (hD : 1 ≤ D)
    (hj : ∀ k < m, ‖coeff c a k‖ ≤ E * D⁻¹ * D^k) :
    ∀ k < m-1, ‖coeff (quotient c a) a k‖ ≤ E * D^k := by
  intro k hk
  rw [h.coeff_at_root ha]
  refine (hj _ (by omega)).trans_eq ?_
  have hne : D ≠ 0 := by linarith
  rw [pow_succ]
  field_simp

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation

-- NodeProducts

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
open Finset
noncomputable section
variable {F ι : Type} [DecidableEq ι] [NormedField F] {S : Finset ι} {x : ι → F}
    {m : ι → ℕ} {D : ℝ} {i : ι}

def gap (D : ℝ) (x : ι → F) (j i : ι) := if j = i then D⁻¹ else ‖x j - x i‖

def factor (S : Finset ι) (D : ℝ) (x : ι → F) (m : ι → ℕ) (j : ι) :=
  ∏ i ∈ S, gap D x j i ^ m i

def decrease (m : ι → ℕ) (i j : ι) := if j = i then m j - 1 else m j

lemma peel (hi : 0 < m i) (j : ι) : m j = decrease m i j + (if j = i then 1 else 0) := by
  unfold decrease
  split <;> simp_all <;> omega

lemma size_decrease (hi : i ∈ S) (hp : 0 < m i) :
    ∑ j ∈ S, m j = (∑ j ∈ S, decrease m i j) + 1 := by
  calc
    _ = ∑ j ∈ S, (decrease m i j + if j = i then 1 else 0) :=
      sum_congr rfl fun j _ ↦ peel hp j
    _ = _ := by rw [sum_add_distrib,sum_ite_eq',ite_eq_left hi]

lemma factor_decrease (hi : i ∈ S) (hp : 0 < m i) (D : ℝ) (x : ι → F) (j : ι) :
    factor S D x m j = factor S D x (decrease m i) j * gap D x j i := by
  unfold factor
  calc
    _ = ∏ l ∈ S, gap D x j l ^ decrease m i l * (if l = i then gap D x j l else 1) := by
      refine prod_congr rfl fun l _ ↦ ?_
      conv_lhs => rw [peel hp l, pow_add]
      split <;> simp
    _ = _ := by rw [prod_mul_distrib,prod_ite_eq',ite_eq_left hi]

lemma gap_nonneg (hD : 1 ≤ D) (x : ι → F) (j i : ι) : 0 ≤ gap D x j i := by
  have hd : 0 < D := by linarith
  unfold gap
  split <;> positivity

lemma factor_nonneg (S : Finset ι) (hD : 1 ≤ D) (x : ι → F) (m : ι → ℕ) (j : ι) :
    0 ≤ factor S D x m j :=
  prod_nonneg fun _ _ ↦ pow_nonneg (gap_nonneg hD x _ _) _

lemma factor_le [IsUltrametricDist F] (hD : 1 ≤ D) (hx : ∀ i ∈ S, ‖x i‖ ≤ 1)
    (m : ι → ℕ) (hi : i ∈ S) : factor S D x m i ≤ 1 := by
  refine prod_le_one₀ (fun j _ ↦ pow_nonneg (gap_nonneg hD x _ _) _) fun j hj ↦
    pow_le_one₀ (gap_nonneg hD x _ _) ?_
  unfold gap
  split
  · exact inv_le_one_of_one_le₀ hD
  · exact sub_le (hx _ hi) (hx _ hj)

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation

-- Schwarz

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
open Finset
noncomputable section
variable {F ι : Type} [DecidableEq ι] [NormedField F] [IsUltrametricDist F] [CompleteSpace F]
    {S : Finset ι} {x : ι → F} {m : ι → ℕ} {D E A ρ : ℝ} {c : ℕ → F} {z : F}

def SmallJets (c : ℕ → F) (S : Finset ι) (x : ι → F) (D E : ℝ) (m : ι → ℕ) : Prop :=
  ∀ i ∈ S, ∀ k < m i, ‖coeff c (x i) k‖ ≤ E * factor S D x m i * D^k

theorem SmallJets.divide (hj : SmallJets c S x D E m)
    (h : Decay c A ρ) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hx : ∀ i ∈ S, ‖x i‖ ≤ 1) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ ‖x i - x j‖ * D)
    (hp : 0 < ∑ i ∈ S, m i) :
    ∃ i ∈ S, 0 < m i ∧ ‖coeff c (x i) 0‖ ≤ E ∧
      SmallJets (quotient c (x i)) S x D E (decrease m i) := by
  have hs : (S.filter fun i ↦ 0 < m i).Nonempty := by
    obtain ⟨i,hi,hp'⟩ := (sum_pos_iff_of_nonneg fun _ _ ↦ Nat.zero_le _).mp hp
    exact ⟨i,mem_filter.mpr ⟨hi,hp'⟩⟩
  obtain ⟨i,hi',hmin⟩ := exists_min_image _ (factor S D x m) hs
  obtain ⟨hi,hp'⟩ := mem_filter.mp hi'
  have h0 : ‖coeff c (x i) 0‖ ≤ E * factor S D x m i := by
    simpa using hj i hi 0 hp'
  refine ⟨i,hi,hp', h0.trans (mul_le_of_le_one_right hE (factor_le hD hx m hi)),?_⟩
  intro j hj' k hk
  have he := factor_decrease hi hp' D x j
  by_cases hji : j = i
  · subst j
    simp only [gap,ite_true] at he
    simp only [decrease,ite_true] at hk
    apply h.same_jet (hx _ hi) hD _ k hk
    intro l hl
    rw [mul_assoc E _ D⁻¹, ← he]
    exact hj _ hi _ hl
  · simp only [gap,if_neg hji] at he
    simp only [decrease,if_neg hji] at hk
    refine h.other_jet (hx _ hi) (hx _ hj') hD (hd _ hj' _ hi hji)
      (mul_nonneg hE (factor_nonneg _ hD _ _ _)) ?_ ?_ k hk
    · rw [mul_assoc, ← he]
      exact h0.trans (mul_le_mul_of_nonneg_left (hmin j
        (mem_filter.mpr ⟨hj',(Nat.zero_le k).trans_lt hk⟩)) hE)
    · intro l hl
      rw [mul_assoc E _ ‖x j - x i‖, ← he]
      exact hj _ hj' _ hl

/-- Hermite interpolation with approximate, possibly nonuniform, multiplicities. -/
theorem schwarz (h : Decay c A ρ) (hD : 1 ≤ D) (hE : 0 ≤ E)
    (hx : ∀ i ∈ S, ‖x i‖ ≤ 1) (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ ‖x i - x j‖ * D)
    (hj : SmallJets c S x D E m) (hz : ‖z‖ ≤ 1) :
    ‖coeff c z 0‖ ≤ max (A * ρ^(∑ i ∈ S, m i)) E := by
  generalize he : ∑ i ∈ S, m i = n
  induction n generalizing m A c with
  | zero =>
    rw [coeff_zero]
    exact (h.series_le hz 0).trans (le_max_left _ _)
  | succ n ih =>
    obtain ⟨i,hi,hp,h0,hj'⟩ := hj.divide h hD hE hx hd (by omega)
    have he' : ∑ j ∈ S, decrease m i j = n := by
      rw [size_decrease hi hp] at he
      exact Nat.succ.inj he
    have h1 := ih (h.divide (hx _ hi)) hj' he'
    rw [mul_assoc A ρ,← pow_succ'] at h1
    rw [h.eval_division (hx i hi) hz]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h0.trans (le_max_right _ _)) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le hz (hx i hi))).trans h1

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation

-- Consecutive

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
open Finset
noncomputable section
variable {F : Type} [NormedField F] [IsUltrametricDist F] {i j N m : ℕ}

lemma cast_norm_dvd (h : i ∣ j) : ‖(j:F)‖ ≤ ‖(i:F)‖ := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (nat_norm _)

lemma gap_factorial (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    ‖(N.factorial:F)‖ ≤ ‖(i:F) - j‖ := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [norm_sub_rev,← Nat.cast_sub h.le]
    exact cast_norm_dvd (Nat.dvd_factorial (by omega) (by omega))
  · rw [← Nat.cast_sub h.le]
    exact cast_norm_dvd (Nat.dvd_factorial (by omega) (by omega))

omit [IsUltrametricDist F] in
lemma factorial_norm_prod (N : ℕ) :
    ‖(N.factorial:F)‖ = ∏ j ∈ range N, ‖((j+1:ℕ):F)‖ := by
  rw [← prod_range_add_one_eq_factorial, Nat.cast_prod,norm_prod]

omit [IsUltrametricDist F] in
lemma consecutive_prod (F : Type) [NormedField F] (hi : i < N) (D : ℝ) :
    ∏ j ∈ range N, gap D (fun n : ℕ ↦ (n:F)) i j =
      ‖((i.factorial * (N-1-i).factorial : ℕ):F)‖ * D⁻¹ := by
  let x := fun n : ℕ ↦ (n:F)
  have hl : ∏ j ∈ range i, gap D x i j = ‖(i.factorial:F)‖ := by
    rw [factorial_norm_prod,← prod_range_reflect (gap D x i)]
    refine prod_congr rfl fun k hk ↦ ?_
    have hk' := mem_range.mp hk
    rw [gap, ite_eq_right (by omega : i ≠ i-1-k)]
    unfold x
    rw [← Nat.cast_sub (by omega), show i - (i-1-k) = k+1 by omega]
  have hr : ∏ j ∈ range (N-1-i), gap D x i (i+1+j) = ‖((N-1-i).factorial:F)‖ := by
    rw [factorial_norm_prod]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [gap, ite_eq_right (by omega : i ≠ i+1+k),norm_sub_rev]
    unfold x
    rw [← Nat.cast_sub (by omega),show i+1+k-i = k+1 by omega]
  change ∏ j ∈ range N, gap D x i j = _
  conv_lhs => rw [show N = i+1+(N-1-i) by omega,prod_range_add,prod_range_succ,hl,hr]
  rw [Nat.cast_mul,norm_mul,gap,ite_eq_left rfl]
  ring

lemma factor_lower (F : Type) [NormedField F] [IsUltrametricDist F] (hi : i < N) (m : ℕ) :
    ‖(N.factorial:F)‖ ^ (2*m) ≤
      factor (range N) ‖(N.factorial:F)‖⁻¹ (fun n : ℕ ↦ (n:F)) (fun _ ↦ m) i := by
  rw [factor,prod_pow,consecutive_prod F hi,inv_inv,pow_mul,sq]
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) _
  exact cast_norm_dvd ((Nat.factorial_mul_factorial_dvd_factorial (by omega : i ≤ N-1)).trans
    (Nat.factorial_dvd_factorial (by omega)))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation

-- IntegerSchwarz

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation
open Finset
variable {F : Type} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
    {c : ℕ → F} {A ρ ε : ℝ} {N m : ℕ} {z : F}

theorem integer_schwarz (h : Decay c A ρ) (he : 0 ≤ ε)
    (hj : ∀ i < N, ∀ k < m, ‖coeff c (i:F) k‖ ≤ ε) (hz : ‖z‖ ≤ 1) :
    ‖coeff c z 0‖ ≤ max (A * ρ^(N*m)) (ε * ‖(N.factorial:F)‖⁻¹ ^ (2*m)) := by
  let x := fun i : ℕ ↦ (i:F)
  let D := ‖(N.factorial:F)‖⁻¹
  have hp : 0 < ‖(N.factorial:F)‖ := norm_pos_iff.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
  have hD : 1 ≤ D := one_le_inv₀ hp |>.mpr (nat_norm _)
  have hd : ∀ i ∈ range N, ∀ j ∈ range N, i ≠ j → 1 ≤ ‖x i - x j‖ * D := by
    intro i hi j hj' hij
    rw [← inv_le_iff_one_le_mul₀ (by linarith : 0 < D)]
    unfold D x
    rw [inv_inv]
    exact gap_factorial (mem_range.mp hi) (mem_range.mp hj') hij
  have hs : SmallJets c (range N) x D (ε * D^(2*m)) (fun _ ↦ m) := by
    intro i hi k hk
    refine (hj i (mem_range.mp hi) k hk).trans (le_trans ?_
      (le_mul_of_one_le_right (mul_nonneg (by positivity)
        (factor_nonneg _ hD _ _ _)) (one_le_pow₀ hD)))
    rw [mul_assoc]
    refine le_mul_of_one_le_right he ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (factor_lower F (mem_range.mp hi) m)
      (pow_nonneg (zero_le_one.trans hD) _))
    unfold D
    rw [← mul_pow,inv_mul_cancel₀ hp.ne',one_pow]
  have hs' := schwarz h hD (by positivity) (fun i _ ↦ nat_norm i) hd hs hz
  simpa only [sum_const,card_range,smul_eq_mul,D] using hs'

end Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Interpolation

-- Translations

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r : ℕ}
    {ι κ : Type} [Fintype ι] {A : Finset κ} {c : κ → Kv v} {a : κ → ι → ℤ}
    {l : ι → Kv v} {z : Kv v}

lemma exp_term_translate {F : Type} [Field F] [CharZero F] (c z x : F) (k n : ℕ) :
    ((n+k).choose k : F) * (z^n * (c * (x^(n+k) / ((n+k).factorial:F)))) =
      c * ((z*x)^n / (n.factorial:F)) * (x^k / (k.factorial:F)) := by
  have he := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n+k)
  rw [Nat.add_sub_cancel] at he
  have he' := congrArg (fun t : ℕ ↦ (t:F)) he
  simp only [Nat.cast_mul] at he'
  have h1 : ((n+k).factorial:F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (k.factorial:F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : (n.factorial:F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [mul_pow,pow_add]
  field_simp
  rw [← he']
  ring

variable (D : Depth v p r)
include D

theorem translate_jet (hl : ∀ i, ‖l i‖ ≤ rad v p) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    coeff (jet A c a l) z k =
      jet A (fun j ↦ c j * expKv (z * frequency (a j) l)) a l k := by
  letI := completion_charZero v
  have hf (j : κ) : ‖z * frequency (a j) l‖ ≤ rad v p := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (frequency_le (exp_pos _).le hl _)
  have he (j : κ) (_ : j ∈ A) :
      HasSum (fun n : ℕ ↦ c j * ((z * frequency (a j) l)^n / (n.factorial:Kv v)) *
        (frequency (a j) l^k / (k.factorial:Kv v)))
        (c j * expKv (z * frequency (a j) l) * (frequency (a j) l^k / (k.factorial:Kv v))) :=
    ((D.exp_summable (hf j)).hasSum.mul_left _).mul_right _
  unfold coeff
  apply HasSum.tsum_eq
  refine (hasSum_sum he).congr_fun fun n ↦ ?_
  rw [term,jet,mul_sum,mul_sum]
  exact sum_congr rfl fun j _ ↦ exp_term_translate _ _ _ _ _

theorem jet_decay (hc : ∀ j ∈ A, ‖c j‖ ≤ 1) (hl : ∀ i, ‖l i‖ ≤ rad v p) :
    Decay (jet A c a l) 1 (exp (-(log (normQ v)/2))) := by
  refine ⟨zero_le_one,(exp_pos _).le,exp_lt_one_iff.mpr (by linarith [logQ_pos v]),?_⟩
  simpa using jet_le (a := a) D hc hl

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- NodeJets

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s M d : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}
    {κ : Type} {A : Finset κ} {a : κ → Fin (s-1) → ℤ} {c : κ → ℤ}

def polySeries {ι : Type} [Fintype ι] (v : FinitePlace K) (p r d : ℕ) (u : ι → K)
    (A : Finset κ) (c : κ → ℤ) (a : κ → ι → ℤ) :=
  jet A (fun b ↦ (c b : Kv v)) a (rescale d (fun i ↦ localLog v p r (localUnit v (u i))))

namespace LocalForm
variable (h : LocalForm (s := s) v u t B p r)
include h

lemma at_node_jet (hd : ‖(d:Kv v)‖ = 1)
    (hv : ∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i)) (c : κ → ℤ) (n k : ℕ) :
    Interpolation.coeff (polySeries v p r d u A c a) (n:Kv v) k =
      jet A (fun b ↦ FinitePlace.embedding v.maximalIdeal
        (atNode u c a (M * n) b)) a (rescale d (logs (s := s) v p r u)) k := by
  have hn : ‖(n:Kv v)‖ ≤ 1 := nat_norm _
  unfold polySeries
  have hb : ∀ i, ‖rescale d (fun i ↦ localLog v p r (localUnit v (u i))) i‖ ≤ rad v p := by
    intro i
    rw [rescale,norm_div,hd,div_one]
    exact h.log_bound i
  rw [translate_jet h.config hb hn]
  unfold jet
  refine sum_congr rfl fun b hb ↦ ?_
  simp only [atNode,node,map_mul,map_intCast]
  rw [(hv b hb).exp_frequency h.config h.margin h.nonzero]
  rfl

lemma small_at_node (hd : ‖(d:Kv v)‖ = 1)
    (hv : ∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i))
    {l : Fin (s-1) → Kv v} {j : Fin (s-1)}
    (hj : ‖(t j:Kv v)‖ = 1) (hl : ∑ i, (t i:Kv v) * l i = 0)
    (herr : ∀ i, ‖logs (s := s) v p r u i - l i‖ ≤ ‖form v p r u t‖)
    (hbound : ∀ i, ‖l i‖ ≤ rad v p)
    {n m : ℕ} (hm : Moments A (atNode u c a (M * n)) a t j m) (k : ℕ) (hk : k < m) :
    ‖Interpolation.coeff (polySeries v p r d u A c a) (n:Kv v) k‖ ≤
      exp (loss v p) * ‖form v p r u t‖ := by
  rw [h.at_node_jet hd hv,jet_rescale,norm_div,norm_pow,hd,one_pow,div_one]
  refine jet_of_vanish h.config ?_ h.log_bound hbound (norm_nonneg _) herr
    (hm.vanish hl (norm_ne_zero_iff.mp (hj.trans_ne one_ne_zero)) k hk)
  intro b hb
  rw [FinitePlace.norm_embedding_eq,atNode,node,map_mul,map_pow,(hv b hb).unit,one_pow,mul_one]
  exact IsNonarchimedean.apply_intCast_le_one (by simp) (map_one v) (v_neg v)
    (FinitePlace.add_le v)


lemma constant_at_node (hd : ‖(d:Kv v)‖ = 1)
    (hv : ∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i)) (c : κ → ℤ) (n : ℕ) :
    Interpolation.coeff (polySeries v p r d u A c a) (n:Kv v) 0 =
      FinitePlace.embedding v.maximalIdeal (rawValue u A c a (M*n)) := by
  rw [h.at_node_jet hd hv]
  simp [jet,rawValue,node,atNode]

end LocalForm
end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MultiPoint

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset Interpolation
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}

def errorCost (v : FinitePlace K) (p N m : ℕ) := (1 + 2 * (N:ℝ)*m) * loss v p

theorem LocalForm.many_zero (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B)) :
    ∃ j : Fin (s-1), ‖(t j:Kv v)‖ = 1 ∧
      ∀ {I : Type} (A : Finset I) (c : I → ℤ) (a : I → Fin (s-1) → ℤ) (M d N m n : ℕ),
        ‖(d:Kv v)‖ = 1 → (∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i)) →
        (∀ z < N, Moments A (atNode u c a (M * z)) a t j m) →
        let X := rawValue u A c a (M*n)
        logHeight₁ X < (N*m:ℕ) * (log (normQ v)/2) →
        logHeight₁ X + errorCost v p N m ≤
          T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B →
        X = 0 := by
  obtain ⟨j,l,hj,hl,_,herr,hbound⟩ := h.project
  refine ⟨j,hj,?_⟩
  intro I A c a M d N m n hdv hv hm X hh ht
  have := completion_charZero v
  have hb : ∀ i, ‖rescale d (fun i ↦ localLog v p r (localUnit v (u i))) i‖ ≤ rad v p := by
    intro i
    rw [rescale,norm_div,hdv,div_one]
    exact h.log_bound i
  have hd : Decay (polySeries v p r d u A c a) 1 (exp (-(log (normQ v)/2))) :=
    jet_decay h.config (fun b _ ↦ integral_coeff v (c b)) hb
  have he := integer_schwarz hd (mul_nonneg (exp_pos (loss v p)).le (norm_nonneg _))
    (fun z hz k hk ↦ h.small_at_node hdv hv hj hl herr hbound (hm z hz) k hk)
    (nat_norm (F := Kv v) n)
  rw [h.constant_at_node hdv hv,FinitePlace.norm_embedding_eq,one_mul] at he
  by_contra hx
  have hx' : exp (-logHeight₁ X) ≤ v X := by
    rw [← le_log_iff_exp_le (FinitePlace.pos_iff.mpr hx)]
    exact neg_le.mp (liouville v hx)
  apply (not_lt.mpr (hx'.trans he))
  refine max_lt ?_ ?_
  · rw [← exp_nat_mul, exp_lt_exp]
    linarith only [hh]
  · have hfac := pow_le_pow_left₀ (by positivity) (h.config.factorial_loss N) (2*m)
    refine (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_lt ?_
    refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsmall (exp_pos _))
      (by positivity)).trans_le ?_
    rw [← exp_nat_mul,← Real.exp_add,← Real.exp_add,exp_le_exp]
    unfold errorCost at ht
    push_cast
    linarith only [ht]

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate

-- MultiPropagation

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {v : FinitePlace K} {p r s : ℕ}
    {u : Fin (s-1) → K} {t : Fin (s-1) → ℤ} {B : ℝ}


omit [NumberField K] in
lemma Moments.atNode_weights {ι κ : Type} [Fintype ι] {A : Finset κ} {u : ι → K}
    {a : κ → ι → ℤ} {t : ι → ℤ} {j : ι} {k m n : ℕ} {c : κ → ℤ}
    (h : Moments A (atNode u c a n) a t j m) (w : Fin k → ι) :
    Moments A (atNode u (UnitFiniteProductEstimate.weights c a t j w) a n) a t j (m-k) := by
  intro d hd z
  have he := h (k+d) (by omega) (Fin.append w z)
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right] at he
  refine Eq.trans (sum_congr rfl fun b _ ↦ ?_) he
  simp only [atNode,UnitFiniteProductEstimate.weights,Int.cast_mul,Int.cast_prod]
  ring

omit [NumberField K] in
lemma raw_weights {ι : Type} [Fintype ι] {κ : Type} {k : ℕ} (u : ι → K)
    (A : Finset κ) (c : κ → ℤ) (a : κ → ι → ℤ) (t : ι → ℤ) (j : ι) (w : Fin k → ι) (n : ℕ) :
    rawValue u A (weights c a t j w) a n =
      ∑ b ∈ A, atNode u c a n b * ∏ i, (direction t j (a b) (w i):K) := by
  unfold rawValue weights atNode node
  refine sum_congr rfl fun b _ ↦ ?_
  rw [Int.cast_mul,Int.cast_prod,mul_right_comm]

theorem LocalForm.propagate_many (h : LocalForm (s := s) v u t B p r)
    (hsmall : ‖form v p r u t‖ <
      exp (-T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B)) :
    ∃ j : Fin (s-1), ‖(t j:Kv v)‖ = 1 ∧
      ∀ {I : Type} (A : Finset I) (c : I → ℤ) (a : I → Fin (s-1) → ℤ)
        (L R : Fin (s-1) → ℕ) (C D : ℝ) (M d N m n l : ℕ),
        A.Nonempty → ‖(d:Kv v)‖ = 1 → (∀ b ∈ A, Step v p r M d (∏ i, u i ^ a b i)) →
        (∀ b ∈ A, ∀ i, -(R i : ℤ) ≤ a b i ∧ a b i ≤ (L i : ℤ)) →
        1 ≤ C → (∀ b ∈ A, |(c b:ℝ)| ≤ C) → 1 ≤ D →
        (∀ b ∈ A, ∀ i, |(a b i:ℝ)| ≤ D) →
        (∀ z < N, Moments A (atNode u c a (M * z)) a t j m) →
        (∀ k < l, let H := weightCost (Module.finrank ℚ K) A.card C B D k +
            (M * n : ℕ) * boxCost u L R
          H < (N*(m-k):ℕ) * (log (normQ v)/2) ∧
          H + errorCost v p N (m-k) ≤ T s (Module.finrank ℚ K) (normQ v) (∏ i, logHeight₁ (u i)) B) →
        Moments A (atNode u c a (M * n)) a t j l := by
  obtain ⟨j,hj,he⟩ := h.many_zero hsmall
  refine ⟨j,hj,?_⟩
  intro I A c a L R C D M d N m n l hA hdv hv ha hC hc hD ha' hm hcost k hk w
  have hB := (window_ge s (show 0 < Module.finrank ℚ K from Module.finrank_pos)).trans h.large.le
  have hh := weighted_raw_height h.nonzero L R ha hA hC hc hD ha' hB h.coeff j w (M*n)
  rw [← raw_weights u A c a t j w (M*n)]
  exact he A (weights c a t j w) a M d N (m-k) n hdv hv
    (fun z hz ↦ (hm z hz).atNode_weights w)
    (hh.trans_lt (hcost k hk).1) ((add_le_add hh le_rfl).trans (hcost k hk).2)

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
