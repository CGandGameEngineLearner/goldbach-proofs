module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.DyadicCycleApproximation.CardGt

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q] {J k : ℕ} (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (R : Fin J → (weierstrassCurveSubmodule → Q) → ℚ)

def zMemRange (c : Fin 3) (o : Option (Fin J)) : (weierstrassCurveSubmodule → Q) → ℚ :=
  if c = 0 then o.elim 0 R else o.elim (L c) 0

def localResolutionDataNeZero (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : weierstrassCurveSubmodule → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, zMemRange L R (ω i) (ν i) fun l => z l i else 0

def piFinsetUniv_3 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : weierstrassCurveSubmodule → {i // ν i = none} → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, L (ω i) fun l => z l i else 0

variable {L R}

theorem expIntegralEqSum (h : L 0 = ∑ j, R j) (τ : Fin 3 → ℕ) : expIntegral L k τ = ∑ ν, localResolutionDataNeZero L R τ ν := by
  have hp : ∀ c z, L c z = ∑ o, zMemRange L R c o z := fun c z => by
    by_cases hc : c = 0 <;> simp [zMemRange, hc, h]
  funext z
  simp only [expIntegral, localResolutionDataNeZero, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs
  · simp only [hp, prod_univ_sum, Fintype.piFinset_univ]
  · simp

theorem powIdentity_139 (q : ℚ) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    localResolutionDataNeZero (q • L) (q • R) τ ν = q ^ k • localResolutionDataNeZero L R τ ν := by
  have hp : ∀ c o z, zMemRange (q • L) (q • R) c o z = q * zMemRange L R c o z := fun c o z => by
    by_cases hc : c = 0 <;> cases o <;> simp [zMemRange, hc]
  funext z
  simp [localResolutionDataNeZero, hp, prod_mul_distrib, mul_sum]

theorem sumBound_50 (τ : Fin 3 → ℕ) : ∑ ν : Fin k → Option (Fin J), ∑ z, |(localResolutionDataNeZero L R τ ν z : ℝ)| ≤
    (∑ o, ∑ c, ∑ z, |(zMemRange L R c o z : ℝ)|) ^ k := by
  rw [Fintype.sum_pow]
  refine sum_le_sum fun ν _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ]
  simp only [localResolutionDataNeZero, Rat.cast_sum]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun ω _ => ?_
  rw [prod_univ_sum, Fintype.piFinset_univ, ← (Equiv.piComm _).sum_comp]
  refine sum_le_sum fun z _ => ?_
  split_ifs
  · simp [abs_prod, Equiv.piComm, Function.swap]
  · simpa using prod_nonneg fun _ _ => abs_nonneg _

theorem elimIdentity_64 (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) (z : weierstrassCurveSubmodule → Fin k → Q) :
    localResolutionDataNeZero L R τ ν z = (∏ i, (ν i).elim 1 R fun l => z l i) * piFinsetUniv_3 L τ ν fun l i => z l i := by
  rw [localResolutionDataNeZero, piFinsetUniv_3, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hc : ∀ c, #{i | ω i = c} = τ c
  swap
  · simp [hc]
  rw [ite_eq_left hc, ite_and, ite_eq_left hc]
  split_ifs with hω
  · rw [← prod_subtype (p := fun i => ν i = none) {i | ν i = none} (by simp) fun i => L (ω i) fun l => z l i,
      prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have := hω i
    cases hi : ν i <;> simp_all [zMemRange]
  · push Not at hω
    obtain ⟨i, hi⟩ := hω
    rw [mul_zero]
    refine prod_eq_zero (mem_univ i) ?_
    cases hi' : ν i <;> simp_all [zMemRange]

theorem integralInProof_22 (h : ∀ c, Integral (L c)) (τ : Fin 3 → ℕ) (ν : Fin k → Option (Fin J)) :
    Integral (piFinsetUniv_3 L τ ν) := by
  choose n hn using h
  exact fun z => ⟨∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ ∀ i, ω i = 0 ↔ ν i ≠ none then
    ∏ i : {i // ν i = none}, n (ω i) fun l => z l i else 0, by simp [piFinsetUniv_3, hn]⟩

theorem valueEqZero_693 {τ : Fin 3 → ℕ} {ν : Fin k → Option (Fin J)} (h : #{i | ν i ≠ none} ≠ τ 0) :
    localResolutionDataNeZero L R τ ν = 0 := by
  funext z
  rw [elimIdentity_64, piFinsetUniv_3, sum_eq_zero, mul_zero, Pi.zero_apply]
  refine fun ω _ => ite_eq_right fun hω => h ?_
  simp only [← hω.1 0, hω.2]

variable {u : ℕ} {p : Fin J → ℕ}

theorem powGt_48 (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c))
    (hR : ∀ j, LogIdentityCondition loadInProof (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ)
    (ν : Fin k → Option (Fin J)) {a b n : ℕ} (ha : ∑ i, (ν i).elim 0 p = a)
    (hb : ∑ i, (ν i).elim 0 (fun j => u - p j) = b) (hn : #{i | ν i = none} = n) :
    LogIdentityCondition loadInProof (localResolutionDataNeZero L R τ ν) fun e => 2 ^ (![a, a, b, b] e + u * n * ![1, 1, 2, 0] e) := by
  have : Nonempty Q := Fintype.card_pos_iff.1 (hQ ▸ Nat.two_pow_pos u)
  have h1 : ∀ o : Option (Fin J), LogIdentityCondition loadInProof (o.elim 1 R) fun e =>
      2 ^ ![o.elim 0 p, o.elim 0 p, o.elim 0 fun j => u - p j, o.elim 0 fun j => u - p j] e := by
    rintro (_ | j)
    exacts [LogIdentityCondition.ackMembership.mono fun _ => Nat.one_le_two_pow, hR j]
  have h2 := (LogIdentityCondition.integralInProof (X := fun _ _ => Q) fun i => h1 (ν i)).kroneckerMapEqTrace (cardGt_13 (integralInProof_22 hL τ ν))
  refine LogIdentityCondition.mono ((MaxCondition.sub' (fun _ x => (x, fun i => x i)) (elimIdentity_64 τ ν)).trans h2) fun e => le_of_eq ?_
  rw [Fintype.card_fun, Fintype.card_subtype, hn, hQ, ← pow_mul, ← pow_mul, prod_pow_eq_pow_sum, pow_add, mul_assoc,
    ← ha, ← hb]
  fin_cases e <;> rfl

theorem elimEqMin (hQ : Fintype.card Q = 2 ^ u) (hL : ∀ c, Integral (L c)) (hp : ∀ j, p j ≤ u)
    (hR : ∀ j, LogIdentityCondition loadInProof (R j) fun e => 2 ^ ![p j, p j, u - p j, u - p j] e) (τ : Fin 3 → ℕ) (P : ℕ) :
    LogIdentityCondition loadInProof (∑ ν : Fin k → Option (Fin J), if ∑ i, (ν i).elim 0 p = P then localResolutionDataNeZero L R τ ν else 0) fun e =>
      ((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := by
  have h1 : ∀ ν : Fin k → Option (Fin J), LogIdentityCondition loadInProof (if ∑ i, (ν i).elim 0 p = P then localResolutionDataNeZero L R τ ν else 0)
      fun e => 2 ^ (![min P (u * τ 0), min P (u * τ 0), u * τ 0 - P, u * τ 0 - P] e +
        u * (k - τ 0) * ![1, 1, 2, 0] e) := fun ν => by
    split_ifs with hP
    swap
    · exact LogIdentityCondition.aevalIff
    by_cases hm : #{i | ν i ≠ none} = τ 0
    swap
    · exact valueEqZero_693 (L := L) (R := R) hm ▸ LogIdentityCondition.aevalIff
    have hsum : P + ∑ i, (ν i).elim 0 (fun j => u - p j) = u * τ 0 := by
      rw [← hP, ← hm, ← sum_add_distrib, card_filter, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      cases ν i <;> simp [hp]
    have hcard := card_filter_add_card_filter_not (s := univ) fun i => ν i = none
    rw [card_univ, Fintype.card_fin] at hcard
    exact powGt_48 hQ hL hR τ ν (by omega) (by omega) (by simp only [ne_eq] at hm; omega)
  have h2 := (MaxCondition.mprInProof h1).trans (MaxCondition.kroneckerMapEqTrace univCard_5 (MaxCondition.reflImpl _))
  exact LogIdentityCondition.mono (h2.trans (LogIdentityCondition.kroneckerMapEqTrace (MaxCondition.reflImpl _) (MaxCondition.reflImpl _))) fun e => by simp

theorem infinitePlaceLeC {m : ℕ} (hJImpl : 0 < J) (hm : m ≤ k) (P : ℕ) :
    ∑ e : Fin 4, Real.log (((J + 1) ^ k) ^ ![1, 1, 1, 0] e * 2 ^ (![min P (u * m), min P (u * m), u * m - P,
      u * m - P] e + u * (k - m) * ![1, 1, 2, 0] e) : ℕ) ≤
      (2 * u * k + 2 * u * (k - m) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  have differentiableOnEqExp : ∀ a b : ℕ, Real.log (((J + 1) ^ k) ^ a * 2 ^ b : ℕ) = a * (k * Real.log (J + 1)) + b * Real.log 2 :=
    fun a b => by
      push_cast
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  have hJ' : (1 : ℝ) ≤ J := Nat.one_le_cast.2 hJImpl
  have h1 : Real.log (J + 1) ≤ Real.log 2 + Real.log J := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have h2 : ((min P (u * m) : ℕ) : ℝ) + (u * m - P : ℕ) = u * m := by
    exact_mod_cast (by omega : min P (u * m) + (u * m - P) = u * m)
  simp only [differentiableOnEqExp]
  simp only [Fin.sum_univ_four, Matrix.cons_val, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm]
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
  have h4 := congrArg (· * Real.log 2) h2
  push_cast at h4 ⊢
  linarith

end GridTensorNetworks

end ArithmeticProofFramework
