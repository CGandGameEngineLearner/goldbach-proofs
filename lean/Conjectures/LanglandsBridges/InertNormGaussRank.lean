import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.InertNormGaussRank : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
      (ψ : k → ℂ) (a b c : k),
      Module.finrank k E = 2 → ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) →
      (∃ x, ψ x ≠ 1) →
      let N := Algebra.norm k (S := E)
      let q : ℂ := Fintype.card k
      let r := (show Matrix (Fin 2) (Fin 2) k from !![a,c;c,-b]).rank
      (∑ x : E, ψ (N x)) = -q ∧
        (∑ x : E, ∑ y : E, ψ (a*N x - b*N y + c*(N (x+y) - N x - N y))) =
          (-q)^r * (q^2)^(2-r)) := by
  classical
  intro k E _ _ _ _ _ ψ a b c hdim h0 hadd hn
  let N := Algebra.norm k (S := E)
  let q : ℂ := Fintype.card k
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k E
  have norm (x : E) : algebraMap k E (N x) = x * σ x := by
    simp only [N, FiniteField.algebraMap_norm_eq_prod_pow, hdim, Finset.prod_range_succ,
      Finset.prod_range_zero, pow_zero, pow_one, one_mul, Nat.card_eq_fintype_card]
    rfl
  have card : (Fintype.card E : ℂ) = q^2 := by
    rw [Module.card_eq_pow_finrank (K := k), hdim, Nat.cast_pow]
  obtain ⟨u, hu⟩ := hn
  have vanish {T : Type} [Fintype T] [AddCommGroup T] (f : T → k) (v : T)
      (h : ∀ t, f (v+t) = u + f t) : ∑ t, ψ (f t) = 0 := by
    apply (mul_eq_zero.mp (show (ψ u - 1) * (∑ t, ψ (f t)) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hu)
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addLeft v) (fun x => ψ (f x)))
    exact Finset.sum_congr rfl fun t _ => by change _ = ψ (f (v + t)); rw [h, hadd]
  let S := fun t : k => ∑ x : E, ψ (t * N x)
  have sz : S 0 = q^2 := by simp [S, h0, card]
  have sn (t : k) (ht : t ≠ 0) : S t = S 1 := by
    obtain ⟨z, hz⟩ := FiniteField.norm_surjective k E t
    have nz : z ≠ 0 := fun e => ht (hz.symm.trans (Algebra.norm_eq_zero_iff.mpr e))
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft₀ z nz) (fun x => ψ (1 * N x)))
    exact Finset.sum_congr rfl fun x _ => by change _ = ψ (1 * N (z * x)); simp [N, hz]
  have tot : ∑ t, S t = q := by
    unfold S
    rw [Finset.sum_comm, Finset.sum_eq_single (0 : E)]
    · simp [N, h0, q]
    · intro x _ hx
      have hnz : N x ≠ 0 := mt Algebra.norm_eq_zero_iff.mp hx
      exact vanish (fun t => t * N x) (u / N x) fun t => by
        rw [add_mul, div_mul_cancel₀ _ hnz]
    · simp
  have s1 : S 1 = -q := by
    have h : (∑ t, S t) = (S 0 - S 1) + q * S 1 := by
      calc
        _ = ∑ t : k, ((if t = 0 then S 0 - S 1 else 0) + S 1) :=
          Finset.sum_congr rfl fun t _ => by
            by_cases ht : t = 0
            · simp [ht]
            · simp [ht, sn t ht]
        _ = _ := by simp [Finset.sum_add_distrib, nsmul_eq_mul, q]
    have nq : q ≠ 1 := by
      dsimp [q]
      exact_mod_cast (Fintype.one_lt_card (α := k)).ne'
    apply mul_left_cancel₀ (sub_ne_zero.mpr nq)
    rw [tot, sz] at h
    linear_combination -h
  constructor
  · simpa [S] using s1
  change (∑ x : E, ∑ y : E, ψ (a*N x - b*N y + c*(N (x+y) - N x - N y))) =
    (-q)^(!![a,c;c,-b] : Matrix (Fin 2) (Fin 2) k).rank *
    (q^2)^(2-(!![a,c;c,-b] : Matrix (Fin 2) (Fin 2) k).rank)
  let P := fun x y : E => N (x+y) - N x - N y
  have shift (x y : E) (t : k) :
      N (x + algebraMap k E t * y) = N x + t * P x y + t^2 * N y := by
    apply (algebraMap k E).injective
    simp only [P, map_add, map_sub, map_mul, map_pow, norm, AlgEquiv.commutes]
    ring
  have pivot (A B : k) (ha : A ≠ 0) :
      (∑ x : E, ∑ y : E, ψ (A*N x + B*N y + c*P x y)) =
        if A*B-c*c = 0 then -q * q^2 else q^2 := by
    let D := B - c*c/A
    have comp (x y : E) : A*N x + B*N y + c*P x y =
        A * N (x + algebraMap k E (c/A) * y) + D*N y := by
      rw [shift]
      dsimp [D]
      field_simp
      <;> ring
    rw [Finset.sum_comm]
    have row (y : E) : (∑ x : E, ψ (A*N x + B*N y + c*P x y)) =
        S A * ψ (D*N y) := by
      simp_rw [comp, hadd]
      rw [← Finset.sum_mul]
      exact congrArg (· * ψ (D*N y)) (Equiv.sum_comp
        (Equiv.addRight (algebraMap k E (c/A) * y)) (fun x => ψ (A*N x)))
    simp_rw [row]
    rw [← Finset.mul_sum, sn A ha, s1]
    change -q * S D = _
    have zd : D = 0 ↔ A*B-c*c = 0 := by
      rw [← mul_right_inj' ha, mul_zero]
      dsimp [D]
      rw [mul_sub, mul_div_cancel₀ _ ha]
    split
    · next h => rw [zd.mpr h, sz]
    · next h => rw [sn D (mt zd.mp h), s1]; ring
  let M : Matrix (Fin 2) (Fin 2) k := !![a,c;c,-b]
  have det : M.det = a*(-b)-c*c := by simp [M, Matrix.det_fin_two]
  have zero (hm : M = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
    have e0 := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 0 0) hm
    have e1 := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 1 1) hm
    have e2 := congrArg (fun m : Matrix (Fin 2) (Fin 2) k => m 0 1) hm
    simpa [M] using And.intro e0 (And.intro e1 e2)
  change (∑ x : E, ∑ y : E, ψ (a*N x - b*N y + c*P x y)) =
    (-q)^M.rank * (q^2)^(2-M.rank)
  by_cases hm : M = 0
  · rw [hm, Matrix.rank_zero]
    obtain ⟨ha, hb, hc⟩ := zero hm
    simp [ha, hb, hc, h0, nsmul_eq_mul, card, pow_two]
  have nonzero : M.rank ≠ 0 := by
    intro hr
    rw [Matrix.rank_eq_finrank_span_cols, Module.finrank_zero_iff,
      Submodule.subsingleton_iff_eq_bot, Submodule.span_eq_bot] at hr
    apply hm
    ext i j
    exact congrFun (hr _ (Set.mem_range_self j)) i
  have full : M.rank = 2 ↔ M.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
      ← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
      Fintype.card_fin]
  have bound := Matrix.rank_le_width M
  have rhs : (-q)^M.rank * (q^2)^(2-M.rank) =
      if a*(-b)-c*c = 0 then -q * q^2 else q^2 := by
    rw [← det]
    split
    · next h =>
      have h2 : M.rank ≠ 2 := fun e => full.mp e h
      have h1 : M.rank = 1 := by omega
      simp [h1]
    · next h => simp [full.mpr h]
  rw [rhs]
  by_cases ha : a = 0
  case neg => simpa only [sub_eq_add_neg, neg_mul] using pivot a (-b) ha
  by_cases hb : b = 0
  case neg =>
    rw [Finset.sum_comm, mul_comm a (-b)]
    refine Eq.trans ?_ (pivot (-b) a (neg_ne_zero.mpr hb))
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    congr 1
    dsimp [P]
    rw [add_comm x y]
    ring
  have hc : c ≠ 0 := by
    intro he
    apply hm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, ha, hb, he]
  have nz : a*(-b) - c*c ≠ 0 := by simp [ha, hc]
  rw [if_neg nz, ha, hb]
  simp only [zero_mul, sub_zero, zero_add]
  rw [Finset.sum_eq_single (0 : E)]
  · simp [P, N, h0, card]
  · intro x _ hx
    have hnz : c * N x ≠ 0 := mul_ne_zero hc (mt Algebra.norm_eq_zero_iff.mp hx)
    obtain ⟨z, hz⟩ := Algebra.trace_surjective k E (u / (c*N x))
    have tr : algebraMap k E (Algebra.trace k E z) = z + σ z := by
      simp only [FiniteField.algebraMap_trace_eq_sum_pow, hdim, Finset.sum_range_succ,
        Finset.sum_range_zero, pow_zero, pow_one, zero_add, Nat.card_eq_fintype_card]
      rfl
    apply vanish (fun y => c * P x y) (x*z)
    intro y
    have eq : P x (x*z+y) = N x * Algebra.trace k E z + P x y := by
      apply (algebraMap k E).injective
      simp only [P, map_add, map_sub, map_mul, norm, tr]
      ring
    rw [eq, mul_add, ← mul_assoc, hz, mul_div_cancel₀ _ hnz]
  · simp
