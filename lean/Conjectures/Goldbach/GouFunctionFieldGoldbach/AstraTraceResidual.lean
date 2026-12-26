import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Mathlib.LinearAlgebra.Charpoly.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.ZetaLinearAlgebra.FrobeniusModule
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.Positivity

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceDiff
section
section
open Polynomial Module
namespace AstraDiff
noncomputable section

universe u v
variable {K : Type v} [Field K] {U Z : FrobeniusModule.{u,v} K}
set_option maxHeartbeats 1500000 in
abbrev b (T : FrobeniusModule.{u,v} K) := Module.finrank K T.carrier
set_option maxHeartbeats 1500000 in
abbrev tr (T : FrobeniusModule.{u,v} K) := LinearMap.trace K _ T.frobeniusEnd

set_option maxHeartbeats 1500000 in
def Incl (U Z : FrobeniusModule.{u,v} K) :=
   ∃ f : U.carrier →ₗ[K] Z.carrier, Function.Injective f ∧
      ∀ x, f (U.frobenius x) = Z.frobenius (f x)

set_option maxHeartbeats 1500000 in
lemma div (h : Incl U Z) : U.frobeniusEnd.charpoly ∣ Z.frobeniusEnd.charpoly := by
  obtain ⟨f,hinj,hf⟩ := h
  let W := LinearMap.range f
  have hW : W ≤ W.comap Z.frobeniusEnd := by
    rintro _ ⟨x,rfl⟩
    exact ⟨U.frobenius x,hf x⟩
  rw [LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ _ W hW]
  have he : (Z.frobeniusEnd.restrict hW).charpoly = U.frobeniusEnd.charpoly := by
    refine (LinearMap.charpoly_eq_of_comp_eq (LinearEquiv.ofInjective f hinj) ?_).symm
    ext x
    exact hf x
  rw [he]
  exact dvd_mul_right _ _

variable [IsAlgClosed K]
set_option maxHeartbeats 1500000 in
lemma card (T : FrobeniusModule.{u,v} K) :
    T.frobeniusEnd.charpoly.roots.card = b T := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,LinearMap.charpoly_natDegree]

set_option maxHeartbeats 1500000 in
theorem difference (h : Incl U Z) {ι : K →+* ℂ} {q : ℕ} {w : ℝ}
    (hw : Z.HasWeightsAtMost ι q w) :
    ‖ι (tr Z - tr U)‖ ≤ ((b Z - b U : ℕ) : ℝ) * (q : ℝ) ^ (w/2) := by
  obtain ⟨P,hP⟩ := div h
  have e : Z.frobeniusEnd.charpoly.roots =
      U.frobeniusEnd.charpoly.roots + P.roots := by
    have hn := Z.frobeniusEnd.charpoly_monic.ne_zero
    rw [hP] at hn ⊢
    exact roots_mul hn
  have hc : b Z - b U = P.roots.card := by
    rw [← card, ← card,e,Multiset.card_add,Nat.add_sub_cancel_left]
  unfold tr
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    e, Multiset.sum_add,add_sub_cancel_left,map_multiset_sum,hc]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ _ fun x hx ↦ ?_).trans_eq (by rw [nsmul_eq_mul,
    Multiset.card_map])
  obtain ⟨α,hα,rfl⟩ := Multiset.mem_map.mp hx
  apply hw α
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
  apply (Polynomial.mem_roots Z.frobeniusEnd.charpoly_monic.ne_zero).mp
  rw [e]
  exact Multiset.mem_add.mpr (Or.inr hα)

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceSum
section
section
namespace AstraDiff
noncomputable section

universe u v
variable {K : Type v} [Field K] {U Z : FrobeniusModule.{u,v} K}
set_option maxHeartbeats 1700000 in
theorem incl_of_twice [CharZero K] (f : U.carrier →ₗ[K] Z.carrier)
    (g : Z.carrier →ₗ[K] U.carrier) (h : ∀ x, g (f x) = (2:K) • x)
    (hf : ∀ x, f (U.frobenius x) = Z.frobenius (f x)) : Incl U Z := by
  refine ⟨f,fun x y e => ?_,hf⟩
  have e' := congrArg g e
  rw [h,h] at e'
  exact smul_right_injective _ (by norm_num : (2:K) ≠ 0) e'

variable (T : ℤ → FrobeniusModule.{u,v} K)
set_option maxHeartbeats 1700000 in
abbrev altTr (i : ℤ) := (i.negOnePow : ℤ) • tr (T i)
set_option maxHeartbeats 1700000 in
def PointGL (n : ℕ) := (n : K) = ∑ᶠ i : ℤ, altTr T i
set_option maxHeartbeats 1700000 in
def Window (S : Finset ℤ) := ∀ i, i ∉ S → b (T i) = 0
set_option maxHeartbeats 1700000 in
lemma sum_GL {n : ℕ} (h : PointGL T n) {S : Finset ℤ} (hs : Window T S) :
    (n : K) = ∑ i ∈ S, altTr T i := by
  rw [h,finsum_eq_sum_of_support_subset _ ?_]
  intro i hi
  by_contra hn
  have he := hs i hn
  have : Subsingleton (T i).carrier := Module.finrank_zero_iff.mp he
  exact hi (by simp [altTr,tr,show (T i).frobeniusEnd = 0 from Subsingleton.elim _ _])

variable [IsAlgClosed K] {q : ℕ} {L c : ℕ} {ι : K →+* ℂ}
set_option maxHeartbeats 1700000 in
theorem part (h : Incl U Z) (hq : 1 ≤ q) (i : ℤ)
    (hhigh : 2*(L:ℤ)-c < i → b Z = b U)
    (hw : Z.HasWeightsAtMost ι q i) :
    ‖ι ((i.negOnePow : ℤ) • (tr Z - tr U))‖ ≤ (b Z : ℝ) * (q:ℝ)^((L:ℝ) - (c:ℝ)/2) := by
  have e : ‖ι ((i.negOnePow : ℤ) • (tr Z - tr U))‖ = ‖ι (tr Z - tr U)‖ := by
    rcases Int.even_or_odd i with he|ho
    · simp [Int.negOnePow_even i he]
    · simp [Int.negOnePow_odd i ho]; exact norm_sub_rev _ _
  rw [e]
  refine (difference h hw).trans ?_
  by_cases hi : 2*(L:ℤ)-c < i
  · rw [hhigh hi,Nat.sub_self,Nat.cast_zero,zero_mul]; positivity
  have hx : (i:ℝ) ≤ 2*(L:ℝ)-c := by exact_mod_cast le_of_not_gt hi
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact_mod_cast Nat.sub_le _ _
  · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq) (by linarith)

set_option maxHeartbeats 1700000 in
theorem estimate (U Z : ℤ → FrobeniusModule.{u,v} K)
    {nZ nU : ℕ} (glU : PointGL U nU) (glZ : PointGL Z nZ) (S : Finset ℤ)
    (winU : Window U S) (winZ : Window Z S) (hq : 1 ≤ q)
    (inc : ∀ i ∈ S, Incl (U i) (Z i))
    (hhigh : ∀ i ∈ S, 2*(L:ℤ)-c < i → b (Z i) = b (U i))
    (hw : ∀ i ∈ S, (Z i).HasWeightsAtMost ι q i) :
    |(nZ:ℝ) - nU| ≤ ((∑ i ∈ S, b (Z i) : ℕ) : ℝ) * (q:ℝ)^((L:ℝ) - (c:ℝ)/2) := by
  have e : |(nZ:ℝ) - nU| = ‖ι ((nZ:K) - nU)‖ := by
    rw [map_sub,map_natCast,map_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [e,sum_GL Z glZ winZ,sum_GL U glU winU,← Finset.sum_sub_distrib,map_sum,
      Nat.cast_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  unfold altTr
  rw [← smul_sub]
  exact part (inc i hi) hq i (hhigh i hi) (hw i hi)

end
end AstraDiff

end
end

-- source module Conjectures.Goldbach.GouFunctionFieldGoldbach.AstraTraceResidual
section
section
namespace AstraDiff
noncomputable section

universe u v
variable {K : Type v} [Field K] {U Z : FrobeniusModule.{u,v} K}


set_option maxHeartbeats 1300000 in
theorem traceComplement (j : U.carrier →ₗ[K] Z.carrier)
    (r : Z.carrier →ₗ[K] U.carrier) (hr : r ∘ₗ j = LinearMap.id)
    (hj : ∀ x, j (U.frobenius x) = Z.frobenius (j x)) :
    LinearMap.trace K _ ((LinearMap.id - j ∘ₗ r) ∘ₗ Z.frobeniusEnd) = tr Z - tr U := by
  have eq : Z.frobeniusEnd ∘ₗ j = j ∘ₗ U.frobeniusEnd := LinearMap.ext fun x => (hj x).symm
  rw [LinearMap.sub_comp,LinearMap.id_comp,map_sub,LinearMap.comp_assoc,
    ← LinearMap.trace_comp_comm',LinearMap.comp_assoc,eq,← LinearMap.comp_assoc,hr,LinearMap.id_comp]

set_option maxHeartbeats 1300000 in
def residual (U Z : FrobeniusModule.{u,v} K) : Multiset K := by
  classical
  exact Z.frobeniusEnd.charpoly.roots - U.frobeniusEnd.charpoly.roots
set_option maxHeartbeats 1300000 in
theorem roots_decompose (h : Incl U Z) :
    Z.frobeniusEnd.charpoly.roots = U.frobeniusEnd.charpoly.roots + residual U Z := by
  classical
  obtain ⟨P,hP⟩ := div h
  have hn := Z.frobeniusEnd.charpoly_monic.ne_zero
  unfold residual
  rw [hP] at hn ⊢
  rw [Polynomial.roots_mul hn]
  congr 1
  exact Multiset.eq_sub_of_add_eq (add_comm _ _)

variable [IsAlgClosed K]
set_option maxHeartbeats 1300000 in
theorem residualCard (h : Incl U Z) : (residual U Z).card = b Z - b U := by
  rw [← card Z,← card U,roots_decompose h,Multiset.card_add,Nat.add_sub_cancel_left]
set_option maxHeartbeats 1300000 in
theorem residualTrace (h : Incl U Z) : tr Z - tr U = (residual U Z).sum := by
  unfold tr
  rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _),
    roots_decompose h,Multiset.sum_add,add_sub_cancel_left]
set_option maxHeartbeats 1300000 in
theorem residualVanish (h : Incl U Z) (hb : b Z = b U) :
    residual U Z = 0 := Multiset.card_eq_zero.mp (by rw [residualCard h,hb,Nat.sub_self])
set_option maxHeartbeats 1300000 in
theorem trace_projector_of_inclusion (h : Incl U Z) :
    ∃ p : Z.carrier →ₗ[K] Z.carrier, p ∘ₗ p = p ∧
      LinearMap.trace K _ (p ∘ₗ Z.frobeniusEnd) = (residual U Z).sum := by
  rw [← residualTrace h]
  obtain ⟨j,hinj,hj⟩ := h
  obtain ⟨r,hr⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.id - j ∘ₗ r, ?_,traceComplement j r hr hj⟩
  have ep : (j ∘ₗ r) ∘ₗ (j ∘ₗ r) = j ∘ₗ r := by
    rw [LinearMap.comp_assoc,← LinearMap.comp_assoc r,hr,LinearMap.id_comp]
  rw [LinearMap.sub_comp,LinearMap.id_comp,LinearMap.comp_sub,LinearMap.comp_id,ep,sub_self,sub_zero]

variable {q L c : ℕ} {ι : K →+* ℂ}
omit [IsAlgClosed K] in
set_option maxHeartbeats 1300000 in
theorem weight_to_residual (h : Incl U Z) (i : ℤ)
    (hw : Z.HasWeightsAtMost ι q i) :
    ∀ α ∈ residual U Z, ‖ι α‖ ≤ (q : ℝ)^((i:ℝ)/2) := by
  intro α hα
  apply hw
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
  apply (Polynomial.mem_roots Z.frobeniusEnd.charpoly_monic.ne_zero).mp
  rw [roots_decompose h]
  exact Multiset.mem_add.mpr (Or.inr hα)



set_option maxHeartbeats 1300000 in
theorem estimateResidual (U Z : ℤ → FrobeniusModule.{u,v} K)
    {nZ nU : ℕ} (S : Finset ℤ) (hq : 1 ≤ q)
    (hgl : (nZ:K) - nU = ∑ i ∈ S, (altTr Z i - altTr U i))
    (inc : ∀ i ∈ S, Incl (U i) (Z i))
    (hhigh : ∀ i ∈ S, 2*(L:ℤ)-c < i → b (Z i) = b (U i))
    (hw : ∀ i ∈ S, i ≤ 2*(L:ℤ)-c → ∀ α ∈ residual (U i) (Z i), ‖ι α‖ ≤ (q:ℝ)^((i:ℝ)/2)) :
    |(nZ:ℝ) - nU| ≤ ((∑ i ∈ S, (b (Z i) - b (U i)) : ℕ) : ℝ) * (q:ℝ)^((L:ℝ) - (c:ℝ)/2) := by
  have e : |(nZ:ℝ) - nU| = ‖ι ((nZ:K) - nU)‖ := by
    rw [map_sub,map_natCast,map_natCast,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [e,hgl,map_sum,Nat.cast_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  unfold altTr
  rw [← smul_sub,residualTrace (inc i hi),← residualCard (inc i hi)]
  by_cases hh : 2*(L:ℤ)-c < i
  · simp [residualVanish (inc i hi) (hhigh i hi hh)]
  have hx : (i:ℝ) ≤ 2*(L:ℝ)-c := by exact_mod_cast le_of_not_gt hh
  have en (x : K) : ‖ι ((i.negOnePow : ℤ) • x)‖ = ‖ι x‖ := by
    rcases Int.even_or_odd i with he|ho
    · simp [Int.negOnePow_even i he]
    · simp [Int.negOnePow_odd i ho]
  rw [en,map_multiset_sum]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ _ fun x hx' => ?_).trans_eq (by rw [nsmul_eq_mul,
    Multiset.card_map])
  obtain ⟨α,hα,rfl⟩ := Multiset.mem_map.mp hx'
  exact (hw i hi (le_of_not_gt hh) α hα).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hq) (by linarith))



end
end AstraDiff


end
end
