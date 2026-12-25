import Mathlib
import Conjectures.SunTwentyFour.LowDenominatorPruningAndShellAssembly.Periods

noncomputable section
open Function Finset Polynomial
namespace SunLow

lemma orbit_product {α : Type} [DecidableEq α] (f : α → α) (x : α) (w : α → ℂ)
    (k : ℕ) :
    OrbitData.weight w (k • (cyc f x).val) =
      ∏ i ∈ range (minimalPeriod f x * k), w (f^[i] x) := by
  have h : ∏ y ∈ cyc f x, w y = ∏ i ∈ range (minimalPeriod f x), w (f^[i] x) := by
    refine prod_image ?_
    intro i hi j hj he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod (mem_range.mp hi)
      (mem_range.mp hj)).mp he
  induction k with
  | zero => simp [OrbitData.weight]
  | succ k ih =>
    have he : f^[minimalPeriod f x * k] x = x :=
      (isPeriodicPt_iff_minimalPeriod_dvd.mpr (dvd_mul_right _ _) : IsPeriodicPt f _ x)
    rw [Nat.mul_succ,prod_range_add]
    have hh (i : ℕ) : f^[minimalPeriod f x * k + i] x = f^[i] x := by
      rw [Nat.add_comm,iterate_add_apply,he]
    simp_rw [hh]
    rw [← ih,← h,succ_nsmul]
    unfold OrbitData.weight
    rw [Multiset.map_add,Multiset.prod_add]
    rfl

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (ZMod p) Ω]

lemma phase_exists {z : ℂ} (hz : IsPrimitiveRoot z p) :
    ∃ ψ : Ω → ℂ, ψ 0 = 1 ∧ (∀ x y, ψ (x+y) = ψ x * ψ y) ∧
      ∀ t : ZMod p, ψ (algebraMap (ZMod p) Ω t) = z^t.val := by
  let φ := Algebra.linearMap (ZMod p) Ω
  obtain ⟨g,hg⟩ := φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap (ZMod p) Ω).injective)
  refine ⟨fun x => z^(g x).val,by simp,?_,?_⟩
  · intro x y
    dsimp only
    rw [map_add,← pow_add]
    have h : ((g x).val + (g y).val) % p = (g x + g y).val := by
      rw [← ZMod.val_natCast p, Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    rw [← h,pmod hz.pow_eq_one]
  · intro t
    have he : g (algebraMap (ZMod p) Ω t) = t := DFunLike.congr_fun hg t
    dsimp only
    rw [he]

lemma phase_product {z : ℂ} {ψ : Ω → ℂ} (h0 : ψ 0 = 1)
    (hψ : ∀ x y, ψ (x+y) = ψ x * ψ y)
    (hp : ∀ t : ZMod p, ψ (algebraMap (ZMod p) Ω t) = z^t.val)
    {E : Type} [Field E] [Fintype E] [Algebra (ZMod p) E]
    (e : E →ₐ[ZMod p] Ω) {d : ℕ} (hd : Fintype.card E = p^d) (t : E) :
    ∏ i ∈ range d, ψ (e t ^ (p^i)) = z ^ (Algebra.trace (ZMod p) E t).val := by
  have he : Module.finrank (ZMod p) E = d := by
    have hh := Module.card_eq_pow_finrank (K:=ZMod p) (V:=E)
    rw [ZMod.card,hd] at hh
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt hh.symm
  have hsum := congrArg e (FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E t)
  rw [e.commutes,he,Nat.card_eq_fintype_card,ZMod.card,map_sum] at hsum
  simp only [map_pow] at hsum
  rw [← hp,hsum]
  suffices ∀ l : ℕ, ∏ i ∈ range l, ψ (e t ^ (p^i)) =
      ψ (∑ i ∈ range l, e t ^ (p^i)) from this d
  intro l
  induction l with
  | zero => simp [h0]
  | succ l ih => rw [prod_range_succ,sum_range_succ,hψ,ih]

end SunLow
