import Conjectures.CenterManuscripts.PlaneHighDecision.Orders
import Mathlib.Tactic.LinearCombination

namespace Conjectures.CenterManuscripts.PlaneHighAux.SimplePole

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (P : SimplePole K F)

theorem perturb {n : ℕ} {x a : F} (hx : P.leading n x) (ha : a ∈ P.S) (hh : P.limit n a) :
    P.leading n (x + a) := by
  refine ⟨P.S.add_mem hx.1 ha, ?_⟩
  rw [add_sub_right_comm]
  exact P.plus hx.2 hh

theorem translate {n : ℕ} {x : F} (hx : P.leading n x) (c : K) :
    P.leading n (x + algebraMap K F c) :=
  P.perturb hx (P.S.algebraMap_mem _) (P.base (P.R.algebraMap_mem _) _)

theorem relation [IsAlgClosed K] (hg : ¬∃ x, P.leading 0 x)
    {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y) :
    ∃ a b c d e : K, y ^ 2 = x ^ 3 + algebraMap K F a * (x * y) +
      algebraMap K F b * x ^ 2 + algebraMap K F c * y +
      algebraMap K F d * x + algebraMap K F e := by
  have hxx : P.leading 3 (x ^ 2) := by rw [sq]; exact P.product hx hx
  have hxy := P.product hx hy
  have hxxx : P.leading 5 (x ^ 3) := by rw [pow_succ]; exact P.product hxx hx
  have hyy : P.leading 5 (y ^ 2) := by rw [sq]; exact P.product hy hy
  have hh := P.minus hyy.2 hxxx.2
  rw [sub_sub_sub_cancel_right] at hh
  obtain ⟨a, ha, h₁⟩ := P.lower hxy hh (P.S.sub_mem hyy.1 hxxx.1)
  obtain ⟨b, hb, h₂⟩ := P.lower hxx h₁ ha
  obtain ⟨c, hc, h₃⟩ := P.lower hy h₂ hb
  obtain ⟨d, hd, h₄⟩ := P.lower hx h₃ hc
  obtain ⟨e, he⟩ := P.first_gap hg hd h₄
  exact ⟨a, b, c, d, e, by rw [he]; ring⟩

theorem short_model [IsAlgClosed K] [CharZero K] (hg : ¬∃ x, P.leading 0 x)
    {x y : F} (hx : P.leading 1 x) (hy : P.leading 2 y) :
    ∃ (X Y : F) (p q : K), P.leading 1 X ∧ P.leading 2 Y ∧
      Y ^ 2 = X ^ 3 + algebraMap K F p * X + algebraMap K F q := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨a, b, c, d, e, he⟩ := P.relation hg hx hy
  let r := (b + a ^ 2 / 4) / 3
  let s := d + a * c / 2 - 3 * r ^ 2
  let u := e + c ^ 2 / 4 - r ^ 3 - s * r
  let Y := y + (x * algebraMap K F (-a / 2) + algebraMap K F (-c / 2))
  refine ⟨_, Y, s, u, P.translate hx r, P.perturb hy ?_ ?_, ?_⟩
  · exact P.S.add_mem (P.S.mul_mem hx.1 (P.S.algebraMap_mem _)) (P.S.algebraMap_mem _)
  · exact P.plus (P.times_base (P.bound_of_leading hx) (P.R.algebraMap_mem _))
      (P.base (P.R.algebraMap_mem _) _)
  · simp only [Y, u, s, r, map_add, map_div₀, map_mul, map_sub, map_neg, map_pow, map_ofNat]
    linear_combination he

theorem bound_value (V : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ V)
    (ht : P.t ∈ V) (hv : 1 < V.valuation P.h) {n : ℕ} {z : F} (hz : P.limit n z) :
    V.valuation z ≤ V.valuation P.h ^ n := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero]
    have he : regular K P.t z := hz
    exact (V.valuation_le_one_iff _).mpr (he V hK ht)
  | succ n ih =>
    obtain ⟨w, hw, he⟩ := hz
    have hh : regular K P.t (z - w * P.h) := he
    have ha : V.valuation (z - w * P.h) ≤ 1 :=
      (V.valuation_le_one_iff _).mpr (hh V hK ht)
    conv_lhs => rw [← sub_add_cancel z (w * P.h)]
    apply V.valuation.map_add_le (ha.trans (one_le_pow₀ hv.le))
    rw [map_mul, pow_succ]
    exact mul_le_mul_of_nonneg_right (ih hw) zero_le

theorem pole_value (V : ValuationSubring F) (hK : ∀ k : K, algebraMap K F k ∈ V)
    (ht : P.t ∈ V) (hv : 1 < V.valuation P.h) {n : ℕ} {z : F} (hz : P.leading n z) :
    V.valuation z = V.valuation P.h ^ (n + 1) := by
  have hh := P.bound_value V hK ht hv hz.2
  have hl : V.valuation (z - P.h ^ (n + 1)) < V.valuation (P.h ^ (n + 1)) := by
    rw [map_pow]
    exact hh.trans_lt (pow_lt_pow_right₀ hv (Nat.lt_succ_self n))
  have he := V.valuation.map_add_eq_of_lt_right hl
  rwa [sub_add_cancel, map_pow] at he

theorem leading_transcendental {n : ℕ} {x : F} (hx : P.leading n x) :
    Transcendental K x := by
  have hn := P.singular
  unfold regular at hn
  push Not at hn
  obtain ⟨V, hK, ht, hh⟩ := hn
  have hv : 1 < V.valuation P.h := lt_of_not_ge (fun he => hh ((V.valuation_le_one_iff _).mp he))
  have : V.valuation.IsTrivialOn K :=
    .of_le_one _ fun c => (V.valuation_le_one_iff _).mpr (hK c)
  have hl : 1 < V.valuation x := by
    rw [P.pole_value V hK ht hv hx]
    exact one_lt_pow₀ hv (Nat.succ_ne_zero n)
  have hx0 : x ≠ 0 := fun he => by simp [he] at hl
  exact Valuation.transcendental_of_ne_one K x hx0 hl.ne'

end Conjectures.CenterManuscripts.PlaneHighAux.SimplePole
