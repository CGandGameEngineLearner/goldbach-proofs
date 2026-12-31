
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.EndoscopyLGroup.SL2FundamentalLemma

noncomputable section
namespace LanglandsGroups.EndoscopyLGroup

namespace RankOne
open Finset

/-- Geodesics meeting a fixed ray in exactly the first j steps. The
endpoint j=0 has q choices away from the ray at the first step; a
strictly interior turn excludes both directions along the ray. -/
def Turns (q r j : ℕ) : Type :=
  if j = 0 then Fin r → Fin q else
    if j = r then Unit else Fin (q-1) × (Fin (r-j-1) → Fin q)

theorem turns_card (q r j : ℕ) : Nat.card (Turns q r j) = paths q r j := by
  unfold Turns paths
  split_ifs <;> simp [Nat.card_eq_fintype_card]

def mon (z : ℂˣ) (m j : ℕ) := (↑(z^j/z^m) : ℂ)

theorem shift (z : ℂˣ) (m j : ℕ) : mon z (m+1) (j+1) = mon z m j := by
  unfold mon
  rw [pow_succ,pow_succ,mul_div_mul_right_eq_div]

theorem endpoints (z : ℂˣ) (m : ℕ) :
    mon z m 0 + mon z m (2*m) = (orbitSum m).val z := by
  change mon z m 0 + mon z m (2*m) = (z:ℂ)^m + (↑(z⁻¹) : ℂ)^m
  rw [mon,mon,two_mul,pow_add,mul_div_cancel_right,pow_zero,one_div,
    ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,add_comm]

theorem splitSum {A : Type} [AddCommMonoid A] (m : ℕ) (f : ℕ → A) :
    ∑ j ∈ range (2*(m+1)+1), f j = f 0 + f (2*(m+1)) +
      ∑ j ∈ range (2*m+1), f (j+1) := by
  rw [sum_range_succ,show 2*(m+1) = 2*m+1+1 by omega,sum_range_succ']
  ac_rfl

theorem interval_value (z : ℂˣ) (m : ℕ) :
    ∑ j ∈ range (2*m+1), mon z m j = (interval m).val z := by
  induction m with
  | zero => simp [interval,mon]
  | succ m ih =>
    rw [splitSum, endpoints,interval]
    simp only [shift,ih]
    exact add_comm _ _

def horospherical (q m : ℕ) (z : ℂˣ) : ℂ :=
  ∑ j ∈ range (2*m+1), (Nat.card (Turns q (2*m) j) : ℂ) *
    (q:ℂ)^j / (q:ℂ)^m * mon z m j

theorem normalized (q m j : ℕ) (hq : 1 < q) (hj : j ≤ 2*(m+1)) :
    (Nat.card (Turns q (2*(m+1)) j) : ℂ) * (q:ℂ)^j / (q:ℂ)^(m+1) =
      if j = 0 ∨ j = 2*(m+1) then (q:ℂ)^(m+1) else
      (q:ℂ)^(m+1) - (q:ℂ)^m := by
  have e := congrArg (fun n : ℤ => (n:ℂ)) (horosphere q m j (by omega) hj)
  have h : (q:ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  rw [turns_card,div_eq_iff (pow_ne_zero _ h),mul_comm _ ((q:ℂ)^(m+1))]
  split_ifs at e ⊢ <;> push_cast at e <;> exact e

theorem satake_from_counts (q m : ℕ) (hq : 1 < q) (z : ℂˣ) :
    horospherical q m z = (basis q m).val z := by
  cases m with
  | zero => simp [horospherical,turns_card,paths,mon,basis]
  | succ m =>
    rw [horospherical,splitSum,normalized _ _ 0 hq (by omega),normalized _ _ _ hq le_rfl]
    simp only [true_or,or_true,↓reduceIte]
    rw [← mul_add,endpoints,basis]
    change _ = (q:ℂ)^(m+1) * (orbitSum (m+1)).val z +
      ((q:ℂ)^(m+1)-(q:ℂ)^m)*(interval m).val z
    rw [← interval_value, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [normalized _ _ _ hq (by omega), shift]
    simp [show j+1 ≠ 2*(m+1) by omega]

theorem fundamental_from_counts {q : ℕ} (hq : 1 < q) (k m : ℕ) :
    delta q k * (Tree.twisted q k m : ℂ) = horospherical q m (-1) := by
  rw [satake_from_counts q m hq]
  exact fundamental_lemma hq k m

end RankOne

end LanglandsGroups.EndoscopyLGroup
