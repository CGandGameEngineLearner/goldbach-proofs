import Conjectures.TriangleLogSaving.Dc04.Frame
import Conjectures.TriangleLogSaving.Dc04.Predict

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace DR

open scoped Topology

theorem prefix_diff {Y : ℕ} {V v : ℝ} (hv : V ≤ v) (hy : v ≤ Y) (n p : ℕ) :
    amount Y n p V v = running n p ⌈v⌉₊ - running n p ⌈V⌉₊ := by
  have ha := Nat.ceil_mono hv
  have hl : ⌈v⌉₊ ≤ Y := Nat.ceil_le.mpr hy
  have hs : (rect Y V v).filter (fun q => (n-p*q).Prime) =
      (Ico ⌈V⌉₊ ⌈v⌉₊).filter (fun q => q.Prime ∧ (n-p*q).Prime) := by
    ext q
    simp only [rect, mem_filter, mem_Ico, mem_Icc, Nat.ceil_le, Nat.lt_ceil]
    constructor
    · rintro ⟨⟨_,hx,h1,h2⟩,h3⟩
      exact ⟨⟨h1,h2⟩,hx,h3⟩
    · rintro ⟨⟨h1,h2⟩,hx,h3⟩
      exact ⟨⟨⟨hx.two_le,(Nat.lt_ceil.mpr h2).le.trans hl⟩,hx,h1,h2⟩,h3⟩
  rw [amount,hs,sum_filter,running,running,← sum_Ico_consecutive _ (Nat.zero_le _) ha,
    show ∀ a b : ℝ, a+b-a=b from fun _ _ => by ring]
  refine sum_congr rfl ?_
  intro i _
  by_cases hp : i.Prime <;> by_cases hx : (n-p*i).Prime <;> simp [wt,hp,hx]

theorem rectangle {T Y n : ℕ} (hw : World T Y) (ap : ∀ X : ℕ, Scale T X → AP T X)
    (hn : n ∈ pop Y) (hc : calm T Y n) (U V u v : ℝ)
    (hU : 0 < U) (hV : 0 < V) (hYU : (Y:ℝ) ≤ U^4) (hYV : (Y:ℝ) ≤ V^4)
    (hu : U ≤ u) (hu' : u ≤ 2*U) (hv : V ≤ v) (hv' : v ≤ 2*V)
    (h1 : (Y:ℝ)/8 ≤ U*V) (h2 : u*v ≤ 2*(Y:ℝ)/3) :
    (∑ p ∈ rect Y U u, |amount Y n p V v - full n*(v-V)|) * (T:ℝ)^6 ≤ 256*(U*V) := by
  obtain ⟨d,hd,ho,hm,hy,hb,hs,hp⟩ := frame hw U V u v hU hV hYU hYV hu hu' hv hv' h1 h2
  obtain ⟨hnl,hnu⟩ := mem_Ico.mp (mem_filter.mp hn).1
  have hg := predict ho (ap _ ho.2.2.1) (show n < 128*Y by omega) hc.1 (hc.2 d hd ho) _ hs
  have hr (z : ℝ) (hz : 0 < z) (hzv : z ≤ v) := hg z hz ((Nat.ceil_mono hzv).trans hb)
    (fun p h => ⟨(hp p h).1,(hp p h).2.1,
      (Nat.mul_le_mul_left _ (Nat.ceil_mono hzv)).trans ((hp p h).2.2.trans hnl)⟩)
  calc
    _ ≤ (∑ p ∈ rect Y U u, (|running n p ⌈v⌉₊ - full n*v| +
        |running n p ⌈V⌉₊ - full n*V|)) * (T:ℝ)^6 := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun p _ => ?_) (by positivity)
      rw [prefix_diff hv hy,mul_sub,sub_sub_sub_comm]
      exact abs_sub _ _
    _ ≤ _ := by
      rw [sum_add_distrib,add_mul]
      linarith only [hr V hV hv,hr v (hV.trans_le hv) le_rfl,hm]
end DR
