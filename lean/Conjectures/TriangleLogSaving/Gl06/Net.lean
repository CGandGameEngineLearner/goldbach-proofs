import Conjectures.TriangleLogSaving.Gl06.Compare

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace SpanG

open scoped Topology

open Crown
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
  {N T M : ℕ} {P R : Finset J} {f : J → (I → ℕ) → ℤ} {s : J → I → ℤ}

theorem boundNet (hn : 15 ≤ N) (hl : 1 ≤ level N) (ht : T ≤ N) (hp : PlaneBound N)
    (hrt : rate N ∈ Set.Icc (0:ℝ) 1)
    (hf : frame N T R f) (hs : Aff f s) (hr : R.card ≤ 130) (hP : P ⊆ R)
    (hd : Dir P s) :
    (cells T M).card ^ 2 * (rate N ^ P.card * net N T M R ∅ f - net N T M R P f) ≤
        P.card * ((grid I T M).card * ((N:ℝ)^2 / level N ^ 500)) := by
  let e := (grid I T M).card * ((N:ℝ)^2 / level N ^ 500)
  have he : 0 ≤ e := by
    have : 0 < level N := by linarith
    unfold e
    positivity
  induction P using Finset.induction_on with
  | empty => simp
  | @insert k P hk ih =>
    obtain ⟨a,b,hab,ha,hb,ha',hb',ho⟩ := hd k (mem_insert_self _ _)
    have sub : P ⊆ insert k P := subset_insert _ _
    have hstep (z : I → ℕ) (hz : z ∈ grid I T M) := comparison hn hl ht hp hf hs hr
       (sub.trans hP) (hP (mem_insert_self k P)) hk hab ha hb ha' hb'
       (fun j hj => ho j (sub hj) (ne_of_mem_of_not_mem hj hk)) z hz
    have diff : ((cells T M).card:ℝ)^2 * (rate N * net N T M R P f - net N T M R (insert k P) f) ≤ e := by
      have tot := sum_le_sum (s := grid I T M) fun z hz => (le_abs_self _).trans (hstep z hz)
      rw [swap_two a b T M (fun z => rate N * value N R P f z - value N R (insert k P) f z),
          sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] at tot
      exact tot
    have prev := ih (sub.trans hP) (by
      intro j hj
      obtain ⟨u,v,t,h₁,h₂,h₃,h₄,h₅⟩ := hd j (sub hj)
      exact ⟨u,v,t,h₁,h₂,h₃,h₄, fun i hi => h₅ i (sub hi)⟩)
    rw [card_insert_of_notMem hk,pow_succ (rate N),Nat.cast_add,Nat.cast_one]
    change _ ≤ (P.card+1:ℝ)*e
    linarith only [mul_le_mul_of_nonneg_left prev hrt.1, diff,
      mul_le_mul_of_nonneg_right hrt.2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) P.card) he)]

end SpanG
