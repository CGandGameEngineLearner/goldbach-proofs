import Conjectures.ArxivProblems.JudiciousUniform.Wait

/-!
Condition on the last item in the same order. This is the key to assigning
each outside vertex exclusively to one of the marked vertices.
-/

noncomputable section
namespace UniformPartition
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

lemma smaller {S : Finset V} {x : V} (hx : x ∈ S) :
    ((S.erase x).card+1 : ℝ) = S.card := by
  exact_mod_cast card_erase_add_one hx

lemma swap_off (S : Finset V) (f : V → V → ℝ) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, f x y = ∑ y ∈ S, ∑ x ∈ S.erase y, f x y := by
  have eq (a b : V) : (if a ≠ b then f a b else 0) = if b ≠ a then f a b else 0 := by
    simp [ne_comm]
  have erase_eq_filter (x : V) : S.erase x = S.filter (fun y => y ≠ x) := by
    ext y; simp [and_comm]
  simp_rw [erase_eq_filter, sum_filter]
  rw [sum_comm]
  simp_rw [eq]

lemma last (F : Finset V → Prop) (S : Finset V) :
    (S.card + 1 : ℝ) * wait F S = loss (F S) + ∑ x ∈ S, wait F (S.erase x) := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rw [first]
    rcases eq_empty_or_nonempty S with rfl|hne
    · simp
    have expand (x) (hx : x ∈ S) :
        (S.card : ℝ) * wait F (S.erase x) =
          loss (F ∅) + ∑ y ∈ S.erase x, wait (give F y) ((S.erase x).erase y) :=
      (smaller hx) ▸ first F (S.erase x)
    have fold (y) (hy : y ∈ S) :
        (S.card : ℝ) * wait (give F y) (S.erase y) =
          loss (F S) + ∑ x ∈ S.erase y, wait (give F y) ((S.erase x).erase y) := by
      have e := ih (S.erase y) (erase_ssubset hy) (give F y)
      rw [smaller hy, show give F y (S.erase y) = F S by simp [give,hy]] at e
      simp_rw [erase_right_comm (a:=y)] at e
      exact e
    have e₁ := sum_congr (s₁:=S) rfl expand
    have e₂ := sum_congr (s₁:=S) rfl fold
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,swap_off] at e₁
    rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at e₂
    have hn : 0 < S.card := card_pos.mpr hne
    apply mul_left_cancel₀ (show (S.card:ℝ) ≠ 0 by positivity)
    rw [mul_add,mul_add,e₂,e₁]
    ring

end UniformPartition

