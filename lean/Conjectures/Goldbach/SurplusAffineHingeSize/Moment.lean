import Mathlib

/- The argument uses the prime subset expansion of a logarithmic Möbius
   sum. Repeated prime factors do not change its value. Marking a member
   of a subset gives one less prime and a translated evaluation point. -/
noncomputable section
open Finset Filter
open scoped Classical
namespace SASH


def cut (x : ℕ → ℝ) (e : Finset ℕ) (b : ℝ) : ℝ :=
  ∑ s ∈ e.powerset, (-1:ℝ)^s.card * max 0 (b - ∑ p ∈ s, x p)

def secondCut (x : ℕ → ℝ) (e : Finset ℕ) (b : ℝ) : ℝ :=
  ∑ s ∈ e.powerset, (-1:ℝ)^s.card * (max 0 (b - ∑ p ∈ s, x p))^2

set_option maxHeartbeats 2500000 in
lemma mark_subset {e : Finset ℕ} {p : ℕ} (hp : p ∈ e)
    (F : Finset ℕ → ℝ) :
    ∑ s ∈ e.powerset.filter (fun s => p ∈ s), F s =
      ∑ s ∈ (e.erase p).powerset, F (insert p s) := by
  symm
  refine sum_bij (fun s _ => insert p s) ?_ ?_ ?_ (by intros; rfl)
  · intro s hs
    exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp
      ((mem_powerset.mp hs).trans (erase_subset _ _))), mem_insert_self ..⟩
  · intro s hs t ht h
    have ha : p ∉ s := fun hx => (notMem_erase _ _) (mem_powerset.mp hs hx)
    have hb : p ∉ t := fun hx => (notMem_erase _ _) (mem_powerset.mp ht hx)
    simpa [ha,hb] using congrArg (fun w : Finset ℕ => w.erase p) h
  · intro s hs
    obtain ⟨hsub,hp⟩ := mem_filter.mp hs
    exact ⟨s.erase p,mem_powerset.mpr (erase_subset_erase p (mem_powerset.mp hsub)),
      insert_erase hp⟩

set_option maxHeartbeats 2500000 in
lemma incidence (e : Finset ℕ) (F : ℕ → Finset ℕ → ℝ) :
    (∑ s ∈ e.powerset, ∑ p ∈ s, F p s) =
    ∑ p ∈ e, ∑ s ∈ (e.erase p).powerset, F p (insert p s) := by
  calc
    _ = ∑ s ∈ e.powerset, ∑ p ∈ e, if p ∈ s then F p s else 0 := by
      refine sum_congr rfl fun s hs => ?_
      rw [← sum_filter]
      have he : e.filter (· ∈ s) = s := by
        ext p
        rw [mem_filter]
        exact and_iff_right_of_imp fun h => mem_powerset.mp hs h
      rw [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      rw [← sum_filter,mark_subset hp]

set_option maxHeartbeats 2500000 in
theorem first_moment (x : ℕ → ℝ) (e : Finset ℕ) (b : ℝ) :
    b * cut x e b = secondCut x e b -
      ∑ p ∈ e, x p * cut x (e.erase p) (b - x p) := by
  let f (s : Finset ℕ) := (-1:ℝ)^s.card * max 0 (b - ∑ q ∈ s, x q)
  have key (s : Finset ℕ) :
      b * f s = (-1:ℝ)^s.card * (max 0 (b - ∑ q ∈ s, x q))^2 +
        ∑ p ∈ s, x p * f s := by
    rw [← sum_mul]
    unfold f
    rcases le_total 0 (b - ∑ q ∈ s, x q) with h|h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  change b * (∑ s ∈ e.powerset, f s) = _
  rw [mul_sum,sum_congr rfl (fun s _ => key s),sum_add_distrib,incidence e (fun p s => x p * f s)]
  rw [sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [cut,mul_sum,← sum_neg_distrib]
  refine sum_congr rfl fun s hs => ?_
  have hps : p ∉ s := fun h => (notMem_erase _ _) (mem_powerset.mp hs h)
  unfold f
  rw [card_insert_of_notMem hps, sum_insert hps,pow_succ,← sub_sub]
  ring
end SASH
