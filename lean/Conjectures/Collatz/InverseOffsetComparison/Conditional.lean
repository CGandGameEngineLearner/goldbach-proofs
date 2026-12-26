import Conjectures.Collatz.InverseOffsetComparison.Base
import Conjectures.Collatz.InverseBlockThreshold

/- The initial offsets can be fixed arbitrarily. After one omitted offset,
the next two coordinates are still jointly uniform. We peel off the fixed
initial segment inside the score recursion of InverseBlockThreshold. -/
noncomputable section
namespace IOC
open Finset BI

abbrev Sample (k : ℕ) := Fin k → Fin 54

def offsets {k : ℕ} (y : ℕ) (h : Fin k → ℕ) := paths 54 k y h

def step (u : Fin 54) : ℕ := u.val + 1

theorem step_le (u : Fin 54) : step u ≤ 54 := u.isLt

def avg (f : ℕ → ℝ) (x : ℕ) : ℝ := (∑ a : Fin 54, f (x + step a)) / 54

variable {k y : ℕ}

theorem offsets_pos (hk : 0 < k) (hy : y % 3 ≠ 0) (h : Fin k → ℕ) :
    0 < (offsets y h).card := by
  cases k with
  | zero => omega
  | succ k =>
    have hg : gap 0 (∅ : Finset (Fin (k+1))) :=
      fun a => ⟨a,le_rfl,le_rfl,by simp⟩
    have he := main_score 0 54 k (by decide) (by decide) h ∅ (fun _ => 0) hg (by simp) y hy
    rw [score_eq] at he
    simp at he
    rw [offsets,he,goal]
    positivity

def Sparse (d : ℕ) (J : Finset (Fin k)) : Prop :=
  (∀ i : Fin k, i.val < d → i ∈ J) ∧
  (∀ i ∈ J, i.val < d ∨ d < i.val ∧ i.val ≤ d+2)

private theorem start {J : Finset (Fin (k+1))} (hJ : Sparse 0 J)
    (h : Fin (k+1) → ℕ) (u : Sample (k+1)) (hy : y % 3 ≠ 0) :
    score 54 (k+1) h J u y = goal 54 k := by
  apply main_score 2 54 k (by decide) (by decide) h J u _ _ y hy
  · intro a
    by_cases ha : a = 0
    · exact ⟨0,by omega,by omega,fun i hi => by have := hJ.2 i hi; omega⟩
    · exact ⟨a+2,by omega,le_rfl,fun i hi => by have := hJ.2 i hi; omega⟩
  · intro h0
    have := hJ.2 _ h0
    simp at this

private theorem sparse_tail {d : ℕ} {J : Finset (Fin (k+1))}
    (hJ : Sparse (d+1) J) : Sparse d (tail J) := by
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,hJ.1 _ (by simp;omega)⟩
  · intro i hi
    have h := hJ.2 i.succ (mem_filter.mp hi).2
    simp only [Fin.val_succ] at h
    omega

private theorem same_score {d : ℕ} {J K : Finset (Fin k)}
    (hd : d < k) (hJ : Sparse d J) (hK : Sparse d K)
    (h : Fin k → ℕ) (u : Sample k) (hy : y % 3 ≠ 0) :
    score 54 k h J u y = score 54 k h K u y := by
  induction d generalizing k y with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rw [start hJ h u hy,start hK h u hy]
  | succ d ih =>
    match k with
    | 0 | 1 => omega
    | k+2 =>
      rw [score_pinned _ _ _ (hJ.1 0 (by simp)),score_pinned _ _ _ (hK.1 0 (by simp))]
      unfold BI.trans
      split
      next he =>
        rw [ih (by omega) (sparse_tail hJ) (sparse_tail hK) _ _ (child_ok he)]
      · rfl

def block (A : Finset (Sample k)) (J : Finset (Fin k)) (u : Sample k) :=
  A.filter (fun v => ∀ j ∈ J, v j = u j)

private theorem next_count (h : Fin k → ℕ) (hy : y % 3 ≠ 0)
    (i : Fin k) {d : ℕ} {J : Finset (Fin k)} (hJ : Sparse d J)
    (hi : d < i.val) (hi' : i.val ≤ d+2) (hni : i ∉ J) (u : Sample k) (a : Fin 54) :
    (((block (offsets y h) J u).filter (fun v => v i = a)).card : ℝ) * 54 =
      ((block (offsets y h) J u).card : ℝ) := by
  let w := Function.update u i a
  have hK : Sparse d (insert i J) := by
    refine ⟨fun j hj => mem_insert_of_mem (hJ.1 _ hj),?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|h'
    · exact Or.inr ⟨hi,hi'⟩
    · exact hJ.2 j h'
  have he := same_score (hi.trans i.isLt) hK hJ h w hy
  rw [score_eq,score_eq,card_insert_of_notMem hni,pow_succ',← mul_assoc] at he
  have hw : ∀ v : Sample k, (∀ j ∈ J, v j = w j) ↔ (∀ j ∈ J, v j = u j) := by
    intro v
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have hn : j ≠ i := fun e => hni (e ▸ hj)
    rw [show w j = u j from Function.update_of_ne hn _ _]
  have hw' : w i = a := Function.update_self _ _ _
  simp only [forall_mem_insert,hw',hw] at he
  have hn := Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 54 ^ J.card) he
  unfold block offsets
  rw [filter_filter]
  simp_rw [and_comm (a:=∀ j ∈ J, _ = u j)]
  exact_mod_cast hn


def centered (f : ℕ → ℝ) (x a : ℕ) := f (x+a) - avg f x

theorem cancel (h : Fin k → ℕ) (hy : y % 3 ≠ 0)
    (i : Fin k) {d : ℕ} {J : Finset (Fin k)} (hJ : Sparse d J)
    (hi : d < i.val) (hi' : i.val ≤ d+2) (hni : i ∉ J)
    (f : ℕ → ℝ) (z : Sample k → ℕ)
    (hz : ∀ u v : Sample k, (∀ j ∈ J, v j = u j) → z v = z u) :
    ∑ v ∈ offsets y h, centered f (z v) (step (v i)) = 0 := by
  let A := offsets y h
  let key := fun v : Sample k => fun j => if j ∈ J then v j else (0 : Fin 54)
  have he (u : Sample k) : A.filter (fun v => key v = key u) = block A J u := by
    ext v
    simp only [block,mem_filter,key,funext_iff]
    constructor
    · rintro ⟨ha,hv⟩
      exact ⟨ha,fun j hj => by simpa [hj] using hv j⟩
    · rintro ⟨ha,hv⟩
      exact ⟨ha,fun j => by by_cases hj : j ∈ J <;> simp [hj,hv]⟩
  have ht : ∀ v ∈ A, key v ∈ A.image key := fun _ hv => mem_image_of_mem _ hv
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_eq_zero
  intro b hb
  obtain ⟨u,_,rfl⟩ := mem_image.mp hb
  rw [he]
  let B := block A J u
  calc
    _ = ∑ v ∈ B, (f (z u + step (v i)) - avg f (z u)) :=
      sum_congr rfl fun v hv => by rw [centered,hz u v (mem_filter.mp hv).2]
    _ = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_eq_zero]
      have hiu : ∀ v ∈ B, v i ∈ (univ : Finset (Fin 54)) := fun _ _ => mem_univ _
      rw [← sum_fiberwise_of_maps_to hiu,avg,← mul_div_assoc,mul_sum,sum_div]
      apply sum_congr rfl
      intro a _
      have hc := next_count h hy i hJ hi hi' hni u a
      change (((B.filter (fun v => v i = a)).card : ℝ) * 54) = (B.card:ℝ) at hc
      rw [sum_congr rfl (g := fun _ => f (z u + step a))
          (fun v hv => by rw [(mem_filter.mp hv).2]),sum_const,nsmul_eq_mul,← hc]
      ring

end IOC
end
