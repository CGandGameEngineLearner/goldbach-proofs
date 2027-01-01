import Conjectures.TriangleLogSaving.Gq10.BCube
import Conjectures.TriangleLogSaving.Gr05.Gather

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Cut with its original credits.
open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace EngineD

open scoped Topology

open Crown

-- The weighted prime and rough indicators are from our GR05.
variable {I J : Type}

def dry (N : ℕ) (R : Finset J) (f : J → (I → ℕ) → ℤ) (z : I → ℕ) : Prop :=
  ∀ i ∈ R, ∀ p ∈ (Y N).primesLE, ¬(p:ℤ) ∣ f i z

def wins (gate : (I → ℕ) → Prop) (N : ℕ) (R P : Finset J) (f : J → (I → ℕ) → ℤ) (z : I → ℕ) : Prop :=
  (gate z ∧ dry N R f z) ∧ ∀ i ∈ P, (f i z).toNat.Prime

def point (N : ℕ) (t : ℤ) := pw t.toNat / (2 * level N)
def rate (N : ℕ) := cash N / (2 * level N)
def value (gate : (I → ℕ) → Prop) (N : ℕ) (R P : Finset J) (f : J → (I → ℕ) → ℤ) (z : I → ℕ) :=
  if gate z ∧ dry N R f z then ∏ i ∈ P, point N (f i z) else 0

def frame [Fintype I] (N T : ℕ) (R : Finset J) (f : J → (I → ℕ) → ℤ) :=
  ∀ z ∈ grid I T 1, ∀ i ∈ R, f i z ∈ Set.Icc (8*(N:ℤ)) (15*N)

theorem pt_le {N : ℕ} (hn : 15 ≤ N) {t : ℤ} (ht : t ∈ Set.Icc (8*(N:ℤ)) (15*N)) :
    |point N t| ≤ 1 := by
  have he : 1 ≤ t.toNat := by have := ht.1;omega
  have hm : t.toNat ≤ N^2 := by
    have := ht.2
    have hh := Nat.mul_le_mul_right N hn
    rw [sq]; omega
  have hx : (1:ℝ) ≤ t.toNat := by exact_mod_cast he
  have hp : 0 < level N := log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold point pw
  split
  · rw [abs_of_nonneg (div_nonneg (log_nonneg hx) (by positivity)),div_le_iff₀ (by positivity),one_mul]
    simpa [log_pow,level] using log_le_log (by linarith : 0 < (t.toNat:ℝ))
       (show (t.toNat:ℝ) ≤ N^2 by exact_mod_cast hm)
  simp

variable {gate : (I → ℕ) → Prop} [Fintype I] [DecidableEq I] {N T M : ℕ} {R P : Finset J}
  {f : J → (I → ℕ) → ℤ} {s : J → I → ℤ}

def net (gate : (I → ℕ) → Prop) (N T M : ℕ) (R P : Finset J) (f : J → (I → ℕ) → ℤ) :=
  ∑ z ∈ grid I T M, value gate N R P f z

omit [DecidableEq I] in
theorem net_count (hn : 15 ≤ N) (hf : frame N T R f) (hP : P ⊆ R) :
    net gate N T M R P f ≤ ((grid I T M).filter (wins gate N R P f)).card := by
  rw [net,← sum_boole]
  refine sum_le_sum fun z hz => ?_
  have hz1 : z ∈ grid I T 1 := inGrid.mpr fun i => ⟨(inGrid.mp hz i).1, one_dvd _⟩
  unfold value wins
  by_cases hd : gate z ∧ dry N R f z
  · rw [ite_eq_left hd]
    by_cases h : ∀ i ∈ P, (f i z).toNat.Prime
    · rw [ite_eq_left ⟨hd,h⟩]
      refine (le_abs_self _).trans ?_
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => pt_le hn (hf z hz1 i (hP hi)))
    push Not at h
    obtain ⟨i,hi,hh⟩ := h
    rw [prod_eq_zero hi (by simp [point,pw,hh])]
    split <;> norm_num
  simp [hd]


omit [Fintype I] [DecidableEq I] in
theorem subtract [DecidableEq J] {i : J} (hit : i ∈ R) (hn : i ∉ P) (z : I → ℕ) (hz : 0 ≤ f i z) :
    rate N * value gate N R P f z - value gate N R (insert i P) f z =
      (if gate z ∧ dry N R f z then delta N (f i z).toNat * ∏ j ∈ P, point N (f j z) else 0) /
        (2*level N) := by
  by_cases h : gate z ∧ dry N R f z
  · have hh : clean N (f i z).toNat := by
      intro p hp hu
      apply h.2 i hit p hp
      simpa [Int.toNat_of_nonneg hz] using (Int.natCast_dvd_natCast.mpr hu)
    simp only [value,h,and_self,ite_true,prod_insert hn,delta,rate,rough,hh,point]
    ring
  simp [value,h]
def Stable (g : (I → ℕ) → Prop) (a : I) := ∀ z i, g (repl a z i) ↔ g z

end EngineD
