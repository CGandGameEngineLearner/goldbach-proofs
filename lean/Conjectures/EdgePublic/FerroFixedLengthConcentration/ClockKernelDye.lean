import Conjectures.EdgePublic.FerroFixedLengthConcentration.ClockBase

noncomputable section
namespace FTOD.FixedClock
open Finset Equiv Press
open scoped Classical Fin.NatCast

variable {l D : ℕ}

def prefixPerm (p : Path l D) (n : ℕ) : Perm (X l) :=
  ((List.range n).map (fun j : ℕ => (p (j : T D)).1)).prod

private lemma map_range (d : ℕ) :
    (List.finRange d).map Fin.val = List.range d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.finRange_succ_last,List.map_append,List.map_map,List.range_succ]
    simp only [List.map_cons,List.map_nil,Fin.val_last]
    exact congrArg (· ++ [d]) ih

lemma prefix_full (p : Path l D) : prefixPerm p (D+1) = net p := by
  rw [prefixPerm,← map_range,List.map_map,net,Clock.joined]
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  have hi : ((i.val:ℕ):T D) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [Function.comp_apply,hi]

lemma prefix_succ (p : Path l D) (n : ℕ) :
    prefixPerm p (n+1) = prefixPerm p n * (p n).1 := by
  simp [prefixPerm,List.range_succ]

theorem valid.carry {p : Path l D} {u : Spins l D} (hu : valid p u) (n : ℕ) :
    u n = u 0 ∘ prefixPerm p n := by
  induction n with
  | zero =>
    rw [Fin.natCast_zero,show prefixPerm p 0 = 1 by simp [prefixPerm]]
    rfl
  | succ n ih =>
    rw [Nat.cast_succ,hu,ih,prefix_succ]
    rfl

theorem valid.spin {p : Path l D} {u : Spins l D} (hu : valid p u) (i : T D) :
    spinSum (u i) = spinSum (u 0) := by
  have h := hu.carry i.val
  rw [show ((i.val:ℕ):T D) = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at h
  rw [h,spinSum_perm]

theorem valid.closed {p : Path l D} {u : Spins l D} (hu : valid p u) :
    u 0 ∘ net p = u 0 := by
  have h := hu.carry (D+1)
  rw [Fin.natCast_self,prefix_full] at h
  exact h.symm

theorem valid.by_root {p : Path l D} {u v : Spins l D}
    (hu : valid p u) (hv : valid p v) (he : u 0 = v 0) : u = v := by
  funext i
  have e : ((i.val:ℕ):T D) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [← e,hu.carry,hv.carry,he]

def walk (p : Path l D) (z : Col l) : Spins l D :=
  fun i => z ∘ prefixPerm p i.val

lemma walk_zero (p : Path l D) (z : Col l) : walk p z 0 = z := by
  rw [walk,Fin.val_zero,show prefixPerm p 0 = 1 by simp [prefixPerm]]
  rfl

lemma walk_valid (p : Path l D) (z : Col l) (hz : z ∘ net p = z) :
    valid p (walk p z) := by
  have he (n : ℕ) (hn : n ≤ D+1) : walk p z n = z ∘ prefixPerm p n := by
    rcases hn.eq_or_lt with rfl|h
    · rw [Fin.natCast_self,walk_zero,prefix_full,hz]
    rw [walk,Fin.val_natCast,Nat.mod_eq_of_lt h]
  intro i
  let n := i.val
  have h : (n:T D) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hn : n < D+1 := i.isLt
  rw [← h,← Nat.cast_succ,he (n+1) hn,he n hn.le,prefix_succ]
  rfl

theorem sum_dye (h : ℝ) (p : Path l D) : ∑ u, dye h p u = weight h (net p) := by
  rw [weight_color]
  simp only [dye,← sum_filter]
  refine sum_bij (fun u _ => u 0) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.closed⟩
  · intro u hu v hv he
    exact (mem_filter.mp hu).2.by_root (mem_filter.mp hv).2 he
  · intro z hz
    exact ⟨walk p z,mem_filter.mpr ⟨mem_univ _,walk_valid p z (mem_filter.mp hz).2⟩,walk_zero p z⟩

end FTOD.FixedClock
