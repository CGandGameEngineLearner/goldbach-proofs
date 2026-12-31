import Conjectures.TriangleLogSaving.Gc06.Arena

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Adapted from our GQ10 with original credits.
-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Lag.
-- Adapted from our verified GR05 Lag, reflecting the coordinates and using one shift.

open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace TileC
open Crown

private theorem lagExt (n : ℕ) (E : Finset ℕ) (w : ℕ → ℝ) (y : ℤ) :
    liftW n E w (n-y) = ∑ x ∈ E, if (x:ℤ) = y then w x else 0 := by
  unfold liftW
  split
  · rename_i hy
    obtain ⟨x,hx,he⟩ := hy
    have e : y = (x:ℤ) := by omega
    subst y
    rw [sum_eq_single_of_mem x hx]
    · simp [face]
    · intro z _ h
      exact ite_eq_right (by exact_mod_cast h)
  · rename_i hy
    symm
    apply sum_eq_zero
    intro x hx
    exact ite_eq_right (fun he => hy ⟨x,hx,by omega⟩)

private theorem lagSide (n : ℕ) (S E : Finset ℕ) (w : ℕ → ℝ) (d : ℤ)
    (hs : Disjoint E S) :
    (∑ x ∈ E, ((S.filter fun p => Nat.dist p x = d.natAbs).card:ℝ) * w x) =
    ∑ p ∈ S, (liftW n E w (n-(p+d)) + liftW n E w (n-(p-d))) := by
  simp_rw [lagExt, ← sum_add_distrib]
  rw [sum_comm (s := S)]
  refine sum_congr rfl fun x hx => ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have hne : x ≠ p := fun h => disjoint_left.mp hs hx (h.symm ▸ hp)
  unfold Nat.dist
  split_ifs <;> first | omega | simp

private theorem lagTail (f : ℤ → ℝ) (p : ℤ) (hp : p ≠ 0)
    (hf : ∀ x, f (x+p) = f x) (hz : ∀ᶠ x : ℤ in atTop, f x = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hz
  have hh (x : ℤ) : f (x+|p|) = f x := by
    rcases le_total 0 p with h|h
    · rw [abs_of_nonneg h, hf]
    · rw [abs_of_nonpos h]
      simpa using (hf (x + -p)).symm
  intro x
  have e (k : ℕ) : f (x + k*|p|) = f x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hh, ih]
  rw [← e (B-x).toNat]
  apply hB
  have a : 1 ≤ |p| := by have := abs_pos.mpr hp; omega
  nlinarith [show B-x ≤ ((B-x).toNat:ℤ) by omega]

private def lagF (Z : Finset ℤ) (v : ℤ → ℝ) (d : ℤ) :=
  ∑ z ∈ Z, v (z+d)

private theorem frontSum {n : ℕ} {Z : Finset ℤ} {s : ℤ}
    (hz : ∀ x ∈ Z, 1 ≤ x + s ∧ x + s < n)
    (E : Finset ℕ) (w : ℕ → ℝ) (d : ℤ) (he : Disjoint E (front n s Z)) :
    (∑ x ∈ E, (((front n s Z).filter fun p => Nat.dist p x = d.natAbs).card:ℝ) * w x) =
      lagF Z (liftW n E w) (s-d) + lagF Z (liftW n E w) (s+d) := by
  have hi : Set.InjOn (fun x : ℤ => face n (x+s)) Z := by
    intro x hx y hy e
    have := hz x hx
    have := hz y hy
    simp only [face] at e
    omega
  rw [lagSide n _ E w d he,front,sum_image hi]
  unfold lagF
  rw [← sum_add_distrib]
  refine sum_congr rfl fun z h => ?_
  have := hz z h
  unfold face
  congr 2 <;> omega

theorem legal {n : ℕ} {Z : Finset ℤ} {s : ℤ} (hs : 0 < s)
    (hz : ∀ x ∈ Z, 1 ≤ x - s ∧ x + s < n) (hn : 1 ≤ n) (w : ℕ → ℝ) :
    let P := front n s Z
    let Q := front n (-s) Z
    ∀ E : Finset ℕ, ∀ _ : E ⊆ free n P Q,
    (∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔ sym Z (liftW n E w) := by
  intro P Q E hh
  have hp (x) (h : x ∈ Z) : 1 ≤ x + s ∧ x + s < n := by have := hz x h; omega
  have hq (x) (h : x ∈ Z) : 1 ≤ x + -s ∧ x + -s < n := by have := hz x h; omega
  have sub (t : ℤ) (h : ∀ x ∈ Z, 1 ≤ x+t ∧ x+t < n) : front n t Z ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    have := h z hz'
    rw [mem_Icc,face]
    omega
  have hP : P ⊆ Icc 1 n := sub s hp
  have hQ : Q ⊆ Icc 1 n := sub (-s) hq
  have he : E ⊆ Icc 1 n := by
    intro x hx
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp (hh hx)).1).1).1
  have ep : Disjoint E P := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hh h)).2 (mem_union_left _ (mem_union_right _ h'))
  have eq : Disjoint E Q := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp (hh h)).2 (mem_union_right _ h')
  let F := lagF Z (liftW n E w)
  let g := fun x => F x - F (-x)
  have formula (d : ℤ) : (∑ x ∈ E, lag P Q d.natAbs x * w x) = g (d+s) - g (d-s) := by
    simp only [lag,sub_mul,sum_sub_distrib]
    rw [frontSum hp E w d ep,frontSum hq E w d eq]
    unfold g F
    rw [show s-d = -(d-s) by omega, show s+d = d+s by omega,
      show -s-d = -(d+s) by omega, show -s+d = d-s by omega]
    ring
  have ht : sym Z (liftW n E w) ↔ ∀ d, g d = 0 := by
    simp only [sym,g,F,lagF,sub_eq_zero]
    simp only [sub_eq_add_neg]
  rw [ht]
  constructor
  · intro hall
    have hper (d : ℤ) : g (d+s) = g (d-s) := by
      apply sub_eq_zero.mp
      rw [← formula]
      by_cases hin : d.natAbs ∈ Icc 1 n
      · exact hall _ hin
      apply sum_eq_zero
      intro x hx
      have hx' := mem_Icc.mp (he hx)
      have empty (S : Finset ℕ) (hS : S ⊆ Icc 1 n) (hD : Disjoint E S) :
          (S.filter fun p => Nat.dist p x = d.natAbs) = ∅ := by
        rw [filter_eq_empty_iff]
        intro p hp'
        have hn : p ≠ x := fun heq => disjoint_left.mp hD hx (heq ▸ hp')
        have := mem_Icc.mp (hS hp')
        rw [mem_Icc] at hin
        unfold Nat.dist
        omega
      simp [lag, empty P hP ep, empty Q hQ eq]
    refine lagTail g (s+s) (by omega) ?_ ?_
    · intro x
      simpa only [add_sub_cancel_right,add_assoc] using hper (x+s)
    filter_upwards [eventually_ge_atTop ((n:ℤ)+n)] with x hx
    have hv (y : ℤ) (hy : y > n ∨ y < 0) : liftW n E w y = 0 := by
      apply ite_eq_right
      rintro ⟨z,hz',hz''⟩
      have := mem_Icc.mp (he hz')
      omega
    have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
    unfold g F lagF
    rw [sum_eq_zero (fun z h => hv _ (by have := hz z h; omega)),
        sum_eq_zero (fun z h => hv _ (by have := hz z h; omega)), sub_zero]
  · intro hall d _
    have hd := formula d
    rw [Int.natAbs_natCast,hall,hall,sub_zero] at hd
    exact hd

end TileC
