import Conjectures.TriangleLogSaving.Gr06.Board
import Conjectures.TriangleLogSaving.Gr05.Lag

-- Adapted from our GQ05 Lag, GL06 Lag and verified GR05 Lag.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace PairV
open Crown

def Contract (n : ℕ) (Z : Finset ℤ) (s t : ℤ) :=
  ∀ f : ℤ → ℝ, (∑ p ∈ twin n s t Z, f p) =
    ∑ x ∈ Z, (f ((n:ℤ)-x-s) + f ((n:ℤ)-x-t))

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

private theorem lagCancel (g : ℤ → ℝ) (U V : ℤ) (hn : U ≠ V) (hs : U+V ≠ 0)
    (hz : ∀ᶠ x : ℤ in atTop, g x = 0)
    (he : ∀ d, g (d-U) + g (d-V) = g (d+U) + g (d+V)) :
    ∀ d, g d = 0 := by
  have h := lagTail (fun d => g (d-U) + g (d-V)) (U+V) hs (by
    intro x
    rw [show x+(U+V)-U = x+V by omega, show x+(U+V)-V = x+U by omega, add_comm, he]) (by
    obtain ⟨B,hB⟩ := eventually_atTop.mp hz
    filter_upwards [eventually_ge_atTop (B + max U V)] with x hx
    rw [hB _ (by omega), hB _ (by omega), add_zero])
  have a (x : ℤ) : g (x+(U-V)) = -g x := by
    have h' := h (x+U)
    rw [add_sub_cancel_right, add_sub_assoc] at h'
    linarith
  refine lagTail g ((U-V)+(U-V)) (by omega) ?_ hz
  intro x
  rw [← add_assoc, a, a, neg_neg]

private theorem twinSum {n : ℕ} {Z : Finset ℤ} {s t : ℤ}
    (h : Contract n Z s t) (E : Finset ℕ) (w : ℕ → ℝ) (d : ℤ)
    (he : Disjoint E (twin n s t Z)) :
    (∑ x ∈ E, (((twin n s t Z).filter fun p => Nat.dist p x = d.natAbs).card:ℝ) * w x) =
      let F := lagF Z (liftW n E w)
      F (s-d) + F (s+d) + (F (t-d) + F (t+d)) := by
  rw [lagSide n _ E w d he]
  refine (h (fun p => liftW n E w (n-(p+d)) + liftW n E w (n-(p-d)))).trans ?_
  dsimp only [lagF]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  congr 3 <;> omega

theorem legal {n : ℕ} {Z : Finset ℤ} {s t : ℤ} (hs : 0 < s) (ht : 0 < t) (hne : s ≠ t)
    (hz : ∀ x ∈ Z, 1 ≤ x - s ∧ x + s < n)
    (hz' : ∀ x ∈ Z, 1 ≤ x - t ∧ x + t < n)
    (hp : Contract n Z s t) (hq : Contract n Z (-s) (-t)) (hn : 1 ≤ n) (w : ℕ → ℝ) :
    let P := twin n s t Z
    let Q := twin n (-s) (-t) Z
    let E := free n P Q
    (∀ d ∈ Icc 1 n, ∑ x ∈ E, lag P Q d x * w x = 0) ↔ sym Z (liftW n E w) := by
  intro P Q E
  have sub (t : ℤ) (h : ∀ x ∈ Z, 1 ≤ x+t ∧ x+t < n) : front n t Z ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp hx
    have := h z hz'
    rw [mem_Icc,face]
    omega
  have hP : P ⊆ Icc 1 n := union_subset
    (sub s fun x h => by have := hz x h; omega)
    (sub t fun x h => by have := hz' x h; omega)
  have hQ : Q ⊆ Icc 1 n := union_subset
    (sub (-s) fun x h => by have := hz x h; omega)
    (sub (-t) fun x h => by have := hz' x h; omega)
  have he : E ⊆ Icc 1 n := by
    intro x hx
    exact (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1
  have ep : Disjoint E P := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_left _ (mem_union_right _ h'))
  have eq : Disjoint E Q := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_union_right _ h')
  let F := lagF Z (liftW n E w)
  let g := fun x => F x - F (-x)
  have formula (d : ℤ) : (∑ x ∈ E, lag P Q d.natAbs x * w x) =
      (g (d+s) + g (d+t)) - (g (d-s) + g (d-t)) := by
    simp only [lag,sub_mul,sum_sub_distrib]
    rw [twinSum hp E w d ep,twinSum hq E w d eq]
    unfold g F
    rw [show s-d = -(d-s) by omega, show s+d = d+s by omega,
      show -s-d = -(d+s) by omega, show -s+d = d-s by omega,
      show t-d = -(d-t) by omega, show t+d = d+t by omega,
      show -t-d = -(d+t) by omega, show -t+d = d-t by omega]
    ring
  have ht : sym Z (liftW n E w) ↔ ∀ d, g d = 0 := by
    simp only [sym,g,F,lagF,sub_eq_zero]
    simp only [sub_eq_add_neg]
  rw [ht]
  constructor
  · intro hall
    refine lagCancel g s t hne (by omega) ?_ ?_
    · filter_upwards [eventually_ge_atTop ((n:ℤ)+n)] with x hx
      have hv (y : ℤ) (hy : y > n ∨ y < 0) : liftW n E w y = 0 := by
        apply ite_eq_right
        rintro ⟨z,hz',hz''⟩
        have := mem_Icc.mp (he hz')
        omega
      have hn' : (1:ℤ) ≤ n := by exact_mod_cast hn
      unfold g F lagF
      rw [sum_eq_zero (fun z h => hv _ (by have := hz z h; omega)),
          sum_eq_zero (fun z h => hv _ (by have := hz z h; omega)), sub_zero]
    · intro d
      symm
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
  · intro hall d _
    have hd := formula d
    simpa only [Int.natAbs_natCast,hall,add_zero,sub_zero] using hd

end PairV
