import Conjectures.Bsd.ClosureDotPort02.NSASequencesPure
import Mathlib.Order.Filter.Finite
import Mathlib.Data.Finset.Max

/- [NEED-PC1] Countable realization for fixed types in the actual bounded
   history carrier. The proof uses the joint support bound and finite
   maximal-index choice directly, rather than any rule for arbitrary
   predicates on internal objects.
   Compare NSA/Saturation, OpenAI/math revision
   25d68c071b4859f800ddbe07a3d51f37830104d2, blob
   b0f1c67ee476cda671b39e78b114114998d7d6db.
   SPDX-License-Identifier: Apache-2.0 -/
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Filter ShelfModel GermKit Transfer
universe u

def FixedHolds {α : Type u} (P : Hy (α → Prop)) (x : Hy α) : Prop :=
  Truth (Lift.map₂ (fun f z => f z) P x)

theorem fixedHolds_rep {α : Type u} {j : Stage} {P : Hy (α → Prop)}
    {x : Hy α} {p : Sample → α → Prop} {a : Sample → α}
    (hp : Rep j P p) (hx : Rep j x a) :
    Tr j (FixedHolds P x) (fun i => p i (a i)) := by
  have hrep : Rep j (Lift.map₂ (fun (f : α → Prop) (z : α) => f z) P x)
      (fun i => p i (a i)) :=
    Lift.rep_map₂ (j := j) (x := P) (y := x) (a := p) (b := a)
      (fun (f : α → Prop) (z : α) => f z) hp hx
  change Tr j (Truth (Lift.map₂ (fun (f : α → Prop) (z : α) => f z) P x))
    (fun i => p i (a i))
  exact truth_rep (j := j) (p := Lift.map₂ (fun (f : α → Prop) (z : α) => f z) P x)
    (a := fun i => p i (a i)) hrep

theorem extend_fixed_map {α : Type u} (x : ℕ → Hy α) :
    ∃ f : Hy (ℕ → α), ∀ n : ℕ,
      @Eq (Hy α)
        (Lift.map₂ (α := ℕ → α) (β := ℕ) (γ := α)
          (fun (g : ℕ → α) (m : ℕ) => g m) f (std (α := ℕ) n))
        (x n) := by
  obtain ⟨j, hj⟩ := Stage.sequence_bound (fun n => support (germEquiv α (x n)))
  choose a ha using (fun n => support_le (hj n))
  let f : Hy (ℕ → α) := germ j (α := ℕ → α) (fun (i : Sample) (m : ℕ) => a m i)
  have hf : Rep (I := fixed (ℕ → α)) (α := fun _ => ℕ → α)
      j f (fun i m => a m i) := rep_germ (α := ℕ → α) j _
  refine ⟨f, ?_⟩
  intro n
  have hn : Rep (I := fixed ℕ) (α := fun _ => ℕ) j
      (std (α := ℕ) n) (fun _ => n) := rep_std (α := ℕ) j n
  have hx : Rep (I := fixed α) (α := fun _ => α) j (x n) (a n) :=
    (rep_hy (α := α) (j := j) (x := x n) (y := a n)).mpr (ha n).symm
  have hm : Rep (I := fixed α) (α := fun _ => α) j
      (Lift.map₂ (α := ℕ → α) (β := ℕ) (γ := α)
        (fun (g : ℕ → α) (m : ℕ) => g m) f (std (α := ℕ) n)) (a n) :=
    Lift.rep_map₂ (α := ℕ → α) (β := ℕ) (γ := α) (j := j)
      (x := f) (y := std (α := ℕ) n) (a := fun i m => a m i) (b := fun _ => n)
      (fun (g : ℕ → α) (m : ℕ) => g m) hf hn
  exact Rep.unique (I := fixed α) (α := fun _ => α) (j := j) hm hx

theorem saturation_fixed {α : Type u} (P : ℕ → Hy (α → Prop))
    (h : ∀ n, ∃ x : Hy α, ∀ m ≤ n, FixedHolds (P m) x) :
    ∃ x : Hy α, ∀ m, FixedHolds (P m) x := by
  classical
  choose x hx using h
  let jp (n : ℕ) := support (germEquiv _ (P n))
  let jx (n : ℕ) := support (germEquiv _ (x n))
  obtain ⟨j, hj⟩ := Stage.sequence_bound (fun n => (jp n).joint (jx n))
  have hjp (n : ℕ) : support (germEquiv _ (P n)) ≤ j :=
    (Stage.le_joint_left (jp n) (jx n)).trans (hj n)
  have hjx (n : ℕ) : support (germEquiv _ (x n)) ≤ j :=
    (Stage.le_joint_right (jp n) (jx n)).trans (hj n)
  choose p hp using (fun n => support_le (hjp n))
  choose a ha using (fun n => support_le (hjx n))
  have hpr (n : ℕ) : Rep j (P n) (p n) := rep_hy.mpr (hp n).symm
  have hxr (n : ℕ) : Rep j (x n) (a n) := rep_hy.mpr (ha n).symm
  have hg (n : ℕ) : ∀ᶠ i in base j, ∀ m ≤ n, p m i (a n i) := by
    have he : ∀ᶠ i in base j, ∀ m ∈ Finset.range (n + 1), p m i (a n i) := by
      apply (eventually_all_finset (Finset.range (n + 1))).mpr
      intro m hm
      exact (fixedHolds_rep (hpr m) (hxr n)).mp (hx n m
        (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))
    exact he.mono (fun i hi m hm => hi m
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
  let good (i : Sample) : Finset ℕ :=
    (Finset.range (i.idx + 1)).filter (fun n => ∀ m ≤ n, p m i (a n i))
  let pick (i : Sample) : ℕ :=
    if e : (good i).Nonempty then (good i).max' e else 0
  refine ⟨germ j (fun i => a (pick i) i), fun m => ?_⟩
  apply (fixedHolds_rep (hpr m) (rep_germ j _)).mpr
  have hmidx : ∀ᶠ i in base j, m ≤ i.idx := by
    change ∀ᶠ w in full, m ≤ w.idx
    exact ShelfModel.idx_ge (fun _ => m)
  filter_upwards [hg m, hmidx] with i hgi hidx
  have hm : m ∈ good i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hidx), hgi⟩
  have hne : (good i).Nonempty := ⟨m, hm⟩
  have hle : m ≤ (good i).max' hne := (good i).le_max' m hm
  have hmax : (good i).max' hne ∈ good i := (good i).max'_mem hne
  have hpick : pick i = (good i).max' hne := dif_pos hne
  rw [hpick]
  exact (Finset.mem_filter.mp hmax).2 m hle

end OAI.NumberTheory.RankCircuits.NSA
