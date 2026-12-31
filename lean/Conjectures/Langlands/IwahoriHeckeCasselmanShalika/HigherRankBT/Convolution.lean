
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.HigherRankBT.Products
import Mathlib.Algebra.BigOperators.Finprod


namespace LanglandsGroups.HigherRankBT.Hecke

open Weyl
open scoped Classical

variable {n : ℕ} {G : Type*} [Group G] {I : Subgroup G} {m : Extended n →* G}
  {w v : Extended n} {i j : Fin n} {k : Type*}

/-- Characteristic kernel of a double coset, on pairs of left cosets. -/
noncomputable def T (I : Subgroup G) (m : Extended n →* G) (w : Extended n)
    (x z : G ⧸ I) : ℕ := if Step I m w x z then 1 else 0

/-- Counting convolution. The kernels used below have finite rows by
`Rules.row_finite`, with Haar volume normalized by vol(I) = 1. -/
noncomputable def conv {X : Type*} (f g : X → X → ℕ) (x z : X) : ℕ :=
  ∑ᶠ y, f x y * g y z

theorem T_mk (w : Extended n) (a b : G) :
    T I m w a b = if a⁻¹ * b ∈ DoubleCoset.doubleCoset (m w) I I then 1 else 0 := by
  simp only [T, step_mk, cell_iff]

theorem T_one (x z : G ⧸ I) : T I m 1 x z = if x = z then 1 else 0 := by
  simp only [T, step_one]

theorem Rules.row_finite (A : Rules I m) [Finite k] (P : Panels I m k) (w : Extended n)
    (x : G ⧸ I) : (T I m w x).HasFiniteSupport := by
  have e : Function.support (T I m w x) = {y : G ⧸ I | Step I m w x y} := by
    ext y
    simp [Function.mem_support,T]
  rw [Function.HasFiniteSupport, e]
  exact Set.finite_coe_iff.mp (A.finite P w x)

theorem Reduced.convolution (h : Reduced I m w v) :
    conv (T I m w) (T I m v) = T I m (w*v) := by
  funext x z
  unfold conv T
  by_cases p : Step I m (w*v) x z
  · obtain ⟨y,r,t⟩ := p.split
    rw [finsum_eq_single _ y]
    · simp [p,r,t]
    · intro a ha
      by_cases q : Step I m w x a
      · have e : ¬ Step I m v a z := fun u => ha (h.unique q u r t)
        simp [e]
      · simp [q]
  · have e (y : G ⧸ I) : (if Step I m w x y then 1 else 0) *
        (if Step I m v y z then 1 else 0) = (0 : ℕ) := by
      by_cases q : Step I m w x y
      · have t : ¬ Step I m v y z := fun u => p (h.join q u)
        simp [t]
      · simp [q]
    simp only [e, finsum_zero, ite_eq_right p]

theorem Rules.additive (A : Rules I m) (l : length (w*v) = length w + length v) :
    conv (T I m w) (T I m v) = T I m (w*v) := (A.reduced l).convolution

/-- For two distinct endpoints on a panel all neighbors except the target are
possible intermediate chambers. For equal endpoints none need be removed. -/
theorem Rules.quadratic (A : Rules I m) [Finite k] (P : Panels I m k) (s : Simple i j) :
    conv (T I m (refl i j)) (T I m (refl i j)) =
      (Nat.card k - 1) • T I m (refl i j) + Nat.card k • T I m 1 := by
  funext x z
  let f := T I m (refl i j) x
  have hf : (Function.support f).Finite := A.row_finite P _ _
  have mem (y : G ⧸ I) : y ∈ hf.toFinset ↔ Step I m (refl i j) x y := by
    simp [Set.Finite.mem_toFinset, Function.mem_support, f,T]
  have card : hf.toFinset.card = Nat.card k := by
    have e : (↑hf.toFinset : Set (G ⧸ I)) = {y : G ⧸ I | Step I m (refl i j) x y} :=
      Set.ext mem
    rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, e]
    change Nat.card (Fibre I m (refl i j) x) = _
    rw [A.card P, s.length,pow_one]
  rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,T_one]
  unfold conv
  by_cases h : x = z
  · subst z
    rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by
      intro y hy
      exact (mem y).mpr (by
        by_contra q
        exact hy (by simp [T,q])))]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) (by
      intro y hy
      have e := (mem y).mp hy
      simp [T,e,symm_step s e])]
    simp [card,T,A.no_loop s x]
  · by_cases hz : Step I m (refl i j) x z
    · rw [finsum_eq_sum_of_support_subset _ (s := hf.toFinset.erase z) (by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_erase, mem]
        constructor
        · rintro rfl
          exact hy (by simp [T,A.no_loop s y])
        · by_contra q
          exact hy (by simp [T,q]))]
      rw [Finset.sum_congr rfl (g := fun _ => (1 : ℕ)) (by
        intro y hy
        obtain ⟨hy,hm⟩ := Finset.mem_erase.mp hy
        have e := (mem y).mp hm
        have r := (A.two s (symm_step s e) hz).resolve_left hy
        simp [T,e,r])]
      simp [Finset.card_erase_of_mem ((mem z).mpr hz),card,T,h,hz]
    · have zero (y : G ⧸ I) : T I m (refl i j) x y * T I m (refl i j) y z = 0 := by
        by_cases e : Step I m (refl i j) x y
        · have t : ¬ Step I m (refl i j) y z :=
            fun r => hz ((A.two s e r).resolve_left h)
          simp [T,t]
        · simp [T,e]
      simp only [zero, finsum_zero, ite_eq_right h, mul_zero, add_zero]
      simp [T,hz]

end LanglandsGroups.HigherRankBT.Hecke
