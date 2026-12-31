
import Mathlib.Data.Fintype.Order
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.WhittakerCosets
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.GodementJacquetCS.Cartan


/-!
# Local scalar data and finite precision representatives

Only a uniformizer, its residue representatives, and the decomposition
of nonzero field elements as powers times units are used.
-/

noncomputable section
open Finset
namespace LanglandsAutomorphic.GodementJacquetCS.GJ
open Whittaker

structure DVR (F : Type*) [Field F] where
  O : Subring F
  π : F
  π_ne : π ≠ 0
  q : ℕ
  lift : Fin q → F
  res : Residues O π lift
  factor : ∀ x : F, x ≠ 0 → ∃ (k : ℤ) (u : F), x = π ^ k * u ∧ u ∈ O ∧ u⁻¹ ∈ O

namespace DVR
variable {F : Type*} [Field F] (D : DVR F)

theorem power_mem (m : ℤ) : D.π ^ m ∈ D.O ↔ 0 ≤ m := by
  refine ⟨fun h => ?_, zpow_mem D.res.uniformizer⟩
  by_contra hn
  have hh := D.O.mul_mem h (zpow_mem D.res.uniformizer (show 0 ≤ -1-m by omega))
  rw [← zpow_add₀ D.π_ne, add_sub_cancel, zpow_neg_one] at hh
  exact D.res.nonunit hh

theorem clear {ι : Type*} [Finite ι] (f : ι → F) : ∃ b : ℤ, ∀ i, D.π ^ b * f i ∈ D.O := by
  have h (i : ι) : ∃ b : ℤ, D.π ^ b * f i ∈ D.O := by
    by_cases he : f i = 0
    · exact ⟨0, by simp [he]⟩
    obtain ⟨k,u,hk,hu,_⟩ := D.factor _ he
    exact ⟨-k, by rw [hk, ← mul_assoc, ← zpow_add₀ D.π_ne, neg_add_cancel, zpow_zero, one_mul]; exact hu⟩
  obtain ⟨b,hb⟩ := Classical.skolem.mp h
  obtain ⟨t,ht⟩ := Finite.bddAbove_range b
  refine ⟨t, fun i => ?_⟩
  have hi := ht (Set.mem_range_self i)
  have a := D.O.mul_mem ((D.power_mem (t - b i)).mpr (sub_nonneg.mpr hi)) (hb i)
  rwa [← mul_assoc, ← zpow_add₀ D.π_ne, sub_add_cancel] at a

/-- Congruence modulo π^m O, with m allowed to be negative. -/
def relation (m : ℤ) : Setoid F where
  r x y := D.π ^ (-m) * (x - y) ∈ D.O
  iseqv := by
    constructor
    · intro x; simp
    · intro x y h
      rw [← neg_sub, mul_neg]
      exact D.O.neg_mem h
    · intro x y z h k
      have hh := D.O.add_mem h k
      rwa [← mul_add, sub_add_sub_cancel] at hh

def reduce (m : ℤ) (x : F) := (Quotient.mk (D.relation m) x).out

theorem reduce_iff (m : ℤ) (x y : F) : D.reduce m x = D.reduce m y ↔
    D.π ^ (-m) * (x - y) ∈ D.O := by
  constructor
  · intro h
    have he := congrArg (Quotient.mk (D.relation m)) h
    rw [reduce, reduce, Quotient.out_eq, Quotient.out_eq] at he
    exact Quotient.exact he
  · intro h
    exact congrArg Quotient.out (Quotient.sound (s := D.relation m) h)

theorem reduce_delta (m : ℤ) (x : F) : D.π ^ (-m) * (x - D.reduce m x) ∈ D.O := by
  apply (D.reduce_iff _ _ _).mp
  unfold reduce
  rw [Quotient.out_eq]

theorem reduce_fixed (m : ℤ) (x : F) : D.reduce m (D.reduce m x) = D.reduce m x :=
  ((D.reduce_iff _ _ _).mpr (D.reduce_delta m x)).symm

theorem reduce_integral {m : ℤ} (hm : 0 ≤ m) {x : F} (hx : x ∈ D.O) :
    D.reduce m x ∈ D.O := by
  have a := D.O.mul_mem ((D.power_mem m).mpr hm) (D.reduce_delta m x)
  rw [← mul_assoc, ← zpow_add₀ D.π_ne, add_neg_cancel, zpow_zero, one_mul] at a
  simpa using D.O.sub_mem hx a

/-- A complete digit system to precision m. -/
structure Digits (m : ℕ) (f : Fin (D.q ^ m) → F) : Prop where
  integral : ∀ i, f i ∈ D.O
  cover : ∀ x ∈ D.O, ∃ i, D.π ^ (-(m : ℤ)) * (x - f i) ∈ D.O
  unique : ∀ i j, D.π ^ (-(m : ℤ)) * (f i - f j) ∈ D.O → i = j

theorem digits_exist (m : ℕ) : ∃ f, D.Digits m f := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, fun _ => D.O.zero_mem, fun x hx => ⟨⟨0, by simp⟩, by simpa⟩, ?_⟩
    intro i j _
    have := i.isLt
    have := j.isLt
    simp at *
    omega
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih
    let e : Fin (D.q ^ (m+1)) ≃ Fin (D.q ^ m) × Fin D.q :=
      (Fintype.equivFinOfCardEq (by simp [pow_succ])).symm
    let g (i : Fin (D.q ^ (m+1))) := D.lift (e i).2 + D.π * f (e i).1
    refine ⟨g, fun i => D.O.add_mem (D.res.integral _) (D.O.mul_mem D.res.uniformizer
      (hf.integral _)), ?_, ?_⟩
    · intro x hx
      obtain ⟨a,ha⟩ := D.res.exists_rep x hx
      obtain ⟨b,hb⟩ := hf.cover _ ha
      refine ⟨e.symm (b,a), ?_⟩
      simp only [g, Equiv.apply_symm_apply, Nat.cast_succ, neg_add, zpow_add₀ D.π_ne,
        zpow_neg_one]
      rw [mul_assoc, ← sub_sub, mul_sub, inv_mul_cancel_left₀ D.π_ne]
      exact hb
    · intro i j h
      have h' := D.O.mul_mem (D.O.pow_mem D.res.uniformizer m) h
      rw [← zpow_natCast, ← mul_assoc, ← zpow_add₀ D.π_ne, Nat.cast_succ,
        show (m : ℤ) + -(m + 1) = -1 by omega, zpow_neg_one] at h'
      have ha : (e i).2 = (e j).2 := by
        apply D.res.unique
        have hd := D.O.sub_mem h' (D.O.sub_mem (hf.integral (e i).1) (hf.integral (e j).1))
        simp only [g, add_sub_add_comm, mul_add, mul_sub, inv_mul_cancel_left₀ D.π_ne, add_sub_cancel_right] at hd
        rwa [mul_sub]
      apply e.injective
      refine Prod.ext (hf.unique _ _ ?_) ha
      simp only [g, ha, add_sub_add_left_eq_sub, Nat.cast_succ, neg_add,
        zpow_add₀ D.π_ne, zpow_neg_one, mul_assoc, ← mul_sub,
        inv_mul_cancel_left₀ D.π_ne] at h
      exact h

end DVR
end LanglandsAutomorphic.GodementJacquetCS.GJ
