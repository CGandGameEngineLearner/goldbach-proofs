
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.AubertZelevinsky.SmallTypes

/-! Compute the diagonal of duality independently of the square theorem.
In ranks at most two a proper parabolic has at most one generator. -/

noncomputable section

namespace LFInfra.AubertZelevinsky

namespace Characters
open Finset
variable {S W : Type*} [Group W] (A : Weyl S W)
variable [Fintype S] [Fintype W]

lemma projection (I : Finset S) (f : K A univ) (t : W) :
    ev A univ t (ind A I univ (res A I univ f)) =
      ev A univ t (ind A I univ (trivial A I)) * ev A univ t f := by
  rw [ev_ind A (subset_univ _),ev_ind A (subset_univ _),sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : pull x t ∈ A.par I
  · rw [ev_res A (subset_univ _) h, invariant A (A.all_mem x), inside A h]
    exact (one_mul _).symm
  rw [outside A h, outside A h, zero_mul]

omit [Fintype W] in
lemma small_par (rk : Fintype.card S ≤ 2) (I : Finset S) (t : W) :
    t ∈ A.par I ↔ I = univ ∨ t = 1 ∨ ∃ i ∈ I, t = A.s i := by
  constructor
  · by_cases h : I = univ
    · exact fun _ => Or.inl h
    have l := card_lt_card (ssubset_univ_iff.mpr h)
    rw [card_univ] at l
    have u := card_le_one.mp (show I.card ≤ 1 by omega)
    intro ht
    right
    refine A.walk (P := fun x => x = 1 ∨ ∃ i ∈ I, x = A.s i) (Or.inl rfl) ?_ ht
    rintro i hi _ _ (rfl|⟨j,hj,rfl⟩)
    · exact Or.inr ⟨i,hi,mul_one _⟩
    · exact Or.inl (by rw [u _ hi _ hj, A.square])
  rintro (rfl|rfl|⟨i,hi,rfl⟩)
  · exact A.all_mem _
  · exact (A.par I).one_mem
  · exact A.gen hi

/-- A finite signed fixed-point count, computable from the length table. -/
def diagonal [DecidableEq W] [DecidableEq S] (t : W) : ℤ :=
  ∑ I : Finset S, (-1 : ℤ)^I.card *
    ((univ.filter fun x : W => (∀ i ∈ I, A.len x < A.len (x*A.s i)) ∧
      (I = univ ∨ pull x t = 1 ∨ ∃ i ∈ I, pull x t = A.s i)).card : ℤ)

lemma eval_D [DecidableEq W] [DecidableEq S] (rk : Fintype.card S ≤ 2)
    (f : K A univ) (t : W) :
    ev A univ t ((model A).D univ f) = diagonal A t * ev A univ t f := by
  rw [DualitySystem.D_apply,powerset_univ,map_sum,diagonal,sum_mul]
  refine sum_congr rfl fun I _ => ?_
  rw [map_smul]
  change (-1 : ℤ)^I.card • ev A univ t (ind A I univ (res A I univ f)) = _
  rw [projection, zsmul_eq_mul, mul_assoc]
  unfold trivial
  rw [ind_trivial A (subset_univ _)]
  congr 4
  ext x
  simp only [mem_filter, A.mem_transv, A.all_mem, true_and, mem_univ, A.right_iff,
    small_par A rk]

open SmallTypes

theorem diagonal_a1 : ∀ t, diagonal a1 t = (-1 : ℤ)^a1.len t := by decide +kernel

theorem diagonal_a2 : ∀ t, diagonal a2 t = (-1 : ℤ)^a2.len t := by decide +kernel

theorem diagonal_b2 : ∀ t, diagonal b2 t = (-1 : ℤ)^b2.len t := by decide +kernel

end Characters
end LFInfra.AubertZelevinsky
