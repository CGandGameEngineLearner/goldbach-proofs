import Conjectures.EdgePublic.TothMarkedLongGaps.BucketCount
import Conjectures.EdgePublic.TothMarkedLongGaps.ColorBase
namespace Mark783
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel LatticeNashFlows NearestArcPrep NearestArcTail LocalRateAndBoxQ3
open PoissonInsertion BoxReconnectQ25 CutSegmentQ26 BallDecouplingQ31
open WindowGoodEventQ31 WindowParamsQ31 WindowCouplingQ31 SegmentSwapRanks SymRankBasics
open CycleWindowQ14 BoxVarianceQ5 MeasureTheory
open scoped Classical
noncomputable section
open Equiv (Perm)
open Finset

variable {m k : ℕ} {start : Fin m → Fin k}

def tailMap (c : U start → Fin (m+1)) (i : Fin (N c)) : Fin k :=
  (tailEq c i).val.val

lemma tailMap_inj (c : U start → Fin (m+1)) : Function.Injective (tailMap c) := by
  intro a b h
  exact (tailEq c).injective (Subtype.ext (Subtype.ext h))

lemma tailMap_ne (c : U start → Fin (m+1)) (i : Fin (N c)) (j : Fin m) :
    tailMap c i ≠ start j := fun h => (tailEq c i).val.property ⟨j,h.symm⟩

lemma tailSum {ι : Type} [Fintype ι] (c : ι → Fin (m+1)) (w : ι → ℝ) :
    ∑ i : Fin (N c), w (tailEq c i).val = bucket w c (Fin.last m) := by
  change (∑ i : Fin (N c), (fun x : A c (Fin.last m) => w x.val) (tailEq c i)) = _
  rw [Equiv.sum_comp (tailEq c) (fun x : A c (Fin.last m) => w x.val), bucket]
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

variable (start stop : Fin m → Fin k) (hs : Function.Injective start)
    (ht : Function.Injective stop) (hr : Set.range start = Set.range stop)
    (c : U start → Fin (m+1)) (γ : Perm (Fin m)) (o : BOrd c) (ρ : Perm (Fin (N c)))

theorem orbit_tail (i : Fin (N c)) :
    orbitOf (encode start stop hs ht hr c γ o ρ) (tailMap c i) =
      (orbitOf ρ i).image (tailMap c) := by
  let π := encode start stop hs ht hr c γ o ρ
  have h (n : ℕ) : (π : Fin k → Fin k)^[n] (tailMap c i) =
      tailMap c ((ρ : Fin (N c) → Fin (N c))^[n] i) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact encode_tail start stop hs ht hr c γ o ρ _
  ext y
  rw [mem_orbitOf,sameCycle_iff_exists_nat_iterate,mem_image]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,mem_orbitOf.mpr (sameCycle_iff_exists_nat_iterate.mpr ⟨n,rfl⟩),(h n).symm⟩
  rintro ⟨j,hj,rfl⟩
  obtain ⟨n,rfl⟩ := sameCycle_iff_exists_nat_iterate.mp (mem_orbitOf.mp hj)
  exact ⟨n,h n⟩

theorem free_orbit_tail (x : Fin k)
    (hx : ∀ i : Fin m, start i ∉ orbitOf (encode start stop hs ht hr c γ o ρ) x) :
    ∃ j, tailMap c j = x := by
  let π := encode start stop hs ht hr c γ o ρ
  have h : x ∉ Set.range start := by
    rintro ⟨i,rfl⟩
    exact hx i (self_mem_orbitOf _ _)
  rcases bucketCases start c o ⟨x,h⟩ with ⟨i,j,hj⟩|⟨j,hj⟩
  · exfalso
    exact hx i (mem_orbitOf.mpr (Equiv.Perm.SameCycle.symm
      (sameCycle_iff_exists_nat_iterate.mpr ⟨j.val+1,
        (encode_in start stop hs ht hr c γ o ρ i j).trans (congrArg Subtype.val hj)⟩)))
  exact ⟨j,congrArg Subtype.val hj⟩

end
end Mark783
