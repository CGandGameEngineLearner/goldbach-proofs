import Conjectures.TriangleLogSaving.Gc06.Arena
import Conjectures.TriangleLogSaving.Gc06.Seed

open Finset Filter Real
open scoped BigOperators Classical
noncomputable section
namespace TileC

open scoped Topology

variable {k : ℕ}
def sm (s : Ix k → ℤ) (r : ℤ) (j : Ix k) := s j*r
def ampSet (r : ℤ) (F : Finset ℤ) := F.image (fun x => x*r)

theorem lin_eq {r x : ℤ} {F : Finset ℤ} : x ∈ ampSet r F ↔ ∃ a ∈ F, x = a*r := by
  simp [ampSet,eq_comm]
theorem lin_union (r : ℤ) (A B : Finset ℤ) : ampSet r (A ∪ B) = ampSet r A ∪ ampSet r B := by
  simp only [ampSet,image_union]
theorem lin_zero (r : ℤ) (A : Finset ℤ) : ampSet r (insert 0 A) = insert 0 (ampSet r A) := by
  simp [ampSet]
theorem lin_seed (s : Ix k → ℤ) (r : ℤ) : seed (sm s r) = ampSet r (seed s) := by
  simp only [ampSet,seed,image_image]
  apply image_congr
  intro x _
  simp [Function.comp,enc,sm,sum_mul,mul_assoc]
theorem lin_full (s : Ix k → ℤ) (r : ℤ) (i : Fin 4) : full (sm s r) i = ampSet r (full s i) := by
  simp only [ampSet,full,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,sm,sum_mul,mul_assoc]
theorem lin_all (s : Ix k → ℤ) (r : ℤ) : allF (sm s r) = ampSet r (allF s) := by
  rw [allF, allF, ampSet,biUnion_image]
  exact biUnion_congr rfl fun i _ => lin_full s r i
theorem lin_ports (s : Ix k → ℤ) (r S : ℤ) : ports (sm s r) (S*r) = ampSet r (ports s S) := by
  simp only [ports,lin_seed,ampSet,image_image,Function.comp_def,add_mul,sub_mul,image_union]
theorem lin_extra (s : Ix k → ℤ) (r : ℤ) : extra (sm s r) = ampSet r (extra s) := by
  rw [extra,extra,lin_zero,ampSet,biUnion_image]
  refine congrArg (insert 0) (biUnion_congr rfl fun i _ => ?_)
  cases i with
  | inl j => simp only [offs,Sum.elim_inl,nbs,sm,image_image,Function.comp_def,neg_mul,mul_assoc,image_union]
  | inr j =>
    have hp (i : Fin 4) : peak (sm s r) i = peak s i * r := by
      simp only [peak,tip,sm,sum_mul,mul_assoc]
    fin_cases j <;> simp [offs,clasp,hp]
theorem lin_keys (s : Ix k → ℤ) (r S : ℤ) : keys (sm s r) (S*r) = ampSet r (keys s S) := by
  unfold keys rest
  rw [lin_extra,lin_seed,lin_all,lin_ports,← lin_union,← lin_union,← lin_zero]
  ext z
  simp only [mem_biUnion,mem_image,lin_eq]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨_,⟨_,ha,_,hb,rfl⟩,(add_mul a b r).symm⟩
  rintro ⟨_,⟨a,ha,b,hb,rfl⟩,rfl⟩
  exact ⟨_,⟨_,ha,rfl⟩,_,⟨_,hb,rfl⟩,(add_mul a b r).symm⟩

structure Layout (s : Ix k → ℤ) (S b : ℤ) : Prop where
  unit : UnitS s
  base : b ∈ seed s
  pos : 0 < S
  small : ∀ z ∈ extra s ∪ (seed s ∪ allF s), 10*|z| ≤ S
theorem layout (k : ℕ) : ∃ (s : Ix k → ℤ) (S b : ℤ), Layout s S b := by
  obtain ⟨s,hs⟩ := basis_exists k
  let T := extra s ∪ (seed s ∪ allF s)
  have hn : (seed s).Nonempty := card_pos.mp (by rw [seedCard hs]; positivity)
  obtain ⟨b,hb⟩ := hn
  refine ⟨s,10*(∑ x ∈ T, |x|)+1,b,hs,hb,by positivity,?_⟩
  intro z hz
  have := single_le_sum (f:=fun x : ℤ => |x|) (fun _ _ => abs_nonneg _) (show z ∈ T from hz)
  omega

end TileC
