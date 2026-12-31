
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondBorel
import Conjectures.Langlands.RamificationWeilDeligneJacquetAubert.TateAndAdjoint.SecondInduction

/-! # GL₂ principal series and second adjunction

The same diagonal torus acts on both Jacquet modules, with reciprocal twists.
The open subgroup topology on the torus is tested on the diagonal congruence
levels. Its cofinality suffices to prove the uniform opposite shrinkage used in
admissibility of normalized restriction.
-/

noncomputable section
namespace LanglandsAutomorphic.TateAndAdjoint.RankTwo
open Matrix Casselman Jacquet Representation
open scoped ComplexConjugate

variable {K R V : Type*} [Field K] [CommRing R] [AddCommGroup V] [Module ℂ V]

theorem diagonal_torus {g : GL₂ K} (h : Diagonal g) : ∃ m : T K, torus m = g := by
  have nz := GeneralLinearGroup.det_ne_zero g
  rw [Matrix.det_fin_two, h.1, zero_mul, sub_zero] at nz
  refine ⟨(Units.mk0 _ (left_ne_zero_of_mul nz), Units.mk0 _ (right_ne_zero_of_mul nz)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torus,diag,h.1,h.2]

namespace Chart

variable (C : Chart R K) [IsLocalRing R] [TopologicalSpace (GL₂ K)] [TopologicalSpace (T K)]
    (L : Levels (GL₂ K)) (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1))

/-- Cofinality of the congruence basis in the subspace topology on the torus. -/
def diagonalBasis (L : Levels (GL₂ K)) : Prop :=
  ∀ H : OpenSubgroup (T K), ∃ i, ∀ m, torus m ∈ L.K i → m ∈ H

omit [TopologicalSpace (T K)] in
include hL in
theorem opposite (d : T K →* ℂˣ) :
    Opposite (plus.parabolic d) (minus.parabolic d⁻¹) L (C.positiveElement d)
      (C.negativeElement d⁻¹) :=
  ⟨C.positive d L hL, C.negative d⁻¹ L hL, rfl, fun _ => rfl,
    fun m => mul_inv_cancel (d m)⟩

include hL in
theorem shrinking [IsTopologicalGroup (T K)]
    (hT : diagonalBasis L) (d : T K →* ℂˣ) (hd : LeviTopology (plus.parabolic d)) :
    Shrinking (plus.parabolic d) L (C.positiveElement d) := by
  intro H _
  obtain ⟨U,hU⟩ := hd.unramified
  obtain ⟨i,hi⟩ := hT (H ⊓ U)
  refine ⟨i, fun J => ?_⟩
  obtain ⟨j,hj⟩ := L.basis J
  refine ⟨j+1, fun g hg => ?_⟩
  change g ∈ (L.K i).toSubgroup at hg
  rw [hL] at hg
  obtain ⟨g,hg,rfl⟩ := hg
  obtain ⟨x,y,_,_,b,hb,e,rfl⟩ := iwahoriOpposite C.nonunit (Nat.succ_pos i) hg
  have eb : Diagonal (GeneralLinearGroup.map C.f b) := by
    constructor <;> simp [GeneralLinearGroup.map_apply, e.1, e.2]
  obtain ⟨m,hm⟩ := diagonal_torus eb
  have em : torus m ∈ L.K i := by
    change _ ∈ (L.K i).toSubgroup
    rw [hm,hL]
    exact ⟨b,hb,rfl⟩
  refine ⟨plus.root d (C.f x), m, (hi m em).1, hU m (hi m em).2,
    down (C.f (C.π^(j+1)*y)), hj ?_, ?_⟩
  · change _ ∈ (L.K j).toSubgroup
    rw [hL]
    exact C.down_group (dvd_mul_right ..)
  · change _ * a C.z ^ (j+1) =
      up (C.f x) * a C.z ^ (j+1) * torus m * down (C.f (C.π^(j+1)*y))
    rw [map_mul, map_mul, map_up, map_down, mul_assoc, down_pow, ← mul_assoc,
      mul_assoc (up _), (diag_comm C.f C.z e).pow_right (j+1) |>.eq,
      ← mul_assoc (up _), hm, map_mul, map_pow]
    rfl

variable [IsTopologicalGroup (GL₂ K)] [IsTopologicalGroup (T K)]

def integralTorus (C : Chart R K) : Subgroup (T K) :=
  Subgroup.comap torus (C.group 0)

def Unramified (χ : T K →* ℂˣ) : Prop := ∀ m ∈ C.integralTorus, χ m = 1

omit [IsLocalRing R] [TopologicalSpace (GL₂ K)] [IsTopologicalGroup (GL₂ K)]
  [IsTopologicalGroup (T K)] in
theorem unramified_smooth (χ : T K →* ℂˣ) (hχ : C.Unramified χ)
    (ho : IsOpen (C.integralTorus : Set (T K))) :
    ∃ H : OpenSubgroup (T K), ∀ m ∈ H, χ m = 1 := ⟨⟨_,ho⟩,hχ⟩

/-- Unitary unramified principal series in the first slot and arbitrary
principal series in the second. The scalar density integral and compactness
of the flag variety are geometric inputs. -/
def principalSecond (hL : ∀ i, (L.K i).toSubgroup = C.group (i+1)) (hT : diagonalBasis L)
    (ho : IsOpen (C.integralTorus : Set (T K))) (hc : IsCompact (C.integralTorus : Set (T K)))
    (d : T K →* ℂˣ) (hd : LeviTopology (plus.parabolic d))
    (hd' : LeviTopology (minus.parabolic d⁻¹))
    (χ η : T K →* ℂˣ) (hχ : C.Unramified χ)
    (unitary : ∀ m, conj (χ m : ℂ) = ((χ m)⁻¹ : ℂˣ).val)
    (μ : (plus.parabolic d).FlagIntegral) (fin : (plus.parabolic d).FiniteFlags) :
    ((plus.parabolic d).i (line χ)).IntertwiningMap ((plus.parabolic d).i (line η)) ≃ₗ[ℂ]
    (line χ).IntertwiningMap ((minus.parabolic d⁻¹).r ((plus.parabolic d).i (line η))) :=
  (C.opposite L hL d).second ⟨⟨_,ho⟩,hc⟩ ((plus.parabolic d).smooth_i (line η))
    ((plus.parabolic d).principal_admissible η fin) hd hd' (C.shrinking L hL hT d hd)
    (linePair χ (C.unramified_smooth χ hχ ho)) (Parabolic.integralPair μ unitary fin)

end Chart
end LanglandsAutomorphic.TateAndAdjoint.RankTwo
