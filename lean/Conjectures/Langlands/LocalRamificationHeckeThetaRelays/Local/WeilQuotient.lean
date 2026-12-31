import Conjectures.Langlands.LocalRamificationHeckeThetaRelays.Local.Factors
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.GroupWithZero

namespace LanglandsBCKit.LocalInterfaces

/-! Descend an abelian quotient of the Weil group through geometric
reciprocity. Openness gives a finite congruence depth without using
a ramification filtration or a conductor for that quotient. -/

noncomputable section
namespace LanglandsBCLocal

open ValuativeRel Topology
open scoped WithZeroTopology

namespace Local

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem containsLayer {s : Set Kˣ} (hs : s ∈ 𝓝 (1 : Kˣ)) :
    ∃ n, (unitLayer K n : Set Kˣ) ⊆ s := by
  rw [Units.isEmbedding_val₀.nhds_eq_comap,Filter.mem_comap] at hs
  obtain ⟨t,ht,h⟩ := hs
  obtain ⟨r,hr⟩ := IsValuativeTopology.mem_nhds_iff'.mp ht
  obtain ⟨n,hn⟩ := exists_pow_lt₀ (uniformizer_lt_one (R := K)) r
  refine ⟨n,fun u hu => h (hr ?_)⟩
  exact hu.2.trans_lt hn

end Local

namespace GL2.Reciprocity

open Local
universe u
variable {K W : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (R : Reciprocity K W)

theorem unitIff (w : W) : R.invArt w ∈ unitLayer K 0 ↔ w ∈ R.degree.ker := by
  rw [memUnitZero,R.laws.normalized,zpow_eq_one_iff_right₀ zero_le uniformizer_lt_one.ne,
    MonoidHom.mem_ker]
  exact Multiplicative.toAdd.injective.eq_iff

theorem inertiaUnits : R.degree.ker.map R.invArt = unitLayer K 0 := by
  ext u
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (R.unitIff w).mpr hw
  · obtain ⟨w,rfl⟩ := R.laws.onto u
    exact fun h => ⟨w,(R.unitIff w).mp h,rfl⟩

variable {H : Type*} [Group H] (s : W →* H) (ab : ∀ x y : H, Commute x y)
  (hs : IsOpen (s.ker : Set W))

include ab hs

theorem factors : R.invArt.ker ≤ s.ker := by
  rw [R.laws.kernel]
  refine Subgroup.topologicalClosure_minimal _ ?_ (s.ker.isClosed_of_isOpen hs)
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_commute]
  exact ab _ _

def finiteMap : Kˣ →* H :=
  R.invArt.liftOfSurjective R.laws.onto ⟨s,R.factors s ab hs⟩

theorem finiteMapApply (w : W) : R.finiteMap s ab hs (R.invArt w) = s w :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ w

theorem finiteMapUnique (g : Kˣ →* H) (h : g.comp R.invArt = s) :
    g = R.finiteMap s ab hs := by
  ext u
  obtain ⟨w,rfl⟩ := R.laws.onto u
  exact (DFunLike.congr_fun h w).trans (R.finiteMapApply s ab hs w).symm

theorem finiteMapOnto (sur : Function.Surjective s) :
    Function.Surjective (R.finiteMap s ab hs) := by
  intro y
  obtain ⟨w,rfl⟩ := sur y
  exact ⟨_, R.finiteMapApply s ab hs w⟩

theorem finiteKernel : IsOpen ((R.finiteMap s ab hs).ker : Set Kˣ) := by
  have eq : (R.finiteMap s ab hs).ker = s.ker.map R.invArt := by
    ext u
    constructor
    · obtain ⟨w,rfl⟩ := R.laws.onto u
      rw [MonoidHom.mem_ker,R.finiteMapApply]
      exact fun h => ⟨w,MonoidHom.mem_ker.mpr h,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      rw [MonoidHom.mem_ker,R.finiteMapApply]
      exact hw
  rw [eq]
  exact R.laws.openMap _ hs

theorem finiteDepth : ∃ n, unitLayer K n ≤ (R.finiteMap s ab hs).ker :=
  containsLayer ((R.finiteKernel s ab hs).mem_nhds (Subgroup.one_mem _))

end GL2.Reciprocity
end LanglandsBCLocal
end

end LanglandsBCKit.LocalInterfaces
