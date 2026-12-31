
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.Hecke.CosetEquiv

/-! Sums on left cosets. Right invariance is needed only to change representatives. -/


noncomputable section
namespace LFInfra.Hecke

open scoped Pointwise Classical

variable {G : Type*} [Group G] {Δ : Submonoid G} {H J K L : Subgroup G}
variable {R : Type*} [CommSemiring R]
variable {V W : Type*}

def RightInv (J : Subgroup G) (u : G → V) : Prop :=
  ∀ x : G, ∀ j ∈ J, u (x * j) = u x

theorem RightInv.out {u : G → V} (hu : RightInv J u) (x : G) :
    u (QuotientGroup.mk x : G ⧸ J).out = u x := by
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul J x
  rw [e, hu x j.val j.property]

theorem RightInv.congr {u : G → V} (hu : RightInv J u) {x y : G}
    (h : (QuotientGroup.mk x : G ⧸ J) = QuotientGroup.mk y) : u x = u y := by
  exact (hu.out x).symm.trans ((congrArg (fun q : G ⧸ J => u q.out) h).trans (hu.out y))

variable [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Sum weighted by the coefficients, using volume one per J-coset. -/
def weigh (f : G ⧸ J →₀ R) (u : G → V) : V :=
  f.sum fun q c => c • u q.out

theorem weigh_eq (f : G ⧸ J →₀ R) (u : G → V) :
    weigh f u = Finsupp.linearCombination R (fun q : G ⧸ J => u q.out) f := rfl

theorem weigh_reps (f : G ⧸ J →₀ R) {u : G → V} (hu : RightInv J u)
    (s : G ⧸ J → G) (hs : ∀ q, QuotientGroup.mk (s q) = q) :
    weigh f u = ∑ q ∈ f.support, f q • u (s q) := by
  refine Finset.sum_congr rfl fun q _ => congrArg (f q • ·) ?_
  exact hu.congr ((QuotientGroup.out_eq' q).trans (hs q).symm)

theorem map_weigh (m : V →ₗ[R] W) (f : G ⧸ J →₀ R) (u : G → V) :
    m (weigh f u) = weigh f (fun x => m (u x)) := by
  simp only [weigh, Finsupp.sum, map_sum, map_smul]

theorem weigh_add (f : G ⧸ J →₀ R) (u v : G → V) :
    weigh f (fun x => u x + v x) = weigh f u + weigh f v := by
  simp only [weigh, Finsupp.sum, smul_add, Finset.sum_add_distrib]

theorem weigh_smul (f : G ⧸ J →₀ R) (r : R) (u : G → V) :
    weigh f (fun x => r • u x) = r • weigh f u := by
  simp only [weigh, Finsupp.sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Reindex the sum by left translation. -/
theorem weigh_translate (f : G ⧸ J →₀ R) (a : G) {u : G → V} (hu : RightInv J u) :
    weigh (f.equivMapDomain (MulAction.toPerm a)) u = weigh f (fun x => u (a * x)) := by
  unfold weigh
  rw [Finsupp.sum_equivMapDomain]
  refine Finset.sum_congr rfl fun q _ => congrArg (f q • ·) ?_
  apply hu.congr
  rw [QuotientGroup.out_eq']
  exact congrArg (a • ·) (QuotientGroup.out_eq' q).symm

theorem translate_invariant (f : Kernel R H J) {a : G} (ha : a ∈ H) :
    f.val.equivMapDomain (MulAction.toPerm a) = f.val := by
  apply Finsupp.ext
  intro q
  exact invariant f (H.inv_mem ha) q

theorem weigh_left (f : Kernel R H J) {a : G} (ha : a ∈ H)
    {u : G → V} (hu : RightInv J u) : weigh f.val (fun x => u (a * x)) = weigh f.val u := by
  rw [← weigh_translate _ _ hu, translate_invariant f ha]

section Basis
variable [IsHeckeTriple Δ H J]

theorem mem_delta_of_piece (x : Δ) {y : G} (hy : QuotientGroup.mk y ∈ pieces H J x.val) :
    y ∈ Δ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_pieces.mp hy
  exact Δ.mul_mem (Δ.mul_mem (IsHeckeTriple.mem_of_mem_left J ha) x.property)
    (IsHeckeTriple.mem_of_mem_right H hb)

theorem basis_apply (R : Type*) [CommSemiring R] (H J : Subgroup G)
    [IsHeckeTriple Δ H J] (x : Δ) (q : G ⧸ J) :
    (expand (basisElt R H J x)).val q = if q ∈ pieces H J x.val then 1 else 0 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  by_cases hy : y ∈ Δ
  · rw [expand_apply _ (⟨y, hy⟩ : Δ), basisElt, HeckeCosetModule.of_apply,
      Finsupp.single_apply, mk_eq_iff]
  · rw [expand_supported _ y hy, ite_eq_right (fun h => hy (mem_delta_of_piece x h))]

theorem weigh_basis (x : Δ) (u : G → V) :
    weigh (expand (basisElt R H J x)).val u =
      ∑ q ∈ (pieces_finite H J x).toFinset, u q.out := by
  unfold weigh
  rw [Finsupp.sum_of_support_subset _ (s := (pieces_finite H J x).toFinset) ?_ (fun q (c : R) => c • u q.out)
    (fun _ _ => zero_smul _ _)]
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [basis_apply, ite_eq_left ((pieces_finite H J x).mem_toFinset.mp hq), one_smul]
  · intro q hq
    rw [Finsupp.mem_support_iff, basis_apply] at hq
    exact (pieces_finite H J x).mem_toFinset.mpr (by
      by_contra h
      exact hq (ite_eq_right h))
end Basis

end LFInfra.Hecke
