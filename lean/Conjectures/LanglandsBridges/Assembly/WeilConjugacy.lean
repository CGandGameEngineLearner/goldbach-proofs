import Conjectures.LanglandsBridges.Assembly.DenseDegree
open IntermediateField Filter
noncomputable section
namespace DanusWeil.Places
variable (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
variable {Γ Δ : Type} [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Δ]
variable (v : Valuation (AlgebraicClosure F) Γ) (w : Valuation (AlgebraicClosure F) Δ)
local notation "AutF" => Gal(AlgebraicClosure F/F)
def decomp : Subgroup AutF where
  carrier := {g | ∀ x, v (g x) = v x}
  one_mem' := fun _ => rfl
  mul_mem' := fun {a b} ha hb x => (ha _).trans (hb x)
  inv_mem' := fun {a} ha x => by
    change v (a.symm x) = v x
    simpa using (ha (a.symm x)).symm

theorem decomp_closed : IsClosed (decomp F v : Set AutF) := by
  apply isClosed_iff_frequently.mpr
  intro g h x
  let K := adjoin F ({x} : Set (AlgebraicClosure F))
  have : FiniteDimensional F K := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have h1 : ∀ᶠ y : AutF in nhds g, g⁻¹*y ∈ K.fixingSubgroup :=
    (K.fixingSubgroup_isOpen.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by change g⁻¹*g ∈ K.fixingSubgroup;rw [inv_mul_cancel];exact K.fixingSubgroup.one_mem)
  obtain ⟨y,hy,hgy⟩ := (h.and_eventually h1).exists
  have he : g.symm (y x) = x := hgy ⟨x,mem_adjoin_simple_self F x⟩
  have hxy : y x = g x := g.symm_apply_eq.mp he
  rw [← hxy]
  exact hy x

theorem weil_conjugate {d : ℕ} (hd : 0 < d) (z : ArithmeticLift k F v d)
    (he : (v.comap (algebraMap F _)).IsEquiv (w.comap (algebraMap F _))) :
    ∃ a : W k F, v.IsEquiv (w.comap (act k F a).toRingEquiv.toRingHom) := by
  obtain ⟨g,hg⟩ := extends_conjugate F v w he
  let R : AutF →* (G k) := (res k F).toMonoidHom
  have : CompactSpace AutF := absCompact F
  have : T2Space (G k) := inferInstanceAs (T2Space (AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k))
  let D := (decomp F v).map R
  have hc : IsClosed (D : Set (G k)) := by
    rw [show D = _ from rfl,Subgroup.coe_map]
    exact ((decomp_closed F v).isCompact.image (show Continuous R from (res k F).continuous)).isClosed
  have hm : phi k ^ d ∈ D := by
    have h : R z.σ ∈ D := ⟨z.σ,z.preserves,rfl⟩
    have e : R z.σ = (phi k)⁻¹ ^ d := z.restriction
    rw [e,inv_pow] at h
    exact D.inv_mem_iff.mp h
  obtain ⟨n,t,ht,et⟩ := coset_degree k D hc d hd hm (R g)
  have hdeg : R (g*t⁻¹) = phi k ^ n := by
    rw [map_mul,map_inv,et,mul_inv_rev,zpow_neg,inv_inv,mul_inv_cancel_left]
  let a : W k F := ⟨(g*t⁻¹,Multiplicative.ofAdd n),hdeg⟩
  refine ⟨a,Valuation.isEquiv_iff_val_le_one.mpr ?_⟩
  intro x
  change v x ≤ 1 ↔ w (g (t.symm x)) ≤ 1
  have hfix : v (t.symm x) = v x := (decomp F v).inv_mem ht x
  exact (iff_of_eq (congrArg (· ≤ 1) hfix.symm)).trans (Valuation.isEquiv_iff_val_le_one.mp hg)
#print axioms weil_conjugate
end DanusWeil.Places
