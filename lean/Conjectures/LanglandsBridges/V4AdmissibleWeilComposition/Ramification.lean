import Mathlib

/- The finite conjugate argument follows LFInfra.LocalGlobalWild.AbsoluteInertia.
   Here the field is the algebraic closure, the prolongation is prescribed,
   and the field of constants may be larger than the prime field. -/
namespace WP
open Filter IsLocalRing Polynomial
variable {F : Type} [Field F]

theorem integralAt (B : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (hB : ∀ v, (B v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (hfin : ∀ x : F, x ≠ 0 → {v : {v : ValuationSubring F // IsDiscreteValuationRing v} | x ∉ v.val}.Finite)
    (x : (AlgebraicClosure F)) : ∀ᶠ v in cofinite, x ∈ B v := by
  let f := minpoly F x
  have ht : ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v} in cofinite, ∀ i ∈ (f.support : Set ℕ), f.coeff i ∈ v.val :=
    (eventually_all_finite f.support.finite_toSet).mpr fun i hi =>
      hfin _ (mem_support_iff.mp hi)
  filter_upwards [ht] with v hv
  let A := B v
  let r := f.map (algebraMap F (AlgebraicClosure F))
  have hr : r.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have hc (i : ℕ) : r.coeff i ∈ A := by
    rw [show r = f.map (algebraMap F (AlgebraicClosure F)) from rfl,coeff_map]
    change f.coeff i ∈ (B v).comap (algebraMap F (AlgebraicClosure F))
    rw [hB v]
    by_cases hi : i ∈ f.support
    · exact hv i hi
    · rw [notMem_support_iff.mp hi]
      exact v.val.zero_mem
  obtain ⟨t,ht⟩ := (lifts_iff_coeff_lifts (f := algebraMap A (AlgebraicClosure F)) r).mpr
    (fun i => ⟨⟨_,hc i⟩,rfl⟩)
  change t.map (algebraMap A (AlgebraicClosure F)) = r at ht
  have hi : IsIntegral A x := by
    refine ⟨t,monic_of_injective (IsFractionRing.injective A _) (ht.symm ▸ hr),?_⟩
    rw [← eval_map,ht,show r = f.map (algebraMap F (AlgebraicClosure F)) from rfl,eval_map]
    exact minpoly.aeval F x
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  exact hy ▸ y.property

theorem openInertia (B : {v : ValuationSubring F // IsDiscreteValuationRing v} → ValuationSubring (AlgebraicClosure F))
    (hB : ∀ v, (B v).comap (algebraMap F (AlgebraicClosure F)) = v.val)
    (hfin : ∀ x : F, x ≠ 0 → {v : {v : ValuationSubring F // IsDiscreteValuationRing v} | x ∉ v.val}.Finite)
    (L : Subgroup ((AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F))) (hL : IsOpen (L : Set ((AlgebraicClosure F) ≃ₐ[F] (AlgebraicClosure F)))) :
    ∀ᶠ v in cofinite, ∀ g ∈ (B v).inertiaSubgroup F, g.val ∈ L := by
  classical
  have point (x : (AlgebraicClosure F)) : ∀ᶠ v in cofinite, ∀ g ∈ (B v).inertiaSubgroup F, g.val x = x := by
    let C := ((minpoly F x).aroots (AlgebraicClosure F)).toFinset
    have hi : ∀ᶠ v in cofinite, ∀ y ∈ (C : Set (AlgebraicClosure F)), (y - x)⁻¹ ∈ B v :=
      (eventually_all_finite C.finite_toSet).mpr (fun _ _ => integralAt B hB hfin _)
    filter_upwards [hi,integralAt B hB hfin x] with v hv hx g hg
    have hc : g.val x ∈ C := by
      apply Multiset.mem_toFinset.mpr
      rw [mem_aroots,aeval_algHom_apply,minpoly.aeval,map_zero]
      exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),rfl⟩
    let z : B v := ⟨x,hx⟩
    have he : residue (B v) (g • z) = residue (B v) z := by
      rw [ResidueField.residue_smul]
      exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) _
    by_contra h
    have hu : IsUnit (g • z - z) := by
      refine isUnit_iff_exists_inv.mpr ⟨⟨_, hv _ hc⟩,Subtype.ext ?_⟩
      exact mul_inv_cancel₀ (sub_ne_zero.mpr h)
    have hz := hu.map (residue (B v))
    rw [map_sub,he,sub_self] at hz
    exact not_isUnit_zero hz
  obtain ⟨D,hD,inc⟩ := (krullTopology_mem_nhds_one_iff F (AlgebraicClosure F) L).mp (hL.mem_nhds L.one_mem)
  let b := Module.finBasis F D
  have hb := eventually_all.mpr (fun i => point (b i).val)
  filter_upwards [hb] with v hv g hg
  apply inc
  have eq : g.val.toAlgHom.toLinearMap.comp D.val.toLinearMap = D.val.toLinearMap :=
    b.ext (fun i => hv i g hg)
  exact (IntermediateField.mem_fixingSubgroup_iff D g.val).mpr
    (fun y hy => DFunLike.congr_fun eq ⟨y,hy⟩)
end WP

theorem WP.inertiaGeom : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F]
      [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F],
    let E := AlgebraicClosure F
    let Γ := E ≃ₐ[F] E
    let consts := fun x : E => ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x
    let geom := {g : Γ | ∀ x : E, consts x → g x = x}
    ∀ (W : ValuationSubring E) (g : W.inertiaSubgroup F), g.val.val ∈ geom) := by
  classical
  intro p _ F _ _ _ E Γ consts geom W g
  have hp : p.Prime := Fact.out
  haveI : CharP (RatFunc (ZMod p)) p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) _) p hp.ne_zero
  haveI : CharP F p :=
    CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) _) p hp.ne_zero
  haveI : CharP E p := CharP.of_ringHom_of_ne_zero (algebraMap F _) p hp.ne_zero
  intro x hx
  obtain ⟨d, hd, hx⟩ := hx
  have hpow : 1 < p ^ d := one_lt_pow₀ hp.one_lt hd.ne'
  have valOne (y : E) (hy : y ^ (p ^ d) = y) (hne : y ≠ 0) :
      W.valuation y = 1 := by
    have h1 : y ^ (p ^ d - 1) = 1 := by
      apply mul_right_cancel₀ hne
      rw [← pow_succ, Nat.sub_add_cancel hpow.le, hy, one_mul]
    have e := congrArg W.valuation h1
    rw [map_pow, map_one] at e
    exact (pow_eq_one_iff.mp e).resolve_right (by omega)
  have hxW : x ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff]
    by_cases hz : x = 0
    · rw [hz, map_zero]
      exact zero_le_one
    exact (valOne x hx hz).le
  let a : W := ⟨x, hxW⟩
  have hg : MulSemiringAction.toRingAut (W.decompositionSubgroup F)
      (IsLocalRing.ResidueField W) g.val = 1 := g.property
  have hred : IsLocalRing.residue W (g.val • a) = IsLocalRing.residue W a :=
    DFunLike.congr_fun hg (IsLocalRing.residue W a)
  have hv : W.valuation (g.val.val x - x) < 1 := by
    apply (W.valuation_lt_one_iff (g.val • a - a)).mp
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hred, sub_self]
  by_contra hne
  have hy : (g.val.val x - x) ^ (p ^ d) = g.val.val x - x := by
    rw [sub_pow_char_pow, ← map_pow, hx]
  exact (valOne _ hy (sub_ne_zero.mpr hne)).not_lt hv
