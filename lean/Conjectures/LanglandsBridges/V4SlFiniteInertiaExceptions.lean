import Mathlib
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Diagonal

namespace Exc4
open Filter

abbrev Places (F : Type) [Field F] := {v : ValuationSubring F // IsDiscreteValuationRing v}

set_option maxHeartbeats 1000000 in
theorem except {F : Type} [Field F]
    (good : ∀ z : AlgebraicClosure F, ∀ᶠ v : Places F in cofinite,
      ∀ W : ValuationSubring (AlgebraicClosure F), W.comap (algebraMap F (AlgebraicClosure F)) = v.val →
        z ∈ W)
    (inert : ∀ (W : ValuationSubring (AlgebraicClosure F))
      (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      g ∈ (W.inertiaSubgroup F).map (W.decompositionSubgroup F).subtype ↔
        ∀ x ∈ W, W.valuation (g x - x) < 1)
    (H : Subgroup (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)) (ho : IsOpen (H : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))) :
    Set.Finite {v : Places F | ∃ W : ValuationSubring (AlgebraicClosure F),
      W.comap (algebraMap F (AlgebraicClosure F)) = v.val ∧
      ¬ (W.inertiaSubgroup F).map (W.decompositionSubgroup F).subtype ≤ H} := by
  classical
  let E := AlgebraicClosure F
  obtain ⟨L,hL,hsub⟩ := (krullTopology_mem_nhds_one_iff F E (H : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F))).mp
      (ho.mem_nhds H.one_mem)
  let b := Module.finBasis F L
  have h₁ : ∀ᶠ v : Places F in cofinite, ∀ i, ∀ W : ValuationSubring E,
      W.comap (algebraMap F E) = v.val → (b i).val ∈ W :=
    eventually_all.mpr fun i => good (b i).val
  have h₂ : ∀ᶠ v : Places F in cofinite, ∀ i, ∀ a : L →ₐ[F] E, ∀ W : ValuationSubring E,
      W.comap (algebraMap F E) = v.val → (a (b i) - (b i).val)⁻¹ ∈ W :=
    eventually_all.mpr fun i => eventually_all.mpr fun a => good _
  have h : ∀ᶠ v : Places F in cofinite, ∀ W : ValuationSubring E,
      W.comap (algebraMap F E) = v.val → (W.inertiaSubgroup F).map (W.decompositionSubgroup F).subtype ≤ H := by
    filter_upwards [h₁,h₂] with v hv hu
    intro W hw g hg
    apply hsub
    have hl : g.toLinearMap.comp L.val.toLinearMap = L.val.toLinearMap := by
      apply b.ext
      intro i
      change g (b i).val = (b i).val
      by_contra hne
      have hlt := (inert W g).mp hg _ (hv i W hw)
      have hmem : (g (b i).val - (b i).val)⁻¹ ∈ W := hu i (g.toAlgHom.comp L.val) W hw
      have ht := mul_lt_one_of_nonneg_of_lt_one_left (by exact zero_le) hlt
        ((W.valuation_le_one_iff _).mpr hmem)
      rw [← map_mul, mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one] at ht
      exact lt_irrefl _ ht
    apply (IntermediateField.mem_fixingSubgroup_iff L g).mpr
    intro x hx
    exact LinearMap.congr_fun hl (⟨x,hx⟩ : L)
  apply (eventually_cofinite.mp h).subset
  rintro v ⟨W, hw, hn⟩ hv
  exact hn (hv W hw)

end Exc4

namespace Exc4

open scoped Pointwise
open IsLocalRing

theorem inertia {F : Type} [Field F] (W : ValuationSubring (AlgebraicClosure F))
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    g ∈ (W.inertiaSubgroup F).map (W.decompositionSubgroup F).subtype ↔
      ∀ x ∈ W, W.valuation (g x - x) < 1 := by
  have hres (s : W.decompositionSubgroup F) (x : W) :
      s • residue W x = residue W x ↔ W.valuation (s.val x - x.val) < 1 := by
    change residue W (s • x) = residue W x ↔
      W.valuation ((s • x - x : W) : AlgebraicClosure F) < 1
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, W.valuation_lt_one_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩ x hx
    change MulSemiringAction.toRingAut (W.decompositionSubgroup F) (ResidueField W) s = 1 at hs
    apply (hres s ⟨x, hx⟩).mp
    exact DFunLike.congr_fun hs (residue W ⟨x, hx⟩)
  · intro h
    have hmem (x : AlgebraicClosure F) : g x ∈ W ↔ x ∈ W := by
      constructor
      · intro hg
        by_contra hx
        have hx0 : x ≠ 0 := fun h0 => hx (h0.symm ▸ W.zero_mem)
        have hi : x⁻¹ ∈ W.nonunits := W.inv_mem_nonunits_iff.mpr (Or.inr hx)
        have ht := W.nonunits.add_mem
          (W.mem_nonunits_iff.mpr (h x⁻¹ (W.mem_of_valuation_le_one _ (W.mem_nonunits_iff.mp hi).le))) hi
        rw [sub_add_cancel, map_inv₀] at ht
        exact (W.inv_mem_nonunits_iff.mp ht).elim ((map_ne_zero_iff g g.injective).mpr hx0) (fun hn => hn hg)
      · intro hx
        have ht := W.add_mem _ _ (W.mem_of_valuation_le_one _ (h x hx).le) hx
        rwa [sub_add_cancel] at ht
    have hg : g ∈ W.decompositionSubgroup F := by
      change g • W = W
      apply SetLike.ext
      intro x
      rw [ValuationSubring.mem_smul_pointwise_iff_exists]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (hmem y).mpr hy
      · intro hx
        obtain ⟨y, rfl⟩ := g.surjective x
        exact ⟨y, (hmem y).mp hx, rfl⟩
    let s : W.decompositionSubgroup F := ⟨g, hg⟩
    refine ⟨s, ?_, rfl⟩
    change MulSemiringAction.toRingAut (W.decompositionSubgroup F) (ResidueField W) s = 1
    apply RingEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := residue_surjective y
    exact (hres s x).mpr (h x x.property)

end Exc4

namespace Exc4

open Polynomial Filter

theorem almost {F : Type} [Field F]
    (hfin : ∀ x : F, ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v}
      in Filter.cofinite, x ∈ v.val)
    (z : AlgebraicClosure F) :
    ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v} in Filter.cofinite,
      ∀ W : ValuationSubring (AlgebraicClosure F),
        W.comap (algebraMap F (AlgebraicClosure F)) = v.val → z ∈ W := by
  classical
  have hi : IsIntegral F z := (Algebra.IsAlgebraic.isAlgebraic z).isIntegral
  obtain ⟨f, hf, hz⟩ := hi
  have hall : ∀ᶠ v : {v : ValuationSubring F // IsDiscreteValuationRing v}
      in Filter.cofinite, ∀ n ∈ f.support, f.coeff n ∈ v.val :=
    (Filter.eventually_all_finset f.support).mpr fun n _ => hfin (f.coeff n)
  refine hall.mono ?_
  intro v hv W hw
  have hl : f.map (algebraMap F (AlgebraicClosure F)) ∈
      Polynomial.lifts (algebraMap W (AlgebraicClosure F)) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    rw [Polynomial.coeff_map]
    have hm : algebraMap F (AlgebraicClosure F) (f.coeff n) ∈ W := by
      rw [← ValuationSubring.mem_comap, hw]
      by_cases hn : n ∈ f.support
      · exact hv n hn
      · rw [Polynomial.notMem_support_iff.mp hn]
        exact v.val.zero_mem
    exact ⟨⟨_, hm⟩, rfl⟩
  obtain ⟨q, he, _, hq⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hf.map _)
  apply W.mem_of_valuation_le_one
  apply (ValuationRing.integers W (AlgebraicClosure F)).isIntegral_iff_v_le_one.mp
  refine ⟨q, hq, ?_⟩
  rw [← Polynomial.eval_map, he, Polynomial.eval_map]
  exact hz

end Exc4

set_option maxHeartbeats 1200000 in
theorem Conjectures.LanglandsBridges.V4SlFiniteInertiaExceptions : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Finite k] [Field F]
      [Algebra (RatFunc k) F] [FunctionField k F],
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := AlgebraicClosure F
    let G := E ≃ₐ[F] E
    let above := fun (v : P) (W : ValuationSubring E) =>
      W.comap (algebraMap F E) = v.val
    let I := fun W : ValuationSubring E =>
      (W.inertiaSubgroup F).map (W.decompositionSubgroup F).subtype
    (∃ W : P → ValuationSubring E, ∀ v, above v (W v)) ∧
    (∀ (W : ValuationSubring E) (g : G),
      g ∈ I W ↔ ∀ x ∈ W, W.valuation (g x - x) < 1) ∧
    (∀ H : Subgroup G, IsOpen (H : Set G) →
      Set.Finite {v : P | ∃ W : ValuationSubring E, above v W ∧ ¬ I W ≤ H}) ∧
    ∀ W : P → ValuationSubring E, (∀ v, above v (W v)) →
      ∀ H : Subgroup G, IsOpen (H : Set G) →
        Set.Finite {v : P | ¬ I (W v) ≤ H}) := by
  classical
  intro k F _ _ _ _ _ P E G above I
  have hfin (x : F) : ∀ᶠ v : Exc4.Places F in Filter.cofinite, x ∈ v.val := by
    have hh := ResearchSupport.Defs.Ramanujan.integralAlmostEverywhere k x
    apply Filter.Eventually.mono hh
    intro w hw
    change Valued.v (ResearchSupport.Defs.Ramanujan.embedLocal w x) ≤ 1 at hw
    rw [ResearchSupport.Defs.Ramanujan.localValue, w.val.valuation_le_one_iff] at hw
    exact hw
  have hex (v : P) : ∃ W, above v W :=
    ResearchSupport.Defs.Ramanujan.C3.FrobWork.above_exists v
  choose W hW using hex
  have h := Exc4.except (Exc4.almost hfin) Exc4.inertia
  refine ⟨⟨W,hW⟩,Exc4.inertia,h,?_⟩
  intro V hV H hH
  apply (h H hH).subset
  exact fun v hv => ⟨V v,hV v,hv⟩
