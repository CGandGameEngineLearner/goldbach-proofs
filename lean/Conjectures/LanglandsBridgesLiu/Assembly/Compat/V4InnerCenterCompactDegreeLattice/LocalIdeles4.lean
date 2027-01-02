-- Adapted from community proof Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.LocalIdeles4.
-- Source revision 53c4652e341906435b0aae45885bd5a229d2afa3, original SHA256 2e40b9127339c1cc83fcac6c6aabcb0b02dced9f142aebf2906a0d5c32ec7fe9.
-- Adjusted import paths for the LiuV4 assembly. Uses the compatible version from the joint replay.
import Mathlib
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Picard
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.Center
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart3
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.CenterPart4
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.EqsGroup
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalOrbit
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.GlobalDeg
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles2
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4InnerCenterCompactDegreeLattice.LocalIdeles3
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree

noncomputable section
namespace ICCDL
open MvPolynomial LB4Liuxiv LB4Liuxiv.FunctionFieldIdeleDivisor LB4Liuxiv.FunctionFieldPrincipalDegree
open scoped Matrix

section CenterDivisors

/-- Every element of `qSat D` has a positive integer multiple in `Q := closure {d.1 | d ∈ D}`. -/
lemma qSat_torsion_multiple {r : ℕ} (D : Finset (TcV.X r × TcV.X r))
    {x : TcV.X r} (hx : x ∈ qSat D) :
    ∃ k : ℕ, 0 < k ∧ k • x ∈ AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r))) := by
  classical
  let Q : AddSubgroup (TcV.X r) :=
    AddSubgroup.closure ((fun d => d.1) '' (D : Set (TcV.X r × TcV.X r)))
  let toQ : TcV.X r →+ (Fin r → ℚ) :=
    { toFun := fun a l => (a l : ℚ)
      map_zero' := by funext l; simp
      map_add' := fun a b => by funext l; simp }
  let WQ : Submodule ℚ (Fin r → ℚ) := Submodule.span ℚ (toQ '' (Q : Set (TcV.X r)))
  by_cases hmem : toQ x ∈ WQ
  · -- Express toQ x as a finite ℚ-linear combination of generators of Q and clear denominators!
    have hfin : ∃ (s : Finset (TcV.X r)) (c : TcV.X r → ℚ),
        (∀ y ∈ s, y ∈ Q) ∧ toQ x = ∑ y ∈ s, c y • toQ y := by
      refine Submodule.span_induction ?_ ⟨∅, fun _ => 0, by simp, by simp⟩
        (fun a b _ _ ⟨sa, ca, hsa, ha⟩ ⟨sb, cb, hsb, hb⟩ =>
          ⟨sa ∪ sb, fun y => (if y ∈ sa then ca y else 0) + (if y ∈ sb then cb y else 0),
            fun y hy => (Finset.mem_union.mp hy).elim (hsa y) (hsb y), by
              rw [ha, hb]; simp_rw [add_smul, Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.sum_subset Finset.subset_union_left]
                · exact Finset.sum_congr rfl fun y hy => by simp [hy]
                · intro y _ hy; simp [hy]
              · rw [← Finset.sum_subset Finset.subset_union_right]
                · exact Finset.sum_congr rfl fun y hy => by simp [hy]
                · intro y _ hy; simp [hy]⟩)
        (fun q a _ ⟨sa, ca, hsa, ha⟩ =>
          ⟨sa, fun y => q * ca y, hsa, by
            rw [ha, Finset.smul_sum]; exact Finset.sum_congr rfl fun y _ => by rw [mul_smul]⟩) hmem
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨{y}, fun _ => 1, fun z hz => (Finset.mem_singleton.mp hz) ▸ hy, by simp⟩
    obtain ⟨s, c, hs, hx_eq⟩ := hfin
    let k : ℕ := ∏ y ∈ s, (c y).den
    have hk_pos : 0 < k := Finset.prod_pos fun y _ => (c y).pos
    refine ⟨k, hk_pos, ?_⟩
    let cz : TcV.X r → ℤ := fun y => (c y * k).num
    have hcz : ∀ y ∈ s, (cz y : ℚ) = c y * k := fun y hy => by
      obtain ⟨q0, hq0⟩ := Finset.dvd_prod_of_mem (fun z => (c z).den) hy
      have hm : c y * k = ((c y).num * q0 : ℤ) := by
        rw [show k = (c y).den * q0 from hq0, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
        push_cast; rfl
      rw [show cz y = (c y).num * q0 by dsimp [cz]; rw [hm, Rat.num_intCast], hm]
    have heq : k • x = ∑ y ∈ s, cz y • y := by
      funext l
      have hl := congrFun hx_eq l
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toQ, AddMonoidHom.coe_mk,
        ZeroHom.coe_mk] at hl ⊢
      have hQ : ((k : ℤ) * x l : ℚ) = ∑ y ∈ s, (cz y : ℚ) * (y l : ℚ) := by
        calc (k : ℚ) * (x l : ℚ) = (k : ℚ) * ∑ y ∈ s, c y * (y l : ℚ) := by rw [hl]
          _ = ∑ y ∈ s, (c y * (k : ℚ)) * (y l : ℚ) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ y ∈ s, (cz y : ℚ) * (y l : ℚ) := Finset.sum_congr rfl fun y hy => by rw [hcz y hy]
      have hZ : ((k : ℤ) * x l : ℚ) = ((∑ y ∈ s, cz y * y l : ℤ) : ℚ) := by
        push_cast; exact hQ
      have hZ' : (k : ℤ) * x l = ∑ y ∈ s, cz y * y l := by exact_mod_cast hZ
      simpa [nsmul_eq_mul] using hZ'
    rw [heq]; exact Q.sum_mem fun y hy => Q.zsmul_mem (hs y hy) (cz y)
  · exfalso
    -- Construct a ℚ-linear functional φ : (Fin r → ℚ) →ₗ[ℚ] ℚ vanishing on WQ with φ(toQ x) = 1!
    let mkQ : (Fin r → ℚ) →ₗ[ℚ] (Fin r → ℚ) ⧸ WQ := Submodule.mkQ WQ
    have hx_ne : mkQ (toQ x) ≠ 0 := fun h0 => hmem ((Submodule.Quotient.mk_eq_zero WQ).mp h0)
    let bQ := Module.Basis.ofVectorSpace ℚ ((Fin r → ℚ) ⧸ WQ)
    obtain ⟨idx, hidx⟩ : ∃ i, bQ.repr (mkQ (toQ x)) i ≠ 0 := by
      by_contra! hall; exact hx_ne (bQ.repr.injective (by ext i; simp [hall]))
    let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := (bQ.coord idx).comp mkQ
    have hφ_x : φ (toQ x) ≠ 0 := hidx
    have hφ_Q : ∀ y ∈ Q, φ (toQ y) = 0 := fun y hy => by
      change bQ.coord idx (mkQ (toQ y)) = 0
      rw [show mkQ (toQ y) = Submodule.Quotient.mk (toQ y) from rfl,
        (Submodule.Quotient.mk_eq_zero WQ).mpr (Submodule.subset_span ⟨y, hy, rfl⟩), map_zero]
    let den : ℕ := ∏ l : Fin r, (φ (Pi.single l 1)).den
    have hden_pos : 0 < den := Finset.prod_pos fun l _ => (φ (Pi.single l 1)).pos
    let cz : Fin r → ℤ := fun l => (φ (Pi.single l 1) * den).num
    have hcz : ∀ l : Fin r, (cz l : ℚ) = φ (Pi.single l 1) * den := fun l => by
      obtain ⟨q0, hq0⟩ := Finset.dvd_prod_of_mem (fun j => (φ (Pi.single j 1)).den) (Finset.mem_univ l)
      have hm : φ (Pi.single l 1) * den = ((φ (Pi.single l 1)).num * q0 : ℤ) := by
        rw [show den = (φ (Pi.single l 1)).den * q0 from hq0, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num]
        push_cast; rfl
      rw [show cz l = (φ (Pi.single l 1)).num * q0 by dsimp [cz]; rw [hm, Rat.num_intCast], hm]
    let e : TcV.X r →+ ℤ :=
      { toFun := fun a => ∑ l : Fin r, a l * cz l
        map_zero' := by simp
        map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib] }
    have he_Q : ∀ a : TcV.X r, (e a : ℚ) = φ (toQ a) * den := fun a => by
      have ha : toQ a = ∑ l : Fin r, (a l : ℚ) • Pi.single l (1 : ℚ) := by
        funext l; simp [toQ, Finset.sum_apply, Pi.single_apply]
      rw [ha, map_sum, Finset.sum_mul]
      dsimp [e]; push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, smul_eq_mul, mul_assoc, hcz l]
    have he_D : ∀ d ∈ D, e d.1 = 0 := fun d hd => by
      have h1 : (e d.1 : ℚ) = 0 := by rw [he_Q, hφ_Q d.1 (AddSubgroup.subset_closure ⟨d, hd, rfl⟩), zero_mul]
      exact_mod_cast h1
    have h0 : (e x : ℚ) = 0 := by exact_mod_cast hx e he_D
    rw [he_Q] at h0
    exact (mul_eq_zero.mp h0).elim hφ_x (Nat.cast_ne_zero.mpr hden_pos.ne')

/-- `d 1` lies in `Z(G)`, hence is diagonal `TcV.T w t1`. -/
lemma d1_is_diagonal {p n r : ℕ} [Fact p.Prime]
    {F : Type} [Field F] {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (hmd : RPar.Roots.Shape G w D)
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hcoc : ∀ g h, ∀ x ∈ G,
      (d (g * h)).val.val * (Matrix.of fun a b => (g * h) (x.val (σ (g * h)⁻¹ a) (σ (g * h)⁻¹ b))) *
        (d (g * h)).val.inv =
      (d g).val.val * (Matrix.of fun a b => g (((d h).val.val *
        (Matrix.of fun u v => h (x.val (σ h⁻¹ u) (σ h⁻¹ v))) *
        (d h).val.inv) (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv) :
    ∃ t1 : Fin r → (AlgebraicClosure F)ˣ, (d 1).val.val = TcV.T w t1 := by
  have hcent : d 1 ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr fun ⟨x, hx⟩ => Subtype.ext (Units.ext ?_)
    have hc := hcoc 1 1 x hx
    simp only [mul_one, inv_one, map_one, Equiv.Perm.coe_one, id_eq, AlgEquiv.one_apply] at hc
    have h1 : (Matrix.of fun a b => x.val a b) = x.val := rfl
    have h2 : (Matrix.of fun a b => ((d 1).val.val * x.val * (d 1).val.inv) a b) =
        (d 1).val.val * x.val * (d 1).val.inv := rfl
    rw [h1, h2] at hc
    have hconj : ∀ M : Matrix (Fin n) (Fin n) (AlgebraicClosure F),
        (d 1).val.inv * ((d 1).val.val * M * (d 1).val.inv) * (d 1).val.val = M := fun M => by
      calc (d 1).val.inv * ((d 1).val.val * M * (d 1).val.inv) * (d 1).val.val
          = ((d 1).val.inv * (d 1).val.val) * M * ((d 1).val.inv * (d 1).val.val) := by
              simp only [Matrix.mul_assoc]
        _ = M := by rw [(d 1).val.inv_val, Matrix.one_mul, Matrix.mul_one]
    have heq : (d 1).val.val * x.val * (d 1).val.inv = x.val := by
      calc (d 1).val.val * x.val * (d 1).val.inv
          = (d 1).val.inv * ((d 1).val.val * ((d 1).val.val * x.val * (d 1).val.inv) *
              (d 1).val.inv) * (d 1).val.val := (hconj _).symm
        _ = (d 1).val.inv * ((d 1).val.val * x.val * (d 1).val.inv) * (d 1).val.val := by rw [← hc]
        _ = x.val := hconj x.val
    calc x.val * (d 1).val.val = ((d 1).val.val * x.val * (d 1).val.inv) * (d 1).val.val := by rw [heq]
      _ = (d 1).val.val * x.val * ((d 1).val.inv * (d 1).val.val) := by simp only [Matrix.mul_assoc]
      _ = (d 1).val.val * x.val := by rw [(d 1).val.inv_val, Matrix.mul_one]
  exact ⟨((center_iff_torus hmd (d 1)).mp hcent).choose,
    ((center_iff_torus hmd (d 1)).mp hcent).choose_spec.1⟩

/-- If `x ∈ AlgebraicClosure F` is separable over `F` and fixed by `L.fixingSubgroup`,
then `x ∈ L` (where `L` is finite Galois over `F`). -/
lemma mem_L_of_fix {F : Type} [Field F]
    {L : IntermediateField F (AlgebraicClosure F)} [FiniteDimensional F L] [IsGalois F L]
    {x : AlgebraicClosure F} (hsep : IsSeparable F x)
    (hfix : ∀ h ∈ L.fixingSubgroup, h x = x) : x ∈ L := by
  let B := AlgebraicClosure F
  let L0 : IntermediateField F B := L ⊔ IntermediateField.adjoin F {x}
  let Lx : IntermediateField F B := IntermediateField.normalClosure F L0 B
  haveI : FiniteDimensional F L0 := inferInstance
  haveI : FiniteDimensional F Lx := inferInstance
  haveI : Normal F Lx := inferInstance
  have hL_leS : L ≤ separableClosure F B := fun a ha =>
    mem_separableClosure_iff.mpr (by
      have hsep_a := Algebra.IsSeparable.isSeparable F (⟨a, ha⟩ : L)
      have h1 := minpoly.algHom_eq L.val L.val.injective (⟨a, ha⟩ : L)
      change (minpoly F a).Separable
      rw [show a = L.val ⟨a, ha⟩ from rfl, h1]
      exact hsep_a)
  haveI : Algebra.IsSeparable F Lx := by
    have hle : Lx ≤ separableClosure F B := by
      dsimp only [Lx, IntermediateField.normalClosure]
      refine iSup_le fun f => ?_; rintro _ ⟨u, rfl⟩
      have hsub : L0 ≤ separableClosure F B :=
        sup_le hL_leS (IntermediateField.adjoin_le_iff.mpr fun a ha => by
          rw [Set.mem_singleton_iff.mp ha]; exact mem_separableClosure_iff.mpr hsep)
      have hu_sep : (minpoly F u.val).Separable := mem_separableClosure_iff.mp (hsub u.property)
      have hmp : minpoly F (f u) = minpoly F u.val :=
        (minpoly.algHom_eq f f.injective u).trans
          (minpoly.algHom_eq L0.val L0.val.injective u).symm
      exact mem_separableClosure_iff.mpr (by change (minpoly F (f u)).Separable; rwa [hmp])
    exact ⟨fun u => by
      have := mem_separableClosure_iff.mp (hle u.property)
      change (minpoly F u).Separable
      rwa [← minpoly.algHom_eq Lx.val Lx.val.injective u]⟩
  haveI : IsGalois F Lx := IsGalois.mk
  have hL_le : L ≤ Lx := le_sup_left.trans (IntermediateField.le_normalClosure L0)
  have hx_Lx : x ∈ Lx := (le_sup_right.trans (IntermediateField.le_normalClosure L0))
    (IntermediateField.subset_adjoin F {x} rfl)
  let L' : IntermediateField F Lx := L.comap Lx.val
  let H : Subgroup (Lx ≃ₐ[F] Lx) := L'.fixingSubgroup
  have hmem : (⟨x, hx_Lx⟩ : Lx) ∈ IntermediateField.fixedField H := fun ⟨gL, hgL⟩ => by
    let gB : B ≃ₐ[F] B := AlgEquiv.liftNormal gL B
    have hgB : gB ∈ L.fixingSubgroup := fun ⟨a, ha⟩ => by
      have ha' : (⟨a, hL_le ha⟩ : Lx) ∈ L' := ha
      have h1 := AlgEquiv.liftNormal_commutes gL B ⟨a, hL_le ha⟩
      have h2 : gL ⟨a, hL_le ha⟩ = ⟨a, hL_le ha⟩ := hgL ⟨⟨a, hL_le ha⟩, ha'⟩
      exact h1.trans (congrArg Subtype.val h2)
    exact Subtype.ext ((AlgEquiv.liftNormal_commutes gL B ⟨x, hx_Lx⟩).symm.trans (hfix gB hgB))
  have hL'_eq : IntermediateField.fixedField H = L' :=
    IsGalois.fixedField_fixingSubgroup L'
  rw [hL'_eq] at hmem
  exact hmem

lemma exists_constSubfield_ext {p : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] :
    letI : Algebra (ZMod p) F :=
      ((algebraMap (RatFunc (ZMod p)) F).comp
        (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
    letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    let kF := constSubfield p F
    letI : Algebra (RatFunc kF) F := (constRatFuncHom p F).toAlgebra
    letI : Algebra kF L := ((algebraMap F L).comp (algebraMap kF F)).toAlgebra
    ∃ (kL : Type) (_ : Field kL) (_ : Algebra kL L) (_ : Algebra (RatFunc kL) L)
      (_ : Algebra kF kL),
      (∀ (a : kF) (b : kL) (x : L),
        algebraMap kL L (algebraMap kF kL a * b) * x =
          algebraMap F L a.val * (algebraMap kL L b * x)) ∧
      IsGlobalFunctionField kL L := by
  letI : Algebra (ZMod p) F :=
    ((algebraMap (RatFunc (ZMod p)) F).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).toAlgebra
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (ZMod p) L :=
    ((algebraMap F L).comp (algebraMap (ZMod p) F)).toAlgebra
  letI : IsScalarTower (ZMod p) F L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra (RatFunc (ZMod p)) L :=
    ((algebraMap F L).comp (algebraMap (RatFunc (ZMod p)) F)).toAlgebra
  letI : IsScalarTower (RatFunc (ZMod p)) F L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower (ZMod p) (RatFunc (ZMod p)) L :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : FunctionField (ZMod p) L := Module.Finite.trans F L
  let kF := constSubfield p F
  let kL := constSubfield p L
  letI : Algebra (RatFunc kL) L := (constRatFuncHom p L).toAlgebra
  letI : Algebra kF L := ((algebraMap F L).comp (algebraMap kF F)).toAlgebra
  let kFtoL : kF →+* kL :=
    { toFun := fun x => ⟨algebraMap F L x.val, isAlgebraic_iff_isIntegral.mpr
        ((isAlgebraic_iff_isIntegral.mp x.property).map (IsScalarTower.toAlgHom (ZMod p) F L))⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ _ _) }
  letI : Algebra kF kL := kFtoL.toAlgebra
  exact ⟨kL, inferInstance, inferInstance, inferInstance, inferInstance,
    fun a b x => by
      change algebraMap kL L (algebraMap kF kL a * b) * x = _
      rw [map_mul, mul_assoc]; rfl,
    isGlobalFunctionField_constSubfield p L⟩

open Classical in
lemma galois_place_stats_ext
    {F L kF kL : Type} [Field F] [Field L] [Field kF] [Field kL]
    [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    [Algebra (RatFunc kF) F] [Algebra (RatFunc kL) L]
    [Algebra kF F] [Algebra kL L] [Algebra kF kL]
    (hST_eq : ∀ (a : kF) (b : kL) (x : L),
      algebraMap kL L (algebraMap kF kL a * b) * x =
        algebraMap F L (algebraMap kF F a) * (algebraMap kL L b * x))
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L)
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    [v.val.valuation.IsRankOneDiscrete]
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0]
    [w0.valuation.IsRankOneDiscrete]
    (hcomap0 : w0.comap (algebraMap F L) = v.val) :
    let dKL : ℕ := Module.finrank kF kL
    let vP : GlobalFunctionFieldPlace kF F := placeEquiv hkF v
    ∃ (e_v f_v r_v : ℕ),
      0 < e_v ∧ 0 < f_v ∧ 0 < r_v ∧
      r_v * (e_v * f_v) = Fintype.card (L ≃ₐ[F] L) ∧
      (∀ g : L ≃ₐ[F] L,
        let wg := w0.comap g.toRingHom
        letI := (dvr_comap_algEquiv v.val w0 hcomap0 g).1
        (placeEquiv hkL ⟨wg, inferInstance⟩).valSubring.comap (algebraMap F L) = v.val) ∧
      (∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
        ∃ g : L ≃ₐ[F] L, w.valSubring = w0.comap g.toRingHom) ∧
      (∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
        (Finset.univ.filter fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = w.valSubring).card = e_v * f_v) ∧
      (∀ y : Fˣ,
        LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map (algebraMap F L).toMonoidHom y) =
        (e_v : ℤ) * LB4Liuxiv.DiscreteValuationOrder.ord v.val.valuation y) ∧
      (∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
        dKL * w.degree = f_v * vP.degree) := by
  letI : Algebra kF L := ((algebraMap F L).comp (algebraMap kF F)).toAlgebra
  haveI : IsScalarTower kF F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower kF kL L := ⟨fun a b x => by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    exact hST_eq a b x⟩
  exact galois_place_stats hkF hkL v w0 hcomap0

lemma diag_submatrix_det_val {n : ℕ} {E0 Γ0 : Type*} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (A0 : Matrix (Fin n) (Fin n) E0) (s : Finset (Fin n)) (f : Fin n → E0)
    (hA : A0 = Matrix.diagonal f) (xv : Γ0) (hconst : ∀ j0 ∈ s, Valued.v (f j0) = xv) :
    Valued.v ((A0.submatrix (Subtype.val : s → Fin n) Subtype.val).det) = xv ^ s.card := by
  have hdiag_sub :
      (Matrix.diagonal f).submatrix (Subtype.val : s → Fin n) Subtype.val =
      Matrix.diagonal fun j0 : s => f j0.val := by
    ext ⟨x, _⟩ ⟨y, _⟩
    simp [Matrix.diagonal_apply]
  rw [hA, hdiag_sub, Matrix.det_diagonal, map_prod]
  calc ∏ j0 : s, Valued.v (f j0.val)
      = ∏ _j0 : s, xv := Finset.prod_congr rfl fun j0 _ => hconst j0.val j0.property
    _ = xv ^ s.card := by
        rw [Finset.prod_const, Finset.card_univ]
        exact congrArg (xv ^ ·) (Fintype.card_coe s)

lemma isOpen_block_det_ball {n : ℕ} {E0 Γ0 : Type*} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (s : Finset (Fin n)) (di : E0) (hdi : di ≠ 0) :
    IsOpen {M : Matrix (Fin n) (Fin n) E0 |
      Valued.v ((M.submatrix (Subtype.val : s → Fin n) Subtype.val).det - di) < Valued.v di} := by
  have hd_pos : 0 < Valued.v di := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hdi)
  let ε : (Valued.v (R := E0)).ValueGroup₀ˣ :=
    Units.mk0 (Valued.v.restrict di) (ne_of_gt ((Valued.v.restrict_pos_iff _).mpr hd_pos))
  have hball : IsOpen {z : E0 | Valued.v (z - di) < Valued.v di} := by
    rw [isOpen_iff_mem_nhds]; intro z hz
    refine Filter.mem_of_superset (Valued.mem_nhds.mpr ⟨ε, fun _ hw => hw⟩) fun w0' hw0' => ?_
    have h1 : Valued.v (w0' - z) < Valued.v di := by
      have h0 := (Valuation.restrict_lt_iff_lt_embedding _).mp hw0'
      change Valued.v (w0' - z) < MonoidWithZeroHom.ValueGroup₀.embedding (Valued.v.restrict di) at h0
      rwa [Valuation.embedding_restrict] at h0
    change Valued.v (w0' - di) < Valued.v di
    rw [show w0' - di = (w0' - z) + (z - di) by ring]
    exact (Valued.v.map_add _ _).trans_lt (max_lt h1 hz)
  have hcont : Continuous fun M : Matrix (Fin n) (Fin n) E0 =>
      (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det := by
    have heq : (fun M : Matrix (Fin n) (Fin n) E0 =>
        (M.submatrix (Subtype.val : s → Fin n) Subtype.val).det) =
        fun M => ∑ τ : Equiv.Perm s, ((Equiv.Perm.sign τ : ℤ) : E0) *
          ∏ l : s, M (τ l).val l.val :=
      funext fun M => by
        simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul, Matrix.submatrix_apply]
    rw [heq]
    have hcsum : ∀ (t : Finset (Equiv.Perm s)) (f : Equiv.Perm s → Matrix (Fin n) (Fin n) E0 → E0),
        (∀ x ∈ t, Continuous (f x)) → Continuous (fun M => ∑ x ∈ t, f x M) := fun t f hf => by
      classical
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert a t ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a t)).add
          (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have hcprod : ∀ (t : Finset s) (f : s → Matrix (Fin n) (Fin n) E0 → E0),
        (∀ x ∈ t, Continuous (f x)) → Continuous (fun M => ∏ x ∈ t, f x M) := fun t f hf => by
      classical
      induction t using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact continuous_const
      | @insert a t ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact (hf a (Finset.mem_insert_self a t)).mul
          (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    exact hcsum Finset.univ (fun τ M => ((Equiv.Perm.sign τ : ℤ) : E0) * ∏ l : s, M (τ l).val l.val)
      fun τ _ => continuous_const.mul
        (hcprod Finset.univ (fun l M => M (τ l).val l.val) fun l _ =>
          (continuous_apply l.val).comp (continuous_apply (τ l).val))
  exact hball.preimage hcont

lemma ord_map_eq_of_comap_eq {L : Type*} [Field L]
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0]
    (gL : L ≃+* L) (hgL : w0.comap gL.toRingHom = w0) (zU : Lˣ) :
    LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map gL.toRingHom.toMonoidHom zU) =
      LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation zU := by
  have hpos_iff : ∀ u : Lˣ,
      0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation (Units.map gL.toRingHom.toMonoidHom u) ↔
      0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation u := fun u => by
    rw [LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff, LB4Liuxiv.DiscreteValuationOrder.ord_nonneg_iff,
      w0.valuation_le_one_iff, w0.valuation_le_one_iff]
    change u.val ∈ w0.comap gL.toRingHom ↔ u.val ∈ w0; rw [hgL]
  obtain ⟨πL, hπL⟩ := LB4Liuxiv.DiscreteValuationOrder.exists_order_one w0.valuation
  have hgπ_ord : LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
      (Units.map gL.toRingHom.toMonoidHom πL) = 1 := by
    have h1 : 0 < LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
        (Units.map gL.toRingHom.toMonoidHom πL) := by
      have ha1 := (hpos_iff πL).mpr (by rw [hπL]; omega)
      have ha2 := (hpos_iff πL⁻¹).not.mpr (by rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπL]; omega)
      rw [map_inv, LB4Liuxiv.DiscreteValuationOrder.ord_inv] at ha2; omega
    have h2 : 0 ≤ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
        (Units.map gL.symm.toRingHom.toMonoidHom πL * πL⁻¹) := by
      have hc : 0 < LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
          (Units.map gL.symm.toRingHom.toMonoidHom πL) := by
        have hd1 : w0.comap gL.symm.toRingHom = w0 := by
          ext a; change gL.symm a ∈ w0 ↔ a ∈ w0
          calc gL.symm a ∈ w0 ↔ gL.symm a ∈ w0.comap gL.toRingHom := by rw [hgL]
            _ ↔ gL (gL.symm a) ∈ w0 := Iff.rfl
            _ ↔ a ∈ w0 := by rw [gL.apply_symm_apply]
        rw [LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff]
        by_contra hge; push Not at hge
        have hinv : (gL.symm πL.val)⁻¹ ∈ w0 := (w0.valuation_le_one_iff (gL.symm πL.val)⁻¹).mp (by
          rw [map_inv₀]; exact (inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
            (fun h0 => πL.ne_zero (by apply gL.symm.injective; simpa using h0))))).mpr hge)
        have hinv' : πL.val⁻¹ ∈ w0 := by
          rw [← hd1]; change gL.symm πL.val⁻¹ ∈ w0; rwa [map_inv₀]
        have hlt := (LB4Liuxiv.DiscreteValuationOrder.ord_pos_iff w0.valuation πL).mp (by rw [hπL]; omega)
        have hle := (w0.valuation_le_one_iff πL.val⁻¹).mpr hinv'
        rw [map_inv₀] at hle
        exact hlt.not_ge ((inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr πL.ne_zero))).mp hle)
      rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπL]; omega
    have h3 := (hpos_iff (Units.map gL.symm.toRingHom.toMonoidHom πL * πL⁻¹)).mpr h2
    have hmap : Units.map gL.toRingHom.toMonoidHom (Units.map gL.symm.toRingHom.toMonoidHom πL * πL⁻¹) =
        πL * (Units.map gL.toRingHom.toMonoidHom πL)⁻¹ := by
      ext; simp [gL.apply_symm_apply]
    rw [hmap, LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπL] at h3
    omega
  let m := LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation zU
  let u := zU * πL⁻¹ ^ m
  have hu0 : LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation u = 0 := by
    rw [LB4Liuxiv.DiscreteValuationOrder.ord_mul, LB4Liuxiv.DiscreteValuationOrder.ord_zpow,
      LB4Liuxiv.DiscreteValuationOrder.ord_inv, hπL]; omega
  have hu0' : LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation
      (Units.map gL.toRingHom.toMonoidHom u) = 0 := by
    have ha1 := (hpos_iff u).mpr (by omega)
    have ha2 := (hpos_iff u⁻¹).mpr (by rw [LB4Liuxiv.DiscreteValuationOrder.ord_inv]; omega)
    rw [map_inv, LB4Liuxiv.DiscreteValuationOrder.ord_inv] at ha2; omega
  have hz_eq : zU = u * πL ^ m := by dsimp [u]; group
  conv_lhs => rw [hz_eq]
  rw [map_mul, map_zpow, LB4Liuxiv.DiscreteValuationOrder.ord_mul,
    LB4Liuxiv.DiscreteValuationOrder.ord_zpow, hu0', hgπ_ord, zero_add, mul_one]

lemma val_diag_one_of_le {n : ℕ} {E0 Γ0 : Type*} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (u : (Matrix (Fin n) (Fin n) E0)ˣ) (f : Fin n → E0ˣ)
    (hu : u.val = Matrix.diagonal fun j => (f j).val) (j0 : Fin n)
    (hle : Valued.v (u.val j0 j0) ≤ 1) (hge : Valued.v (u.inv j0 j0) ≤ 1) :
    Valued.v (u.val j0 j0) = 1 := by
  have hinv_eq : u.inv j0 j0 = (u.val j0 j0)⁻¹ := by
    have hm := congrArg (fun M : Matrix (Fin n) (Fin n) E0 => M j0 j0) u.val_inv
    rw [hu, Matrix.diagonal_mul, Matrix.one_apply_eq] at hm
    exact eq_inv_of_mul_eq_one_right (by rwa [hu, Matrix.diagonal_apply_eq])
  refine le_antisymm hle ?_
  rw [hinv_eq, map_inv₀] at hge
  have hpos : 0 < Valued.v (u.val j0 j0) := by
    rw [hu, Matrix.diagonal_apply_eq]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (f j0).ne_zero)
  exact (inv_le_one₀ hpos).mp hge

lemma diag_inv_eq_diagonal {n : ℕ} {R : Type*} [CommRing R]
    (u : (Matrix (Fin n) (Fin n) R)ˣ) (f : Fin n → Rˣ)
    (hu : u.val = Matrix.diagonal fun j => (f j).val) :
    u.inv = Matrix.diagonal fun j => (f j)⁻¹.val := by
  let Dinv : Matrix (Fin n) (Fin n) R := Matrix.diagonal fun j => (f j)⁻¹.val
  have hm : Matrix.diagonal (fun j => (f j).val) * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one (α := R) (n := Fin n) using 1
    congr 1; funext k; exact Units.mul_inv _
  calc u.inv
      = u.inv * 1 := (Matrix.mul_one _).symm
    _ = u.inv * (u.val * Dinv) := by rw [hu, hm]
    _ = (u.inv * u.val) * Dinv := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * Dinv := by rw [u.inv_val]
    _ = Dinv := Matrix.one_mul _

lemma tcV_ev_inv {r : ℕ} {R : Type} [CommRing R]
    (s : Fin r → Rˣ) (x : TcV.X r) :
    TcV.ev (fun l => (s l)⁻¹) x = (TcV.ev s x)⁻¹ := by
  have h : TcV.ev (fun l => (s l)⁻¹) x * TcV.ev s x = 1 := by
    unfold TcV.ev
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun l _ => by
      rw [← mul_zpow, inv_mul_cancel, one_zpow]
  exact eq_inv_of_mul_eq_one_left h

lemma comap_isDVR_of_place {p : ℕ} [Fact p.Prime]
    {F kF L kL : Type} [Field F] [Field kF] [Field L] [Field kL]
    [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Algebra kF F] [Algebra (RatFunc kF) F] [Algebra F L] [FiniteDimensional F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L)
    (wP : GlobalFunctionFieldPlace kL L) :
    IsDiscreteValuationRing (wP.valSubring.comap (algebraMap F L)) := by
  haveI : IsDiscreteValuationRing wP.valSubring := isDiscreteValuationRing wP hkL
  have hv_ne : wP.valSubring.comap (algebraMap F L) ≠ ⊤ := by
    intro htop
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (maxIdeal_ne_bot_of_ne_top wP)
    have hlt : wP.valSubring.valuation y.val < 1 := (wP.valSubring.valuation_lt_one_iff y).mp hy
    have hy_ne : y.val ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
    have hgt : 1 < wP.valSubring.valuation y.val⁻¹ := by
      rw [map_inv₀]
      exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hy_ne), hlt⟩
    have hintF : IsIntegral F y.val⁻¹ := Algebra.IsIntegral.isIntegral y.val⁻¹
    obtain ⟨qF, hmon, hev⟩ := hintF
    let liftF : F →+* (wP.valSubring.comap (algebraMap F L)) :=
      { toFun := fun c => ⟨c, SetLike.le_def.mp htop.ge trivial⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hint_v : IsIntegral (wP.valSubring.comap (algebraMap F L)) y.val⁻¹ :=
      ⟨qF.map liftF, hmon.map liftF, by
        rw [Polynomial.eval₂_map]
        exact hev⟩
    have hmem := integral_mem_valuationSubring (wP.valSubring.comap (algebraMap F L)) wP.valSubring le_rfl hint_v
    exact hgt.not_ge ((wP.valSubring.valuation_le_one_iff _).mpr hmem)
  exact isDiscreteValuationRing ⟨wP.valSubring.comap (algebraMap F L), hv_ne, isTrivialOn_of_finite hkF _⟩ hkF

lemma dvr_comap_ringEquiv {L : Type} [Field L]
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0] (g : L ≃+* L) :
    IsDiscreteValuationRing (w0.comap g.toRingHom) := by
  let wg := w0.comap g.toRingHom
  let e : wg ≃+* w0 :=
    { toFun := fun x => ⟨g x.val, x.property⟩
      invFun := fun y => ⟨g.symm y.val, by
        change g (g.symm y.val) ∈ w0
        rw [g.apply_symm_apply]; exact y.property⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (g.apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (map_mul g x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add g x.val y.val) }
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm

lemma div_rel_ord_aux {n r : ℕ} {E0 Γ0 : Type} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (t0 : Fin r → E0ˣ) (ht0_D : ∀ d' ∈ D, TcV.ev t0 d'.1 = 1)
    (γL : Γ0) (hγL_pos : 0 < γL) (hγL_lt1 : γL < 1)
    (σg : Equiv.Perm (Fin n)) (e : Fin n → ℤ)
    (k0 : ℕ) (hk0_pos : 0 < k0)
    (hk0_Q : k0 • (∑ i : Fin n, e i • w (σg i)) ∈
      AddSubgroup.closure ((fun d' => d'.1) '' (D : Set (TcV.X r × TcV.X r))))
    (div_i : Fin n → ℤ)
    (hdiv_val : ∀ i : Fin n, Valued.v (TcV.ev t0 (w (σg i))).val = γL ^ div_i i) :
    ∑ i : Fin n, e i * div_i i = 0 := by
  have hev_Q : ∀ x ∈ AddSubgroup.closure ((fun d' => d'.1) '' (D : Set (TcV.X r × TcV.X r))),
      TcV.ev t0 x = 1 := fun x hx =>
    AddSubgroup.closure_induction (fun _ ⟨d', hd', hdeq⟩ => hdeq ▸ ht0_D d' hd') (by simp [TcV.ev])
      (fun x y _ _ hx hy => by
        have : TcV.ev t0 (x + y) = TcV.ev t0 x * TcV.ev t0 y := by
          unfold TcV.ev; simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        rw [this, hx, hy, mul_one])
      (fun x _ hx => by
        have : TcV.ev t0 (-x) = (TcV.ev t0 x)⁻¹ := by
          unfold TcV.ev; simp_rw [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
        rw [this, hx, inv_one]) hx
  have h1 := hev_Q _ hk0_Q
  have hpz : ∀ (t : Finset (Fin r)) (f : Fin r → E0ˣ) (m : ℤ),
      (∏ l ∈ t, f l) ^ m = ∏ l ∈ t, f l ^ m := fun t f m => by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]
  have hps : ∀ (t : Finset (Fin n)) (x : E0ˣ) (f : Fin n → ℤ),
      ∏ i ∈ t, x ^ f i = x ^ ∑ i ∈ t, f i := fun t x f => by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x0 t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add, ih]
  have hpn : ∀ (t : Finset (Fin n)) (f : Fin n → E0ˣ),
      (∏ i ∈ t, f i) ^ k0 = ∏ i ∈ t, f i ^ k0 := fun t f => by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x0 t hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_pow, ih]
  have hprod1 : (∏ i : Fin n, TcV.ev t0 (w (σg i)) ^ e i) ^ k0 = 1 := by
    rw [hpn]; convert h1 using 1
    unfold TcV.ev
    simp_rw [← zpow_natCast, ← zpow_mul, hpz, ← zpow_mul]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun l _ => by
      rw [hps]; congr 1
      have hrhs : (k0 • ∑ i : Fin n, e i • w (σg i)) l =
          ∑ i : Fin n, (k0 : ℤ) * (e i * w (σg i) l) := by
        simp only [Pi.smul_apply, Finset.sum_apply, nsmul_eq_mul, smul_eq_mul, Finset.mul_sum]
      rw [hrhs]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
  have hv_prod : Valued.v (∏ i : Fin n, (TcV.ev t0 (w (σg i))).val ^ e i) ^ k0 = 1 := by
    have hcast : (∏ i : Fin n, (TcV.ev t0 (w (σg i))).val ^ e i) ^ k0 =
        ((∏ i : Fin n, TcV.ev t0 (w (σg i)) ^ e i) ^ k0).val := by
      rw [show ((∏ i : Fin n, TcV.ev t0 (w (σg i)) ^ e i) ^ k0).val =
        (Units.coeHom E0) ((∏ i : Fin n, TcV.ev t0 (w (σg i)) ^ e i) ^ k0) from rfl]
      rw [map_pow, map_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ => (Units.val_zpow_eq_zpow_val _ _).symm
    rw [← map_pow, hcast, hprod1, Units.val_one, map_one]
  rw [map_prod] at hv_prod
  have hpow_sum : ∏ i : Fin n, Valued.v ((TcV.ev t0 (w (σg i))).val ^ e i) =
      γL ^ ∑ i : Fin n, e i * div_i i := by
    have hpsg : ∀ (t : Finset (Fin n)) (f : Fin n → ℤ),
        ∏ i ∈ t, γL ^ f i = γL ^ ∑ i ∈ t, f i := fun t f => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ hγL_pos.ne', ih]
    rw [← hpsg]; refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow₀, hdiv_val i, mul_comm, zpow_mul]
  rw [hpow_sum, ← zpow_natCast, ← zpow_mul] at hv_prod
  have hk0_eq : (∑ i : Fin n, e i * div_i i) * (k0 : ℤ) = 0 :=
    (zpow_right_strictAnti₀ hγL_pos hγL_lt1).injective (by simpa using hv_prod)
  exact (mul_eq_zero.mp hk0_eq).resolve_right (Int.natCast_ne_zero.mpr hk0_pos.ne')

lemma gal_orb_sum_aux {n : ℕ} {G : Type} [Group G] [Fintype G]
    (σL : G →* Equiv.Perm (Fin n)) (orb : Finset (Fin n))
    (f : Fin n → ℤ) (i : Fin n)
    (hinv : ∀ (g : G) (j0 : Fin n), σL g j0 ∈ orb ↔ j0 ∈ orb)
    (htrans : ∀ j0 ∈ orb, ∃ g : G, f (σL g i) = f j0 ∧ ∀ h : G, f (σL h (σL g i)) = f (σL h j0)) :
    (orb.card : ℤ) * ∑ g : G, f (σL g i) =
      (Fintype.card G : ℤ) * ∑ j0 ∈ orb, f j0 := by
  have htrans_sum : ∀ j0 ∈ orb, ∑ g : G, f (σL g i) = ∑ g : G, f (σL g j0) := fun j0 hj0 => by
    obtain ⟨gL, _, hEq⟩ := htrans j0 hj0
    refine Eq.symm (Fintype.sum_equiv (Equiv.mulRight gL) _ _ fun g => ?_)
    change f (σL g j0) = f (σL (g * gL) i)
    rw [map_mul, Equiv.Perm.mul_apply]
    exact (hEq g).symm
  calc (orb.card : ℤ) * ∑ g : G, f (σL g i)
      = ∑ _j0 ∈ orb, ∑ g : G, f (σL g i) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ j0 ∈ orb, ∑ g : G, f (σL g j0) := Finset.sum_congr rfl htrans_sum
    _ = ∑ g : G, ∑ j0 ∈ orb, f (σL g j0) := Finset.sum_comm
    _ = ∑ _g : G, ∑ j0 ∈ orb, f j0 :=
        Finset.sum_congr rfl fun g _ =>
          Finset.sum_bij (fun j0 _ => σL g j0)
            (fun j0 hj0 => (hinv g j0).mpr hj0)
            (fun _ _ _ _ h => (σL g).injective h)
            (fun j0 hj0 => ⟨(σL g)⁻¹ j0,
              (hinv g _).mp (by change σL g ((σL g)⁻¹ j0) ∈ orb; simpa using hj0), by simp⟩)
            (fun _ _ => rfl)
    _ = (Fintype.card G : ℤ) * ∑ j0 ∈ orb, f j0 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

lemma sum_chi_ord_aux {n : ℕ} {E0 Γ0 : Type} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (orb : Finset (Fin n)) (u : Fin n → E0ˣ) (χv : E0ˣ)
    (hχ : χv = ∏ j0 ∈ orb, u j0)
    (γL γv : Γ0) (hγL_pos : 0 < γL) (hγL_lt1 : γL < 1)
    (hγ_pos : 0 < γv) (hγ_lt1 : γv < 1)
    (e_v : ℕ) (hγ_pow : γL ^ e_v = γv)
    (f : Fin n → ℤ) (hf : ∀ j0, Valued.v (u j0).val = γL ^ f j0)
    (hχ_zpow : ∃ m : ℤ, Valued.v χv.val = γv ^ m) :
    ∑ j0 ∈ orb, f j0 = (e_v : ℤ) * valOrdAt γv χv.val := by
  have hprod_val : Valued.v χv.val = γL ^ ∑ j0 ∈ orb, f j0 := by
    rw [hχ, show (∏ j0 ∈ orb, u j0).val = ∏ j0 ∈ orb, (u j0).val from
      map_prod (Units.coeHom E0) _ _, map_prod]
    have hps : ∀ (t : Finset (Fin n)) (g : Fin n → ℤ),
        ∏ j0 ∈ t, γL ^ g j0 = γL ^ ∑ j0 ∈ t, g j0 := fun t g => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ hγL_pos.ne', ih]
    rw [← hps]
    exact Finset.prod_congr rfl fun j0 _ => hf j0
  have hval_ev : Valued.v χv.val = γL ^ ((e_v : ℤ) * valOrdAt γv χv.val) := by
    obtain ⟨m0, hm0⟩ := hχ_zpow
    rw [valOrdAt_spec hγ_pos hγ_lt1 hm0, hm0, ← hγ_pow, ← zpow_natCast γL e_v, ← zpow_mul]
  exact (zpow_right_strictAnti₀ hγL_pos hγL_lt1).injective (hprod_val.symm.trans hval_ev)

lemma rat_torus_build_aux {p n r : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [CharP (AlgebraicClosure F) p]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (V : {v : ValuationSubring F // IsDiscreteValuationRing v} →
          ValuationSubring (AlgebraicClosure F))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (j : ∀ v, (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (H : ∀ v, Subgroup (Matrix (Fin n) (Fin n) (V v).valuation.Completion)ˣ)
    (hj : ∀ v, ∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion)
      (cdMat (j v).val (j v).inv) q = 0)
    (hH : let inc := fun v (x : AlgebraicClosure F) =>
            (↑(WithVal.toVal (V v).valuation x) : (V v).valuation.Completion)
          let tw := fun (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
            (x : Matrix (Fin n) (Fin n) (AlgebraicClosure F)) =>
            (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
          let lc := fun v => closure {a : Matrix (Fin n) (Fin n) (V v).valuation.Completion |
            ∃ y, (∀ i j, IsSeparable F (y i j)) ∧ (∀ g, tw g y = y) ∧ ∀ i j, a i j = inc v (y i j)}
          ∀ v g, g ∈ H v ↔
            (∀ q ∈ S, eval₂ (Int.castRingHom (V v).valuation.Completion) (cdMat g.val g.inv) q = 0) ∧
            (j v).inv * g.val * (j v).val ∈ lc v)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n))
    (hσL_eq : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (gL : L ≃ₐ[F] L),
      (∀ x : L, g x.val = (gL x).val) → σ g = σL gL)
    (t : Fin r → Lˣ)
    (ht_gal : ∀ (g : L ≃ₐ[F] L) (i : Fin n), g (TcV.ev t (w i)).val = (TcV.ev t (w (σL g i))).val)
    (ht_D : ∀ d' ∈ D, TcV.ev t d'.1 = 1)
    (hcharE : ∀ v, CharP (V v).valuation.Completion p) :
    let B := AlgebraicClosure F
    let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
    let E := fun v : P => (V v).valuation.Completion
    let incR : ∀ v : P, B →+* E v := fun v =>
      UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
    let tw := fun (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) =>
      (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
    let y : Matrix (Fin n) (Fin n) B := Matrix.diagonal fun i => (TcV.ev t (w i)).val.val
    let tE : ∀ v : P, Fin r → (E v)ˣ := fun v l =>
      Units.map ((incR v).comp L.val.toRingHom).toMonoidHom (t l)
    let uE : ∀ v : P, (Matrix (Fin n) (Fin n) (E v))ˣ := fun v =>
      ⟨TcV.T w (tE v), TcV.T w (fun l => (tE v l)⁻¹),
       by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
          rw [show (fun i => (TcV.ev (tE v) (w i)).val * (TcV.ev (fun l => (tE v l)⁻¹) (w i)).val) = 1 from
            funext fun i => by rw [tcV_ev_inv]; exact Units.mul_inv _]
          exact Matrix.diagonal_one,
       by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
          rw [show (fun i => (TcV.ev (fun l => (tE v l)⁻¹) (w i)).val * (TcV.ev (tE v) (w i)).val) = 1 from
            funext fun i => by rw [tcV_ev_inv]; exact Units.inv_mul _]
          exact Matrix.diagonal_one⟩
    (∀ i j0, IsSeparable F (y i j0)) ∧
    (∀ g, tw g y = y) ∧
    (∀ v d', d' ∈ D → TcV.ev (tE v) d'.1 = 1) ∧
    (∀ v, (j v).val * (Matrix.of fun a1 b1 => incR v (y a1 b1)) * (j v).inv = (uE v).val) ∧
    (∀ v, uE v ∈ H v) := by
  let B := AlgebraicClosure F
  let P := {v : ValuationSubring F // IsDiscreteValuationRing v}
  let E := fun v : P => (V v).valuation.Completion
  let incR : ∀ v : P, B →+* E v := fun v =>
    UniformSpace.Completion.coeRingHom.comp (WithVal.equiv (V v).valuation).symm.toRingHom
  let tw := fun (g : B ≃ₐ[F] B) (x : Matrix (Fin n) (Fin n) B) =>
    (d g).val.val * (Matrix.of fun i j => g (x (σ g⁻¹ i) (σ g⁻¹ j))) * (d g).val.inv
  let y : Matrix (Fin n) (Fin n) B := Matrix.diagonal fun i => (TcV.ev t (w i)).val.val
  let tE : ∀ v : P, Fin r → (E v)ˣ := fun v l =>
    Units.map ((incR v).comp L.val.toRingHom).toMonoidHom (t l)
  let uE : ∀ v : P, (Matrix (Fin n) (Fin n) (E v))ˣ := fun v =>
    ⟨TcV.T w (tE v), TcV.T w (fun l => (tE v l)⁻¹),
     by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
        rw [show (fun i => (TcV.ev (tE v) (w i)).val * (TcV.ev (fun l => (tE v l)⁻¹) (w i)).val) = 1 from
          funext fun i => by rw [tcV_ev_inv]; exact Units.mul_inv _]
        exact Matrix.diagonal_one,
     by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
        rw [show (fun i => (TcV.ev (fun l => (tE v l)⁻¹) (w i)).val * (TcV.ev (tE v) (w i)).val) = 1 from
          funext fun i => by rw [tcV_ev_inv]; exact Units.inv_mul _]
        exact Matrix.diagonal_one⟩
  have hy_sep : ∀ i j0, IsSeparable F (y i j0) := fun i j0 => by
    by_cases hij : i = j0
    · subst hij; simp only [y, Matrix.diagonal_apply_eq]
      have := Algebra.IsSeparable.isSeparable F (TcV.ev t (w i)).val
      change (minpoly F (L.val (TcV.ev t (w i)).val)).Separable
      rwa [minpoly.algHom_eq L.val L.val.injective _]
    · simp only [y, Matrix.diagonal_apply_ne _ hij]
      exact mem_separableClosure_iff.mp (separableClosure F B).zero_mem
  have hy_fix : ∀ g : B ≃ₐ[F] B, tw g y = y := fun g => by
    let gL : L ≃ₐ[F] L := AlgEquiv.restrictNormalHom L g
    have hσ_eq : σ g⁻¹ = σL gL⁻¹ := by
      have hinv_eq : gL⁻¹ = AlgEquiv.restrictNormalHom L g⁻¹ :=
        (map_inv (AlgEquiv.restrictNormalHom L) g).symm
      rw [hinv_eq]
      exact hσL_eq g⁻¹ (AlgEquiv.restrictNormalHom L g⁻¹) fun x =>
        (AlgEquiv.restrictNormal_commutes g⁻¹ L x).symm
    have hM_eq : (Matrix.of fun i j0 => g (y (σ g⁻¹ i) (σ g⁻¹ j0))) = y := by
      ext i j0; simp only [y, Matrix.of_apply]
      by_cases hij : i = j0
      · subst hij; simp only [Matrix.diagonal_apply_eq]
        have h1 := ht_gal gL (σL gL⁻¹ i)
        rw [show σL gL (σL gL⁻¹ i) = i by simp] at h1
        rw [hσ_eq, show g (TcV.ev t (w (σL gL⁻¹ i))).val.val =
          (gL (TcV.ev t (w (σL gL⁻¹ i))).val).val from
          (AlgEquiv.restrictNormal_commutes g L _).symm]
        exact congrArg Subtype.val h1
      · have hne : σ g⁻¹ i ≠ σ g⁻¹ j0 := fun h => hij ((σ g⁻¹).injective h)
        simp only [Matrix.diagonal_apply_ne _ hne, Matrix.diagonal_apply_ne _ hij, map_zero]
    change (d g).val.val * (Matrix.of fun i j0 => g (y (σ g⁻¹ i) (σ g⁻¹ j0))) * (d g).val.inv = y
    rw [hM_eq]
    let tB : Fin r → Bˣ := fun l => Units.map L.val.toRingHom.toMonoidHom (t l)
    have hy_T : y = TcV.T w tB := by
      ext i j0; by_cases hij : i = j0
      · subst hij; simp only [y, TcV.T, Matrix.diagonal_apply_eq]
        change (Units.map L.val.toRingHom.toMonoidHom (TcV.ev t (w i))).val = (TcV.ev tB (w i)).val
        congr 1; unfold TcV.ev; simp [tB, map_prod, map_zpow]
      · simp [y, TcV.T, Matrix.diagonal_apply_ne _ hij]
    have htB_D : ∀ d' ∈ D, TcV.ev tB d'.1 = 1 := fun d' hd' => by
      have := congrArg (Units.map L.val.toRingHom.toMonoidHom) (ht_D d' hd')
      simpa [TcV.ev, tB, map_prod, map_zpow] using this
    have hc := central_torus_comm_of_eqs p n r hS hmd ((hS _).mp (d g).property) htB_D
    rw [hy_T, hc.eq, mul_assoc, (d g).val.val_inv, mul_one]
  have htE_D : ∀ v d', d' ∈ D → TcV.ev (tE v) d'.1 = 1 := fun v d' hd' => by
    have := congrArg (Units.map ((incR v).comp L.val.toRingHom).toMonoidHom) (ht_D d' hd')
    simpa [TcV.ev, tE, map_prod, map_zpow] using this
  have huE_eqs : ∀ v : P, ∀ q ∈ S, eval₂ (Int.castRingHom (E v)) (cdMat (uE v).val (uE v).inv) q = 0 :=
    fun v q hq => by
      let tB : Fin r → Bˣ := fun l => Units.map L.val.toRingHom.toMonoidHom (t l)
      let uB : (Matrix (Fin n) (Fin n) B)ˣ :=
        ⟨TcV.T w tB, TcV.T w (fun l => (tB l)⁻¹),
         by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
            rw [show (fun i => (TcV.ev tB (w i)).val * (TcV.ev (fun l => (tB l)⁻¹) (w i)).val) = 1 from
              funext fun i => by rw [tcV_ev_inv]; exact Units.mul_inv _]
            exact Matrix.diagonal_one,
         by rw [TcV.T, TcV.T, Matrix.diagonal_mul_diagonal]
            rw [show (fun i => (TcV.ev (fun l => (tB l)⁻¹) (w i)).val * (TcV.ev tB (w i)).val) = 1 from
              funext fun i => by rw [tcV_ev_inv]; exact Units.inv_mul _]
            exact Matrix.diagonal_one⟩
      obtain ⟨gB, hgBG, hgB_val⟩ := hmd.2.2.2.2.1 tB
      have hgB_eq : gB = uB := Units.ext hgB_val
      have h0 := congrArg (incR v) ((hS uB).mp (hgB_eq ▸ hgBG) q hq)
      rw [map_zero, hom_eval₂] at h0
      have hc : (incR v).comp (Int.castRingHom B) = Int.castRingHom (E v) := RingHom.ext_int _ _
      have hcd : (fun z => incR v (cdMat uB.val uB.inv z)) = cdMat (uE v).val (uE v).inv :=
        funext fun ⟨bl, a1, b1⟩ => by
          cases bl <;> by_cases hab : a1 = b1 <;>
            simp [cdMat, uB, uE, TcV.T, hab, TcV.ev, tB, tE, map_prod, Units.val_zpow_eq_zpow_val]
      rw [hc, hcd] at h0; exact h0
  have hyE_eq : ∀ v : P, (Matrix.of fun a1 b1 => incR v (y a1 b1)) = TcV.T w (tE v) := fun v => by
    ext a1 b1; by_cases hab : a1 = b1
    · subst hab; simp only [Matrix.of_apply, y, TcV.T, Matrix.diagonal_apply_eq]
      change (Units.map ((incR v).comp L.val.toRingHom).toMonoidHom (TcV.ev t (w a1))).val =
        (TcV.ev (tE v) (w a1)).val
      congr 1; unfold TcV.ev; simp [tE, map_prod, map_zpow]
    · simp [y, TcV.T, Matrix.diagonal_apply_ne _ hab]
  have hconj_uE : ∀ v : P, (j v).val * (Matrix.of fun a1 b1 => incR v (y a1 b1)) * (j v).inv = (uE v).val :=
    fun v => by
      haveI := hcharE v
      rw [hyE_eq v, (central_torus_comm_of_eqs p n r hS hmd (hj v) (htE_D v)).eq,
        mul_assoc, (j v).val_inv, mul_one]
  have huE_H : ∀ v : P, uE v ∈ H v := fun v => by
    haveI := hcharE v
    refine (hH v (uE v)).mpr ⟨huE_eqs v, ?_⟩
    have h1 : (j v).inv * (uE v).val * (j v).val = TcV.T w (tE v) := by
      change (j v).inv * TcV.T w (tE v) * (j v).val = TcV.T w (tE v)
      rw [mul_assoc, ← (central_torus_comm_of_eqs p n r hS hmd (hj v) (htE_D v)).eq,
        ← mul_assoc, (j v).inv_val, one_mul]
    rw [h1, ← hyE_eq v]; exact subset_closure ⟨y, hy_sep, hy_fix, fun _ _ => rfl⟩
  exact ⟨hy_sep, hy_fix, htE_D, hconj_uE, huE_H⟩

lemma val_blk_eq_aux {n r : ℕ} {E0 Γ0 : Type} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (w : Fin n → TcV.X r) (D : Finset (TcV.X r × TcV.X r))
    (aM : Matrix (Fin n) (Fin n) E0) (t0 : Fin r → E0ˣ)
    (ha_T : aM = TcV.T w t0) (ht0_D : ∀ d' ∈ D, TcV.ev t0 d'.1 = 1)
    {i j0 : Fin n} (hq : w i - w j0 ∈ qSat D) :
    Valued.v (aM j0 j0) = Valued.v (aM i i) := by
  obtain ⟨k, hk_pos, hk_mem⟩ := qSat_torsion_multiple D hq
  have hpow1 : TcV.ev t0 (k • (w i - w j0)) = 1 :=
    AddSubgroup.closure_induction (fun _ ⟨d', hd', hdeq⟩ => hdeq ▸ ht0_D d' hd')
      (by simp [TcV.ev])
      (fun x y _ _ hx hy => by
        have : TcV.ev t0 (x + y) = TcV.ev t0 x * TcV.ev t0 y := by
          unfold TcV.ev; simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        rw [this, hx, hy, mul_one])
      (fun x _ hx => by
        have : TcV.ev t0 (-x) = (TcV.ev t0 x)⁻¹ := by
          unfold TcV.ev; simp_rw [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
        rw [this, hx, inv_one]) hk_mem
  have heq_k : (TcV.ev t0 (w i)) ^ k = (TcV.ev t0 (w j0)) ^ k := by
    have h1 : TcV.ev t0 (k • (w i - w j0)) = (TcV.ev t0 (w i) * (TcV.ev t0 (w j0))⁻¹) ^ k := by
      unfold TcV.ev
      have heq_f : ∀ l : Fin r, t0 l ^ (k • (w i - w j0)) l = (t0 l ^ w i l * (t0 l ^ w j0 l)⁻¹) ^ k := fun l => by
        change t0 l ^ ((k : ℤ) * (w i l - w j0 l)) = _
        rw [mul_comm, zpow_mul, zpow_natCast, zpow_sub]
      rw [Finset.prod_congr rfl fun l _ => heq_f l, Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [h1] at hpow1
    exact mul_inv_eq_one.mp (by rwa [mul_pow, inv_pow] at hpow1)
  have hvk : Valued.v (TcV.ev t0 (w i)).val ^ k = Valued.v (TcV.ev t0 (w j0)).val ^ k := by
    rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, heq_k]
  rw [ha_T, TcV.T, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (pow_lt_pow_left₀ h (zero_le') hk_pos.ne').ne hvk.symm
  · exact (pow_lt_pow_left₀ h (zero_le') hk_pos.ne').ne hvk

open Classical in
lemma local_sum_fib_aux {n : ℕ} {F kF L kL : Type}
    [Field F] [Field kF] [Field L] [Field kL]
    [Algebra kF F] [Algebra (RatFunc kF) F] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    [Algebra kL L] [Algebra (RatFunc kL) L]
    (hkF : IsGlobalFunctionField kF F) (hkL : IsGlobalFunctionField kL L)
    (placeToF : GlobalFunctionFieldPlace kL L → {v : ValuationSubring F // IsDiscreteValuationRing v})
    (hplace_val : ∀ wP, (placeToF wP).val = wP.valSubring.comap (algebraMap F L))
    (v : {v : ValuationSubring F // IsDiscreteValuationRing v})
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0]
    (hw0_comap : w0.comap (algebraMap F L) = v.val)
    (dKL e_v f_v : ℕ)
    (hv_comap_g : ∀ g : L ≃ₐ[F] L,
      letI := (dvr_comap_algEquiv v.val w0 hw0_comap g).1
      (placeEquiv hkL ⟨w0.comap g.toRingHom, inferInstance⟩).valSubring.comap (algebraMap F L) = v.val)
    (hv_fib : ∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
      (Finset.univ.filter fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = w.valSubring).card = e_v * f_v)
    (hv_deg : ∀ w : GlobalFunctionFieldPlace kL L, w.valSubring.comap (algebraMap F L) = v.val →
      dKL * w.degree = f_v * (placeEquiv hkF v).degree)
    (hfib_fin : {wP : GlobalFunctionFieldPlace kL L | placeToF wP = v}.Finite)
    (σL : (L ≃ₐ[F] L) →* Equiv.Perm (Fin n)) (i : Fin n)
    (divV : GlobalFunctionFieldPlace kL L → ℤ) (f_v_ord : Fin n → ℤ)
    (hdiv_indep : ∀ (wP : GlobalFunctionFieldPlace kL L) (g : L ≃ₐ[F] L),
      placeToF wP = v → w0.comap g.toRingHom = wP.valSubring → divV wP = f_v_ord (σL g i)) :
    (e_v : ℤ) * (dKL : ℤ) * (∑ wP ∈ hfib_fin.toFinset, (wP.degree : ℤ) * divV wP) =
      ((placeEquiv hkF v).degree : ℤ) * ∑ g : L ≃ₐ[F] L, f_v_ord (σL g i) := by
  rw [Finset.mul_sum]
  have hstep1 : ∀ wP ∈ hfib_fin.toFinset,
      (e_v : ℤ) * (dKL : ℤ) * ((wP.degree : ℤ) * divV wP) =
      ((placeEquiv hkF v).degree : ℤ) *
        ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = wP.valSubring),
          f_v_ord (σL g i) := fun wP hwP => by
    have hwv : placeToF wP = v := hfib_fin.mem_toFinset.mp hwP
    have hwc : wP.valSubring.comap (algebraMap F L) = v.val :=
      (hplace_val wP).symm.trans (congrArg Subtype.val hwv)
    have hdeg_z : (dKL : ℤ) * (wP.degree : ℤ) = (f_v : ℤ) * ((placeEquiv hkF v).degree : ℤ) := by
      exact_mod_cast hv_deg wP hwc
    have hcard_z : ((Finset.univ.filter fun g : L ≃ₐ[F] L =>
        w0.comap g.toRingHom = wP.valSubring).card : ℤ) = (e_v : ℤ) * (f_v : ℤ) := by
      exact_mod_cast hv_fib wP hwc
    have hsum_c : ∑ g ∈ Finset.univ.filter (fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = wP.valSubring),
        f_v_ord (σL g i) =
        ((Finset.univ.filter fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = wP.valSubring).card : ℤ) *
          divV wP := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun g hg => (hdiv_indep wP g hwv (Finset.mem_filter.mp hg).2).symm
    rw [hsum_c, hcard_z]
    calc (e_v : ℤ) * (dKL : ℤ) * ((wP.degree : ℤ) * divV wP)
        = (e_v : ℤ) * ((dKL : ℤ) * (wP.degree : ℤ)) * divV wP := by ring
      _ = (e_v : ℤ) * ((f_v : ℤ) * ((placeEquiv hkF v).degree : ℤ)) * divV wP := by rw [hdeg_z]
      _ = ((placeEquiv hkF v).degree : ℤ) * ((e_v : ℤ) * (f_v : ℤ) * divV wP) := by ring
  rw [Finset.sum_congr rfl hstep1, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_biUnion]
  · have huniv : hfib_fin.toFinset.biUnion (fun wP =>
        Finset.univ.filter fun g : L ≃ₐ[F] L => w0.comap g.toRingHom = wP.valSubring) = Finset.univ := by
      ext g; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      haveI := (dvr_comap_algEquiv v.val w0 hw0_comap g).1
      let wgP : GlobalFunctionFieldPlace kL L := placeEquiv hkL ⟨w0.comap g.toRingHom, inferInstance⟩
      exact ⟨wgP, hfib_fin.mem_toFinset.mpr (Subtype.ext ((hplace_val wgP).trans (hv_comap_g g))), rfl⟩
    rw [huniv]
  · intro w1 _ w2 _ hne
    exact Finset.disjoint_left.mpr fun g h1 h2 => hne
      (GlobalFunctionFieldPlace.ext_valSubring
        ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))

lemma weighted_sum_partition_aux {P Q : Type} (placeToF : Q → P)
    (d : Q →₀ ℤ) (degQ : Q → ℤ) (S_bad : Finset P)
    (hfib_fin : ∀ v : P, {wP : Q | placeToF wP = v}.Finite)
    (hsupp : ∀ wP : Q, d wP ≠ 0 → placeToF wP ∈ S_bad) :
    (∑ wP ∈ d.support, degQ wP * d wP) =
      ∑ v ∈ S_bad, ∑ wP ∈ (hfib_fin v).toFinset, degQ wP * d wP := by
  classical
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_subset ?_ fun wP _ hwP => ?_
    · intro wP hwP
      exact Finset.mem_biUnion.mpr ⟨placeToF wP, hsupp wP (Finsupp.mem_support_iff.mp hwP),
        (hfib_fin _).mem_toFinset.mpr rfl⟩
    · rw [Finsupp.notMem_support_iff.mp hwP, mul_zero]
  · intro v1 _ v2 _ hne
    exact Finset.disjoint_left.mpr fun wP h1 h2 => hne
      (((hfib_fin v1).mem_toFinset.mp h1).symm.trans ((hfib_fin v2).mem_toFinset.mp h2))

lemma valOrdAt_eq_of_val_eq {E0 Γ0 : Type*} [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    {γ : Γ0} (hγ_pos : 0 < γ) (hγ_lt1 : γ < 1) {x y : E0}
    (hxy : Valued.v x = Valued.v y) (hy : ∃ m : ℤ, Valued.v y = γ ^ m) :
    valOrdAt γ x = valOrdAt γ y := by
  obtain ⟨m, hm⟩ := hy
  rw [valOrdAt_spec hγ_pos hγ_lt1 (hxy.trans hm), valOrdAt_spec hγ_pos hγ_lt1 hm]

lemma block_det_gal_aux {p n r : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [CharP (AlgebraicClosure F) p]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (d : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) → G)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (blk : Fin n → Finset (Fin n))
    (hblk_mem : ∀ i j0, j0 ∈ blk i ↔ w i - w j0 ∈ qSat D)
    (hblk_inv : ∀ (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (i j0 : Fin n),
      σ g j0 ∈ blk (σ g i) ↔ j0 ∈ blk i)
    (hblk_eq : ∀ i j0, j0 ∈ blk i → blk j0 = blk i)
    (y : Matrix (Fin n) (Fin n) (AlgebraicClosure F))
    (hfix : ∀ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      (d g).val.val * (Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))) * (d g).val.inv = y)
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (i : Fin n) :
    (y.submatrix (Subtype.val : blk (σ g i) → Fin n) Subtype.val).det =
      g ((y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det) := by
  let B := AlgebraicClosure F
  have hdg_blk : ∀ a b, a ∈ blk (σ g i) → b ∉ blk (σ g i) → (d g).val.val a b = 0 :=
    fun a b ha hb => entry_zero_of_not_qSat p n r hS hmd
      (fun hq => hb ((hblk_eq (σ g i) a ha).symm ▸ (hblk_mem a b).mpr hq))
      ((hS _).mp (d g).property)
  let M : Matrix (Fin n) (Fin n) B := Matrix.of fun a b => g (y (σ g⁻¹ a) (σ g⁻¹ b))
  have h1 := congrArg (fun X : Matrix (Fin n) (Fin n) B =>
    (X.submatrix (Subtype.val : blk (σ g i) → Fin n) Subtype.val).det) (hfix g)
  let subB : Matrix (Fin n) (Fin n) B → Matrix (blk (σ g i)) (blk (σ g i)) B :=
    fun X => X.submatrix Subtype.val Subtype.val
  have hM_sub : ∀ (a b : Fin n) (ha : a ∈ blk (σ g i)) (hb : b ∈ blk (σ g i)),
      (((d g).val.val * M) * (d g).val.inv) a b =
      (subB (d g).val.val * subB M * subB (d g).val.inv) ⟨a, ha⟩ ⟨b, hb⟩ :=
    fun a b ha hb => by
      simp only [subB, Matrix.mul_apply, Matrix.submatrix_apply]
      have hd_inv : ∀ k, k ∉ blk (σ g i) → (d g).val.inv k b = 0 := fun k hk =>
        entry_zero_of_not_qSat p n r hS hmd
          (fun hq => hk ((hblk_mem (σ g i) k).mpr (by
            have h1 := (qSat D).add_mem ((hblk_mem (σ g i) b).mp hb) ((qSat D).neg_mem hq)
            simpa [sub_add_sub_cancel] using h1)))
          ((hS _).mp (G.inv_mem (d g).property))
      rw [← Finset.sum_subset (Finset.subset_univ (blk (σ g i)))
        (fun k _ hk => by rw [hd_inv k hk, mul_zero])]
      rw [← Finset.sum_coe_sort (blk (σ g i))]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [← Finset.sum_subset (Finset.subset_univ (blk (σ g i)))
        (fun l _ hl => by rw [hdg_blk a l ha hl, zero_mul])]
      rw [← Finset.sum_coe_sort (blk (σ g i))]
  have hsub_eq : subB (((d g).val.val * M) * (d g).val.inv) =
      subB (d g).val.val * subB M * subB (d g).val.inv := by
    ext ⟨a, ha⟩ ⟨b, hb⟩; exact hM_sub a b ha hb
  change (subB (((d g).val.val * M) * (d g).val.inv)).det = _ at h1
  rw [hsub_eq, Matrix.det_mul, Matrix.det_mul] at h1
  have hcan : (subB (d g).val.val).det * (subB (d g).val.inv).det = 1 := by
    rw [← Matrix.det_mul, ← block_submatrix_mul (blk (σ g i)) hdg_blk, (d g).val.val_inv]
    change (subB (1 : Matrix (Fin n) (Fin n) B)).det = 1
    rw [show subB (1 : Matrix (Fin n) (Fin n) B) = 1 by
      ext ⟨a, _⟩ ⟨b, _⟩; simp [subB, Matrix.one_apply]]
    exact Matrix.det_one
  rw [show (subB (d g).val.val).det * (subB M).det * (subB (d g).val.inv).det =
      ((subB (d g).val.val).det * (subB (d g).val.inv).det) * (subB M).det by ring,
    hcan, one_mul] at h1
  let eB : blk i ≃ blk (σ g i) :=
    { toFun := fun a => ⟨σ g a.val, (hblk_inv g i a.val).mpr a.property⟩
      invFun := fun b => ⟨σ g⁻¹ b.val, (hblk_inv g i (σ g⁻¹ b.val)).mp
        (by simp [show σ g (σ g⁻¹ b.val) = b.val by simp])⟩
      left_inv := fun a => Subtype.ext (by simp)
      right_inv := fun b => Subtype.ext (by simp) }
  have hdetM : (subB M).det =
      ((y.map g.toRingHom).submatrix (Subtype.val : blk i → Fin n) Subtype.val).det := by
    have : (subB M).submatrix eB eB =
        (y.map g.toRingHom).submatrix (Subtype.val : blk i → Fin n) Subtype.val := by
      ext a b; simp [subB, M, eB, map_inv]
    rw [← this]
    exact (Matrix.det_reindex_self eB.symm (subB M)).symm
  rw [hdetM] at h1
  rw [← h1, show g (y.submatrix Subtype.val Subtype.val).det =
    g.toRingHom (y.submatrix Subtype.val Subtype.val).det from rfl, RingHom.map_det]
  rfl

lemma qSat_sigma_comb_aux {p n r : ℕ} [Fact p.Prime]
    {F : Type} [Field F] [Algebra (RatFunc (ZMod p)) F] [CharP (AlgebraicClosure F) p]
    {S : Set (MvPolynomial (Bool × Fin n × Fin n) ℤ)}
    {w : Fin n → TcV.X r} {D : Finset (TcV.X r × TcV.X r)}
    {G : Subgroup (Matrix (Fin n) (Fin n) (AlgebraicClosure F))ˣ}
    (hS : ∀ g, g ∈ G ↔ ∀ q ∈ S,
      eval₂ (Int.castRingHom (AlgebraicClosure F)) (cdMat g.val g.inv) q = 0)
    (hmd : RPar.Roots.Shape G w D)
    (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* Equiv.Perm (Fin n))
    (hσ_G : ∀ g, ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ g i) (σ g j) = x.val i j)
    (e : Fin n → ℤ)
    (he : (∑ i : Fin n, e i • w i) ∈
      AddSubgroup.closure ((fun d' => d'.1) '' (D : Set (TcV.X r × TcV.X r))))
    (g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    (∑ i : Fin n, e i • w (σ g i)) ∈ qSat D := by
  let B := AlgebraicClosure F
  let qF : Fˣ := Units.mk0 (algebraMap (RatFunc (ZMod p)) F RatFunc.X)
    ((map_ne_zero _).mpr RatFunc.X_ne_zero)
  let qB : Bˣ := Units.map (algebraMap F B).toMonoidHom qF
  have hqB_inj : Function.Injective (fun m : ℤ => qB ^ m) := fun m1 m2 hm => by
    by_contra hne
    have h1 : qB ^ (m1 - m2) = 1 := by
      change qB ^ m1 = qB ^ m2 at hm
      rw [sub_eq_add_neg, zpow_add, zpow_neg, hm, mul_inv_cancel]
    have h2 : qF ^ (m1 - m2) = 1 := by
      apply Units.ext; apply (algebraMap F B).injective
      have := congrArg Units.val h1
      simpa [qB, map_zpow₀, Units.val_zpow_eq_zpow_val] using this
    set m := m1 - m2 with hm_def
    have hmn : m ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨k, hk_pos, h3⟩ : ∃ k : ℕ, 0 < k ∧ (RatFunc.X : RatFunc (ZMod p)) ^ k = 1 := by
      refine ⟨m.natAbs, Int.natAbs_pos.mpr hmn, ?_⟩
      apply (algebraMap (RatFunc (ZMod p)) F).injective
      rw [map_pow, map_one]
      have hv : qF.val ^ m = 1 := by simpa [Units.val_zpow_eq_zpow_val] using congrArg Units.val h2
      rcases Int.natAbs_eq m with hn | hn
      · rw [hn, zpow_natCast] at hv; exact hv
      · rw [hn, zpow_neg, zpow_natCast, inv_eq_one] at hv; exact hv
    have h4 : (Polynomial.X : Polynomial (ZMod p)) ^ k = 1 :=
      IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
        (by simpa [RatFunc.algebraMap_X] using h3)
    have := congrArg Polynomial.natDegree h4
    simp at this; omega
  intro e' he'D
  let t0 : Fin r → Bˣ := fun l => qB ^ e' (Pi.single l 1)
  have hprod_zpow : ∀ {α : Type} (s : Finset α) (f : α → ℤ),
      ∏ l ∈ s, qB ^ f l = qB ^ ∑ l ∈ s, f l := fun s f => by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add, ih]
  have hev_t0 : ∀ x : TcV.X r, TcV.ev t0 x = qB ^ e' x := fun x => by
    have hx : x = ∑ l : Fin r, x l • Pi.single l (1 : ℤ) := by
      funext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    unfold TcV.ev
    refine Eq.trans ?_ (hprod_zpow Finset.univ (fun l => e' (x l • Pi.single l (1 : ℤ))))
    refine Finset.prod_congr rfl fun l _ => by
      dsimp only [t0]; rw [← zpow_mul, map_zsmul, smul_eq_mul, mul_comm]
  obtain ⟨z, hzG, hz_val⟩ := hmd.2.2.2.2.1 t0
  have hz_cent : (⟨z, hzG⟩ : G) ∈ Subgroup.center G :=
    Subgroup.mem_center_iff.mpr fun ⟨x, hx⟩ => Subtype.ext (Units.ext
      (hz_val ▸ central_torus_comm_of_eqs p n r hS hmd ((hS x).mp hx)
        (fun d' hd' => by rw [hev_t0, he'D d' hd', zpow_zero])).eq)
  obtain ⟨y, hyG, hy_eq⟩ := hσ_G g⁻¹ z hzG
  have hy_cent : (⟨y, hyG⟩ : G) ∈ Subgroup.center G :=
    Subgroup.mem_center_iff.mpr fun ⟨u, hu⟩ => Subtype.ext (Units.ext <| by
      obtain ⟨u', hu'G, hu'_eq⟩ := hσ_G g u hu
      have hc := congrArg (fun a0 : G => a0.val.val) (Subgroup.mem_center_iff.mp hz_cent ⟨u', hu'G⟩)
      ext a1 c1
      have h1 := congrArg (fun M : Matrix (Fin n) (Fin n) B => M (σ g a1) (σ g c1)) hc
      change (u'.val * z.val) (σ g a1) (σ g c1) = (z.val * u'.val) (σ g a1) (σ g c1) at h1
      change (u.val * y.val) a1 c1 = (y.val * u.val) a1 c1
      simp only [Matrix.mul_apply] at h1 ⊢
      rw [(Equiv.sum_comp (σ g) (fun k => u'.val (σ g a1) k * z.val k (σ g c1))).symm,
        (Equiv.sum_comp (σ g) (fun k => z.val (σ g a1) k * u'.val k (σ g c1))).symm] at h1
      have hy_v : ∀ a2 a3, y.val a2 a3 = z.val (σ g a2) (σ g a3) := fun a2 a3 => by
        have := hy_eq (σ g a2) (σ g a3)
        simpa [show σ g⁻¹ (σ g a2) = a2 by simp, show σ g⁻¹ (σ g a3) = a3 by simp] using this
      simpa [hu'_eq, hy_v] using h1)
  obtain ⟨t1, hy_T, ht1_D⟩ := (center_iff_torus hmd ⟨y, hyG⟩).mp hy_cent
  have ht1_eq : ∀ a1 : Fin n, TcV.ev t1 (w a1) = qB ^ e' (w (σ g a1)) := fun a1 => by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) B => M a1 a1) hy_T
    have hy_v : y.val a1 a1 = z.val (σ g a1) (σ g a1) := by
      have := hy_eq (σ g a1) (σ g a1); simpa [show σ g⁻¹ (σ g a1) = a1 by simp] using this
    rw [hy_v, hz_val, TcV.T, TcV.T, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
    exact (Units.ext h).symm.trans (hev_t0 _)
  have ht1_Q : TcV.ev t1 (∑ i : Fin n, e i • w i) = 1 :=
    AddSubgroup.closure_induction (fun _ ⟨d', hd', hdeq⟩ => hdeq ▸ ht1_D d' hd') (by simp [TcV.ev])
      (fun x1 x2 _ _ hx1 hx2 => by
        have : TcV.ev t1 (x1 + x2) = TcV.ev t1 x1 * TcV.ev t1 x2 := by
          unfold TcV.ev; simp_rw [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        rw [this, hx1, hx2, mul_one])
      (fun x1 _ hx1 => by
        have : TcV.ev t1 (-x1) = (TcV.ev t1 x1)⁻¹ := by
          unfold TcV.ev; simp_rw [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]
        rw [this, hx1, inv_one]) he
  have ht1_sum : TcV.ev t1 (∑ i : Fin n, e i • w i) = ∏ i : Fin n, TcV.ev t1 (w i) ^ e i := by
    have hpz : ∀ (t : Finset (Fin r)) (f : Fin r → Bˣ) (m : ℤ),
        (∏ l ∈ t, f l) ^ m = ∏ l ∈ t, f l ^ m := fun t f m => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x t hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, mul_zpow, ih]
    have hps : ∀ (t : Finset (Fin n)) (x : Bˣ) (f : Fin n → ℤ),
        ∏ i ∈ t, x ^ f i = x ^ ∑ i ∈ t, f i := fun t x f => by
      induction t using Finset.induction_on with
      | empty => simp
      | @insert x0 t hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add, ih]
    unfold TcV.ev; simp_rw [hpz, ← zpow_mul]; rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun l _ => by
      rw [hps]; congr 1
      rw [show (∑ i : Fin n, e i • w i) l = ∑ i : Fin n, e i * w i l by
        simp [Finset.sum_apply]]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [ht1_sum] at ht1_Q
  have hq_eq : qB ^ e' (∑ i : Fin n, e i • w (σ g i)) = qB ^ (0 : ℤ) := by
    rw [zpow_zero, ← ht1_Q, map_sum]
    refine Eq.trans (hprod_zpow Finset.univ (fun i => e' (e i • w (σ g i)))).symm ?_
    refine Finset.prod_congr rfl fun i _ => by
      rw [ht1_eq i, ← zpow_mul, map_zsmul, smul_eq_mul, mul_comm]
  exact hqB_inj hq_eq

lemma val_stab_aux {n r : ℕ} {F E0 Γ0 : Type} [Field F] [Field E0]
    [LinearOrderedCommGroupWithZero Γ0] [Valued E0 Γ0]
    (w : Fin n → TcV.X r) (blk : Fin n → Finset (Fin n))
    (hblk_ne : ∀ i, (blk i).Nonempty)
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L] [IsGalois F L]
    (w0 : ValuationSubring L) [IsDiscreteValuationRing w0]
    (incR : AlgebraicClosure F →+* E0) (γL : Γ0)
    (hval_L : ∀ x : Lˣ, Valued.v (incR x.val.val) = γL ^ LB4Liuxiv.DiscreteValuationOrder.ord w0.valuation x)
    (aM : Matrix (Fin n) (Fin n) E0) (t0 : Fin r → E0ˣ) (ha_T : aM = TcV.T w t0)
    (hval_blk : ∀ i0 j0, j0 ∈ blk i0 → Valued.v (aM j0 j0) = Valued.v (aM i0 i0))
    (P_y : Matrix (Fin n) (Fin n) (AlgebraicClosure F) → Prop)
    (ha_lc : aM ∈ closure {M | ∃ y, P_y y ∧ ∀ a b, M a b = incR (y a b)})
    (hP_sep : ∀ y, P_y y → ∀ a b, IsSeparable F (y a b))
    (gL : L ≃ₐ[F] L) (hgL : w0.comap gL.toRingHom = w0)
    (gB : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hgB_comm : ∀ x : L, gB x.val = (gL x).val)
    (i j : Fin n) (hcard_blk : (blk j).card = (blk i).card)
    (hdet_fix : ∀ y, P_y y →
      (y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det ∈ L)
    (hdet_gal : ∀ y, P_y y →
      (y.submatrix (Subtype.val : blk j → Fin n) Subtype.val).det =
      gB ((y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det)) :
    Valued.v (aM j j) = Valued.v (aM i i) := by
  have hdet_a : ∀ i0 : Fin n,
      Valued.v ((aM.submatrix (Subtype.val : blk i0 → Fin n) Subtype.val).det) =
      Valued.v (aM i0 i0) ^ (blk i0).card := fun i0 =>
    diag_submatrix_det_val aM (blk i0) (fun k => (TcV.ev t0 (w k)).val)
      ha_T (Valued.v (aM i0 i0)) fun j0 hj0 => by
        have hb := hval_blk i0 j0 hj0
        have hd : aM j0 j0 = (TcV.ev t0 (w j0)).val := by
          rw [ha_T, TcV.T, Matrix.diagonal_apply_eq]
        rwa [hd] at hb
  let d1_a := (aM.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det
  let d2_a := (aM.submatrix (Subtype.val : blk j → Fin n) Subtype.val).det
  have hd1_ne : d1_a ≠ 0 := by
    intro h0; have hd := hdet_a i; change Valued.v d1_a = _ at hd; rw [h0, map_zero] at hd
    have hpos : 0 < Valued.v (aM i i) := by
      rw [ha_T, TcV.T, Matrix.diagonal_apply_eq]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (TcV.ev t0 (w i)).ne_zero)
    exact (pow_pos hpos _).ne' hd.symm
  have hd2_ne : d2_a ≠ 0 := by
    intro h0; have hd := hdet_a j; change Valued.v d2_a = _ at hd; rw [h0, map_zero] at hd
    have hpos : 0 < Valued.v (aM j j) := by
      rw [ha_T, TcV.T, Matrix.diagonal_apply_eq]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (TcV.ev t0 (w j)).ne_zero)
    exact (pow_pos hpos _).ne' hd.symm
  have hU := (isOpen_block_det_ball (blk i) d1_a hd1_ne).inter
    (isOpen_block_det_ball (blk j) d2_a hd2_ne)
  obtain ⟨M, ⟨hM1, hM2⟩, y, hPy, hMy⟩ := mem_closure_iff.mp ha_lc _ hU
    ⟨by change Valued.v (d1_a - d1_a) < Valued.v d1_a; rw [sub_self, map_zero]
        exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hd1_ne),
     by change Valued.v (d2_a - d2_a) < Valued.v d2_a; rw [sub_self, map_zero]
        exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hd2_ne)⟩
  have hdetM_eq : ∀ i0 : Fin n,
      (M.submatrix (Subtype.val : blk i0 → Fin n) Subtype.val).det =
      incR (y.submatrix (Subtype.val : blk i0 → Fin n) Subtype.val).det := fun i0 => by
    rw [RingHom.map_det]; congr 1; ext a0 b0; exact hMy a0.val b0.val
  have hv1 : Valued.v (incR (y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det) = Valued.v d1_a := by
    change Valued.v ((M.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det - d1_a) < Valued.v d1_a at hM1
    rw [← hdetM_eq i]; simpa [sub_add_cancel] using val_add_eq_right Valued.v hM1
  have hv2 : Valued.v (incR (y.submatrix (Subtype.val : blk j → Fin n) Subtype.val).det) = Valued.v d2_a := by
    change Valued.v ((M.submatrix (Subtype.val : blk j → Fin n) Subtype.val).det - d2_a) < Valued.v d2_a at hM2
    rw [← hdetM_eq j]; simpa [sub_add_cancel] using val_add_eq_right Valued.v hM2
  have hdet_y_L := hdet_fix y hPy
  have hdet_ne : (⟨(y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det, hdet_y_L⟩ : L) ≠ 0 := by
    intro h0; have : (y.submatrix Subtype.val Subtype.val).det = 0 := congrArg Subtype.val h0
    rw [this, map_zero, map_zero] at hv1
    exact (Valuation.ne_zero_iff _).mpr hd1_ne hv1.symm
  let zL : L := ⟨(y.submatrix (Subtype.val : blk i → Fin n) Subtype.val).det, hdet_y_L⟩
  let zU : Lˣ := Units.mk0 zL hdet_ne
  have hgal_val : Valued.v (incR (gL zL).val) = Valued.v (incR zL.val) := by
    change Valued.v (incR (Units.map gL.toRingHom.toMonoidHom zU).val.val) = Valued.v (incR zU.val.val)
    rw [hval_L (Units.map gL.toRingHom.toMonoidHom zU), hval_L zU]
    exact congrArg (γL ^ ·) (ord_map_eq_of_comap_eq w0 gL.toRingEquiv hgL zU)
  have hpow_eq : Valued.v (aM j j) ^ (blk i).card = Valued.v (aM i i) ^ (blk i).card :=
    calc Valued.v (aM j j) ^ (blk i).card
        = Valued.v (aM j j) ^ (blk j).card := by rw [hcard_blk]
      _ = Valued.v d2_a := (hdet_a j).symm
      _ = Valued.v (incR (y.submatrix (Subtype.val : blk j → Fin n) Subtype.val).det) := hv2.symm
      _ = Valued.v (incR (gB zL.val)) := by rw [hdet_gal y hPy]
      _ = Valued.v (incR (gL zL).val) := by rw [hgB_comm zL]
      _ = Valued.v (incR zL.val) := hgal_val
      _ = Valued.v d1_a := hv1
      _ = Valued.v (aM i i) ^ (blk i).card := hdet_a i
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (pow_lt_pow_left₀ h (zero_le') (hblk_ne i).card_pos.ne').ne hpow_eq
  · exact (pow_lt_pow_left₀ h (zero_le') (hblk_ne i).card_pos.ne').ne hpow_eq.symm

end CenterDivisors

end ICCDL
