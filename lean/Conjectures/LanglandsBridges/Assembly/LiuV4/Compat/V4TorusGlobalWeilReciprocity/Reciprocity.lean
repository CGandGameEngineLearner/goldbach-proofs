-- Adapted from the community proof Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.Reciprocity in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob b1c47c84ab8a93c591550d9185beb06a62195ce4.
-- Import paths point to the compatible assembly copies. Liuxiv is named LB4Liuxiv to keep the two degree constructions distinct.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Degree
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4TorusGlobalWeilReciprocity.Tsen
import Conjectures.LanglandsBridges.V4TorusGlobalWeilReciprocity.SumLaw
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.Tactic.FieldSimp
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.Tactic.LinearCombination

-- GeomField
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime]
  [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

-- Every subfield of E containing the algebraic constants is a C₁ field.
set_option maxHeartbeats 900000 in
theorem geom_c1 {A : Type} [Field A] (j : A →+* AlgebraicClosure F)
    (hj : ∀ x, IsConst p x → ∃ y, j y = x) : IsQuasiAlgClosed A := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  let : CharP A p := j.charP j.injective p
  let : Algebra (ZMod p) F := ZMod.algebra _ _
  let : Algebra (ZMod p) A := ZMod.algebra _ _
  let : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra _ _
  let : Algebra A (AlgebraicClosure F) := j.toAlgebra
  let e : AlgebraicClosure (ZMod p) →ₐ[ZMod p] AlgebraicClosure F := IsAlgClosed.lift
  have hex (x : AlgebraicClosure (ZMod p)) : ∃ y, j y = e x := by
    apply hj
    let S := IntermediateField.adjoin (ZMod p) ({x} : Set (AlgebraicClosure (ZMod p)))
    have : FiniteDimensional (ZMod p) S := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : Finite S := Module.finite_of_finite (ZMod p)
    let : Fintype S := Fintype.ofFinite S
    refine ⟨Module.finrank (ZMod p) S,Module.finrank_pos,?_⟩
    rw [← map_pow,FiniteField.pow_finrank_eq_card p S]
    exact congrArg e (congrArg Subtype.val (FiniteField.pow_card (⟨x,mem_adjoin_simple_self _ _⟩ : S)))
  choose u hu using hex
  let f : AlgebraicClosure (ZMod p) →+* A :=
    { toFun := u
      map_zero' := j.injective (by rw [hu,map_zero,map_zero])
      map_one' := j.injective (by rw [hu,map_one,map_one])
      map_add' := fun a b => j.injective (by rw [hu,map_add,map_add,hu,hu])
      map_mul' := fun a b => j.injective (by rw [hu,map_mul,map_mul,hu,hu]) }
  let : Algebra (AlgebraicClosure (ZMod p)) A := f.toAlgebra
  apply IsQuasiAlgClosed.of_trdeg_le_one (AlgebraicClosure (ZMod p))
  have ht : Algebra.trdeg (ZMod p) (AlgebraicClosure F) = 1 := by
    have : Algebra.IsAlgebraic (Polynomial (ZMod p)) (RatFunc (ZMod p)) :=
      IsLocalization.isAlgebraic _ (nonZeroDivisors (Polynomial (ZMod p)))
    rw [← trdeg_add_eq (ZMod p) F,trdeg_eq_zero (R := F),add_zero,
      ← trdeg_add_eq (ZMod p) (RatFunc (ZMod p)),trdeg_eq_zero (R := RatFunc (ZMod p)),add_zero,
      ← trdeg_add_eq (ZMod p) (Polynomial (ZMod p)),trdeg_eq_zero (R := Polynomial (ZMod p)),add_zero,
      Polynomial.trdeg_of_isDomain]
  rw [← trdeg_add_eq (ZMod p) A,← trdeg_add_eq (ZMod p) (AlgebraicClosure (ZMod p)) (A := A),
    trdeg_eq_zero (R := ZMod p) (A := AlgebraicClosure (ZMod p)),zero_add] at ht
  exact le_trans le_self_add ht.le

omit [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] [Fact p.Prime] in
theorem stable_const (g : Aut F) (x : AlgebraicClosure F) (hx : IsConst p x) :
    IsConst p (g x) := by
  obtain ⟨i,hi,e⟩ := hx
  exact ⟨i,hi,by rw [← map_pow,e]⟩

def geoGroup (p : ℕ) (F : Type) [Field F] : Subgroup (Aut F) where
  carrier := Geometric p F
  one_mem' := geom_one F p
  mul_mem' := by
    intro a b ha hb x hx
    change a (b x) = x
    rw [hb x hx,ha x hx]
  inv_mem' := by
    intro a ha x hx
    change a.symm x = _
    exact a.symm_apply_eq.mpr (ha x hx).symm

def bigConsts (p : ℕ) (F : Type) [Field F] : IntermediateField F (AlgebraicClosure F) :=
  IntermediateField.adjoin F {x | IsConst p x}

omit [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] [Fact p.Prime] in
instance bigConsts_normal : Normal F (bigConsts p F) := by
  apply normal_iff_forall_map_le'.mpr
  intro g
  unfold bigConsts
  rw [adjoin_map,adjoin_le_iff]
  rintro _ ⟨x,hx,rfl⟩
  exact subset_adjoin _ _ (stable_const p g x hx)

omit [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] [Fact p.Prime] in
theorem geoGroup_eq : geoGroup p F = (bigConsts p F).fixingSubgroup := by
  ext g
  constructor
  · intro hg
    have hl : g.toAlgHom.comp (bigConsts p F).val = (bigConsts p F).val := by
      apply adjoin_algHom_ext
      exact fun x hx => hg x hx
    exact fun y => DFunLike.congr_fun hl y
  · exact fun hg x hx => hg ⟨x,subset_adjoin _ _ hx⟩

omit [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] in
theorem sep_pow [CharP F p] (x : AlgebraicClosure F) :
    ∃ i, x ^ p ^ (i : ℕ) ∈ separableClosure F (AlgebraicClosure F) := by
  obtain ⟨i,y,hy⟩ := IsPurelyInseparable.pow_mem (separableClosure F (AlgebraicClosure F)) p x
  exact ⟨i,by rw [← hy];exact y.property⟩

omit [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F] in
theorem sep_const [CharP F p] (x : AlgebraicClosure F) (hx : IsConst p x) :
    x ∈ separableClosure F (AlgebraicClosure F) := by
  obtain ⟨i,hi⟩ := sep_pow p x
  obtain ⟨d,hd,e⟩ := hx
  have h (k : ℕ) : x ^ p ^ (k*d) = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,pow_add,pow_mul,ih,e]
  have e' := h i
  have le : i ≤ i*d := Nat.le_mul_of_pos_right i hd
  rw [← Nat.add_sub_of_le le,pow_add,pow_mul] at e'
  exact e' ▸ pow_mem hi (p^(i*d-i))

end
end LB4
end

-- GeoSplit
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] {p : ℕ}
    (R : IntermediateField F (AlgebraicClosure F)) [Normal F R]

def imageGeom (p : ℕ) := (geoGroup p F).map (AlgEquiv.restrictNormalHom R)

theorem image_realize (g : imageGeom R p) :
    ∃ s ∈ Geometric p F, AlgEquiv.restrictNormalHom R s = g.val := g.property

theorem image_finite (T : IntermediateField F (AlgebraicClosure F)) [Normal F T]
    [FiniteDimensional F T] (he : R = bigConsts p F ⊔ T) :
    Finite (imageGeom R p) := by
  choose s hs es using fun g : imageGeom R p => image_realize R g
  apply Finite.of_injective (fun g => AlgEquiv.restrictNormalHom T (s g))
  intro g h e
  have hg : s g ∈ (bigConsts p F).fixingSubgroup := by rw [← geoGroup_eq]; exact hs g
  have hh : s h ∈ (bigConsts p F).fixingSubgroup := by rw [← geoGroup_eq]; exact hs h
  apply Subtype.ext
  rw [← es g,← es h]
  apply (eq_on_iff R (s g) (s h)).mpr
  rw [he,fixingSubgroup_sup]
  exact ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) hh,(eq_on_iff T _ _).mp e⟩

theorem geom_field (p : ℕ) [Fact p.Prime] [CharP F p]
    (L J : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    [IsGalois F L] [FiniteDimensional F J] [Normal F J] :
    ∃ R : IntermediateField F (AlgebraicClosure F), ∃ _ : Normal F R,
      Algebra.IsSeparable F R ∧ L ≤ R ∧ bigConsts p F ≤ R ∧ Finite (imageGeom R p) ∧
      R.fixingSubgroup ≤ J.fixingSubgroup := by
  let T := (L ⊔ J) ⊓ separableClosure F (AlgebraicClosure F)
  let R := bigConsts p F ⊔ T
  have : FiniteDimensional F T :=
    FiniteDimensional.of_injective (inclusion (show T ≤ L ⊔ J from inf_le_left)).toLinearMap
      (inclusion (show T ≤ L ⊔ J from inf_le_left)).injective
  have : Algebra.IsSeparable F R := by
    apply (le_separableClosure_iff F _ _).mp
    exact sup_le (adjoin_le_iff.mpr (fun x hx => sep_const p x hx)) inf_le_right
  refine ⟨R,inferInstance,this,?_,le_sup_left,image_finite R T rfl,?_⟩
  · exact le_sup_of_le_right (le_inf le_sup_left ((le_separableClosure_iff F _ L).mpr inferInstance))
  intro g hg x
  obtain ⟨i,hi⟩ := sep_pow p x.val
  have hu : x.val ^ p ^ i ∈ R := (show T ≤ R from le_sup_right)
    ⟨pow_mem (show x.val ∈ L ⊔ J from (show J ≤ L ⊔ J from le_sup_right) x.property) _,hi⟩
  apply iterateFrobenius_inj (AlgebraicClosure F) p i
  change (g x.val) ^ p ^ i = _
  rw [← map_pow]
  exact hg ⟨_,hu⟩

variable [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]

theorem fixed_c1 [Finite (imageGeom R p)] (hB : bigConsts p F ≤ R) :
    IsQuasiAlgClosed (FixedPoints.subfield (imageGeom R p) R) := by
  let A := FixedPoints.subfield (imageGeom R p) R
  let j := R.val.toRingHom.comp A.subtype
  apply geom_c1 p j
  intro x hx
  let y : R := ⟨x,hB (subset_adjoin _ _ hx)⟩
  have hy : y ∈ A := by
    intro g
    obtain ⟨s,hs,e⟩ := image_realize R g
    change g.val y = y
    rw [← e]
    apply Subtype.ext
    rw [AlgEquiv.restrictNormalHom_apply]
    exact hs x hx
  exact ⟨⟨y,hy⟩,rfl⟩

set_option maxHeartbeats 1700000 in
theorem split_geometric [Finite (imageGeom R p)] (hB : bigConsts p F ≤ R)
    (C : Aut F → Aut F → AlgebraicClosure F)
    (hn : ∀ g h, C g h ≠ 0) (hm : ∀ g h, C g h ∈ R)
    (hc : ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F, ∀ k ∈ Geometric p F,
      g (C h k) * C g (h*k) = C (g*h) k * C g h)
    (hf : ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F, ∀ g' ∈ Geometric p F, ∀ h' ∈ Geometric p F,
      EqualOn R g g' → EqualOn R h h' → C g h = C g' h') :
    ∃ u : Aut F → Rˣ, (∀ g h, EqualOn R g h → u g = u h) ∧
      ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F,
        C g h * (u (g*h)).val.val = g (u h).val.val * (u g).val.val := by
  classical
  let H := imageGeom R p
  let A := FixedPoints.subfield H R
  let : IsQuasiAlgClosed A := fixed_c1 R hB
  let e : H ≃* Gal(R/A) := FixedPoints.toAlgAutMulEquiv H R
  choose s hs es using fun g : H => image_realize R g
  let r (g : Gal(R/A)) := s (e.symm g)
  have hr (g : Gal(R/A)) : r g ∈ Geometric p F := hs _
  have hres (g : Gal(R/A)) (y : R) : (g y).val = r g y.val := by
    have hr' := es (e.symm g)
    rw [← AlgEquiv.restrictNormalHom_apply R (r g) y]
    unfold r
    rw [hr']
    exact congrArg (fun f : Gal(R/A) => (f y).val) (e.apply_symm_apply g).symm
  have hmul (g h : Gal(R/A)) : EqualOn R (r (g*h)) (r g * r h) := by
    unfold EqualOn r
    rw [map_mul (AlgEquiv.restrictNormalHom R),es,es,es,map_mul]
    rfl
  let f (g h : Gal(R/A)) : Rˣ :=
    Units.mk0 ⟨C (r g) (r h),hm _ _⟩ (fun he => hn _ _ (congrArg Subtype.val he))
  have eq (g h k : Gal(R/A)) :
      g (f h k : R) * f g (h*k) = f (g*h) k * f g h := by
    apply Subtype.ext
    rw [IntermediateField.coe_mul,IntermediateField.coe_mul,hres]
    change r g (C (r h) (r k)) * C (r g) (r (h*k)) = C (r (g*h)) (r k) * C (r g) (r h)
    rw [hf _ (hr g) _ (hr (h*k)) _ (hr g) _ ((geoGroup p F).mul_mem (hr h) (hr k))
      rfl (hmul h k),hf _ (hr (g*h)) _ (hr k) _ ((geoGroup p F).mul_mem (hr g) (hr h))
      _ (hr k) (hmul g h) rfl]
    exact hc _ (hr g) _ (hr h) _ (hr k)
  obtain ⟨z,hz⟩ := IsQuasiAlgClosed.exists_eq_of_isCocycle f eq
  let lift (g : Gal(R/F)) : H := if h : g ∈ H then ⟨g,h⟩ else 1
  let i (g : Aut F) := e (lift (AlgEquiv.restrictNormalHom R g))
  have hi (g : Aut F) (hg : g ∈ Geometric p F) : EqualOn R (r (i g)) g := by
    have hm' : AlgEquiv.restrictNormalHom R g ∈ H := ⟨g,hg,rfl⟩
    unfold EqualOn r i
    rw [e.symm_apply_apply,es]
    simp [lift,hm']
  refine ⟨fun g => z (i g),fun g h he => congrArg (fun x => z (e (lift x))) he,?_⟩
  intro g hg h hh
  have mul : i (g*h) = i g * i h := by
    unfold i
    rw [← map_mul,map_mul (AlgEquiv.restrictNormalHom R)]
    congr 1
    have e1 : AlgEquiv.restrictNormalHom R g ∈ H := ⟨g,hg,rfl⟩
    have e2 : AlgEquiv.restrictNormalHom R h ∈ H := ⟨h,hh,rfl⟩
    apply Subtype.ext
    simp [lift,e1,e2,H.mul_mem e1 e2]
  have hg' (y : R) : g y.val = (i g y).val := by
    rw [hres,← AlgEquiv.restrictNormalHom_apply R (r (i g)) y,
      ← AlgEquiv.restrictNormalHom_apply R g y]
    exact congrArg (fun f : Gal(R/F) => (f y).val) (hi g hg).symm
  dsimp only
  rw [mul,hg',← hf _ (hr (i g)) _ (hr (i h)) _ hg _ hh (hi g hg) (hi h hh)]
  have eq' := hz (i g) (i h)
  rw [← div_eq_mul_inv] at eq'
  exact congrArg Subtype.val ((eq_div_iff (z (i g*i h)).ne_zero).mp eq')
end
end LB4
end

-- Transport
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] {p : ℕ} {R : IntermediateField F (AlgebraicClosure F)} [Normal F R]
    {L J : IntermediateField F (AlgebraicClosure F)} [Normal F J]
    {C : Aut F → Aut F → AlgebraicClosure F}

theorem equalOn_mul {a b g h : Aut F} (e : EqualOn R a b) (f : EqualOn R g h) :
    EqualOn R (a*g) (b*h) := by
  unfold EqualOn at *
  rw [map_mul,map_mul,e,f]

theorem equalOn_apply {g h : Aut F} (e : EqualOn R g h) {x : AlgebraicClosure F}
    (hx : x ∈ R) : g x = h x := by
  have eq := congrArg (fun f : Gal(R/F) => (f ⟨x,hx⟩).val) e
  simpa only [AlgEquiv.restrictNormalHom_apply] using eq

theorem hilbert_field {A B : Type} [Field A] [Field B] [Algebra A B] [FiniteDimensional A B]
    (f : Gal(B/A) → Bˣ)
    (h : ∀ g h, (f (g*h)).val = g (f h).val * (f g).val) :
    ∃ z : Bˣ, ∀ g : Gal(B/A), g z.val / z.val = (f g).val := by
  have he : ∀ g h : Gal(B/A), f (g*h) = g • f h * f g := by
    intro g k
    apply Units.ext
    simpa only [AlgEquiv.smul_units_def,Units.val_mul,Units.coe_map,MonoidHom.coe_ofClass] using h g k
  obtain ⟨z,hz⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f he
  refine ⟨z, fun g => ?_⟩
  have e := congrArg Units.val (hz g)
  simpa only [AlgEquiv.smul_units_def,Units.val_div_eq_div_val,Units.coe_map,MonoidHom.coe_ofClass] using e

/-- Hilbert 90 on the geometric image, keeping track of the actual
algebraic field of the trivializing element. -/
theorem geometric_hilbert [Finite (imageGeom R p)]
    (f : Aut F → AlgebraicClosure F)
    (hn : ∀ g ∈ Geometric p F, f g ≠ 0)
    (hm : ∀ g ∈ Geometric p F, f g ∈ R)
    (hf : ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F, EqualOn R g h → f g = f h)
    (hc : ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F, f (g*h) = g (f h) * f g) :
    ∃ z : Rˣ, ∀ g ∈ Geometric p F, g z.val.val / z.val.val = f g := by
  let H := imageGeom R p
  let A := FixedPoints.subfield H R
  let e : H ≃* Gal(R/A) := FixedPoints.toAlgAutMulEquiv H R
  choose s hs es using fun g : H => image_realize R g
  let r (g : Gal(R/A)) := s (e.symm g)
  have hr (g : Gal(R/A)) : r g ∈ Geometric p F := hs _
  have hres (g : Gal(R/A)) (y : R) : (g y).val = r g y.val := by
    have hr' := es (e.symm g)
    rw [← AlgEquiv.restrictNormalHom_apply R (r g) y]
    unfold r
    rw [hr']
    exact congrArg (fun f : Gal(R/A) => (f y).val) (e.apply_symm_apply g).symm
  have hmul (g h : Gal(R/A)) : EqualOn R (r (g*h)) (r g * r h) := by
    unfold EqualOn r
    rw [map_mul (AlgEquiv.restrictNormalHom R),es,es,es,map_mul]
    rfl
  let f' (g : Gal(R/A)) : Rˣ :=
    Units.mk0 ⟨f (r g),hm _ (hr g)⟩ (fun he => hn _ (hr g) (congrArg Subtype.val he))
  have he (g h : Gal(R/A)) : (f' (g*h)).val = g (f' h).val * (f' g).val := by
    apply Subtype.ext
    change f (r (g*h)) = (g (f' h).val).val * f (r g)
    rw [hres,hf _ (hr (g*h)) _ ((geoGroup p F).mul_mem (hr g) (hr h)) (hmul g h)]
    exact hc _ (hr g) _ (hr h)
  obtain ⟨z,hz⟩ := hilbert_field f' he
  refine ⟨z,fun g hg => ?_⟩
  let i := e ⟨AlgEquiv.restrictNormalHom R g,⟨g,hg,rfl⟩⟩
  have hi : EqualOn R (r i) g := by
    unfold EqualOn r i
    rw [e.symm_apply_apply,es]
  have eq := congrArg (fun y : R => y.val) (hz i)
  change (i z.val).val / z.val.val = f (r i) at eq
  rw [hres,hf _ (hr i) _ hg hi,equalOn_apply hi z.val.property] at eq
  exact eq

def congBy (s g : Aut F) := s⁻¹ * g * s

theorem conj_geom (s : Aut F) {g : Aut F} (hg : g ∈ Geometric p F) :
    congBy s g ∈ Geometric p F := by
  intro x hx
  change s.symm (g (s x)) = _
  rw [hg _ (stable_const p s x hx),s.symm_apply_apply]

theorem conj_mul (s g h : Aut F) :
    congBy s (g*h) = congBy s g * congBy s h := by
  unfold congBy
  simp only [mul_assoc,mul_inv_cancel_left]

theorem conj_shift (s g : Aut F) : s * congBy s g = g * s := by
  unfold congBy
  rw [← mul_assoc,mul_inv_cancel_left]

variable (C) (u : Aut F → AlgebraicClosure F)

def prodVal (g h : Aut F) (a b : AlgebraicClosure F) := (g b * a) / C g h
def conjugateTwist (s g : Aut F) :=
  (s (u (congBy s g)) * C g s) / (C s (congBy s g) * u g)

variable {C} (hc : FactorSet p L J C)
    (un : ∀ g, u g ≠ 0)
    (hu : ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F, C g h * u (g*h) = g (u h) * u g)

include hc in
theorem prod_assoc (a b d : AlgebraicClosure F) {g h k : Aut F}
    (hg : g ∈ Weil p F) (hh : h ∈ Weil p F) (hk : k ∈ Weil p F) :
    prodVal C (g*h) k (prodVal C g h a b) d =
      prodVal C g (h*k) a (prodVal C h k b d) := by
  unfold prodVal
  rw [map_div₀,map_mul]
  change (g (h d) * (g b * a / C g h)) / C (g*h) k = _
  rw [← mul_div_assoc,div_div,div_mul_eq_mul_div,div_div,
    hc.cocycle _ hg _ hh _ hk,mul_comm (C g h) (C (g*h) k),← mul_assoc (g (h d))]

include hc hu in
theorem prod_geom {g h : Aut F} (hg : g ∈ Geometric p F) (hh : h ∈ Geometric p F) :
    prodVal C g h (u g) (u h) = u (g*h) := by
  rw [prodVal,← hu _ hg _ hh,mul_div_cancel_left₀ _ (hc.nz _ _)]

include hc un in
theorem prod_shift {s g : Aut F} (x : AlgebraicClosure F) :
    prodVal C g s (u g) x =
      prodVal C s (congBy s g) (g x / conjugateTwist C u s g) (u (congBy s g)) := by
  unfold prodVal conjugateTwist
  have hs : s (u (congBy s g)) ≠ 0 := (map_ne_zero _).mpr (un _)
  field_simp [hc.nz,un]

include hc hu un in
theorem twist_is_cocycle {s g h : Aut F} (hs : s ∈ Weil p F)
    (hg : g ∈ Geometric p F) (hh : h ∈ Geometric p F) :
    conjugateTwist C u s (g*h) = g (conjugateTwist C u s h) * conjugateTwist C u s g := by
  have ng := geometric_in_weil hg
  have nh := geometric_in_weil hh
  have cg := conj_geom s hg
  have ch := conj_geom s hh
  have wg := geometric_in_weil cg
  have wh := geometric_in_weil ch
  have e := prod_assoc hc (u g) (u h) 1 ng nh hs
  rw [prod_geom u hc hu hg hh,prod_shift u hc un (s := s) (g := g*h),
    prod_shift u hc un (s := s) (g := h),← conj_shift s h,
    ← prod_assoc hc _ _ _ ng hs wh,prod_shift u hc un (s := s) (g := g),
    ← conj_shift s g,prod_assoc hc _ _ _ hs wg wh,prod_geom u hc hu cg ch,conj_mul] at e
  simp only [prodVal,map_one,map_div₀] at e
  have hz := (map_ne_zero s).mpr (un (congBy s g * congBy s h))
  apply inv_injective
  rw [mul_inv_rev]
  have he := mul_left_cancel₀ hz (div_left_inj₀ (hc.nz _ _) |>.mp e)
  simpa only [one_div,div_eq_mul_inv,mul_comm,one_mul,mul_one] using he
end
end LB4
end

-- Lift
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] {p : ℕ} {R : IntermediateField F (AlgebraicClosure F)} [Normal F R]
    {L J : IntermediateField F (AlgebraicClosure F)} [Normal F J]
    {C : Aut F → Aut F → AlgebraicClosure F} {s : Aut F}

theorem normal_apply (g : Aut F) {x : AlgebraicClosure F} (hx : x ∈ R) :
    g x ∈ R := by
  rw [← show (AlgEquiv.restrictNormalHom R g ⟨x,hx⟩).val = g x from
    AlgEquiv.restrictNormalHom_apply R g ⟨x,hx⟩]
  exact Subtype.property _

theorem eq_descent (hj : R.fixingSubgroup ≤ J.fixingSubgroup) {g h : Aut F}
    (he : EqualOn R g h) : EqualOn J g h :=
  (eq_on_iff _ _ _).mpr (hj ((eq_on_iff _ _ _).mp he))

structure LiftData (p : ℕ) (R : IntermediateField F (AlgebraicClosure F)) [Normal F R]
    (C : Aut F → Aut F → AlgebraicClosure F) (s : Aut F) where
  u : Aut F → AlgebraicClosure F
  x : AlgebraicClosure F
  un : ∀ g, u g ≠ 0
  um : ∀ g, u g ∈ R
  uf : ∀ g h, EqualOn R g h → u g = u h
  xn : x ≠ 0
  xm : x ∈ R
  ug : ∀ g ∈ Geometric p F, ∀ h ∈ Geometric p F, prodVal C g h (u g) (u h) = u (g*h)
  ux : ∀ g ∈ Geometric p F, prodVal C g s (u g) x =
    prodVal C s (congBy s g) x (u (congBy s g))

set_option maxHeartbeats 1400000 in
theorem get_lift [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Finite (imageGeom R p)] (hb : bigConsts p F ≤ R) (hl : L ≤ R)
    (hj : R.fixingSubgroup ≤ J.fixingSubgroup) (hc : FactorSet p L J C) (hs : s ∈ Weil p F) :
    Nonempty (LiftData p R C s) := by
  obtain ⟨v,vf,hv⟩ := split_geometric R hb C hc.nz (fun g h => hl (hc.mem g h))
    (fun _ hg _ hh _ hk => hc.cocycle _ (geometric_in_weil hg) _ (geometric_in_weil hh)
      _ (geometric_in_weil hk))
    (fun _ hg _ hh _ hg' _ hh' e f => hc.factor _ (geometric_in_weil hg) _ (geometric_in_weil hh)
      _ (geometric_in_weil hg') _ (geometric_in_weil hh') (eq_descent hj e) (eq_descent hj f))
  let u (g : Aut F) := (v g).val.val
  have un (g) : u g ≠ 0 := fun e => (v g).ne_zero (Subtype.ext e)
  have um (g) : u g ∈ R := (v g).val.property
  have uf (g h) (e : EqualOn R g h) : u g = u h := congrArg (fun a : Rˣ => a.val.val) (vf g h e)
  have tn (g) : conjugateTwist C u s g ≠ 0 :=
    div_ne_zero (mul_ne_zero ((map_ne_zero s).mpr (un _)) (hc.nz _ _))
      (mul_ne_zero (hc.nz _ _) (un _))
  have tm (g) : conjugateTwist C u s g ∈ R := R.div_mem
    (R.mul_mem (normal_apply s (um _)) (hl (hc.mem _ _))) (R.mul_mem (hl (hc.mem _ _)) (um _))
  have tf (g) (hg : g ∈ Geometric p F) (h) (hh : h ∈ Geometric p F) (he : EqualOn R g h) :
      conjugateTwist C u s g = conjugateTwist C u s h := by
    have e' : EqualOn R (congBy s g) (congBy s h) := equalOn_mul (equalOn_mul rfl he) rfl
    unfold conjugateTwist
    rw [uf _ _ e',uf _ _ he,hc.factor _ (geometric_in_weil hg) _ hs _ (geometric_in_weil hh) _ hs
      (eq_descent hj he) rfl,hc.factor _ hs _ (geometric_in_weil (conj_geom s hg)) _ hs
      _ (geometric_in_weil (conj_geom s hh)) rfl (eq_descent hj e')]
  obtain ⟨z,hz⟩ := geometric_hilbert (R := R) (conjugateTwist C u s) (fun g _ => tn g)
    (fun g _ => tm g) tf (fun _ hg _ hh => twist_is_cocycle u hc un hv hs hg hh)
  have zn : z.val.val ≠ 0 := fun e => z.ne_zero (Subtype.ext e)
  refine ⟨u,z.val.val,un,um,uf,zn,z.val.property,fun _ hg _ hh => prod_geom u hc hv hg hh,?_⟩
  intro g hg
  rw [prod_shift u hc un,← hz _ hg,div_div_cancel₀ ((map_ne_zero g).mpr zn)]

def Stage (p : ℕ) (s : Aut F) (i : ℕ) (g : Aut F) :=
  (s^i)⁻¹ * g ∈ Geometric p F

theorem Stage.weil {i : ℕ} {g : Aut F} (hg : Stage p s i g) (hs : s ∈ Weil p F) :
    g ∈ Weil p F := by
  have h := weil_mul (weil_pow hs i) (geometric_in_weil hg)
  rwa [mul_inv_cancel_left] at h

theorem stage_geom {g : Aut F} : Stage p s 0 g ↔ g ∈ Geometric p F := by
  simp [Stage]

theorem stage_succ {i : ℕ} {g : Aut F} : Stage p s (i+1) (s*g) ↔ Stage p s i g := by
  rw [Stage,pow_succ',mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  rfl

theorem stage_step {i : ℕ} {g : Aut F} (hg : Stage p s (i+1) g) : Stage p s i (s⁻¹*g) := by
  rw [← stage_succ,mul_inv_cancel_left];exact hg

theorem Stage.mul {i j : ℕ} {g h : Aut F} (hg : Stage p s i g) (hh : Stage p s j h) :
    Stage p s (i+j) (g*h) := by
  have hm := (geoGroup p F).mul_mem (conj_geom (s^j) hg) hh
  unfold congBy at hm
  rw [mul_assoc _ (s^j),mul_inv_cancel_left] at hm
  unfold Stage
  rw [pow_add,mul_inv_rev]
  simp only [mul_assoc] at hm ⊢
  exact hm

theorem Stage.pow {i : ℕ} {g : Aut F} (hg : Stage p s i g) (n : ℕ) :
    Stage p s (i*n) (g^n) := by
  induction n with
  | zero => rw [mul_zero,pow_zero,stage_geom];exact geom_one _ _
  | succ n ih => rw [Nat.mul_succ,pow_succ];exact ih.mul hg

variable (b : LiftData p R C s) (hc : FactorSet p L J C) (hs : s ∈ Weil p F)

def LiftData.val (b : LiftData p R C s) : ℕ → Aut F → AlgebraicClosure F
  | 0,g => b.u g
  | i+1,g => prodVal C s (s⁻¹*g) b.x (b.val i (s⁻¹*g))

theorem LiftData.step (i : ℕ) (g : Aut F) :
    b.val (i+1) (s*g) = prodVal C s g b.x (b.val i g) := by
  rw [LiftData.val,inv_mul_cancel_left]

include hc in
theorem LiftData.nz (i : ℕ) (g : Aut F) : b.val i g ≠ 0 := by
  induction i generalizing g with
  | zero => exact b.un _
  | succ i ih =>
    rw [LiftData.val]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero s).mpr (ih _)) b.xn) (hc.nz _ _)

include hc in
theorem LiftData.mem (hl : L ≤ R) (i : ℕ) (g : Aut F) : b.val i g ∈ R := by
  induction i generalizing g with
  | zero => exact b.um _
  | succ i ih =>
    rw [LiftData.val]
    exact R.div_mem (R.mul_mem (normal_apply _ (ih _)) b.xm) (hl (hc.mem _ _))

include hc hs in
theorem LiftData.left_geom {j : ℕ} {g h : Aut F} (hg : g ∈ Geometric p F) (hh : Stage p s j h) :
    b.val j (g*h) = prodVal C g h (b.u g) (b.val j h) := by
  induction j generalizing g h with
  | zero => exact (b.ug g hg h (stage_geom.mp hh)).symm
  | succ j ih =>
    obtain ⟨k,rfl⟩ := (Group.mulLeft_bijective s).surjective h
    have hk := stage_succ.mp hh
    have hw := hk.weil hs
    have cg := conj_geom s hg
    rw [← mul_assoc,← conj_shift s g,mul_assoc,b.step,b.step,ih cg hk,
      ← prod_assoc hc _ _ _ hs (geometric_in_weil cg) hw,← b.ux g hg,conj_shift,
      prod_assoc hc _ _ _ (geometric_in_weil hg) hs hw]

include hc hs in
theorem LiftData.mul {i j : ℕ} {g h : Aut F} (hg : Stage p s i g) (hh : Stage p s j h) :
    b.val (i+j) (g*h) = prodVal C g h (b.val i g) (b.val j h) := by
  induction i generalizing g with
  | zero =>
    rw [zero_add]
    exact b.left_geom hc hs (stage_geom.mp hg) hh
  | succ i ih =>
    obtain ⟨k,rfl⟩ := (Group.mulLeft_bijective s).surjective g
    have hk := stage_succ.mp hg
    rw [Nat.succ_add,mul_assoc,b.step,b.step,ih hk,
      prod_assoc hc _ _ _ hs (hk.weil hs) (hh.weil hs)]

include hc in
theorem LiftData.one : b.val 0 1 = 1 := by
  have hw := geometric_in_weil (geom_one F p)
  have e := b.ug 1 (geom_one F p) 1 (geom_one F p)
  rw [prodVal,(hc.normal _ hw).1,one_mul,div_one] at e
  exact mul_right_cancel₀ (b.un 1) (show b.u 1 * b.u 1 = 1 * b.u 1 by rw [one_mul];exact e)
end
end LB4
end

-- Product
section
namespace LB4
noncomputable section
open LB4Liuxiv IntermediateField IsLocalRing
open LB4Liuxiv.FunctionFieldIdeleTopology LB4Liuxiv.FunctionFieldIdeleDivisor
open LB4Liuxiv.DiscreteValuationOrder Valuation.IsRankOneDiscrete

variable {F k : Type} [Field F] [Field k] [Algebra k F] [Algebra (RatFunc k) F]

def placeMap (h : IsGlobalFunctionField k F) : GlobalFunctionFieldPlace k F ≃ Place F where
  toFun v := ⟨v.valSubring,LB4Liuxiv.isDiscreteValuationRing v h⟩
  invFun v := by
    have : Finite k := h.1
    have : IsDiscreteValuationRing v.val := v.property
    refine ⟨v.val,?_,inferInstance⟩
    obtain ⟨x,hx⟩ := IsDiscreteValuationRing.exists_irreducible v.val
    rw [Ne,v.val.eq_top_iff,not_not,Valuation.isNontrivial_iff_exists_lt_one]
    exact ⟨x.val,fun e => hx.ne_zero (Subtype.ext e),
      (v.val.valuation_lt_one_iff x).mp hx.not_isUnit⟩
  left_inv v := GlobalFunctionFieldPlace.ext_valSubring rfl
  right_inv v := Subtype.ext rfl

theorem val_equiv {v : Place F} {T : ValuationSubring (AlgebraicClosure F)}
    (ha : Above v T) (x y : F) (hy : y ≠ 0) :
    Valued.v (incl T x) ≤ Valued.v (incl T y) ↔ v.val.valuation x ≤ v.val.valuation y := by
  have e := le_incl ha (x/y)
  rw [map_div₀,map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le ((map_ne_zero _).mpr
    ((map_ne_zero _).mpr hy)).symm),← v.val.valuation_le_one_iff,map_div₀,
    div_le_one₀ (lt_of_le_of_ne zero_le ((map_ne_zero _).mpr hy).symm)] at e
  exact e

theorem val_equiv_eq {v : Place F} {T : ValuationSubring (AlgebraicClosure F)}
    (ha : Above v T) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    Valued.v (incl T x) = Valued.v (incl T y) ↔ v.val.valuation x = v.val.valuation y := by
  rw [le_antisymm_iff,le_antisymm_iff (a := v.val.valuation x),val_equiv ha x y hy,val_equiv ha y x hx]

set_option maxHeartbeats 950000 in
theorem norm_at_place (h : IsGlobalFunctionField k F) (v : GlobalFunctionFieldPlace k F)
    (T : ValuationSubring (AlgebraicClosure F)) (ha : Above (placeMap h v) T)
    {t : K T} (ht : Uniform T t) (x : Fˣ) :
    Valued.v (incl T x.val) = Valued.v t ^ (divisor h (diagonalUnitsEmbedding h x) v) := by
  have := v.localValuation_discrete h
  let w := valuationAt v
  obtain ⟨q,hq⟩ := v.valSubring.valuation_surjective (generator w).val
  have hq0 : q ≠ 0 := by
    intro e
    rw [e,map_zero] at hq
    exact generator_ne_zero w hq.symm
  have hq' : Uniform T (incl T q) := by
    have hm (b : F) : incl T b ∈ base T := subset_closure (Set.mem_range_self b)
    have hn : incl T q ≠ 0 := (map_ne_zero _).mpr hq0
    have hs : Valued.v (incl T q) < 1 := (lt_incl ha q).mpr (hq.trans_lt (generator_lt_one w))
    refine ⟨hm _,hn,fun y hy => ⟨fun hlt => ?_,?_⟩⟩
    · obtain ⟨b,hb⟩ := val_representative (incl T) y hy
      refine ⟨y / incl T q,(base T).div_mem hy (hm _),?_,(mul_div_cancel₀ _ hn).symm⟩
      rw [map_div₀,div_le_one₀ (lt_of_le_of_ne zero_le ((map_ne_zero _).mpr hn).symm),
        ← hb,val_equiv ha _ _ hq0]
      change v.valSubring.valuation b ≤ v.valSubring.valuation q
      rw [hq]
      by_cases h0 : b = 0
      · rw [h0,map_zero];exact zero_le
      let u := Units.mk0 (algebraMap F v.localField b) ((map_ne_zero _).mpr h0)
      have he : w u.val = v.valSubring.valuation b := v.valuation_algebraMap b
      have ho : 0 < ord w u := (ord_pos_iff w u).mpr (he.trans_lt ((lt_incl ha b).mp (hb.trans_lt hlt)))
      have le := (pow_strictAnti w).antitone (show (1 : ℤ) ≤ ord w u by omega)
      simpa only [pow_ord,he,zpow_one] using le
    · rintro ⟨b,_,hb,rfl⟩
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hb).trans_lt hs
  rw [ht.same hq']
  let z := divisor h (diagonalUnitsEmbedding h x) v
  change _ = _ ^ z
  rw [← map_zpow₀,← map_zpow₀]
  apply (val_equiv_eq ha _ _ x.ne_zero (zpow_ne_zero _ hq0)).mpr
  change v.valSubring.valuation x.val = v.valSubring.valuation (q^z)
  rw [map_zpow₀,hq]
  have he := pow_ord w (ideleGroupEquiv k F (diagonalUnitsEmbedding h x) v)
  exact (v.valuation_algebraMap x.val).symm.trans he.symm

def fdeg (p : ℕ) (v : Place F) : ℕ := Nat.log p (size v)

theorem degree_formula (h : IsGlobalFunctionField k F) (p d : ℕ) (hp : 1 < p)
    (hd : Nat.card k = p^d)
    (W : Prolong F) (t : ∀ v, K (W v)) (hW : ∀ v, Above v (W v))
    (ht : ∀ v, Uniform (W v) (t v)) (x : Fˣ) :
    ∃ o : Place F → ℤ, ∃ S : Finset (Place F), (∀ v ∉ S, o v = 0) ∧
      (∀ v, Valued.v (incl (W v) x.val) = Valued.v (t v) ^ (o v)) ∧
      ∑ v ∈ S, (fdeg p v : ℤ) * o v = 0 := by
  classical
  have : Finite k := h.1
  let j := placeMap h
  let D := divisor h (diagonalUnitsEmbedding h x)
  let o (v : Place F) := D (j.symm v)
  refine ⟨o,D.support.map j.toEmbedding,?_,?_,?_⟩
  · intro v hv
    by_contra ne
    exact hv (Finset.mem_map.mpr ⟨j.symm v,Finsupp.mem_support_iff.mpr ne,j.apply_symm_apply v⟩)
  · intro v
    obtain ⟨v,rfl⟩ := j.surjective v
    unfold o
    rw [j.symm_apply_apply]
    exact norm_at_place h v _ (hW _) (ht _) x
  · have hdv (v : GlobalFunctionFieldPlace k F) : fdeg p (j v) = d * v.degree := by
      have : FiniteDimensional k v.residueField := LB4Liuxiv.finiteDimensional_residueField v h
      change Nat.log p (Nat.card v.residueField) = _
      rw [Module.natCard_eq_pow_finrank (K := k),hd,← pow_mul,Nat.log_pow hp]
      rfl
    have he : ∑ v ∈ D.support, (v.degree : ℤ) * D v = 0 :=
      LB4Liuxiv.FunctionFieldPrincipalDegree.degree_principal h x
    rw [Finset.sum_map]
    have e := congrArg (fun x : ℤ => (d : ℤ) * x) he
    rw [mul_zero,Finset.mul_sum] at e
    refine Eq.trans ?_ e
    refine Finset.sum_congr rfl (fun v _ => ?_)
    change (fdeg p (j v) : ℤ) * D (j.symm (j v)) = _
    rw [j.symm_apply_apply,hdv,Nat.cast_mul,mul_assoc]

set_option maxHeartbeats 1100000 in
theorem all_degrees (p : ℕ) [hp : Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (W : Prolong F) (t : ∀ v, K (W v))
    (hW : ∀ v, Above v (W v)) (ht : ∀ v, Uniform (W v) (t v)) (x : Fˣ) :
    ∃ o : Place F → ℤ, ∃ S : Finset (Place F), (∀ v ∉ S, o v = 0) ∧
      (∀ v, Valued.v (incl (W v) x.val) = Valued.v (t v) ^ (o v)) ∧
      ∑ v ∈ S, (fdeg p v : ℤ) * o v = 0 := by
  classical
  cases isEmpty_or_nonempty (Place F) with
  | inl h => exact ⟨0,∅,fun _ _ => rfl,fun v => isEmptyElim v,Finset.sum_empty⟩
  | inr h =>
    obtain ⟨v⟩ := h
    let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
    let : Algebra (ZMod p) F := ZMod.algebra _ _
    let K := algebraicClosure (ZMod p) F
    have hmem (x : K) : x.val ∈ v.val := by
      by_cases hz : x.val = 0
      · rw [hz]; exact zero_mem _
      apply (v.val.valuation_le_one_iff _).mp
      exact le_of_eq (by_contra fun ne => Valuation.transcendental_of_ne_one (ZMod p)
        x.val hz ne (mem_algebraicClosure_iff.mp x.property))
    let kmap := (residue v.val).comp ((algebraMap K F).codRestrict v.val hmem)
    have : Finite (ResidueField v.val) := residue_finite F (ZMod p) v
    have hk : Finite K := Finite.of_injective _ kmap.injective
    let y := algebraMap (RatFunc (ZMod p)) F RatFunc.X
    have hy : Transcendental (ZMod p) y :=
      (transcendental_algebraMap_iff (algebraMap (RatFunc (ZMod p)) F).injective).mpr
        RatFunc.transcendental_X
    let E := IntermediateField.adjoin K ({y} : Set F)
    let D := IntermediateField.adjoin (ZMod p) ({y} : Set F)
    have : FiniteDimensional D F := FunctionField.finiteDimensional_of_adjoin_transcendental hy
    have he : FiniteDimensional E F := by
      have ht' : D ≤ E.restrictScalars (ZMod p) :=
        adjoin_le_iff.mpr (fun _ h => subset_adjoin _ _ h)
      let : Algebra D E := ((inclusion ht').toRingHom : D →+* E).toAlgebra
      have : IsScalarTower D E F := IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact Module.Finite.of_restrictScalars_finite D _ _
    let e : RatFunc K ≃ₐ[K] E := RatFunc.algEquivOfTranscendental y hy.algebraicClosure
    let : Algebra (RatFunc K) F := (E.val.comp e.toAlgHom).toRingHom.toAlgebra
    have htower : IsScalarTower K (RatFunc K) F := by
      apply IsScalarTower.of_algebraMap_eq
      intro a
      exact (congrArg Subtype.val (e.commutes a)).symm
    have hf : FunctionField K F := by
      have hs (a : E) (y : F) : e.symm a • y = a • y := by
        rw [Algebra.smul_def,Algebra.smul_def]
        change (e (e.symm a)).val * y = a.val * y
        rw [e.apply_symm_apply]
      exact ((Module.finBasis E F).mapCoeffs e.symm.toRingEquiv hs).finiteDimensional_of_finite
    have hglobal : IsGlobalFunctionField K F := by
      refine ⟨hk,htower,hf,fun z hz => ?_⟩
      apply IntermediateField.mem_bot.mp
      rw [← algebraicClosure.algebraicClosure_eq_bot (ZMod p) F]
      exact mem_algebraicClosure_iff.mpr hz
    exact degree_formula hglobal p (Module.finrank (ZMod p) K) hp.out.one_lt
      (FiniteField.pow_finrank_eq_natCard p K).symm W t hW ht x

end
end LB4
end

-- ConstDegree
section
namespace LB4
noncomputable section
open Field IntermediateField Filter Polynomial
open scoped Topology

variable {F : Type} [Field F] {p d : ℕ} {s : Aut F}

structure Generator (p : ℕ) (s : Aut F) (d : ℕ) : Prop where
  pos : 0 < d
  fwd : Forward p s⁻¹ d
  minimal : ∀ i, 0 < i → ∀ g : Aut F, Forward p g i → d ≤ i

theorem Generator.weil (hs : Generator p s d) : s ∈ Weil p F := ⟨d, Or.inr hs.fwd⟩

theorem Generator.dvd (hs : Generator p s d) (i : ℕ) (g : Aut F) (hg : Forward p g i) :
    d ∣ i := by
  induction i using Nat.strong_induction_on generalizing g with
  | ind i ih =>
    rcases i.eq_zero_or_pos with h|hi
    · rw [h]; exact dvd_zero _
    have le := hs.minimal i hi g hg
    have hr : Forward p (s*g) (i-d) := by
      intro x hx
      change s (g x) = _
      apply (s⁻¹).injective
      rw [map_pow,hs.fwd x hx,← pow_mul,← pow_add,Nat.add_sub_of_le le]
      exact (s.symm_apply_apply _).trans (hg x hx)
    have hdiv := dvd_add (ih _ (Nat.sub_lt hi hs.pos) _ hr) (dvd_refl d)
    rwa [Nat.sub_add_cancel le] at hdiv

theorem local_forward [hp : Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (v : Place F) {T : ValuationSubring (AlgebraicClosure F)}
    (hw : Above v T) (g : D T) (hg : Frob v T g) :
    0 < fdeg p v ∧ Forward p g.val⁻¹ (fdeg p v) := by
  obtain ⟨n,hn,hs,_,_,he⟩ := local_claim (ZMod p) F v
  rw [Nat.card_zmod] at hs he
  rw [fdeg,hs,Nat.log_pow hp.out.one_lt]
  refine ⟨hn,fun x hx => ?_⟩
  apply g.val.injective
  change g.val (g.val.symm x) = _
  rw [g.val.apply_symm_apply,map_pow]
  exact (he g.val ⟨T,hw,(lift_iff v T g).mp hg⟩ x hx).symm

theorem get_generator {i : ℕ} (hi : 0 < i) {g : Aut F} (hg : Forward p g i) :
    ∃ d, ∃ s : Aut F, Generator p s d := by
  classical
  have h : ∃ i : ℕ, 0 < i ∧ ∃ g : Aut F, Forward p g i := ⟨i,hi,g,hg⟩
  obtain ⟨hd,t,ht⟩ := Nat.find_spec h
  exact ⟨Nat.find h,t⁻¹,hd,by rw [inv_inv];exact ht,
    fun _ h' _ hg' => Nat.find_min' h ⟨h',_,hg'⟩⟩

theorem rational_of_fixed (p : ℕ) [Fact p.Prime] [CharP F p] {x : AlgebraicClosure F}
    (hx : x ∈ separableClosure F (AlgebraicClosure F)) (h : ∀ g : Aut F, g x = x) :
    x ∈ (algebraMap F (AlgebraicClosure F)).range := by
  have he : IsSeparable F x := mem_separableClosure_iff.mp hx
  have he' : (minpoly F x).Separable := he
  rw [← minpoly.natDegree_eq_one_iff,← he'.natSepDegree_eq_natDegree,
    minpoly.natSepDegree_eq_one_iff_pow_mem p]
  exact fixed_pow p x h

open FiniteField in
theorem finite_frob [hp : Fact p.Prime] [CharP F p] (g : Aut F)
    {S : Set (AlgebraicClosure F)} [Finite S] (hS : ∀ x ∈ S, IsConst p x) :
    ∃ m : ℕ, ∀ x ∈ S, g x = x ^ (p ^ m) := by
  classical
  let : Algebra (ZMod p) (AlgebraicClosure F) := ZMod.algebra _ _
  let K := IntermediateField.adjoin (ZMod p) S
  have ha : FiniteDimensional (ZMod p) K := by
    apply finiteDimensional_adjoin
    intro x hx
    obtain ⟨m,hm,e⟩ := hS x hx
    refine ⟨Polynomial.X ^ p^m - Polynomial.X,(monic_X_pow _).sub_of_left ?_,?_⟩
    · rw [degree_X,degree_X_pow]
      exact_mod_cast one_lt_pow₀ hp.out.one_lt hm.ne'
    · change aeval x ((Polynomial.X : (ZMod p)[X]) ^ p^m - Polynomial.X) = 0
      rw [map_sub,map_pow,aeval_X,e,sub_self]
  have : Finite K := Module.finite_of_finite (ZMod p)
  let : Fintype K := Fintype.ofFinite K
  let a : K →ₐ[ZMod p] AlgebraicClosure F :=
    { (g.toRingEquiv.toRingHom.comp K.val.toRingHom) with
      commutes' := fun r => by
        exact DFunLike.congr_fun (Subsingleton.elim
          ((g.toRingEquiv.toRingHom.comp K.val.toRingHom).comp (algebraMap (ZMod p) K))
          (algebraMap (ZMod p) (AlgebraicClosure F))) r }
  let j (m : Fin (Module.finrank (ZMod p) K)) :=
    K.val.comp (frobeniusAlgHom (ZMod p) K ^ m.val)
  have hj : Function.Injective j := by
    intro m n e
    apply (bijective_frobeniusAlgHom_pow (ZMod p) K).1
    apply AlgHom.ext
    exact fun x => K.val.injective (DFunLike.congr_fun e x)
  obtain ⟨m,hm⟩ := (hj.bijective_of_nat_card_le
    ((card_algHom_le_finrank (ZMod p) K (AlgebraicClosure F)).trans_eq (by simp))).2 a
  refine ⟨m.val,fun x hx => ?_⟩
  let y : K := ⟨x,subset_adjoin _ _ hx⟩
  have e := DFunLike.congr_fun hm y
  unfold j at e
  rw [AlgHom.comp_apply,AlgHom.coe_pow,coe_frobeniusAlgHom,pow_iterate,ZMod.card,map_pow] at e
  exact e.symm

theorem fixed_of_generator [Fact p.Prime] [CharP F p] (hs : Generator p s d)
    {y : AlgebraicClosure F} (hy : s y = y)
    (hgeom : ∀ g ∈ Geometric p F, g y = y) (g : Aut F) : g y = y := by
  classical
  let := compact_aut F
  by_contra ne
  let X := {x : AlgebraicClosure F // IsConst p x}
  let S (x : X) : Set (Fin d × Aut F) :=
    {a | a.2 y ≠ y ∧ a.2 x.val = x.val ^ (p ^ a.1.val)}
  have hc (x : X) : IsClosed (S x) := by
    apply isClosed_of_closure_subset
    intro a ha
    have e1 : ∀ᶠ b : Fin d × Aut F in 𝓝 a, b.1 = a.1 :=
      (continuous_fst.tendsto a).eventually (show ∀ᶠ i : Fin d in 𝓝 a.1, i = a.1 by simp)
    have e2 := (continuous_snd.tendsto a).eventually (ev_agree a.2 x.val)
    have e3 := (continuous_snd.tendsto a).eventually (ev_agree a.2 y)
    obtain ⟨b,⟨bn,be⟩,eb,ex,ey⟩ :=
      ((mem_closure_iff_frequently.mp ha).and_eventually (e1.and (e2.and e3))).exists
    rw [ey] at bn
    rw [eb,ex] at be
    exact ⟨bn,be⟩
  have hf (T : Finset X) : (⋂ x ∈ T, S x).Nonempty := by
    let B := T.image Subtype.val
    obtain ⟨m,hm⟩ := finite_frob (p := p) g (S := (B : Set (AlgebraicClosure F))) (by
      intro x hx
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
      exact z.property)
    let n := m / d
    let i : Fin d := ⟨m % d,Nat.mod_lt _ hs.pos⟩
    have ey : ∀ k : ℕ, (s^k) y = y := by
      intro k
      induction k with
      | zero => rw [pow_zero];rfl
      | succ k ih =>
        rw [pow_succ]
        change (s^k) (s y) = _
        rw [hy,ih]
    refine ⟨(i,s^n*g),Set.mem_iInter₂.mpr fun x hx => ⟨?_,?_⟩⟩
    · change (s^n) (g y) ≠ y
      exact fun h => ne ((s^n).injective (h.trans (ey n).symm))
    change (s^n) (g x.val) = x.val ^ (p ^ (m % d))
    apply ((s^n)⁻¹).injective
    have h1 := forward_power _ hs.fwd n
    rw [inv_pow] at h1
    rw [map_pow,h1 _ x.property,← pow_mul,← pow_add,Nat.add_comm,Nat.mod_add_div]
    exact ((s^n).symm_apply_apply _).trans (hm _ (Finset.mem_image_of_mem _ hx))
  obtain ⟨⟨i,t⟩,ht⟩ := CompactSpace.iInter_nonempty hc hf
  have he (x : X) := Set.mem_iInter.mp ht x
  have ht' : Forward p t i.val := fun x hx => (he ⟨x,hx⟩).2
  have hi : i.val = 0 := by
    by_contra hn
    exact i.isLt.not_ge (hs.minimal _ (Nat.pos_of_ne_zero hn) _ ht')
  have hg : t ∈ Geometric p F := fun x hx => by rw [ht' _ hx,hi,pow_zero,pow_one]
  exact (he ⟨1,1,by decide,one_pow _⟩).1 (hgeom t hg)
end
end LB4
end

-- Period
section
namespace LB4
noncomputable section
open Field IntermediateField Filter
open scoped Topology

variable {F : Type} [Field F] {p d : ℕ} {R : IntermediateField F (AlgebraicClosure F)} [Normal F R]
    {L J : IntermediateField F (AlgebraicClosure F)} [Normal F J]
    {C : Aut F → Aut F → AlgebraicClosure F} {s : Aut F}

theorem stage_generator (hs : Generator p s d) {g : Aut F} {i : ℕ}
    (hg : Forward p g⁻¹ (d*i)) : Stage p s i g := by
  have hf := forward_power _ hs.fwd i
  rw [inv_pow] at hf
  intro x hx
  change (s^i)⁻¹ (g x) = _
  rw [hf _ (stable_const p g x hx),← hg _ (stable_const p g x hx)]
  exact g.symm_apply_apply _

theorem stage_id (p : ℕ) (s : Aut F) (i : ℕ) : Stage p s i (s^i) := by
  rw [Stage,inv_mul_cancel]
  exact geom_one _ _

theorem stage_diff {g h : Aut F} {i : ℕ} (hg : Stage p s i g) (hh : Stage p s i h) :
    g⁻¹*h ∈ Geometric p F := by
  have h1 := (geoGroup p F).mul_mem ((geoGroup p F).inv_mem hg) hh
  rw [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left] at h1
  exact h1

variable (b : LiftData p R C s) (hc : FactorSet p L J C) (hs : Generator p s d)

structure PeriodField (b : LiftData p R C s) (J M : IntermediateField F (AlgebraicClosure F)) :
    Prop where
  j : M.fixingSubgroup ≤ J.fixingSubgroup
  r : ∀ g ∈ Geometric p F, g ∈ M.fixingSubgroup → g ∈ R.fixingSubgroup
  u : ∀ h ∈ M.fixingSubgroup, ∀ g ∈ Geometric p F, h (b.u g) = b.u g
  x : ∀ h ∈ M.fixingSubgroup, h b.x = b.x

theorem LiftData.field [Finite (imageGeom R p)] (J : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F J] :
    ∃ M : IntermediateField F (AlgebraicClosure F), FiniteDimensional F M ∧ Normal F M ∧
      PeriodField b J M := by
  classical
  let H := imageGeom R p
  have sep (a : H) : ∃ x : R, a.val x = x → a.val = 1 := by
    by_cases h : a.val = 1
    · exact ⟨0,fun _ => h⟩
    by_contra! he
    exact h (AlgEquiv.ext fun x => (he x).1)
  choose z hz using sep
  choose r hr er using fun i : H => image_realize R i
  let Q (g : Aut F) := g ∈ J.fixingSubgroup ∧ g b.x = b.x ∧
    (∀ i : H, g (z i).val = (z i).val) ∧ ∀ i : H, g (b.u (r i)) = b.u (r i)
  have hQ : ∀ᶠ g in 𝓝 (1 : Aut F), Q g :=
    (show ∀ᶠ g : Aut F in 𝓝 1, g ∈ J.fixingSubgroup from
      J.fixingSubgroup_isOpen.mem_nhds J.fixingSubgroup.one_mem).and
      ((ev_agree 1 b.x).and ((eventually_all.mpr fun i => ev_agree 1 (z i).val).and
        (eventually_all.mpr fun i => ev_agree 1 (b.u (r i)))))
  obtain ⟨M,hM,hN,hm⟩ := (krullTopology_mem_nhds_one_iff_of_normal F (AlgebraicClosure F)
    {g | Q g}).mp hQ
  refine ⟨M,hM,hN,fun _ h => (hm h).1,?_,?_,fun _ h => (hm h).2.1⟩
  · intro g hg hf
    let i : H := ⟨_,g,hg,rfl⟩
    rw [← R.restrictNormalHom_ker,MonoidHom.mem_ker]
    apply hz i
    apply Subtype.ext
    change (AlgEquiv.restrictNormalHom R g (z i)).val = _
    rw [AlgEquiv.restrictNormalHom_apply]
    exact (hm hf).2.2.1 i
  · intro h hh g hg
    let i : H := ⟨_,g,hg,rfl⟩
    rw [← b.uf (r i) g (er i)]
    exact (hm hh).2.2.2 i

variable {M : IntermediateField F (AlgebraicClosure F)} [Normal F M] (hm : PeriodField b J M)

include hc in
theorem trivial_factor {g h : Aut F}
    (hg : g ∈ Weil p F) (hh : h ∈ Weil p F) (he : h ∈ J.fixingSubgroup) :
    C g h = 1 ∧ C h g = 1 := by
  have hw := geometric_in_weil (geom_one F p)
  have e : EqualOn J 1 h := (eq_on_iff _ _ _).mpr (by rwa [inv_one,one_mul])
  exact ⟨(hc.factor _ hg _ hw _ hg _ hh rfl e).symm.trans (hc.normal _ hg).2,
    (hc.factor _ hw _ hg _ hh _ hg e rfl).symm.trans (hc.normal _ hg).1⟩

include hc hs hm in
theorem LiftData.same {g h : Aut F} {i : ℕ} (hg : Stage p s i g) (hh : Stage p s i h)
    (eq : EqualOn M g h) : b.val i g = b.val i h := by
  have ht := stage_diff hg hh
  have hy := (eq_on_iff _ _ _).mp eq
  have hr : EqualOn R 1 (g⁻¹*h) := (eq_on_iff _ _ _).mpr
    (by rw [inv_one,one_mul];exact hm.r _ ht hy)
  have he : b.val 0 (g⁻¹*h) = 1 := (b.uf _ _ hr).symm.trans (b.one hc)
  have e := b.mul hc hs.weil hg (stage_geom.mpr ht)
  rw [mul_inv_cancel_left,add_zero,prodVal,he,map_one,one_mul,
    (trivial_factor hc (hg.weil hs.weil) (geometric_in_weil ht) (hm.j hy)).1,div_one] at e
  exact e.symm

include hc hs hm in
theorem LiftData.central {g : Aut F} {i n : ℕ} (hg : Stage p s i g)
    (hf : s^n ∈ M.fixingSubgroup)
    (he : (s^n) (b.val i g) = b.val i g) :
    g (b.val n (s^n)) = b.val n (s^n) := by
  have hn := stage_id p s n
  have eq : EqualOn M (g*s^n) (s^n*g) := by
    rw [← M.restrictNormalHom_ker,MonoidHom.mem_ker] at hf
    rw [EqualOn,map_mul,map_mul,hf,mul_one,one_mul]
  have h1 := hg.mul hn
  have h2 := hn.mul hg
  rw [add_comm] at h2
  have e := b.same hc hs hm h1 h2 eq
  rw [b.mul hc hs.weil hg hn,add_comm,b.mul hc hs.weil hn hg] at e
  have h := trivial_factor hc (hg.weil hs.weil) (hn.weil hs.weil) (hm.j hf)
  rw [prodVal,prodVal,h.1,h.2,div_one,div_one,he,mul_comm (b.val i g)] at e
  exact mul_right_cancel₀ (b.nz hc _ _) e

include hc hs hm in
theorem LiftData.period_rational [Fact p.Prime] [CharP F p] [Algebra.IsSeparable F R]
    (hl : L ≤ R) {n : ℕ} (hf : s^n ∈ M.fixingSubgroup) :
    b.val n (s^n) ∈ (algebraMap F (AlgebraicClosure F)).range := by
  apply rational_of_fixed p ((le_separableClosure_iff F _ R).mpr inferInstance (b.mem hc hl _ _))
  apply fixed_of_generator hs
  · have h : Stage p s 1 s := by simpa only [pow_one] using stage_id p s 1
    apply b.central hc hs hm h hf
    have e : b.val 1 s = b.x := by
      have hh := b.step 0 1
      rw [mul_one,prodVal,b.one hc,map_one,one_mul,(hc.normal _ hs.weil).2,div_one] at hh
      exact hh
    rw [e,hm.x _ hf]
  · exact fun _ hg => b.central hc hs hm (stage_geom.mpr hg) hf (hm.u _ hf _ hg)

include hc hs hm in
theorem LiftData.period_pow [Fact p.Prime] [CharP F p] [Algebra.IsSeparable F R]
    (hl : L ≤ R) {n : ℕ} (hf : s^n ∈ M.fixingSubgroup)
    (g : Aut F) (k : ℕ) (hg : Stage p s (n*k) g) (hg' : g ∈ M.fixingSubgroup) :
    b.val (n*k) g = b.val n (s^n) ^ k := by
  have he : EqualOn M g (s^(n*k)) := by
    apply (eq_on_iff _ _ _).mpr
    rw [pow_mul]
    exact M.fixingSubgroup.mul_mem (M.fixingSubgroup.inv_mem hg') (M.fixingSubgroup.pow_mem hf _)
  rw [b.same hc hs hm hg (stage_id p s _) he]
  clear he hg hg' g
  obtain ⟨y,hy⟩ := b.period_rational hc hs hm hl hf
  induction k with
  | zero => rw [mul_zero,pow_zero,pow_zero,b.one hc]
  | succ k ih =>
    rw [Nat.mul_succ,pow_add,b.mul hc hs.weil (stage_id p s _) (stage_id p s n),prodVal,
      (trivial_factor hc (weil_pow hs.weil _) (weil_pow hs.weil n) (hm.j hf)).1,div_one,ih]
    rw [← hy,AlgEquiv.commutes,mul_comm,pow_succ]
end
end LB4
end

-- Sizes
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] {T : ValuationSubring (AlgebraicClosure F)}
    {v : Place F} {t : K T}

open scoped Pointwise in
theorem d_stable (g : D T) (x : AlgebraicClosure F) : g.val x ∈ T ↔ x ∈ T := by
    have u : (g⁻¹).val • T = T := (g⁻¹).property
    conv => rhs; rw [← u]
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change _ ↔ ((g.val)⁻¹)⁻¹ • x ∈ T
    rw [inv_inv]
    rfl

theorem d_eq (g : D T) (x y : AlgebraicClosure F) (hy : y ≠ 0)
    (e : T.valuation x = T.valuation y) : T.valuation (g.val x) = T.valuation (g.val y) := by
  have eq : T.valuation (x / y) = 1 := by rw [map_div₀,e,div_self ((map_ne_zero _).mpr hy)]
  have le1 : g.val (x/y) ∈ T := (d_stable g _).mpr ((T.valuation_le_one_iff _).mp eq.le)
  have le2 : g.val ((x/y)⁻¹) ∈ T := (d_stable g _).mpr
    ((T.valuation_le_one_iff _).mp (by rw [map_inv₀,eq,inv_one]))
  rw [← T.valuation_le_one_iff] at le1 le2
  have nx : x/y ≠ 0 := fun h => zero_ne_one ((map_zero T.valuation).symm.trans
    (by rwa [h] at eq))
  have he : T.valuation (g.val (x/y)) = 1 := by
    apply le_antisymm le1
    rw [map_inv₀,map_inv₀,inv_le_one₀ (lt_of_le_of_ne zero_le
      ((map_ne_zero _).mpr ((map_ne_zero _).mpr nx)).symm)] at le2
    exact le2
  rw [map_div₀,map_div₀,div_eq_one_iff_eq ((map_ne_zero _).mpr ((map_ne_zero _).mpr hy))] at he
  exact he

theorem d_iso (g : D T) (x : AlgebraicClosure F) :
    T.valuation (g.val x) = T.valuation x := by
  by_cases hx : x = 0
  · rw [hx,map_zero]
  obtain ⟨n,r,hn,_,e⟩ := T.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  have hr : algebraMap F (AlgebraicClosure F) r ≠ 0 :=
    fun h => (pow_ne_zero n ((map_ne_zero _).mpr hx)) (by rwa [h,map_zero] at e)
  rw [← map_pow] at e
  have he := d_eq g _ _ hr e
  rw [g.val.commutes,map_pow,map_pow,← e,map_pow] at he
  exact (pow_left_inj₀ zero_le zero_le hn.ne').mp he

theorem uniform_pos (ht : Uniform T t) : 0 < Valued.v t :=
  lt_of_le_of_ne zero_le ((map_ne_zero _).mpr ht.2.1).symm

theorem uniform_inj (ht : Uniform T t) : Function.Injective (fun z : ℤ => Valued.v t ^ z) :=
  (zpow_right_strictAnti₀ (uniform_pos ht) ht.small).injective

theorem rational_value (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (w : Prolong F) (t : ∀ v, K (w v))
    (hw : ∀ v, Above v (w v)) (ht : ∀ v, Uniform (w v) (t v)) (v : Place F)
    {x : AlgebraicClosure F} (hx : x ≠ 0) (hr : x ∈ (algebraMap F (AlgebraicClosure F)).range) :
    ∃ m : ℤ, (w v).valuation x = Valued.v (t v) ^ m := by
  obtain ⟨y,rfl⟩ := hr
  have hy := (map_ne_zero _).mp hx
  obtain ⟨o,_,_,e,_⟩ := all_degrees p w t hw ht (Units.mk0 y hy)
  exact ⟨o v,(val_inc _ _).symm.trans (e v)⟩

theorem below (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (w : Prolong F) (t : ∀ v, K (w v))
    (hw : ∀ v, Above v (w v)) (ht : ∀ v, Uniform (w v) (t v)) (v : Place F)
    (x : AlgebraicClosure F) (hx : x ≠ 0) :
    ∃ r : ℕ, Valued.v (t v) ^ r ≤ (w v).valuation x := by
  obtain ⟨n,a,hn,_,e⟩ := (w v).valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) x)
  have ha : algebraMap F (AlgebraicClosure F) a ≠ 0 :=
    fun h => (pow_ne_zero n ((map_ne_zero _).mpr hx)) (by rwa [h,map_zero] at e)
  obtain ⟨m,hm⟩ := rational_value p w t hw ht v ha ⟨_,rfl⟩
  refine ⟨m.toNat,?_⟩
  by_cases le : (w v).valuation x ≤ 1
  · have he := pow_right_anti₀ zero_le le (show 1 ≤ n from hn)
    dsimp only at he
    rw [pow_one,e,hm] at he
    apply le_trans _ he
    rw [← zpow_natCast]
    apply (zpow_right_anti₀ (uniform_pos (ht v)) (ht v).small.le)
    omega
  exact (pow_le_one₀ zero_le (ht v).small.le).trans (le_of_not_ge le)
end
end LB4
end

-- Separation
section
namespace LB4
noncomputable section
open Field IsLocalRing Filter
open scoped Topology Pointwise

namespace Sep
-- Subgroup version of the simultaneous residue argument in Local.
variable {ι R S : Type} [Fintype ι] [CommRing R] [CommRing S]

private def form (v : ι → R) : MvPolynomial ι R :=
  ∑ i, MvPolynomial.C (v i) * MvPolynomial.X i

private lemma form_injective : Function.Injective (form (ι := ι) (R := R)) := by
  classical
  intro x y h
  funext i
  have he := congrArg (MvPolynomial.eval (fun j => if i = j then (1 : R) else 0)) h
  simpa [form] using he

private def orbitPoly (U : Finset (ι → R)) : Polynomial (MvPolynomial ι R) :=
  ∏ u ∈ U, (Polynomial.X - Polynomial.C (form u))

private lemma orbit_map (U : Finset (ι → R)) (f : R →+* S) :
    (orbitPoly U).map (MvPolynomial.map f) =
    ∏ u ∈ U, (Polynomial.X - Polynomial.C (form (fun i => f (u i)))) := by
  simp only [orbitPoly, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C]
  simp only [form, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

private lemma orbit_root [IsDomain S] (U : Finset (ι → R)) (f : R →+* S) (v : ι → S) :
    ((orbitPoly U).map (MvPolynomial.map f)).eval (form v) = 0 ↔
      ∃ u ∈ U, v = fun i => f (u i) := by
  rw [orbit_map, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero,
    form_injective.eq_iff]

variable {F : Type} [Field F]

private lemma tuple_finite (A : Subring (AlgebraicClosure F))
    (H : Subgroup (Aut F)) (s : Finset A) (t : H → ↥s → A)
    (ht : ∀ σ i, (t σ i).val = σ.val i.val.val) :
    (Set.range t).Finite := by
  classical
  let V : ↥s → Set A := fun i =>
    A.subtype ⁻¹' (↑((minpoly F i.val.val).aroots (AlgebraicClosure F)).toFinset :
      Set (AlgebraicClosure F))
  have hV (i : ↥s) : (V i).Finite :=
    Finset.finite_toSet _ |>.preimage (show Function.Injective A.subtype from fun _ _ he => Subtype.ext he).injOn
  apply (Set.Finite.pi' hV).subset
  rintro _ ⟨σ,rfl⟩ i
  change (t σ i).val ∈ ((minpoly F i.val.val).aroots (AlgebraicClosure F)).toFinset
  rw [ht, Multiset.mem_toFinset, Polynomial.mem_aroots]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  change Polynomial.aeval (σ.val.toAlgHom i.val.val) (minpoly F i.val.val) = 0
  rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

private lemma orbit_invariant (A : Subring (AlgebraicClosure F))
    (H : Subgroup (Aut F)) (s : Finset A) (t : H → ↥s → A)
    (ht : ∀ σ i, (t σ i).val = σ.val i.val.val)
    (U : Finset (↥s → A)) (hU : ∀ u, u ∈ U ↔ ∃ σ, t σ = u)
    (σ : H) :
    (orbitPoly U).map (MvPolynomial.map (σ.val.toRingHom.comp A.subtype)) =
      (orbitPoly U).map (MvPolynomial.map A.subtype) := by
  have lift (u : ↥s → A) (hu : u ∈ U) :
      ∃ v ∈ U, ∀ i, σ.val (u i).val = (v i).val := by
    obtain ⟨τ,rfl⟩ := (hU u).mp hu
    exact ⟨t (σ*τ), (hU _).mpr ⟨_,rfl⟩, fun i => by rw [ht, ht]; rfl⟩
  choose g hg eg using lift
  rw [orbit_map, orbit_map]
  refine Finset.prod_bij g hg ?_ ?_ ?_
  · intro u hu v hv h
    funext i
    apply Subtype.ext
    apply σ.val.injective
    rw [eg u hu, eg v hv, h]
  · intro v hv
    obtain ⟨τ,rfl⟩ := (hU v).mp hv
    let u := t (σ⁻¹*τ)
    have hu : u ∈ U := (hU _).mpr ⟨_,rfl⟩
    refine ⟨u,hu,?_⟩
    funext i
    apply Subtype.ext
    rw [← eg u hu, ht]
    change σ.val (σ.val.symm (τ.val i.val.val)) = (t τ i).val
    rw [ht,σ.val.apply_symm_apply]
  · intro u hu
    have h : (fun i => (σ.val.toRingHom.comp A.subtype) (u i)) =
        fun i => A.subtype (g u hu i) := funext (eg u hu)
    rw [h]


private theorem stable_res (A : ValuationSubring (AlgebraicClosure F))
    (σ : Gal(AlgebraicClosure F/F)) (q : ℕ) (hq : 0 < q)
    (hσ : ∀ x : A, ∃ y : A, y.val = σ x.val ∧ residue A y = residue A x ^ q) :
    σ ∈ A.decompositionSubgroup F := by
  have iff_mem (x : AlgebraicClosure F) : σ x ∈ A ↔ x ∈ A := by
    constructor
    · intro h
      by_contra hn
      have hx : x ≠ 0 := fun e => hn (e.symm ▸ A.zero_mem)
      let u : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left hn⟩
      obtain ⟨y, hy, hr⟩ := hσ u
      have uy : IsUnit y := by
        refine isUnit_of_dvd_one ⟨⟨σ x, h⟩, Subtype.ext ?_⟩
        change (1 : AlgebraicClosure F) = y.val * σ x
        rw [hy, ← map_mul, show u.val * x = 1 from inv_mul_cancel₀ hx, map_one]
      have uu : IsUnit u := (residue_ne_zero_iff_isUnit u).mp fun e =>
        (residue_ne_zero_iff_isUnit y).mpr uy (by rw [hr, e, zero_pow hq.ne'])
      obtain ⟨w, hw⟩ := uu.exists_right_inv
      have ew : x⁻¹ * w.val = 1 := congrArg A.subtype hw
      have e : w.val = x := ((inv_mul_eq_one₀ hx).mp ew).symm
      exact hn (e ▸ w.property)
    · intro hx
      obtain ⟨y, hy, _⟩ := hσ ⟨x,hx⟩
      exact (show y.val = σ x from hy) ▸ y.property
  apply MulAction.mem_stabilizer_iff.mpr
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  change σ⁻¹ x ∈ A ↔ x ∈ A
  rw [← iff_mem (σ⁻¹ x)]
  rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x]

def allRing (T : ValuationSubring (AlgebraicClosure F)) : Subring (AlgebraicClosure F) :=
  { add_mem' := fun hx hy g => by rw [map_add]; exact add_mem (hx g) (hy g)
    carrier := {z | ∀ g : Aut F, g z ∈ T}
    neg_mem' := fun hx g => by rw [map_neg]; exact neg_mem (hx g)
    mul_mem' := fun hx hy g => by rw [map_mul]; exact mul_mem (hx g) (hy g)
    one_mem' := fun g => by rw [map_one]; exact T.one_mem
    zero_mem' := fun g => by rw [map_zero]; exact T.zero_mem }

variable (T : ValuationSubring (AlgebraicClosure F))

def red (g : Aut F) : allRing T →+* ResidueField T :=
  (residue T).comp ((g.toRingHom.comp (allRing T).subtype).codRestrict T fun x => x.property g)

def act (g : Aut F) (x : allRing T) : allRing T := ⟨g x.val,fun h => x.property (h*g)⟩

theorem align (H : Subgroup (Aut F)) (g : Aut F)
    (fix : ∀ x : allRing T, (∀ σ : H, σ.val x.val = x.val) → red T g x = red T 1 x)
    (s : Finset (allRing T)) : ∃ σ : H, ∀ x ∈ s, red T σ.val x = red T g x := by
  classical
  let A := allRing T
  let t : H → ↥s → A := fun σ i => act T σ.val i.val
  have ht (σ) (i : ↥s) : (t σ i).val = σ.val i.val.val := rfl
  let U := (tuple_finite A H s t ht).toFinset
  have hU (u) : u ∈ U ↔ ∃ σ, t σ = u := Set.Finite.mem_toFinset _
  have same : (orbitPoly U).map (MvPolynomial.map (red T g)) =
      (orbitPoly U).map (MvPolynomial.map (red T 1)) := by
    ext n : 2
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    apply MvPolynomial.ext
    intro d
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    apply fix
    intro σ
    have h := congrArg (fun P : Polynomial (MvPolynomial ↥s (AlgebraicClosure F)) =>
      (P.coeff n).coeff d) (orbit_invariant A H s t ht U hU σ)
    simp only [Polynomial.coeff_map, MvPolynomial.coeff_map] at h
    exact h
  let v : ↥s → ResidueField T := fun i => red T g i.val
  have root := (orbit_root U (red T g) v).mpr ⟨t 1,(hU _).mpr ⟨_,rfl⟩,rfl⟩
  rw [same] at root
  obtain ⟨u,hu,he⟩ := (orbit_root U (red T 1) v).mp root
  obtain ⟨σ,rfl⟩ := (hU u).mp hu
  exact ⟨σ,fun x hx => (congrFun he ⟨x,hx⟩).symm⟩

theorem inertia_of_red (g : Aut F) (he : ∀ x : allRing T, red T g x = red T 1 x) :
    ∃ a : D T, a ∈ T.inertiaSubgroup F ∧ a.val = g := by
  have hh (x : T) : ∃ y : T, y.val = g x.val ∧ residue T y = residue T x := by
    obtain ⟨u,v,hv,hx,hu',hv'⟩ := fraction_all T x
    let b : T := ⟨g u.val,hu' g⟩
    let d : T := ⟨g v.val,hv' g⟩
    have rb : residue T b = residue T u := he ⟨u.val,hu'⟩
    have rd : residue T d = residue T v := he ⟨v.val,hv'⟩
    have hn : residue T d ≠ 0 := rd ▸ (residue_ne_zero_iff_isUnit _).mpr hv
    have hd := isUnit_of_map_unit (residue T) d (isUnit_iff_ne_zero.mpr hn)
    let a : T := b * ↑hd.unit⁻¹
    have ha : a * d = b := by
      change (b * ↑hd.unit⁻¹) * ↑hd.unit = _
      rw [mul_assoc, Units.inv_mul, mul_one]
    refine ⟨a,?_,?_⟩
    · apply mul_right_cancel₀ (hd.map T.subtype).ne_zero
      change T.subtype a * T.subtype d = g x.val * g v.val
      rw [← map_mul,ha,← map_mul]
      exact congrArg g (congrArg Subtype.val hx.symm)
    · apply mul_right_cancel₀ hn
      rw [← map_mul,ha,rb,rd,← map_mul,hx]
  let a : D T := ⟨g,stable_res T g 1 (by decide) (by simpa using hh)⟩
  refine ⟨a,?_,rfl⟩
  change MulSemiringAction.toRingAut (D T) (ResidueField T) a = 1
  apply RingEquiv.ext
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨y,hy,e⟩ := hh x
  change residue T (a • x) = residue T x
  rwa [show a • x = y from Subtype.ext hy.symm]

def fixY (y : AlgebraicClosure F) : Subgroup (Aut F) where
  carrier := {σ | σ y = y}
  one_mem' := rfl
  mul_mem' := by
    intro g h hg hh
    change g (h y) = _
    exact (congrArg g hh).trans hg
  inv_mem' := by
    intro g hg
    exact g.symm_apply_eq.mpr (Eq.symm hg)

theorem separate {y : AlgebraicClosure F}
    (hy : ∀ a : D T, a ∈ T.inertiaSubgroup F → a.val y = y)
    (g : Aut F) (hne : g y ≠ y) :
    ∃ x : allRing T, (∀ σ : fixY y, σ.val x.val = x.val) ∧ red T g x ≠ red T 1 x := by
  classical
  by_contra! h
  let := compact_aut F
  let S (x : allRing T) : Set (Aut F) := {σ | σ y = y ∧ red T σ x = red T g x}
  have hc (x : allRing T) : IsClosed (S x) := by
    apply isClosed_of_closure_subset
    intro a ha
    obtain ⟨b,⟨bn,be⟩,eb,ex⟩ :=
      ((mem_closure_iff_frequently.mp ha).and_eventually ((ev_agree a y).and (ev_agree a x.val))).exists
    have er : red T b x = red T a x := congrArg (residue T) (show
      (⟨b x.val,x.property b⟩ : T) = ⟨a x.val,x.property a⟩ from Subtype.ext ex)
    exact ⟨eb.symm.trans bn,er.symm.trans be⟩
  have hf (s : Finset (allRing T)) : (⋂ x ∈ s, S x).Nonempty := by
    obtain ⟨a,ha⟩ := align T (fixY y) g h s
    exact ⟨a.val,Set.mem_iInter₂.mpr fun x hx => ⟨a.property,ha x hx⟩⟩
  obtain ⟨a,ha⟩ := CompactSpace.iInter_nonempty hc hf
  have ha' (x : allRing T) := Set.mem_iInter.mp ha x
  have he (x : allRing T) : red T (g*a⁻¹) x = red T 1 x := by
    have e := (ha' (act T a⁻¹ x)).2
    change red T (a*a⁻¹) x = red T (g*a⁻¹) x at e
    rwa [mul_inv_cancel,eq_comm] at e
  obtain ⟨b,hb,eb⟩ := inertia_of_red T _ he
  have e := hy b hb
  rw [eb] at e
  change g (a.symm y) = y at e
  exact hne (by rwa [a.symm_apply_eq.mpr (ha' 0).1.symm] at e)
end Sep
end
end LB4
end

-- Trace
section
namespace LB4
noncomputable section
open Field IntermediateField IsLocalRing

variable {F : Type} [Field F] (T : ValuationSubring (AlgebraicClosure F))

theorem finite_conj (x : AlgebraicClosure F) :
    (Set.range fun g : Aut F => g x).Finite := by
  classical
  apply (((minpoly F x).aroots (AlgebraicClosure F)).toFinset.finite_toSet).subset
  rintro _ ⟨g,rfl⟩
  rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
  refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
  change Polynomial.aeval (g.toAlgHom x) (minpoly F x) = 0
  rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]

namespace Sep
-- Same denominator polynomial as in the local lifting argument.
private def den {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => x
  | n+1 => den x n * (den x n - 1) + 1

private lemma map_den {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (x : R) (n : ℕ) : f (den x n) = den (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [den, map_add, map_mul, map_sub, map_one, ih, ← den]

private lemma den_nonzero {R : Type} [CommRing R] [Nontrivial R] (x : R) :
    ∃ m : ℕ, ∀ n ≥ m, den x n ≠ 0 := by
  by_cases h : ∃ m, den x m = 0
  · obtain ⟨m, hm⟩ := h
    refine ⟨m+1, fun n hn => ?_⟩
    have h1 : den x n = 1 := by
      induction n, hn using Nat.le_induction with
      | base => simp only [den, hm, zero_mul, zero_add]
      | succ n _ ih => simp only [den, ih, sub_self, mul_zero, zero_add]
    exact h1.symm ▸ one_ne_zero
  · exact ⟨0, fun n _ e => h ⟨n, e⟩⟩

private lemma eventual_large {L : Type} [Field L] (B : ValuationSubring L) (x : L) :
    ∃ m : ℕ, ∀ n ≥ m, max 1 (B.valuation x) ≤ B.valuation (den x n) := by
  by_cases hx : x ∈ B
  · let u : B := ⟨x,hx⟩
    obtain ⟨m, hm⟩ := den_nonzero (residue B u)
    refine ⟨m, fun n hn => ?_⟩
    have hu : IsUnit (den u n) := (residue_ne_zero_iff_isUnit _).mp (by
      rw [map_den]
      exact hm n hn)
    have h := (B.valuation_eq_one_iff _).mp hu
    change B.valuation (B.subtype (den u n)) = 1 at h
    rw [map_den] at h
    rw [max_eq_left ((B.valuation_le_one_iff x).mpr hx)]
    exact h.ge
  · have h : 1 < B.valuation x := lt_of_not_ge (mt (B.valuation_le_one_iff x).mp hx)
    refine ⟨0, fun n _ => ?_⟩
    rw [max_eq_right h.le]
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      specialize ih (Nat.zero_le n)
      have h' := h.trans_le ih
      have hv : B.valuation (den x n - 1) = B.valuation (den x n) :=
        B.valuation.map_sub_eq_of_lt_left (by rw [map_one]; exact h')
      have he : B.valuation (den x n) ≤ B.valuation (den x n * (den x n - 1)) := by
        rw [map_mul,hv]
        exact le_mul_of_one_le_right zero_le h'.le
      rw [den, B.valuation.map_add_eq_of_lt_left (by rw [map_one]; exact h'.trans_le he)]
      exact ih.trans he



theorem bound_orbit {y : AlgebraicClosure F} (hn : y ≠ 0)
    (hs : y ∈ separableClosure F (AlgebraicClosure F))
    (hy : ∀ a : D T, a ∈ T.inertiaSubgroup F → a.val y = y) :
    ∃ x : AlgebraicClosure F, x ∈ separableClosure F (AlgebraicClosure F) ∧
      (∀ a : D T, a ∈ T.inertiaSubgroup F → a.val x = x) ∧
      T.valuation x = T.valuation y ∧ ∀ g : Aut F, T.valuation (g x) ≤ T.valuation y := by
  classical
  obtain ⟨m,r,hm,_,e⟩ := T.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic (R := F) y)
  let c := algebraMap F (AlgebraicClosure F) r
  let z := y^m / c
  have hy0 : T.valuation y ≠ 0 := (map_ne_zero _).mpr hn
  have hc : T.valuation c ≠ 0 := e ▸ pow_ne_zero _ hy0
  have he : T.valuation z = 1 := by
    unfold z
    rw [map_div₀,map_pow,e,div_self hc]
  choose k hk using eventual_large T
  let U := (finite_conj z).toFinset
  let n := U.sup k
  have hbound (g : Aut F) : max 1 (T.valuation (g z)) ≤ T.valuation (g (den z n)) := by
    change _ ≤ T.valuation (g.toRingHom _)
    rw [map_den]
    exact hk _ _ (Finset.le_sup (f := k) ((Set.Finite.mem_toFinset _).mpr ⟨g,rfl⟩))
  have hz : z ∈ T := (T.valuation_le_one_iff _).mp he.le
  have hden : T.valuation (den z n) = 1 := by
    apply le_antisymm _ ((le_max_left _ _).trans (hbound 1))
    let a : T := ⟨z,hz⟩
    have le := (T.valuation_le_one_iff _).mpr (den a n).property
    change T.valuation (T.subtype (den a n)) ≤ 1 at le
    rw [map_den] at le
    exact le
  refine ⟨y / den z n,?_,?_,by rw [map_div₀,hden,div_one],?_⟩
  · let B := separableClosure F (AlgebraicClosure F)
    have hzs : z ∈ B := B.div_mem (pow_mem hs _) (B.algebraMap_mem r)
    have hd : den z n ∈ B := by
      generalize n = j
      induction j with
      | zero => exact hzs
      | succ i ih =>
        rw [den]
        exact add_mem (mul_mem ih (sub_mem ih (one_mem _))) (one_mem _)
    exact B.div_mem hs hd
  · intro a ha
    have eq : a.val z = z := by unfold z c;rw [map_div₀,map_pow,hy _ ha,a.val.commutes]
    have hd : a.val (den z n) = den z n := (map_den a.val.toRingHom _ _).trans
      (congrArg (fun x => den x n) eq)
    rw [map_div₀,hd,hy _ ha]
  · intro g
    have h := hbound g
    have h1 := (le_max_left _ _).trans h
    have hd : 0 < T.valuation (g (den z n)) := zero_lt_one.trans_le h1
    rw [map_div₀,map_div₀,div_le_iff₀ hd]
    apply (pow_le_pow_iff_left₀ zero_le zero_le hm.ne').mp
    rw [mul_pow,e]
    have h2 := (le_max_right _ _).trans h
    unfold z c at h2
    rw [map_div₀,map_pow,g.commutes,map_div₀,map_pow,div_le_iff₀
      (lt_of_le_of_ne zero_le hc.symm),mul_comm] at h2
    apply h2.trans
    apply mul_le_mul_of_nonneg_left _ zero_le
    simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ m from hm)

def allowed (y z : AlgebraicClosure F) : Prop :=
  z ∈ separableClosure F (AlgebraicClosure F) ∧ (∀ g : fixY y, g.val z = z) ∧
    ∀ g : Aut F, T.valuation (g z) ≤ 1

theorem distinguish (p : ℕ) [hp : Fact p.Prime] [CharP F p] {y : AlgebraicClosure F}
    (hy : ∀ a : D T, a ∈ T.inertiaSubgroup F → a.val y = y)
    (g : Aut F) (hne : g y ≠ y) :
    ∃ x, allowed T y x ∧ T.valuation (x - g x) = 1 := by
  obtain ⟨a,ha,ne⟩ := separate T hy g hne
  have he : T.valuation (a.val - g a.val) = 1 := by
    have nu : residue T ((⟨a.val,a.property 1⟩ : T) - ⟨g a.val,a.property g⟩) ≠ 0 := by
      rw [map_sub,sub_ne_zero]
      exact Ne.symm ne
    exact (T.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp nu)
  obtain ⟨i,hi⟩ := sep_pow p a.val
  refine ⟨_,⟨hi,fun h => by rw [map_pow,ha h],fun h => ?_⟩,?_⟩
  · rw [map_pow,map_pow]
    exact pow_le_one₀ zero_le ((T.valuation_le_one_iff _).mpr (a.property _))
  · rw [map_pow,← sub_pow_char_pow,map_pow,he,one_pow]

theorem allowed.eq {y z : AlgebraicClosure F} (ha : allowed T y z)
    {g h : Aut F} (e : g y = h y) : g z = h z := by
  have he : h⁻¹*g ∈ fixY y := h.symm_apply_eq.mpr e
  exact h.symm_apply_eq.mp (ha.2.1 ⟨_,he⟩)

variable {ι : Type} [Fintype ι]

-- Linear independence argument with the valuation kept explicit. Reducing
-- the support by one point uses a difference of two integral multipliers.
theorem isolate {y : AlgebraicClosure F} (r : ι → Aut F)
    (j : ι) (hr : r j y = y)
    (sep : ∀ i, i ≠ j → ∃ x, allowed T y x ∧ T.valuation (x - r i x) = 1)
    (S : Finset ι) (w : ι → AlgebraicClosure F)
    (hw : ∀ i, T.valuation (w i) ≤ T.valuation y)
    (hj : T.valuation (w j) = T.valuation y)
    (hz : ∀ i, i ≠ j → i ∉ S → w i = 0) :
    ∃ z, allowed T y z ∧ T.valuation (∑ i, w i * r i z) = T.valuation y := by
  classical
  induction S using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨1,⟨one_mem _,fun _ => map_one _,fun g => by rw [map_one,map_one]⟩,?_⟩
    rw [Finset.sum_eq_single j, map_one,mul_one,hj]
    · exact fun i _ h => by rw [hz i h (Finset.notMem_empty _),zero_mul]
    · simp
  | @insert k s hk ih =>
    by_cases hkj : k = j
    · subst k
      exact ih w hw hj (fun i hi hi' => hz _ hi (by simp [hi,hi']))
    obtain ⟨x,hx,ex⟩ := sep k hkj
    let u (i : ι) := w i * (r i x - r k x)
    have hu (i) : T.valuation (u i) ≤ T.valuation y := by
      unfold u
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (T.valuation.map_sub_le (hx.2.2 _) (hx.2.2 _))).trans (hw _)
    have eu : T.valuation (u j) = T.valuation y := by
      have e : r j x = x := hx.eq T (h := 1) hr
      unfold u
      rw [e, map_mul,ex,mul_one,hj]
    have zu (i) (hi : i ≠ j) (he : i ∉ s) : u i = 0 := by
      unfold u
      by_cases e : i = k
      · rw [e,sub_self,mul_zero]
      rw [hz i hi (by simp [e,he]),zero_mul]
    obtain ⟨z,hz',ez⟩ := ih u hu eu zu
    have hmul : allowed T y (x*z) := by
      refine ⟨mul_mem hx.1 hz'.1,fun g => by rw [map_mul,hx.2.1 g,hz'.2.1 g],fun g => ?_⟩
      rw [map_mul,map_mul]
      exact (mul_le_of_le_one_right zero_le (hz'.2.2 _)).trans (hx.2.2 _)
    by_contra! he
    have hlt (a) (ha : allowed T y a) :
        T.valuation (∑ i, w i * r i a) < T.valuation y := by
      apply lt_of_le_of_ne _ (he a ha)
      apply T.valuation.map_sum_le
      intro i _
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (ha.2.2 _)).trans (hw _)
    have eq : ∑ i, u i * r i z = (∑ i, w i * r i (x*z)) - (r k x) * ∑ i, w i * r i z := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold u
      rw [map_mul]
      ring
    rw [eq] at ez
    apply ez.not_lt
    exact T.valuation.map_sub_lt (hlt _ hmul) (by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le (hx.2.2 _)).trans_lt (hlt _ hz'))
end Sep
end
end LB4
end

-- LocalValue
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] (p : ℕ) [Fact p.Prime]

theorem inertia_to_rational [CharP F p] (T : ValuationSubring (AlgebraicClosure F))
    {y : AlgebraicClosure F} (hn : y ≠ 0)
    (hs : y ∈ separableClosure F (AlgebraicClosure F))
    (hy : ∀ a : D T, a ∈ T.inertiaSubgroup F → a.val y = y) :
    ∃ z ∈ (algebraMap F (AlgebraicClosure F)).range, T.valuation z = T.valuation y := by
  classical
  obtain ⟨x,hx,hi,he,hmax⟩ := Sep.bound_orbit T hn hs hy
  let A := Set.range fun g : Aut F => g x
  let : Fintype A := (finite_conj x).fintype
  choose r hr using (fun i : A => show ∃ g : Aut F, g x = i.val from i.property)
  let j : A := ⟨x,1,rfl⟩
  have hj : r j x = x := hr _
  have hsep (i : A) (ne : i ≠ j) :
      ∃ a, Sep.allowed T x a ∧ T.valuation (a - r i a) = 1 :=
    Sep.distinguish T p hi _ (fun h => ne (Subtype.ext ((hr i).symm.trans h)))
  obtain ⟨a,ha,ea⟩ := Sep.isolate T r j hj hsep Finset.univ (fun i => (i : A).val)
    (fun i => by rw [← hr,he]; exact hmax _) rfl (by simp)
  let z := ∑ i : A, i.val * r i a
  refine ⟨z,rational_of_fixed p ?_ ?_,ea.trans he⟩
  · unfold z
    apply sum_mem
    intro i _
    rw [← hr i]
    exact mul_mem ((map_mem_separableClosure_iff (r i).toAlgHom).mpr hx)
      ((map_mem_separableClosure_iff (r i).toAlgHom).mpr ha.1)
  · intro g
    let φ (g : Aut F) (i : A) : A := ⟨g i.val,g*r i,congrArg g (hr i)⟩
    have hb : Function.Bijective (φ g) := by
      apply Function.bijective_iff_has_inverse.mpr
      exact ⟨φ g.symm,fun i => Subtype.ext (g.symm_apply_apply _),
        fun i => Subtype.ext (g.apply_symm_apply _)⟩
    unfold z
    rw [map_sum]
    refine Fintype.sum_bijective (φ g) hb _ _ (fun i => ?_)
    rw [map_mul]
    have eq : (g*r i) x = r (φ g i) x := (congrArg g (hr i)).trans (hr (φ g i)).symm
    exact congrArg (fun b => g i.val * b) (ha.eq T eq)

theorem inertia_value [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    (w : Prolong F) (t : ∀ v, K (w v))
    (hw : ∀ v, Above v (w v)) (ht : ∀ v, Uniform (w v) (t v)) (v : Place F)
    {y : AlgebraicClosure F} (hn : y ≠ 0)
    (hs : y ∈ separableClosure F (AlgebraicClosure F))
    (hy : ∀ a : D (w v), a ∈ (w v).inertiaSubgroup F → a.val y = y) :
    ∃ m : ℤ, (w v).valuation y = Valued.v (t v) ^ m := by
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  obtain ⟨z,hz,e⟩ := inertia_to_rational p _ hn hs hy
  have hne : z ≠ 0 := (map_ne_zero _).mp (e.trans_ne ((map_ne_zero _).mpr hn))
  rw [← e]
  exact rational_value p w t hw ht v hne hz
end
end LB4
end

-- Quant
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] {T : ValuationSubring (AlgebraicClosure F)}
    {R : IntermediateField F (AlgebraicClosure F)} [Normal F R]
    {ι : Type} [Fintype ι]

def av (r : ι → D T) (w : ι → AlgebraicClosure F) (b : AlgebraicClosure F) :=
  ∑ i, w i * (r i).val b

set_option maxHeartbeats 850000 in
theorem lower_bound (r : ι → D T) (j : ι)
    (hd : ∀ i, i ≠ j → ¬ EqualOn R (r j).val (r i).val)
    (q : T.ValueGroup) (hsmall : ∀ x : AlgebraicClosure F, x ≠ 0 → ∃ m : ℕ, q^m ≤ T.valuation x)
    (S : Finset ι) :
    ∃ n : ℕ, ∀ w : ι → AlgebraicClosure F, w j ≠ 0 → (∀ i, i ≠ j → i ∉ S → w i = 0) →
      ∃ b ∈ R, b ≠ (0 : AlgebraicClosure F) ∧
        q^n * T.valuation (w j) * T.valuation b ≤ T.valuation (av r w b) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0,fun w _ hz => ⟨1,one_mem _,one_ne_zero,?_⟩⟩
    rw [av,Finset.sum_eq_single j,pow_zero,one_mul,map_one,map_one,mul_one,mul_one]
    · exact fun i _ hi => by rw [hz i hi (Finset.notMem_empty _),zero_mul]
    · simp
  | @insert k S _ ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases he : k = j
    · subst k
      exact ⟨n,fun w hw hz => hn w hw (fun i hi hi' => hz i hi (by simp [hi,hi']))⟩
    have hx : ∃ x ∈ R, (r j).val x ≠ (r k).val x := by
      by_contra! h
      apply hd k he
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      rw [AlgEquiv.restrictNormalHom_apply,AlgEquiv.restrictNormalHom_apply]
      exact h _ x.property
    obtain ⟨x,hx,ne⟩ := hx
    have nx : x ≠ 0 := fun e => ne (by rw [e,map_zero,map_zero])
    let d (i : ι) := (r i).val x - (r k).val x
    have nd : d j ≠ 0 := sub_ne_zero.mpr ne
    obtain ⟨m,hm⟩ := hsmall (d j / x) (div_ne_zero nd nx)
    rw [map_div₀,le_div_iff₀ (lt_of_le_of_ne zero_le ((map_ne_zero _).mpr nx).symm)] at hm
    refine ⟨n+m,fun w hw hz => ?_⟩
    let u (i : ι) := w i * d i
    have hu (i) (hi : i ≠ j) (hi' : i ∉ S) : u i = 0 := by
      by_cases e : i = k
      · simp [u,d,e]
      unfold u
      rw [hz i hi (by simp [e,hi']),zero_mul]
    obtain ⟨b,hb,nb,lb⟩ := hn u (mul_ne_zero hw nd) hu
    have eq : av r u b = av r w (x*b) - (r k).val x * av r w b := by
      unfold av
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      unfold u d
      rw [map_mul]
      ring
    have le : q^(n+m) * T.valuation (w j) * T.valuation (x*b) ≤ T.valuation (av r u b) := by
      apply le_trans _ lb
      unfold u
      rw [map_mul,map_mul,pow_add]
      calc
        _ = q^n * T.valuation (w j) * (q^m * T.valuation x) * T.valuation b := by ac_rfl
        _ ≤ q^n * T.valuation (w j) * T.valuation (d j) * T.valuation b := by gcongr
        _ = _ := by ac_rfl
    by_cases h : q^(n+m) * T.valuation (w j) * T.valuation b ≤ T.valuation (av r w b)
    · exact ⟨b,hb,nb,h⟩
    refine ⟨x*b,mul_mem hx hb,mul_ne_zero nx nb,?_⟩
    by_contra! he'
    apply le.not_gt
    rw [eq]
    refine T.valuation.map_sub_lt he' ?_
    rw [map_mul,d_iso,map_mul,mul_left_comm (q^(n+m) * _) (T.valuation x)]
    exact mul_lt_mul_of_pos_left (lt_of_not_ge h)
      (lt_of_le_of_ne zero_le ((map_ne_zero _).mpr nx).symm)

variable {p : ℕ}

def inertiaImage (R : IntermediateField F (AlgebraicClosure F)) [Normal F R]
    (T : ValuationSubring (AlgebraicClosure F)) :=
  (T.inertiaSubgroup F).map ((AlgEquiv.restrictNormalHom R).comp (D T).subtype)

theorem finite_inertia [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F]
    [FunctionField (ZMod p) F] (h : Finite (imageGeom R p)) (T : ValuationSubring (AlgebraicClosure F)) :
    Finite (inertiaImage R T) := by
  have he : inertiaImage R T ≤ imageGeom R p := by
    rintro _ ⟨g,hg,rfl⟩
    exact ⟨g.val,inertia_geometric p T g hg,rfl⟩
  exact Finite.of_injective (Subgroup.inclusion he) (Subgroup.inclusion_injective he)

structure Reps (R : IntermediateField F (AlgebraicClosure F)) [Normal F R]
    (T : ValuationSubring (AlgebraicClosure F)) where
  r : inertiaImage R T → D T
  hr : ∀ i, r i ∈ T.inertiaSubgroup F
  er : ∀ i, AlgEquiv.restrictNormalHom R (r i).val = i.val

theorem get_reps (R : IntermediateField F (AlgebraicClosure F)) [Normal F R]
    (T : ValuationSubring (AlgebraicClosure F)) : Nonempty (Reps R T) := by
  choose r hr er using fun i : inertiaImage R T => show ∃ g ∈ T.inertiaSubgroup F,
    AlgEquiv.restrictNormalHom R g.val = i.val from i.property
  exact ⟨r,hr,er⟩

variable (d : Reps R T)

theorem Reps.translate (g : D T) (hg : g ∈ T.inertiaSubgroup F) :
    ∃ a : inertiaImage R T, ∀ i, EqualOn R (g.val * (d.r i).val) (d.r (a*i)).val := by
  let a : inertiaImage R T := ⟨_,g,hg,rfl⟩
  refine ⟨a,fun i => ?_⟩
  unfold EqualOn
  rw [map_mul,d.er,d.er]
  rfl

variable [Fintype (inertiaImage R T)]

theorem Reps.lower (q : T.ValueGroup)
    (hsmall : ∀ x : AlgebraicClosure F, x ≠ 0 → ∃ m : ℕ, q^m ≤ T.valuation x) :
    ∃ n : ℕ, ∀ w : inertiaImage R T → AlgebraicClosure F, w 1 = 1 →
      ∃ b ∈ R, b ≠ (0 : AlgebraicClosure F) ∧
        q^n * T.valuation b ≤ T.valuation (av d.r w b) := by
  have h (i) (e : i ≠ 1) : ¬EqualOn R (d.r 1).val (d.r i).val := by
    rw [EqualOn,d.er,d.er]
    exact fun h => e (Subtype.ext h.symm)
  obtain ⟨n,hn⟩ := lower_bound d.r 1 h q hsmall Finset.univ
  refine ⟨n,fun w hw => ?_⟩
  obtain ⟨b,hb,nb,le⟩ := hn w (hw.trans_ne one_ne_zero) (by simp)
  rw [hw,map_one,mul_one] at le
  exact ⟨b,hb,nb,le⟩
end
end LB4
end

-- Average
section
namespace LB4
noncomputable section
open Field IntermediateField
variable {F : Type} [Field F] {T : ValuationSubring (AlgebraicClosure F)}
    {R : IntermediateField F (AlgebraicClosure F)} [Normal F R] {p : ℕ}
    {L J : IntermediateField F (AlgebraicClosure F)} [Normal F J]
    {C : Aut F → Aut F → AlgebraicClosure F} {s : Aut F}
    {q : T.ValueGroup}

def Close (T : ValuationSubring (AlgebraicClosure F)) (q : T.ValueGroup) (x : AlgebraicClosure F) :=
  T.valuation (x - 1) < q

theorem Close.unit {x : AlgebraicClosure F} (h : Close T q x) (le : q ≤ 1) :
    T.valuation x = 1 := by
  have h' : T.valuation (x-1) < T.valuation 1 := by rw [map_one];exact lt_of_lt_of_le h le
  rw [← sub_add_cancel x 1,T.valuation.map_add_eq_of_lt_right h',map_one]

theorem Close.mul {x y : AlgebraicClosure F} (h : Close T q x) (k : Close T q y) (le : q ≤ 1) :
    Close T q (x*y) := by
  unfold Close
  rw [show x*y - 1 = x*(y-1) + (x-1) by ring]
  apply T.valuation.map_add_lt _ h
  rw [map_mul,h.unit le,one_mul]
  exact k

theorem Close.div {x y : AlgebraicClosure F} (h : Close T q x) (k : Close T q y) (le : q ≤ 1) :
    Close T q (x/y) := by
  have ne : y ≠ 0 := (map_ne_zero _).mp ((k.unit le).trans_ne one_ne_zero)
  unfold Close
  rw [div_sub_one ne,map_div₀,k.unit le,div_one,← sub_sub_sub_cancel_right x y 1]
  exact T.valuation.map_sub_lt h k

theorem Close.act {x : AlgebraicClosure F} (h : Close T q x) (g : D T) :
    Close T q (g.val x) := by
  unfold Close
  rw [← map_one g.val,← map_sub,d_iso]
  exact h

theorem Close.weaken {x : AlgebraicClosure F} {r : T.ValueGroup} (h : Close T q x)
    (he : q ≤ r) : Close T r x := lt_of_lt_of_le h he

variable [Fintype (inertiaImage R T)] (d : Reps R T)

def Bound (d : Reps R T) (q : T.ValueGroup) :=
  ∀ w : inertiaImage R T → AlgebraicClosure F, w 1 = 1 →
    ∃ b ∈ R, b ≠ (0 : AlgebraicClosure F) ∧
      q * T.valuation b ≤ T.valuation (av d.r w b)

theorem av_in {w : inertiaImage R T → AlgebraicClosure F} (hw : ∀ i, w i ∈ R)
    {b : AlgebraicClosure F} (hb : b ∈ R) : av d.r w b ∈ R := by
  apply sum_mem
  exact fun i _ => mul_mem (hw i) (normal_apply _ hb)

theorem av_fixed {b : AlgebraicClosure F} (hb : b ∈ R)
    (g : D T) (hg : g ∈ T.inertiaSubgroup F) :
    g.val (av d.r (fun _ => 1) b) = av d.r (fun _ => 1) b := by
  obtain ⟨a,ha⟩ := d.translate g hg
  unfold av
  rw [map_sum]
  refine Fintype.sum_bijective (fun i => a*i) (Group.mulLeft_bijective a) _ _ (fun i => ?_)
  rw [one_mul,one_mul]
  exact equalOn_apply (ha i) hb

theorem av_exact (h : Bound d q) (hq : 0 < q) {y : AlgebraicClosure F} (hy : y ∈ R)
    (ny : y ≠ 0) (hi : ∀ g ∈ T.inertiaSubgroup F, Close T q (g.val y / y)) :
    ∃ u ∈ R, (∀ g ∈ T.inertiaSubgroup F, g.val u = u) ∧ T.valuation u = T.valuation y := by
  obtain ⟨b,hb,nb,le⟩ := h (fun _ => 1) rfl
  let z := av d.r (fun _ => 1) b
  let a := av d.r (fun _ => 1) (y*b)
  have hz : 0 < T.valuation z :=
    lt_of_lt_of_le (mul_pos hq (lt_of_le_of_ne zero_le ((map_ne_zero _).mpr nb).symm)) le
  have nz := (map_ne_zero T.valuation).mp hz.ne'
  have hby : y*b ∈ R := mul_mem hy hb
  refine ⟨a / z,R.div_mem (av_in d (fun _ => one_mem _) hby) (av_in d (fun _ => one_mem _) hb),
    fun g hg => by rw [map_div₀,av_fixed d hby g hg,av_fixed d hb g hg],?_⟩
  have py := lt_of_le_of_ne zero_le ((map_ne_zero T.valuation).mpr ny).symm
  have pb := lt_of_le_of_ne zero_le ((map_ne_zero T.valuation).mpr nb).symm
  have he : T.valuation (a - y*z) < T.valuation (y*z) := by
    rw [map_mul]
    unfold a z av
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply T.valuation.map_sum_lt' (mul_pos py hz)
    intro i _
    have hi' := hi _ (d.hr i)
    rw [Close,div_sub_one ny,map_div₀,div_lt_iff₀ py] at hi'
    rw [one_mul,one_mul,map_mul,← sub_mul,map_mul,d_iso (d.r i) b]
    calc
      _ < q * T.valuation y * T.valuation b := mul_lt_mul_of_pos_right hi' pb
      _ = T.valuation y * (q * T.valuation b) := by ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left le zero_le
  have e : T.valuation a = T.valuation (y*z) :=
    (congrArg T.valuation (sub_add_cancel a (y*z))).symm.trans
      (T.valuation.map_add_eq_of_lt_right he)
  rw [map_div₀,e,map_mul,mul_div_cancel_right₀ _ hz.ne']

variable (b : LiftData p R C s) (hc : FactorSet p L J C)
    (geom : ∀ g ∈ T.inertiaSubgroup F, g.val ∈ Geometric p F)
    (near : ∀ g ∈ T.inertiaSubgroup F, ∀ h ∈ Weil p F,
      Close T (q*q) (C g.val h) ∧ Close T (q*q) (C h g.val))

include hc geom near in
theorem unit_inertia (le : q ≤ 1) (g : D T) (hg : g ∈ T.inertiaSubgroup F) :
    T.valuation (b.u g.val) = 1 := by
  let a : inertiaImage R T := ⟨_,g,hg,rfl⟩
  let n := Fintype.card (inertiaImage R T)
  have e : EqualOn R (g.val^n) 1 := by
    rw [EqualOn,map_pow,map_one]
    exact congrArg Subtype.val (show a ^ n = 1 from pow_card_eq_one)
  have hu : b.u 1 = 1 := b.one hc
  have hpow (i : ℕ) : T.valuation (b.u (g.val^i)) = T.valuation (b.u g.val) ^ i := by
    induction i with
    | zero => rw [pow_zero,pow_zero,hu,map_one]
    | succ i ih =>
      have hi : g.val^i ∈ Geometric p F := (geoGroup p F).pow_mem (geom _ hg) _
      have hv := (near _ hg _ (geometric_in_weil hi)).1.unit
        ((mul_le_of_le_one_right zero_le le).trans le)
      rw [pow_succ',← b.ug _ (geom _ hg) _ hi,prodVal,map_div₀,hv,div_one,map_mul,d_iso,ih,pow_succ]
  apply (pow_eq_one_iff_of_nonneg zero_le (show n ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← hpow,b.uf _ _ e,hu,map_one]

set_option maxHeartbeats 1100000 in
include hc geom near in
theorem av_twist (h : Bound d q) (hq : 0 < q) (le : q ≤ 1) :
    ∃ z ∈ R, z ≠ (0 : AlgebraicClosure F) ∧
      ∀ g ∈ T.inertiaSubgroup F, Close T q (b.u g.val * g.val z / z) := by
  let w (i : inertiaImage R T) := b.u (d.r i).val
  have e : EqualOn R (d.r 1).val 1 := by rw [EqualOn,d.er,map_one];rfl
  have hw : w 1 = 1 := (b.uf _ _ e).trans (b.one hc)
  obtain ⟨x,hx,nx,lb⟩ := h w hw
  let z := av d.r w x
  have px := lt_of_le_of_ne zero_le ((map_ne_zero T.valuation).mpr nx).symm
  have hz : 0 < T.valuation z := (mul_pos hq px).trans_le lb
  have nz := (map_ne_zero T.valuation).mp hz.ne'
  refine ⟨z,av_in d (fun _ => b.um _) hx,nz,fun g hg => ?_⟩
  obtain ⟨a,ha⟩ := d.translate g hg
  rw [Close,div_sub_one nz,map_div₀,div_lt_iff₀ hz]
  have eq : b.u g.val * g.val z - z = ∑ i, (C g.val (d.r i).val - 1) *
      (w (a*i) * (d.r (a*i)).val x) := by
    have er : z = ∑ i, w (a*i) * (d.r (a*i)).val x :=
      (Fintype.sum_bijective (fun i => a*i) (Group.mulLeft_bijective a) _
        (fun i => w i * (d.r i).val x) (fun _ => rfl)).symm
    conv => lhs;rhs;rw [er]
    unfold z av
    rw [map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hval := b.ug _ (geom _ hg) _ (geom _ (d.hr i))
    rw [prodVal,b.uf _ _ (ha i),div_eq_iff (hc.nz _ _)] at hval
    have ha' : g.val ((d.r i).val x) = (d.r (a*i)).val x := equalOn_apply (ha i) hx
    unfold w
    rw [map_mul,ha',← mul_assoc,mul_comm (b.u g.val),hval]
    ring
  rw [eq]
  apply T.valuation.map_sum_lt' (mul_pos hq hz)
  intro i _
  have hu : T.valuation (w (a*i)) = 1 := unit_inertia b hc geom near le _ (d.hr _)
  rw [map_mul,map_mul,hu,one_mul,d_iso]
  have hv := (near g hg _ (geometric_in_weil (geom _ (d.hr i)))).1
  apply (mul_lt_mul_of_pos_right hv px).trans_le
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left lb zero_le

end
end LB4
end

-- LocalTwist
section
namespace LB4
noncomputable section
open Field IntermediateField
variable {F : Type} [Field F] {T : ValuationSubring (AlgebraicClosure F)}
    {R : IntermediateField F (AlgebraicClosure F)} [Normal F R] {p : ℕ}
    {L J : IntermediateField F (AlgebraicClosure F)} [Normal F J]
    {C : Aut F → Aut F → AlgebraicClosure F} {s : Aut F}
    {q : T.ValueGroup}

theorem corrected_ratio {K : Type} [Field K] {a b c d e f z t x y : K}
    (ha : a ≠ 0) (_hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : f ≠ 0) (hz : z ≠ 0) (ht : t ≠ 0) (hx : x ≠ 0)
    (eq : e*a/c = b*f/d) :
    (e*y/x)/(f*t/z) = (c * (b*y/t)) / (d * (a*x/z)) := by
  rw [div_eq_div_iff hc hd] at eq
  field_simp
  linear_combination y * eq

theorem inertia_conj (g a : D T) (ha : a ∈ T.inertiaSubgroup F) :
    g⁻¹*a*g ∈ T.inertiaSubgroup F := by
  let φ := MulSemiringAction.toRingAut (D T) (IsLocalRing.ResidueField T)
  have he : φ a = 1 := ha
  change φ (g⁻¹*a*g) = 1
  rw [map_mul,map_mul,map_inv,he,mul_one,inv_mul_cancel]

set_option maxHeartbeats 1200000 in
theorem fix_frob [Fintype (inertiaImage R T)] (d : Reps R T)
    (h : Bound d q) (hq : 0 < q) (le : q ≤ 1)
    (b : LiftData p R C s) (hc : FactorSet p L J C) (hs : s ∈ Weil p F)
    (hl : L ≤ R)
    (geom : ∀ g ∈ T.inertiaSubgroup F, g.val ∈ Geometric p F)
    (near : ∀ g ∈ T.inertiaSubgroup F, ∀ h ∈ Weil p F,
      Close T (q*q) (C g.val h) ∧ Close T (q*q) (C h g.val))
    (f : D T) {k : ℕ} (hk : Stage p s k f.val) :
    ∃ u ∈ R, (∀ g ∈ T.inertiaSubgroup F, g.val u = u) ∧
      T.valuation u = T.valuation (b.val k f.val) := by
  obtain ⟨z,hz,nz,ez⟩ := av_twist d b hc geom near h hq le
  let Y := b.val k f.val * f.val z / z
  have nY : Y ≠ 0 := div_ne_zero (mul_ne_zero (b.nz hc _ _) ((map_ne_zero _).mpr nz)) nz
  have mY : Y ∈ R := R.div_mem (mul_mem (b.mem hc hl _ _) (normal_apply _ hz)) hz
  have eY : T.valuation Y = T.valuation (b.val k f.val) := by
    unfold Y
    rw [map_div₀,map_mul,d_iso,mul_div_cancel_right₀ _ ((map_ne_zero _).mpr nz)]
  rw [← eY]
  apply av_exact d h hq mY nY
  intro g hg
  let a := f⁻¹*g*f
  have ha := inertia_conj f g hg
  have ea : f.val * a.val = g.val * f.val := conj_shift _ _
  have rel := b.mul hc hs (stage_geom.mpr (geom g hg)) hk
  have rel' := b.mul hc hs hk (stage_geom.mpr (geom a ha))
  rw [zero_add] at rel
  rw [add_zero,ea] at rel'
  have e := rel.symm.trans rel'
  simp only [prodVal,LiftData.val] at e
  have eq : g.val Y / Y =
      (C g.val f.val * f.val (b.u a.val * a.val z / z)) /
        (C f.val a.val * (b.u g.val * g.val z / z)) := by
    have ch : f.val (a.val z) = g.val (f.val z) :=
      congrArg (fun u : Aut F => u z) ea
    unfold Y
    rw [map_div₀,map_mul,map_div₀,map_mul,ch]
    exact corrected_ratio (b.un _) ((map_ne_zero _).mpr (b.un _)) (hc.nz _ _) (hc.nz _ _)
      (b.nz hc _ _) nz ((map_ne_zero _).mpr nz) ((map_ne_zero _).mpr nz) e
  rw [eq]
  have hq' : q*q ≤ q := mul_le_of_le_one_right zero_le le
  exact (((near g hg _ (hk.weil hs)).1.weaken hq').mul ((ez a ha).act f) le).div
    (((near a ha _ (hk.weil hs)).2.weaken hq').mul (ez g hg) le) le

theorem local_bound (p : ℕ) [Fact p.Prime] [Algebra (RatFunc (ZMod p)) F] [FunctionField (ZMod p) F]
    [Finite (imageGeom R p)] [Algebra.IsSeparable F R]
    (hl : L ≤ R)
    (W : Prolong F) (t : ∀ v, K (W v))
    (hw : ∀ v, Above v (W v)) (ht : ∀ v, Uniform (W v) (t v))
    (v : Place F) :
    ∃ n : ℕ, ∀ (C : Aut F → Aut F → AlgebraicClosure F) (s : Aut F)
      (b : LiftData p R C s), FactorSet p L J C → s ∈ Weil p F →
      (∀ g ∈ (W v).inertiaSubgroup F, ∀ h ∈ Weil p F,
        Close (W v) (Valued.v (t v)^n) (C g.val h) ∧
        Close (W v) (Valued.v (t v)^n) (C h g.val)) →
      ∀ (f : D (W v)) (k : ℕ), Stage p s k f.val →
        ∃ z : ℤ, (W v).valuation (b.val k f.val) = Valued.v (t v) ^ z := by
  classical
  have : Finite (inertiaImage R (W v)) := finite_inertia (p := p) inferInstance (W v)
  let : Fintype (inertiaImage R (W v)) := Fintype.ofFinite _
  obtain ⟨d⟩ := get_reps R (W v)
  obtain ⟨n,hn⟩ := d.lower _ (below p W t hw ht v)
  refine ⟨n+n,fun C s b hc hs near f k hk => ?_⟩
  simp only [pow_add] at near
  obtain ⟨u,hu,hi,eu⟩ := fix_frob d hn (pow_pos (uniform_pos (ht v)) n)
    (pow_le_one₀ zero_le (ht v).small.le) b hc hs hl (inertia_geometric p _) near f hk
  have nu : u ≠ 0 := (map_ne_zero (W v).valuation).mp
    (eu.trans_ne ((map_ne_zero _).mpr (b.nz hc _ _)))
  rw [← eu]
  exact inertia_value p W t hw ht v nu ((le_separableClosure_iff F _ R).mpr inferInstance hu) hi
end
end LB4
end

-- Telescope
section
namespace LB4
noncomputable section
open Field IntermediateField

variable {F : Type} [Field F] {T : ValuationSubring (AlgebraicClosure F)}
    {R : IntermediateField F (AlgebraicClosure F)} [Normal F R] {p d : ℕ}
    {L J : IntermediateField F (AlgebraicClosure F)} [Normal F J]
    {C : Aut F → Aut F → AlgebraicClosure F} {s : Aut F}

theorem range_period (z : ℕ → ℤ) (e : ℕ) (h : ∀ i, z (e+i) = z i) (a : ℕ) :
    ∑ i ∈ Finset.range (e*a), z i = a * ∑ i ∈ Finset.range e, z i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,Nat.add_comm,Finset.sum_range_add]
    simp only [h,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

variable (b : LiftData p R C s) (hc : FactorSet p L J C) (hs : Generator p s d)

include hc hs in
theorem LiftData.telescope (f : D T) {k : ℕ} (hk : Stage p s k f.val) (t : K T)
    (ht : Uniform T t) (z : Aut F → Aut F → ℤ)
    (hz : ∀ g h, T.valuation (C g h) = Valued.v t ^ z g h)
    (u : ℤ) (hu : T.valuation (b.val k f.val) = Valued.v t ^ u)
    (i : ℕ) :
    T.valuation (b.val (k*i) (f.val^i)) =
      Valued.v t ^ ((i : ℤ)*u - ∑ j ∈ Finset.range i, z (f.val^j) f.val) := by
  have ht0 := (uniform_pos ht).ne'
  induction i with
  | zero => simp only [mul_zero,pow_zero,b.one hc,map_one,Nat.cast_zero,zero_mul,
      Finset.range_zero,Finset.sum_empty,sub_zero,zpow_zero]
  | succ i ih =>
    have he (x : AlgebraicClosure F) : T.valuation ((f.val^i) x) = T.valuation x :=
      d_iso (f^i) x
    rw [Nat.mul_succ,pow_succ,b.mul hc hs.weil (hk.pow i) hk,prodVal,map_div₀,map_mul,
      he,ih,hu,hz,← zpow_add₀ ht0,← zpow_sub₀ ht0,Finset.sum_range_succ,Nat.cast_succ]
    congr 1
    ring

include hc hs in
theorem LiftData.local_formula [Fact p.Prime] [CharP F p] [Algebra.IsSeparable F R]
    (hl : L ≤ R) {M : IntermediateField F (AlgebraicClosure F)} [Normal F M]
    (hm : PeriodField b J M) (f : D T) {k : ℕ} (hk : Stage p s k f.val)
    (t : K T) (ht : Uniform T t) (z : Aut F → Aut F → ℤ)
    (hz : ∀ g h, T.valuation (C g h) = Valued.v t ^ z g h)
    (u : ℤ) (hu : T.valuation (b.val k f.val) = Valued.v t ^ u)
    (a : ℕ) (ha : Nat.card Gal(M/F) ∣ a)
    (o : ℤ) (ho : T.valuation (b.val (Nat.card Gal(J/F)*a) (s^(Nat.card Gal(J/F)*a))) =
      Valued.v t ^ o) :
    let e := Nat.card Gal(J/F)
    (a : ℤ) * (∑ i ∈ Finset.range e, z (f.val^i) f.val) =
      (e : ℤ) * a * u - (k : ℤ) * o := by
  let e := Nat.card Gal(J/F)
  let N := e*a
  have hN : Nat.card Gal(M/F) ∣ N := dvd_mul_of_dvd_right ha _
  have hp (i : ℕ) : z (f.val^(e+i)) f.val = z (f.val^i) f.val := by
    apply uniform_inj ht
    dsimp only
    rw [← hz,← hz]
    apply congrArg T.valuation
    have hf := hk.weil hs.weil
    have hfix := power_fixes J f.val (dvd_refl e)
    rw [← J.restrictNormalHom_ker,MonoidHom.mem_ker] at hfix
    apply hc.factor _ (weil_pow hf _) _ hf _ (weil_pow hf _) _ hf _ rfl
    rw [EqualOn,pow_add,map_mul,hfix,one_mul]
  have ht' := b.telescope hc hs f hk t ht z hz u hu N
  have eq := b.period_pow hc hs hm hl (power_fixes M s hN) (f.val^N) k
    (by rw [Nat.mul_comm];exact hk.pow N) (power_fixes M f.val hN)
  have ho' : T.valuation (b.val N (s^N)) = Valued.v t ^ o := ho
  rw [Nat.mul_comm k N,eq,map_pow,ho',← zpow_natCast,← zpow_mul] at ht'
  have et := uniform_inj ht ht'
  have he := range_period (fun i => z (f.val^i) f.val) e hp a
  change o * (k : ℤ) = (↑(e*a) : ℤ)*u - ∑ j ∈ Finset.range (e*a), z (f.val^j) f.val at et
  rw [he,Nat.cast_mul,mul_comm o] at et
  change (a : ℤ) * (∑ i ∈ Finset.range e, z (f.val^i) f.val) = (e : ℤ) * a * u - (k : ℤ) * o
  omega

theorem sum_cancel {ι : Type} (S B : Finset ι)
    (e a d : ℕ) (ha : 0 < a) (hd : 0 < d) (u z o k f : ι → ℤ)
    (hz : ∀ i ∉ S, z i = 0) (ho : ∀ i ∉ B, o i = 0)
    (hk : ∀ i, (d : ℤ) * k i = f i) (hf : ∑ i ∈ B, f i * o i = 0)
    (h : ∀ i, (a : ℤ)*z i = (e : ℤ)*a*u i - k i*o i) :
    (e : ℤ) ∣ ∑ i ∈ S, z i := by
  classical
  let U := S ∪ B
  have e1 : ∑ i ∈ U, k i * o i = 0 := by
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne')
    rw [mul_zero,Finset.mul_sum,← hf]
    simp only [← mul_assoc,hk]
    exact (Finset.sum_subset Finset.subset_union_right (fun i _ hi => by rw [ho i hi,mul_zero])).symm
  have e2 : ∑ i ∈ S, z i = ∑ i ∈ U, z i :=
    Finset.sum_subset Finset.subset_union_left (fun i _ => hz i)
  refine ⟨∑ i ∈ U, u i,?_⟩
  apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by exact_mod_cast ha.ne')
  rw [e2,Finset.mul_sum,Finset.sum_congr rfl (fun i _ => h i),Finset.sum_sub_distrib,e1,
    sub_zero,← Finset.mul_sum]
  ring

end
end LB4
end

-- Conclude
section
namespace LB4
noncomputable section
open Field IntermediateField

set_option maxHeartbeats 2300000 in
theorem global_sum : GlobalSum := by
  classical
  intro p _ F _ _ _ L _ _ J _ _ W U γ t hW hγ ht hbad
  let : CharP F p := charP_of_injective_algebraMap (algebraMap (RatFunc (ZMod p)) F).injective p
  cases isEmpty_or_nonempty (Place F) with
  | inl h =>
    refine ⟨0,fun _ _ _ _ _ S _ _ _ => ?_⟩
    have e : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun v => isEmptyElim v)
    simp [e]
  | inr h =>
    obtain ⟨v₀⟩ := h
    have hfw (v) := local_forward (p := p) v (hW v) (γ v) (hγ v)
    obtain ⟨d,s,hs⟩ := get_generator (hfw v₀).1 (hfw v₀).2
    choose k hk using fun v => hs.dvd _ _ (hfw v).2
    have hstage (v) : Stage p s (k v) (γ v).val :=
      stage_generator hs (by rw [← hk];exact (hfw v).2)
    obtain ⟨R,hR,hsep,hl,hb,hfin,hj⟩ := geom_field p L J
    choose n hn using fun v => local_bound p (J := J) hl W t hW ht v
    let r := hbad.toFinset.sup n
    refine ⟨r,fun C hc good bad z S hout hzero hval => ?_⟩
    have eC (v) (g h : Aut F) :
        (W v).valuation (C g h) = Valued.v (t v) ^ z v g h := by
      by_cases hv : v ∈ U
      · exact hval v hv g h
      rw [hzero v hv,zpow_zero]
      exact Close.unit (bad v hv g h) (pow_le_one₀ zero_le (ht v).small.le)
    obtain ⟨b⟩ := get_lift hb hl hj hc hs.weil
    have near (v) (g : D (W v)) (hg : g ∈ (W v).inertiaSubgroup F)
        (h : Aut F) (hh : h ∈ Weil p F) :
        Close (W v) (Valued.v (t v)^n v) (C g.val h) ∧
        Close (W v) (Valued.v (t v)^n v) (C h g.val) := by
      by_cases hv : v ∈ U
      · obtain ⟨e,f⟩ := good v hv g hg h hh
        rw [e,f,and_self,Close,sub_self,map_zero]
        exact pow_pos (uniform_pos (ht v)) _
      have hle : n v ≤ r := Finset.le_sup (f := n) (hbad.mem_toFinset.mpr hv)
      have hu := pow_right_anti₀ zero_le (ht v).small.le hle
      exact ⟨lt_of_lt_of_le (bad v hv _ _) hu,lt_of_lt_of_le (bad v hv _ _) hu⟩
    choose u hu using fun v => hn v C s b hc hs.weil (near v) _ _ (hstage v)
    obtain ⟨M,hM,hMN,hm⟩ := b.field J
    let a := Nat.card Gal(M/F)
    let e := Nat.card Gal(J/F)
    let N := e*a
    have hf := power_fixes M s (show a ∣ N from dvd_mul_left _ _)
    obtain ⟨y,ey⟩ := b.period_rational hc hs hm hl hf
    have ny : y ≠ 0 := fun he => b.nz hc N (s^N) (by rw [← ey,he,map_zero])
    obtain ⟨o,B,ho,hvo,hsum⟩ := all_degrees p W t hW ht (Units.mk0 y ny)
    have hv (v) : (W v).valuation (b.val N (s^N)) = Valued.v (t v) ^ o v := by
      rw [← ey,← val_inc]
      exact hvo v
    let Z (v : Place F) := ∑ i ∈ Finset.range e, z v ((γ v).val^i) (γ v).val
    apply sum_cancel S B e a d Nat.card_pos hs.pos u Z o
      (fun v => (k v : ℤ)) (fun v => (fdeg p v : ℤ)) _ ho _ hsum
    · intro v
      exact b.local_formula hc hs hl hm (γ v) (hstage v) _ (ht v) (z v) (eC v)
        _ (hu v) a (dvd_refl _) _ (hv v)
    · intro v hv
      exact Finset.sum_eq_zero fun i _ => hout v hv _ _
    · intro v
      rw [hk,Nat.cast_mul]

end
end LB4
end
