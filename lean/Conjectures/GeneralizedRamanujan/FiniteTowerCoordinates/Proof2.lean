import Conjectures.GeneralizedRamanujan.FiniteTowerCoordinates.Proof1

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
structure LocalModel (p : ℕ) (E : Type) [Field E] where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [dvr : IsDiscreteValuationRing R]
  [char : CharP R p]
  [finite : Finite (ResidueField R)]
  [complete : IsAdicComplete (maximalIdeal R) R]
  L : Type
  [field : Field L]
  [algebra : Algebra R L]
  [frac : IsFractionRing R L]
  emb : L →+* E
  alg : let _ := emb.toAlgebra
        Algebra.IsAlgebraic L E

namespace LocalModel
local instance (M : LocalModel p E) : CommRing M.R := M.ring
local instance (M : LocalModel p E) : IsDomain M.R := M.domain
local instance (M : LocalModel p E) : IsDiscreteValuationRing M.R := M.dvr
local instance (M : LocalModel p E) : CharP M.R p := M.char
local instance (M : LocalModel p E) : Finite (ResidueField M.R) := M.finite
local instance (M : LocalModel p E) : IsAdicComplete (maximalIdeal M.R) M.R := M.complete
local instance (M : LocalModel p E) : Field M.L := M.field
local instance (M : LocalModel p E) : Algebra M.R M.L := M.algebra
local instance (M : LocalModel p E) : IsFractionRing M.R M.L := M.frac
variable (M N : LocalModel p E)

abbrev k := ResidueField M.R
def u := (IsDiscreteValuationRing.exists_irreducible M.R).choose
omit [Fact p.Prime] in
theorem prime_u : Irreducible M.u := (IsDiscreteValuationRing.exists_irreducible M.R).choose_spec

def series : PowerSeries M.k ≃+* M.R :=
  coordinate (maximalIdeal M.R) (coefficientField p M.R) M.u M.prime_u.not_isUnit
    M.prime_u.ne_zero M.prime_u.maximalIdeal_eq.symm (coefficient_surjective p)

theorem series_X : M.series PowerSeries.X = M.u :=
  develop_X _ _ _ M.prime_u.not_isUnit

theorem series_C (a : M.k) : M.series (PowerSeries.C a) = coefficientField p M.R a :=
  develop_C _ _ _ M.prime_u.not_isUnit a

def laurent : LaurentSeries M.k ≃+* M.L :=
  IsFractionRing.ringEquivOfRingEquiv M.series

theorem laurent_inc (x : PowerSeries M.k) :
    M.laurent (inc M.k x) = algebraMap M.R M.L (M.series x) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap M.series x
end LocalModel
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
local instance (M : LocalModel p E) : CommRing M.R := M.ring
local instance (M : LocalModel p E) : IsDomain M.R := M.domain
local instance (M : LocalModel p E) : IsDiscreteValuationRing M.R := M.dvr
local instance (M : LocalModel p E) : CharP M.R p := M.char
local instance (M : LocalModel p E) : Finite (ResidueField M.R) := M.finite
local instance (M : LocalModel p E) : IsAdicComplete (maximalIdeal M.R) M.R := M.complete
local instance (M : LocalModel p E) : Field M.L := M.field
local instance (M : LocalModel p E) : Algebra M.R M.L := M.algebra
local instance (M : LocalModel p E) : IsFractionRing M.R M.L := M.frac
variable (M N : LocalModel p E)

structure Extension where
  i : M.R →+* N.R
  integral : i.IsIntegral
  f : M.L →+* N.L
  comm : ∀ a, f (algebraMap M.R M.L a) = algebraMap N.R N.L (i a)
  factor : N.emb.comp f = M.emb

namespace Extension
variable {M N} (A : M.Extension N)

def ψ := N.series.symm.toRingHom.comp (A.i.comp M.series.toRingHom)
def φ := N.laurent.symm.toRingHom.comp (A.f.comp M.laurent.toRingHom)

theorem ψ_integral : A.ψ.IsIntegral := by
  apply RingHom.IsIntegral.trans
  · exact RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ M.series.surjective) A.integral
  exact RingHom.isIntegral_of_surjective _ N.series.symm.surjective

theorem compat (x : PowerSeries M.k) : inc N.k (A.ψ x) = A.φ (inc M.k x) := by
  apply N.laurent.injective
  change N.laurent (inc N.k (N.series.symm (A.i (M.series x)))) =
    N.laurent (N.laurent.symm (A.f (M.laurent (inc M.k x))))
  rw [laurent_inc,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,laurent_inc,A.comm]

theorem nonunit : ¬ IsUnit (A.ψ PowerSeries.X) := by
  have h := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ A.ψ_integral
    (maximalIdeal (PowerSeries N.k))
  change PowerSeries.X ∈ (maximalIdeal (PowerSeries N.k)).comap A.ψ
  rw [eq_maximalIdeal h]
  change ¬ IsUnit (PowerSeries.X : PowerSeries M.k)
  simp [PowerSeries.isUnit_iff_constantCoeff]
end Extension
end LocalModel
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
local instance (M : LocalModel p E) : CommRing M.R := M.ring
local instance (M : LocalModel p E) : IsDomain M.R := M.domain
local instance (M : LocalModel p E) : IsDiscreteValuationRing M.R := M.dvr
local instance (M : LocalModel p E) : CharP M.R p := M.char
local instance (M : LocalModel p E) : Finite (ResidueField M.R) := M.finite
local instance (M : LocalModel p E) : IsAdicComplete (maximalIdeal M.R) M.R := M.complete
local instance (M : LocalModel p E) : Field M.L := M.field
local instance (M : LocalModel p E) : Algebra M.R M.L := M.algebra
local instance (M : LocalModel p E) : IsFractionRing M.R M.L := M.frac
variable (M N : LocalModel p E)

namespace Extension
variable {M N} (A : M.Extension N)

theorem positive : 0 < (A.φ (coord M.k)).order := by
  have hx : coord M.k ≠ 0 := (map_ne_zero_iff (inc M.k)
    (IsFractionRing.injective _ _)).mpr PowerSeries.X_ne_zero
  have h := (HahnSeries.coeff_order_eq_zero (x := A.φ (coord M.k))).not.mpr
    ((map_ne_zero_iff _ A.φ.injective).mpr hx)
  have hc : PowerSeries.constantCoeff (A.ψ PowerSeries.X) = 0 := by
    simpa [PowerSeries.isUnit_iff_constantCoeff] using A.nonunit
  by_contra! hn
  apply h
  generalize hd : (A.φ (coord M.k)).order = d at hn ⊢
  unfold coord
  rw [← A.compat]
  change ((A.ψ PowerSeries.X : PowerSeries N.k) : LaurentSeries N.k).coeff d = 0
  rw [PowerSeries.coeff_coe]
  rcases hn.eq_or_lt with rfl | hlt
  · simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  rw [ite_eq_left hlt]
end Extension
end LocalModel
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
local instance (M : LocalModel p E) : CommRing M.R := M.ring
local instance (M : LocalModel p E) : IsDomain M.R := M.domain
local instance (M : LocalModel p E) : IsDiscreteValuationRing M.R := M.dvr
local instance (M : LocalModel p E) : CharP M.R p := M.char
local instance (M : LocalModel p E) : Finite (ResidueField M.R) := M.finite
local instance (M : LocalModel p E) : IsAdicComplete (maximalIdeal M.R) M.R := M.complete
local instance (M : LocalModel p E) : Field M.L := M.field
local instance (M : LocalModel p E) : Algebra M.R M.L := M.algebra
local instance (M : LocalModel p E) : IsFractionRing M.R M.L := M.frac
variable (M N : LocalModel p E)

abbrev extended := M.emb.comp M.laurent.toRingHom
end LocalModel
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
open PowerSeries
noncomputable section
variable {k R : Type} [Field k] [CommRing R]

theorem order_unit {f : PowerSeries k} (hf : IsUnit f) : (inc k f).order = 0 := by
  have hx : (inc k f).coeff 0 ≠ 0 := by
    change ((f : LaurentSeries k).coeff 0) ≠ 0
    simpa [PowerSeries.coeff_coe,coeff_zero_eq_constantCoeff_apply]
      using (isUnit_iff_ne_zero.mp (hf.map constantCoeff))
  apply le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hx)
  by_contra! hn
  have he := HahnSeries.coeff_order_eq_zero.not.mpr (hf.map (inc k)).ne_zero
  apply he
  change (f : LaurentSeries k).coeff (inc k f).order = _
  rw [PowerSeries.coeff_coe,ite_eq_left hn]

theorem order_part {x : LaurentSeries k} (hx : x ≠ 0) : IsUnit x.powerSeriesPart := by
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff]
  simpa using (HahnSeries.coeff_order_eq_zero (x := x)).not.mpr hx

theorem expand_pos (x : LaurentSeries k) (hx : 0 < x.order) :
    coord k ^ x.order.toNat * inc k x.powerSeriesPart = x := by
  have h : (HahnSeries.single x.order 1 : LaurentSeries k) = coord k ^ x.order.toNat := by
    rw [RatFunc.single_zpow,← PowerSeries.coe_X]
    change coord k ^ x.order = _
    rw [← zpow_natCast,Int.toNat_of_nonneg hx.le]
  exact h ▸ x.single_order_mul_powerSeriesPart
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {E : Type} [Field E] {p : ℕ} [Fact p.Prime]
namespace LocalModel
local instance (M : LocalModel p E) : CommRing M.R := M.ring
local instance (M : LocalModel p E) : IsDomain M.R := M.domain
local instance (M : LocalModel p E) : IsDiscreteValuationRing M.R := M.dvr
local instance (M : LocalModel p E) : CharP M.R p := M.char
local instance (M : LocalModel p E) : Finite (ResidueField M.R) := M.finite
local instance (M : LocalModel p E) : IsAdicComplete (maximalIdeal M.R) M.R := M.complete
local instance (M : LocalModel p E) : Field M.L := M.field
local instance (M : LocalModel p E) : Algebra M.R M.L := M.algebra
local instance (M : LocalModel p E) : IsFractionRing M.R M.L := M.frac
variable (M N : LocalModel p E)

namespace Extension
variable {M N} (A : M.Extension N)

theorem commute (x : LaurentSeries M.k) : N.extended (A.φ x) = M.extended x := by
  change N.emb (N.laurent (N.laurent.symm (A.f (M.laurent x)))) = _
  rw [RingEquiv.apply_symm_apply]
  exact DFunLike.congr_fun A.factor (M.laurent x)

theorem index (x : LaurentSeries M.k) (hx : 0 < x.order) :
    (A.φ x).order.toNat = x.order.toNat * (A.φ (coord M.k)).order.toNat := by
  have hn : x ≠ 0 := by
    intro h
    rw [h,HahnSeries.order_zero] at hx
    exact lt_irrefl _ hx
  have hc : A.φ (coord M.k) ≠ 0 := by
    intro h
    have hh := A.positive
    rw [h,HahnSeries.order_zero] at hh
    exact lt_irrefl _ hh
  have hu := (order_part hn).map A.ψ
  have he := congrArg A.φ (expand_pos x hx)
  rw [map_mul,map_pow,← A.compat x.powerSeriesPart] at he
  conv_lhs => rw [← he,HahnSeries.order_mul (pow_ne_zero _ hc) (hu.map (inc N.k)).ne_zero,
    order_unit hu,add_zero,HahnSeries.order_pow]
  rw [nsmul_eq_mul,Int.toNat_mul (by positivity) A.positive.le,Int.toNat_natCast]
end Extension
end LocalModel
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {R L E : Type} [CommRing R] [IsDomain R] [Field L] [Field E]
  [Algebra R L] [IsFractionRing R L] [Algebra L E] [Algebra R E] [IsScalarTower R L E]
  {F G : IntermediateField L E}

def move (R : Type) [CommRing R] [Algebra R L] [Algebra R E] [IsScalarTower R L E]
    (h : F ≤ G) : integralClosure R F →+* integralClosure R G :=
  ((IntermediateField.inclusion h).toRingHom.comp (integralClosure R F).val.toRingHom).codRestrict
    (integralClosure R G) (fun x => IsIntegral.map (IntermediateField.inclusion h)
      (show IsIntegral R (x : F) from x.property))

omit [IsDomain R] [IsFractionRing R L] in
theorem move_integral (h : F ≤ G) : (move R h).IsIntegral := by
  apply RingHom.IsIntegral.tower_top (algebraMap R (integralClosure R F))
  have he : (move R h).comp (algebraMap R (integralClosure R F)) =
      algebraMap R (integralClosure R G) := by
    ext x
    rfl
  rw [he]
  exact fun x => Algebra.IsIntegral.isIntegral x
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates

namespace ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
noncomputable section
open IsLocalRing
variable {R L E : Type} [CommRing R] [IsDomain R] [Field L] [Field E]
  [Algebra R L] [IsFractionRing R L] [Algebra L E] [Algebra R E] [IsScalarTower R L E]
  {F G : IntermediateField L E}

variable (p : ℕ) [Fact p.Prime] [CharP R p] [Algebra.IsAlgebraic L E]
structure FiniteRing (R : Type) [CommRing R] [Algebra R L] [Algebra R E] [IsScalarTower R L E]
    (F : IntermediateField L E) where
  [dvr : IsDiscreteValuationRing (integralClosure R F)]
  [finite : Finite (ResidueField (integralClosure R F))]
  [complete : IsAdicComplete (maximalIdeal (integralClosure R F)) (integralClosure R F)]

variable (H : ∀ F : IntermediateField L E, [FiniteDimensional L F] → FiniteRing R F)

def modelOf (F : IntermediateField L E) [FiniteDimensional L F] : LocalModel p E := by
  let _ := (H F).dvr
  let _ := (H F).finite
  let _ := (H F).complete
  exact {
    R := integralClosure R F
    char := CharP.of_ringHom_of_ne_zero (algebraMap R (integralClosure R F)) p
      (Fact.out : p.Prime).ne_zero
    L := F
    frac := integralClosure.isFractionRing_of_finite_extension L F
    emb := F.val.toRingHom
    alg := Algebra.IsAlgebraic.tower_top (K := L) F }

def extensionOf [FiniteDimensional L F] [FiniteDimensional L G] (h : F ≤ G) :
    (modelOf p H F).Extension (modelOf p H G) where
  i := move R h
  integral := move_integral (R := R) h
  f := (IntermediateField.inclusion h).toRingHom
  comm _ := rfl
  factor := rfl
end
end ResearchSupport.Defs.Ramanujan.C3.TowerCoordinates
