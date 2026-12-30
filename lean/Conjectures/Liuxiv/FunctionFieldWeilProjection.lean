import Conjectures.Liuxiv.GlobalFunctionField
import Conjectures.Liuxiv.WeilGroupDegree
import Conjectures.Liuxiv.WeilContinuousExtension
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Galois.Profinite

/-!
# The geometric constant-field projection

Liu, liuxiv:2612.0205v2, Set-up 2.1(1),(6), pp. 7 and 9.
Arithmetic Frobenius raises a constant to its q-th power. We record the
exponents of the inverse automorphism, so geometric Frobenius has degree +1.
The residue-system construction is independent of choices of constant embeddings.
-/

namespace Liuxiv.FunctionFieldWeilProjection

open FiniteField WeilGroupDegree Multiplicative

noncomputable section

variable (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
  {Ω : Type*} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]

omit [IsAlgClosed Ω] in
theorem embeddings_differ (n : ℕ+) (i j : Extension k p n →ₐ[k] Ω) :
    ∃ a : ℕ, ∀ x, j x = i x ^ (Nat.card k ^ a) := by
  let := i.toAlgebra
  let : IsScalarTower k (Extension k p n) Ω :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  let e := Normal.algHomEquivAut k Ω (Extension k p n)
  obtain ⟨a, _, ha⟩ := Extension.exists_frob_pow_eq k p n (e j)
  refine ⟨a, fun x => ?_⟩
  have h : i (e j x) = j x := DFunLike.congr_fun (e.symm_apply_apply j) x
  rw [← ha, Extension.frob_iterate_apply, map_pow] at h
  exact h.symm

/-- All embeddings give the same exponent because Frobenius powers commute. -/
theorem exists_exponent (n : ℕ+) (g : Gal(Ω/k)) :
    ∃ a : ℕ, ∀ (i : Extension k p n →ₐ[k] Ω) x, g (i x) = i x ^ (Nat.card k ^ a) := by
  let i : Extension k p n →ₐ[k] Ω := IsAlgClosed.lift
  obtain ⟨a, ha⟩ := embeddings_differ k p n i (g.toAlgHom.comp i)
  refine ⟨a, fun j x => ?_⟩
  obtain ⟨b, hb⟩ := embeddings_differ k p n i j
  have h : g (i x) = i x ^ (Nat.card k ^ a) := ha x
  rw [hb, map_pow, h, ← pow_mul, ← pow_mul, mul_comm]

def exponent (n : ℕ+) (g : Gal(Ω/k)) : ℕ := (exists_exponent k p n g).choose

theorem exponent_spec (n : ℕ+) (g : Gal(Ω/k))
    (i : Extension k p n →ₐ[k] Ω) (x : Extension k p n) :
    g (i x) = i x ^ (Nat.card k ^ exponent k p n g) := (exists_exponent k p n g).choose_spec i x

theorem orderOf_frob (n : ℕ+) :
    orderOf (Extension.frob k p n) = (n : ℕ) := by
  let := Fintype.ofFinite k
  exact (orderOf_frobeniusAlgEquivOfAlgebraic k (Extension k p n)).trans
    (finrank_extension k p n)

/-- A single embedding already determines the exponent modulo the extension degree. -/
theorem exponent_eq_iff (n : ℕ+) (g : Gal(Ω/k)) (i : Extension k p n →ₐ[k] Ω) (a : ℕ) :
    (exponent k p n g : ZMod n) = (a : ZMod n) ↔
      ∀ x, g (i x) = i x ^ (Nat.card k ^ a) := by
  have he : (exponent k p n g : ZMod n) = (a : ZMod n) ↔
      Extension.frob k p n ^ exponent k p n g = Extension.frob k p n ^ a := by
    rw [ZMod.natCast_eq_natCast_iff, pow_eq_pow_iff_modEq, orderOf_frob]
  rw [he]
  constructor
  · intro h x
    rw [exponent_spec k p n g i, ← map_pow, ← Extension.frob_iterate_apply, h,
      Extension.frob_iterate_apply, map_pow]
  · intro h
    apply AlgEquiv.ext
    intro x
    apply i.injective
    rw [Extension.frob_iterate_apply, Extension.frob_iterate_apply, map_pow, map_pow]
    exact (exponent_spec k p n g i x).symm.trans (h x)

theorem exponent_dvd (g : Gal(Ω/k)) (m n : ℕ+) (hmn : (m : ℕ) ∣ (n : ℕ)) :
    ZMod.castHom hmn (ZMod m) (exponent k p n g : ZMod n) = (exponent k p m g : ZMod m) := by
  let i : Extension k p n →ₐ[k] Ω := IsAlgClosed.lift
  obtain ⟨j⟩ : Nonempty (Extension k p m →ₐ[k] Extension k p n) :=
    nonempty_algHom_of_finrank_dvd (by rw [finrank_extension, finrank_extension]; exact hmn)
  rw [map_natCast, eq_comm, exponent_eq_iff k p m g (i.comp j)]
  exact fun x => exponent_spec k p n g i (j x)

/-- Compatible exponents of the inverse, in the residue model of Ẑ. -/
def geometricProjection : Gal(Ω/k) →* Multiplicative ProfiniteInt :=
  MonoidHom.mk'
    (fun g : Gal(Ω/k) => ofAdd (⟨fun n => (exponent k p n g⁻¹ : ZMod n),
      exponent_dvd k p g⁻¹⟩ : ProfiniteInt)) (by
    intro g h
    apply toAdd.injective
    apply Subtype.ext
    funext n
    change (exponent k p n (g * h)⁻¹ : ZMod n) = ↑(exponent k p n g⁻¹) + ↑(exponent k p n h⁻¹)
    let i : Extension k p n →ₐ[k] Ω := IsAlgClosed.lift
    rw [← Nat.cast_add, exponent_eq_iff k p n _ i, mul_inv_rev]
    intro x
    rw [AlgEquiv.mul_apply, exponent_spec k p n g⁻¹ i, map_pow,
      exponent_spec k p n h⁻¹ i, ← pow_mul, pow_add, mul_comm])

theorem residue_iff (n : ℕ+) (g : Gal(Ω/k)) (i : Extension k p n →ₐ[k] Ω) (a : ℕ) :
    residue n (geometricProjection k p g).toAdd = (a : ZMod n) ↔
      ∀ x, g⁻¹ (i x) = i x ^ (Nat.card k ^ a) := exponent_eq_iff k p n g⁻¹ i a

omit [IsAlgClosed Ω] in
theorem exists_constant_embedding (x : Ω) (hx : IsAlgebraic k x) :
    ∃ (n : ℕ+) (i : Extension k p n →ₐ[k] Ω) (y : Extension k p n), i y = x := by
  let E := IntermediateField.adjoin k ({x} : Set Ω)
  let : FiniteDimensional k E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  let n : ℕ+ := ⟨Module.finrank k E, Module.finrank_pos⟩
  let e := algEquivExtension k p n E rfl
  let y : E := ⟨x, IntermediateField.mem_adjoin_simple_self k x⟩
  exact ⟨n, E.val.comp e.symm.toAlgHom, e y, by simp [y]⟩

theorem geometricProjection_eq_iff (g : Gal(Ω/k)) (a : ℕ) :
    geometricProjection k p g = ofAdd (a : ProfiniteInt) ↔
      ∀ x : Ω, IsAlgebraic k x → g⁻¹ x = x ^ (Nat.card k ^ a) := by
  constructor
  · intro h x hx
    obtain ⟨n, i, y, rfl⟩ := exists_constant_embedding k p x hx
    apply (residue_iff k p n g i a).mp _ y
    rw [h, toAdd_ofAdd, map_natCast]
  · intro h
    apply toAdd.injective
    apply Subtype.ext
    funext n
    let i : Extension k p n →ₐ[k] Ω := IsAlgClosed.lift
    have he := (residue_iff k p n g i a).mpr
      (fun x => h _ ((Algebra.IsAlgebraic.isAlgebraic x).algHom i))
    rw [← map_natCast (residue n)] at he
    exact he

theorem mem_ker_iff (g : Gal(Ω/k)) :
    g ∈ (geometricProjection k p).ker ↔ ∀ x : Ω, IsAlgebraic k x → g x = x := by
  rw [MonoidHom.mem_ker, ← show ofAdd (↑(0 : ℕ) : ProfiniteInt) = 1 by simp,
    geometricProjection_eq_iff]
  simp only [pow_zero, pow_one]
  exact forall_congr' fun x => forall_congr' fun _ => by
    change g.symm x = x ↔ g x = x
    rw [AlgEquiv.symm_apply_eq, eq_comm]

end

end Liuxiv.FunctionFieldWeilProjection

namespace Liuxiv.FunctionFieldWeilProjection

open WeilGroupDegree WeilContinuousExtension

open IntermediateField FiniteField Multiplicative Filter

open scoped Topology

noncomputable section

variable (k : Type*) [Field k] [Finite k] (F : Type*) [Field F] [Algebra k F]

abbrev Absolute (F : Type*) [Field F] := Gal(SeparableClosure F/F)

/-- Constants embed in the separable closure even if F is imperfect. -/
def embedConstants : AlgebraicClosure k →ₐ[k] SeparableClosure F := IsSepClosed.lift

def restrictConstants (i : AlgebraicClosure k →ₐ[k] SeparableClosure F) :
    Absolute F →* Gal(AlgebraicClosure k/k) := by
  letI := i.toAlgebra
  letI : IsScalarTower k (AlgebraicClosure k) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  exact (AlgEquiv.restrictNormalHom (F := k) (K₁ := SeparableClosure F)
    (AlgebraicClosure k)).comp
      (MonoidHom.mk' (fun g : Absolute F => g.restrictScalars k) (fun _ _ => rfl))

theorem restrict_commutes (i : AlgebraicClosure k →ₐ[k] SeparableClosure F)
    (g : Absolute F) (x : AlgebraicClosure k) :
    i (restrictConstants k F i g x) = g (i x) := by
  let := i.toAlgebra
  let : IsScalarTower k (AlgebraicClosure k) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  exact AlgEquiv.restrictNormal_commutes (g.restrictScalars k) (AlgebraicClosure k) x

theorem restrict_continuous (i : AlgebraicClosure k →ₐ[k] SeparableClosure F) :
    Continuous (restrictConstants k F i) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hsub⟩ := (krullTopology_mem_nhds_one_iff k _ U).mp hU
  have : Finite E := Module.finite_of_finite k
  rw [Filter.mem_map]
  apply mem_of_superset (x := ⋂ x : E, (MulAction.stabilizer (Absolute F) (i x) : Set _))
  · exact iInter_mem.mpr fun x =>
      (stabilizer_isOpen_of_isIntegral (K := F) (i x)).mem_nhds (Subgroup.one_mem _)
  · intro g hg
    apply hsub
    apply (mem_fixingSubgroup_iff E _).mpr
    intro x hx
    apply i.injective
    exact (restrict_commutes k F i g x).trans (Set.mem_iInter.mp hg (⟨x,hx⟩ : E))

variable [Algebra (RatFunc k) F]

/-- The compact image is closed. Its fixed constants lie in F and hence in k
by the full constant field condition. Infinite Galois theory then gives surjectivity. -/
theorem restrict_surjective (h : IsGlobalFunctionField k F)
    (i : AlgebraicClosure k →ₐ[k] SeparableClosure F) :
    Function.Surjective (restrictConstants k F i) := by
  let r := restrictConstants k F i
  let U : ClosedSubgroup Gal(AlgebraicClosure k/k) :=
    ⟨r.range, (isCompact_range (restrict_continuous k F i)).isClosed⟩
  have hfix : fixedField U.toSubgroup = ⊥ := by
    apply bot_unique
    intro x hx
    have hg : ∀ g : Absolute F, g (i x) = i x := by
      intro g
      have he : r g x = x := (mem_fixedField_iff _ x).mp hx _ ⟨g, rfl⟩
      exact (restrict_commutes k F i g x).symm.trans (congrArg i he)
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (i x)).mpr hg
    have ha : IsAlgebraic k y := by
      obtain ⟨q, hq, he⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := k) x).algHom i
      refine ⟨q, hq, (algebraMap F (SeparableClosure F)).injective ?_⟩
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hy, he]
    obtain ⟨a, rfl⟩ := h.2.2.2 y ha
    apply IntermediateField.mem_bot.mpr
    refine ⟨a, i.injective ?_⟩
    exact (i.commutes a).trans ((IsScalarTower.algebraMap_apply k F _ a).trans hy)
  have he := InfiniteGalois.fixingSubgroup_fixedField U
  rw [hfix, fixingSubgroup_bot] at he
  exact MonoidHom.range_eq_top.mp he.symm

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem exists_geometric_one :
    ∃ g : Gal(AlgebraicClosure k/k), geometricProjection k p g = ofAdd (1 : ProfiniteInt) := by
  let := Fintype.ofFinite k
  refine ⟨(frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k))⁻¹, ?_⟩
  rw [← Nat.cast_one (R := ProfiniteInt), geometricProjection_eq_iff, inv_inv]
  intro x _
  simp [frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]

/-- Fixing a finite field pointwise gives an open neighborhood on which the
corresponding residue does not change. -/
theorem geometric_continuous :
    ContinuousResidues (geometricProjection k p (Ω := AlgebraicClosure k)) := by
  intro n
  let i : Extension k p n →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  apply continuous_iff_continuousAt.mpr
  intro g
  apply (continuousAt_const (y := residue n (geometricProjection k p g).toAdd)).congr
  have he : ∀ᶠ h in 𝓝 g, ∀ x, (g * h⁻¹) (i x) = i x := by
    rw [Filter.eventually_all]
    intro x
    have ht : ContinuousAt (fun h => g * h⁻¹) g :=
      continuousAt_const.mul continuousAt_id.inv
    apply ht.eventually_mem (s := (MulAction.stabilizer Gal(AlgebraicClosure k/k) (i x) : Set _))
    apply (stabilizer_isOpen_of_isIntegral (K := k) (i x)).mem_nhds
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _
  filter_upwards [he] with h hh
  change (exponent k p n g⁻¹ : ZMod n) = residue n (geometricProjection k p h).toAdd
  symm
  apply (residue_iff k p n h i _).mpr
  intro x
  rw [← exponent_spec k p n g⁻¹ i]
  apply g.injective
  exact (hh x).trans (g.apply_symm_apply (i x)).symm

/-- The projection on the absolute Galois group of the function field. -/
def projection : Absolute F →* Multiplicative ProfiniteInt :=
  (geometricProjection k p).comp (restrictConstants k F (embedConstants k F))

omit [Algebra (RatFunc k) F] in
theorem continuous_residues : ContinuousResidues (projection k F p) :=
  fun n => (geometric_continuous k p n).comp (restrict_continuous k F _)

theorem exists_degree_one (h : IsGlobalFunctionField k F) :
    ∃ φ : weilSubgroup (projection k F p), degInt (projection k F p) φ = 1 := by
  obtain ⟨g, hg⟩ := exists_geometric_one k p
  obtain ⟨σ, hσ⟩ := restrict_surjective k F h (embedConstants k F) g
  have he : projection k F p σ = ofAdd (1 : ProfiniteInt) := by
    rw [projection, MonoidHom.comp_apply, hσ, hg]
  have hdeg : (↑(1 : ℤ) : ProfiniteInt) = (projection k F p σ).toAdd := by simp [he]
  exact ⟨⟨σ, 1, hdeg.symm⟩, degInt_unique _ _ hdeg⟩

theorem dense (h : IsGlobalFunctionField k F) :
    DenseRange (fun w : weilSubgroup (projection k F p) => w.val) := by
  obtain ⟨φ, hφ⟩ := exists_degree_one k F p h
  exact dense_weil _ φ hφ (continuous_residues k F p)

omit [Algebra (RatFunc k) F] in
private theorem compare_constants (i : AlgebraicClosure k →ₐ[k] SeparableClosure F)
    (g : Absolute F) (a : ℕ) :
    geometricProjection k p (restrictConstants k F i g) = ofAdd (a : ProfiniteInt) ↔
      ∀ y : SeparableClosure F, IsAlgebraic k y → g⁻¹ y = y ^ (Nat.card k ^ a) := by
  rw [geometricProjection_eq_iff]
  constructor
  · intro hg y hy
    obtain ⟨n, j, z, rfl⟩ := exists_constant_embedding k p y hy
    let e : Extension k p n →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
    obtain ⟨b, hb⟩ := embeddings_differ k p n (i.comp e) j
    have he : j z = i (e z ^ (Nat.card k ^ b)) := by
      rw [map_pow]
      exact hb z
    rw [he, ← restrict_commutes, map_inv, hg _ (Algebra.IsAlgebraic.isAlgebraic _), map_pow]
  · intro h x hx
    have he := h (i x) (hx.algHom i)
    rw [← restrict_commutes, map_inv, ← map_pow] at he
    exact i.injective he

omit [Algebra (RatFunc k) F] in
theorem projection_eq_iff (g : Absolute F) (a : ℕ) :
    projection k F p g = ofAdd (a : ProfiniteInt) ↔
      ∀ y : SeparableClosure F, IsAlgebraic k y → g⁻¹ y = y ^ (Nat.card k ^ a) := compare_constants k F p (embedConstants k F) g a

omit [Algebra (RatFunc k) F] in
theorem kernel_iff (g : Absolute F) :
    g ∈ (projection k F p).ker ↔
      ∀ y : SeparableClosure F, IsAlgebraic k y → g y = y := by
  rw [MonoidHom.mem_ker, ← show ofAdd (↑(0 : ℕ) : ProfiniteInt) = 1 by simp,
    projection_eq_iff]
  simp only [pow_zero, pow_one]
  exact forall_congr' fun x => forall_congr' fun _ => by
    change g.symm x = x ↔ g x = x
    rw [AlgEquiv.symm_apply_eq, eq_comm]

private theorem geometric_injective :
    Function.Injective (geometricProjection k p (Ω := AlgebraicClosure k)) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply AlgEquiv.ext
  intro x
  exact (mem_ker_iff k p g).mp hg x (Algebra.IsAlgebraic.isAlgebraic _)

/-- Each residue condition cuts out a closed nonempty set. The product of two
moduli refines both conditions, so compactness realizes the entire system. -/
private theorem geometric_surjective :
    Function.Surjective (geometricProjection k p (Ω := AlgebraicClosure k)) := by
  intro a
  let f := geometricProjection k p (Ω := AlgebraicClosure k)
  let C := fun n : ℕ+ => {g : Gal(AlgebraicClosure k/k) |
    residue n (f g).toAdd = residue n a.toAdd}
  have hc (n : ℕ+) : IsClosed (C n) :=
    isClosed_eq (geometric_continuous k p n) continuous_const
  have hle (m n : ℕ+) (h : (m : ℕ) ∣ n) : C n ⊆ C m := by
    intro g hg
    exact ((f g).toAdd.property m n h).symm.trans
      ((congrArg (ZMod.castHom h (ZMod m)) hg).trans (a.toAdd.property m n h))
  have hd : Directed (· ⊇ ·) C := fun m n =>
    ⟨m * n, hle m _ (dvd_mul_right _ _), hle n _ (dvd_mul_left _ _)⟩
  obtain ⟨φ, hφ⟩ := exists_geometric_one k p
  have hn (n : ℕ+) : (C n).Nonempty := by
    let j := (residue n a.toAdd).val
    refine ⟨φ ^ j, ?_⟩
    change residue n (geometricProjection k p (φ ^ j)).toAdd = _
    rw [map_pow, hφ, toAdd_pow, toAdd_ofAdd, nsmul_one, map_natCast]
    exact ZMod.natCast_zmod_val _
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd hn (fun n => (hc n).isCompact) hc
  exact ⟨g, toAdd.injective (Subtype.ext (funext fun n => Set.mem_iInter.mp hg n))⟩

theorem projection_surjective (h : IsGlobalFunctionField k F) :
    Function.Surjective (projection k F p) := (geometric_surjective k p).comp (restrict_surjective k F h (embedConstants k F))

omit [Algebra (RatFunc k) F] in
/-- Two choices of embedding differ by an automorphism of the constants.
Injectivity of the geometric projection implies these automorphisms commute. -/
theorem restrict_independent (i j : AlgebraicClosure k →ₐ[k] SeparableClosure F) :
    restrictConstants k F i = restrictConstants k F j := by
  ext g x
  have he : ∃ r : Gal(AlgebraicClosure k/k), ∀ y, j y = i (r y) := by
    let := i.toAlgebra
    let : IsScalarTower k (AlgebraicClosure k) (SeparableClosure F) :=
      IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
    let E := Normal.algHomEquivAut k (SeparableClosure F) (AlgebraicClosure k)
    exact ⟨E j, fun y => (DFunLike.congr_fun (E.symm_apply_apply j) y).symm⟩
  obtain ⟨r, hr⟩ := he
  have hcomm : r * restrictConstants k F i g = restrictConstants k F i g * r := by
    let : Fact (Nat.Prime (ringChar k)) := ⟨CharP.char_is_prime k (ringChar k)⟩
    apply geometric_injective k (ringChar k)
    rw [map_mul, map_mul, mul_comm]
  have hc : r (restrictConstants k F i g x) = restrictConstants k F i g (r x) :=
    DFunLike.congr_fun hcomm x
  refine j.injective ?_
  exact (hr _).trans ((congrArg i hc).trans ((restrict_commutes k F i g (r x)).trans
    ((congrArg g (hr x).symm).trans (restrict_commutes k F j g x).symm)))

theorem geometric_bijective :
    Function.Bijective (geometricProjection k p (Ω := AlgebraicClosure k)) := ⟨geometric_injective k p, geometric_surjective k p⟩

def geometricEquiv : Gal(AlgebraicClosure k/k) ≃* Multiplicative ProfiniteInt :=
  MulEquiv.ofBijective _ (geometric_bijective k p)

omit [Algebra (RatFunc k) F] in
theorem projection_factor (i : AlgebraicClosure k →ₐ[k] SeparableClosure F) :
    projection k F p =
      (geometricEquiv k p).toMonoidHom.comp (restrictConstants k F i) := by
  rw [projection, restrict_independent k F (embedConstants k F) i]
  rfl

end

end Liuxiv.FunctionFieldWeilProjection
