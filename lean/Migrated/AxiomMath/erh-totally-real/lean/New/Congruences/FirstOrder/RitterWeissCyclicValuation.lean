import New.Congruences.FirstOrder.RitterWeissTate
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Lib.General.Groups.ProfiniteCharacters

/-!
# The cyclic integral Tate lattice

A lift of a generator's bar gives a homomorphism from the regular
representation to the local Tate lattice. Its norm on the cyclic relation
is the sum of the valuations of the local cocycle, up to a multiple of the
degree arising from the choice of lift.
-/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open LinearMap CategoryTheory
open scoped MonoidAlgebra Classical
section Character

variable {D : Type} [Group D] [Fintype D] [TopologicalSpace D]
  (t : New.Z2 (Representation.trivial ℤ D ℤ)) (s : D) (k : ℤ)

/-- The norm of the carry cocycle is the degree times the rational
representative of the character on the generator. -/
theorem sum_carry_generator (χ : New.QZChar D) (g : D) :
    ((∑ i : D, (χ.val i).carry (χ.val g) : ℤ) : ℚ) = Fintype.card D * (χ.val g).fracRep := by
  rw [Int.cast_sum]
  simp_rw [New.QZ.cast_carry, ← New.QZChar.apply_mul χ]
  have he : ∑ i : D, (χ.val (i * g)).fracRep = ∑ i : D, (χ.val i).fracRep :=
    Equiv.sum_comp (Equiv.mulRight g) (fun i ↦ (χ.val i).fracRep)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, he]
  simp

/-- The cyclic character normalized at a specified generator, including
the trivial decomposition group. -/
def generatorCharacter [DiscreteTopology D] (hs : ∀ i, i ∈ Subgroup.zpowers s) : New.QZChar D :=
  let e := (zmodMulEquivOfGenerator hs (Nat.card_eq_fintype_card (α := D))).symm
  ⟨fun i ↦ New.QZ.ofZMod (Fintype.card D) (e i).toAdd, continuous_of_discreteTopology,
    fun i j ↦ by simp [map_mul]⟩

theorem generatorCharacter_normalized [DiscreteTopology D] (hs : ∀ i, i ∈ Subgroup.zpowers s) :
    ∃ m : ℤ, (Fintype.card D : ℚ) * ((generatorCharacter s hs).val s).fracRep + (Fintype.card D : ℚ) * m = 1 := by
  let n := Fintype.card D
  have hn : 0 < n := Fintype.card_pos
  have hnQ : (0 : ℚ) < n := by exact_mod_cast hn
  have h : (generatorCharacter s hs).val s = New.QZ.ofZMod n 1 := by simp [generatorCharacter, n]
  rw [h, New.QZ.ofZMod_apply, New.QZ.fracRep_mk]
  have hlt : ((1 : ZMod n).val : ℚ) < n := by exact_mod_cast (1 : ZMod n).val_lt
  rw [Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hnQ).mpr hlt⟩]
  refine ⟨(1 / n : ℕ), ?_⟩
  change (n : ℚ) * ((1 : ZMod n).val / n) + n * ((1 / n : ℕ) : ℚ) = 1
  rw [mul_div_cancel₀ _ (ne_of_gt hnQ)]
  exact_mod_cast (show (1 : ZMod n).val + n * (1 / n) = 1 by
    simpa [ZMod.val_one_eq_one_mod] using (Nat.mod_add_div 1 n))

/-- Replacing the valuation cocycle by a cohomologous representative
changes the generator lift by an integer. A normalized cyclic character
therefore supplies a lift of norm one for the actual representative. -/
theorem exists_norm_one_of_cyclicClass (χ : New.QZChar D)
    (hchar : ∃ m : ℤ, (Fintype.card D : ℚ) * (χ.val s).fracRep + (Fintype.card D : ℚ) * m = 1)
    (ht : (Submodule.Quotient.mk t : New.H2 (Representation.trivial ℤ D ℤ)) =
      New.cyclicClass (Representation.trivial ℤ D ℤ) χ ⟨1, fun _ ↦ rfl⟩) :
    ∃ k : ℤ, ∑ i : D, (t.val (i, s) + k) = 1 := by
  obtain ⟨m, hm⟩ := hchar
  obtain ⟨c, _, hc⟩ := (Submodule.Quotient.eq _).mp ht
  have norm : (∑ i : D, (χ.val i).carry (χ.val s)) + (Fintype.card D : ℤ) * m = 1 := by
    exact_mod_cast (show ((∑ i : D, (χ.val i).carry (χ.val s) : ℤ) : ℚ) + (Fintype.card D : ℚ) * m = 1 by
      rw [sum_carry_generator, hm])
  refine ⟨m - c s, ?_⟩
  have he (i : D) : t.val (i, s) + (m - c s) =
      (χ.val i).carry (χ.val s) + m + c i - c (i * s) := by
    have h := hc i s
    change t.val (i, s) - (χ.val i).carry (χ.val s) • (1 : ℤ) = c s - c (i * s) + c i at h
    simp only [zsmul_one, Int.cast_id] at h
    omega
  have hp : ∑ i : D, c (i * s) = ∑ i : D, c i := Equiv.sum_comp (Equiv.mulRight s) c
  simp_rw [he]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hp, add_sub_cancel_right]
  simpa using norm

end Character

variable {D : Type} [CommGroup D] [Fintype D] [TopologicalSpace D]
  (t : New.Z2 (Representation.trivial ℤ D ℤ)) (s : D) (k : ℤ)

private abbrev liftAt := barLift t s + inclusion t k

private abbrev orbitMap := (Rep.leftRegularHom (Rep.of (action t)) (liftAt t s k)).hom

private abbrev diffAt := ((Rep.leftRegular ℤ D).applyAsHom s - 𝟙 _).hom

private abbrev normVector (D : Type) [Group D] [Fintype D] : ℤ[D] := ∑ i : D, MonoidAlgebra.single i 1

omit [TopologicalSpace D] in
private lemma normVector_coeff (i : D) : (normVector D).coeff i = 1 := by
  simp [normVector, MonoidAlgebra.coeff_single]

private lemma differential_orbitMap (x : ℤ[D]) :
    differential t (orbitMap t s k x) = diffAt s x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i n =>
    rw [Rep.leftRegularHom_hom_single, map_smul, (differential t).isIntertwining]
    have hd : differential t (liftAt t s k) = MonoidAlgebra.single s 1 - MonoidAlgebra.single 1 1 := by
      apply (coordinates D).injective
      change coordinates D ((coordinates D).symm (bar s + 0).val) = _
      simp [bar, coordinates, Finsupp.linearEquivFunOnFinite_single]
    rw [hd, map_sub, smul_sub]
    change n • Representation.ofMulAction ℤ D D i (.single s 1) - n • Representation.ofMulAction ℤ D D i (.single 1 1) =
      Representation.ofMulAction ℤ D D s (.single i n) - .single i n
    simp only [Representation.ofMulAction_single, MonoidAlgebra.smul_single, zsmul_one, Int.cast_id]
    change MonoidAlgebra.single (i * s) n - MonoidAlgebra.single (i * 1) n = _
    rw [mul_one, mul_comm i s]
    rfl

private lemma first_orbit (i : D) :
    (action t i (liftAt t s k)).1 = t.val (i, s) + k := by
  have h1 : t.val (i, 1) = t.val (1, 1) := by simpa using t.property.2 i 1 1
  change (t.val (1, 1) + k) + evaluate (fun j ↦ t.val (i, j)) (bar s + 0).val = _
  rw [add_zero, evaluate_bar, h1]
  abel

private lemma norm_orbitMap :
    orbitMap t s k (normVector D) = inclusion t (∑ i : D, (t.val (i, s) + k)) := by
  apply Prod.ext
  · change (orbitMap t s k (∑ i : D, MonoidAlgebra.single i 1)).1 = _
    rw [map_sum, Prod.fst_sum]
    change ∑ i : D, (orbitMap t s k (.single i 1)).1 = ∑ i : D, (t.val (i, s) + k)
    apply Finset.sum_congr rfl
    intro i _
    rw [Rep.leftRegularHom_hom_single, one_smul]
    exact first_orbit t s k i
  · apply Subtype.ext
    apply (coordinates D).symm.injective
    change differential t (orbitMap t s k (normVector D)) = (coordinates D).symm 0
    rw [differential_orbitMap, map_zero]
    change Representation.leftRegular ℤ D s (normVector D) - normVector D = 0
    apply sub_eq_zero.mpr
    ext a
    rw [Representation.coeff_ofMulAction, normVector_coeff, normVector_coeff]

private lemma differential_mem_generator (hs : ∀ i, i ∈ Subgroup.zpowers s) (x : ℤ × Delta D) :
    differential t x ∈ range (diffAt s).toLinearMap := by
  rw [Rep.FiniteCyclicGroup.leftRegular.range_applyAsHom_sub_eq_ker_linearCombination ℤ s hs]
  change Finsupp.linearCombination ℤ (fun _ : D ↦ (1 : ℤ)) ((coordinates D).symm x.2.val).coeff = 0
  have hx : ∑ i, x.2.val i = 0 := (aug_apply D x.2.val).symm.trans x.2.property
  simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, coordinates] using hx

private lemma orbitMap_bijective (hs : ∀ i, i ∈ Subgroup.zpowers s)
    (hn : ∑ i : D, (t.val (i, s) + k) = 1) : Function.Bijective (orbitMap t s k) := by
  have hN : orbitMap t s k (normVector D) = inclusion t 1 := (norm_orbitMap t s k).trans (congrArg (inclusion t) hn)
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro x hx
    have hfix : Representation.leftRegular ℤ D s x = x := sub_eq_zero.mp <|
      (differential_orbitMap t s k x).symm.trans ((congrArg (differential t) hx).trans (map_zero _))
    have he : x = x.coeff s • normVector D := by
      ext i
      rw [MonoidAlgebra.coeff_smul_apply, normVector_coeff, zsmul_one, Int.cast_id]
      exact Representation.coeff_of_leftRegular_of_generator s hs x hfix i
    have hxs : x.coeff s = 0 := by
      rw [he, map_smul, hN] at hx
      have h : x.coeff s • (1 : ℤ) = 0 := congrArg Prod.fst hx
      simpa using h
    rw [he, hxs, zero_smul]
  · intro x
    obtain ⟨y, hy⟩ := differential_mem_generator t s hs x
    change diffAt s y = differential t x at hy
    have hg : differential t (x - orbitMap t s k y) = 0 := by
      rw [map_sub, differential_orbitMap, hy, sub_self]
    obtain ⟨a, ha⟩ := ((exact_inclusion_differential t) _).1 hg
    refine ⟨a • normVector D + y, ?_⟩
    rw [map_add, map_smul, hN, ← map_smul, zsmul_one]
    exact (eq_sub_iff_add_eq.mp ha)

/-- The regular identification before induction from the decomposition subgroup. -/
def cyclicValuationRegularIso (hs : ∀ i, i ∈ Subgroup.zpowers s)
    (hn : ∑ i : D, (t.val (i, s) + k) = 1) : Rep.of (action t) ≅ Rep.leftRegular ℤ D := by
  let φ := Rep.leftRegularHom (Rep.of (action t)) (liftAt t s k)
  exact (Rep.mkIso (.mk (LinearEquiv.ofBijective φ.hom.toLinearMap (orbitMap_bijective t s k hs hn))
    φ.hom.2)).symm

/-- A generator of a cyclic decomposition group and a lift with valuation
norm one identify the local integral Tate lattice with its regular representation. -/
def cyclicValuationRegularEquiv (hs : ∀ i, i ∈ Subgroup.zpowers s)
    (hn : ∑ i : D, (t.val (i, s) + k) = 1) :
    (action t).asModule ≃ₗ[ℤ[D]] (Representation.leftRegular ℤ D).asModule :=
  (Rep.toModuleMonoidAlgebra.mapIso (cyclicValuationRegularIso t s k hs hn)).toLinearEquiv

/-- A cyclic class normalized by the residue character already provides the
regular integral lattice for any representative of the class. -/
def cyclicClassRegularIso [DiscreteTopology D] (hs : ∀ i, i ∈ Subgroup.zpowers s)
    (ht : (Submodule.Quotient.mk t : New.H2 (Representation.trivial ℤ D ℤ)) =
      New.cyclicClass (Representation.trivial ℤ D ℤ) (generatorCharacter s hs) ⟨1, fun _ ↦ rfl⟩) :
    Rep.of (action t) ≅ Rep.leftRegular ℤ D :=
  let h := exists_norm_one_of_cyclicClass t s _ (generatorCharacter_normalized s hs) ht
  cyclicValuationRegularIso t s h.choose hs h.choose_spec

end New.OddPart.RitterWeiss.Tate
