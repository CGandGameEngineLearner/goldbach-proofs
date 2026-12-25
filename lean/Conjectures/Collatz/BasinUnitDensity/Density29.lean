import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Conjectures.Collatz.BasinUnitDensity.Density28

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricCoreBackwardMean
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def ndRootCoreTransportWord (b a K k : ℕ) (g : ZMod (3 ^ k) → ℝ)
    (w : ndShiftedReferenceSelectedWords b a K) :
    ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k)) → ℝ :=
  ndReferencePrefixTransportAt (ndGeom2ShiftedWideSymmetricHorizon b + k) w.val
    (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K w; omega)
    (fun z => g (Tao.taoZModThreeProjection
      (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K w; omega) z))

def ndRootCoreFilteredKernel (b a K k : ℕ) (psi : List ℕ+ → ℝ)
    (g : ZMod (3 ^ k) → ℝ) :
    ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k)) → ℝ :=
  fun y => ∑ w : ndShiftedReferenceSelectedWords b a K,
    psi w.val * ndRootCoreTransportWord b a K k g w y

theorem sum_unitIncidence_word_mark_eq_filteredKernel
    {Label : Type*} (Labels : Finset Label) (root : Label → ℕ)
    (outerWeight : Label → ℝ) (b a K k : ℕ)
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hrootLower : ∀ i, 16 ^ b ≤ root i)
    (psi : List ℕ+ → ℝ) (g : ZMod (3 ^ k) → ℝ)
    (hunit : ∀ N : ℕ, ¬ IsUnit (N : ZMod (3 ^ 1)) → g (N : ZMod (3 ^ k)) = 0) :
    (∑ z : NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
        psi (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) *
        g (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))) =
      ∑ i : {i : Label // i ∈ Labels}, outerWeight i.val *
        ndRootCoreFilteredKernel b a K k psi g
          (root i.val : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) := by
  classical
  let I := NDGeom2PredictableRootSideUnitChildIncidence Labels root b a K
  let J := {i : Label // i ∈ Labels} × ndShiftedReferenceSelectedWords b a K
  let e : I → J := unitIncidenceSelectedWord
  let f (z : I) := ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
    psi (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) *
    g (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))
  let h (x : J) := outerWeight x.1.val *
    (psi x.2.val * ndRootCoreTransportWord b a K k g x.2
      (root x.1.val : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))))
  have hzero : ∀ x ∉ Set.range e, h x = 0 := by
    intro x hx
    have hz : ndRootCoreTransportWord b a K k g x.2
        (root x.1.val : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) = 0 := by
      by_contra hn
      exact hx (exists_unitIncidence_of_referencePrefixTransportAt_ne_zero
        hrootOdd hb hrootLower (ndGeom2ShiftedWideSymmetricHorizon b + k) k g hunit x
        (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K x.2; omega)
        (by have h := shiftedReferenceSelectedWords_length_le_horizon b a K x.2; omega) hn)
    simp only [h, hz, mul_zero]
  have hmatch : ∀ z, f z = h (e z) := by
    intro z
    have hw := shiftedReferenceSelectedWords_length_le_horizon b a K (e z).2
    change (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).length ≤
      ndGeom2ShiftedWideSymmetricHorizon b at hw
    have heval := referencePrefixTransportAt_apply_unitIncidence hrootOdd hb hrootLower z
      (ndGeom2ShiftedWideSymmetricHorizon b + k) k (by omega) (by omega) g
    change _ = outerWeight (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) *
      (psi (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) * _)
    change ndRootCoreTransportWord b a K k g (e z).2
      (root (e z).1.val : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) = _ at heval
    rw [heval]
    dsimp only [f, ndGeom2PredictableRootSideUnitChildIncidenceWeight]
    ring
  calc
    (∑ z : I, f z) = ∑ x : J, h x := Fintype.sum_of_injective e
      (unitIncidenceSelectedWord_injective hrootOdd hb hrootLower) f h hzero hmatch
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [h, ndRootCoreFilteredKernel, Finset.mul_sum]

theorem referenceWordTransport_nonneg (d t : ℕ) (word : List ℕ+)
    (g : ZMod (3 ^ t) → ℝ) (hg : ∀ z, 0 ≤ g z) (y : ZMod (3 ^ (t + d))) :
    0 ≤ ndReferenceWordTransport d t word g y := by
  classical
  rw [referenceWordTransport_eq_sum]
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun z _ => by split_ifs <;> simp only [hg z, le_refl]

theorem referencePrefixTransportAt_nonneg (q : ℕ) (word : List ℕ+) (hlen : word.length ≤ q)
    (g : ZMod (3 ^ (q - word.length)) → ℝ) (hg : ∀ z, 0 ≤ g z) (y : ZMod (3 ^ q)) :
    0 ≤ ndReferencePrefixTransportAt q word hlen g y := by
  have h := referenceWordTransport_nonneg word.length (q - word.length) word g hg
    (y.val : ZMod (3 ^ ((q - word.length) + word.length)))
  rw [← referencePrefixTransportAt_apply_natCast] at h
  simpa only [ZMod.natCast_zmod_val] using h

private theorem rootCore_uniformMean_lift {k q : ℕ} (hkq : k ≤ q)
    (g : ZMod (3 ^ k) → ℝ) :
    ndTernaryUniformMean q (fun z => g (Tao.taoZModThreeProjection hkq z)) =
      ndTernaryUniformMean k g := by
  classical
  let p : ZMod (3 ^ q) → ZMod (3 ^ k) := Tao.taoZModThreeProjection hkq
  have hs : (∑ y : ZMod (3 ^ q), g (p y)) =
      ((3 ^ (q - k) : ℕ) : ℝ) * ∑ z : ZMod (3 ^ k), g z := by
    rw [← Fintype.sum_fiberwise p (fun y => g (p y)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    calc
      (∑ y : {y : ZMod (3 ^ q) // p y = z}, g (p y.1)) =
          ∑ _y : {y : ZMod (3 ^ q) // p y = z}, g z := by
        apply Finset.sum_congr rfl
        intro y _
        rw [y.2]
      _ = _ := by
        have hc : Fintype.card {y : ZMod (3 ^ q) // p y = z} = 3 ^ (q - k) :=
          Tao.taoZModThreeProjection_fiber_card hkq z
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  unfold ndTernaryUniformMean ndTernaryUniformScale
  change _ * (∑ y, g (p y)) = _
  rw [hs]
  have hp : (3 : ℝ) ^ q = 3 ^ (q - k) * 3 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkq]
  push_cast
  rw [hp]
  field_simp

theorem rootCoreTransportWord_nonneg (b a K k : ℕ) (g : ZMod (3 ^ k) → ℝ)
    (hg : ∀ z, 0 ≤ g z) (w : ndShiftedReferenceSelectedWords b a K)
    (y : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) :
    0 ≤ ndRootCoreTransportWord b a K k g w y :=
  referencePrefixTransportAt_nonneg _ _ _ _ (fun _ => hg _) y

theorem rootCoreTransportWord_fullMean_eq (b a K k : ℕ) (g : ZMod (3 ^ k) → ℝ)
    (hg : ∀ z, 0 ≤ g z) (w : ndShiftedReferenceSelectedWords b a K) :
    ndTernaryUniformMean (ndGeom2ShiftedWideSymmetricHorizon b + k)
        (ndRootCoreTransportWord b a K k g w) =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ)) * ndTernaryUniformMean k g := by
  have hw := shiftedReferenceSelectedWords_length_le_horizon b a K w
  have h := referencePrefixTransportAt_fullL1_eq
    (ndGeom2ShiftedWideSymmetricHorizon b + k) w.val (by omega)
    (fun z => g (Tao.taoZModThreeProjection (by omega : k ≤
      ndGeom2ShiftedWideSymmetricHorizon b + k - w.val.length) z))
  change ndTernaryUniformMean _ (fun y => |ndRootCoreTransportWord b a K k g w y|) = _ at h
  simp_rw [abs_of_nonneg (rootCoreTransportWord_nonneg b a K k g hg w _), abs_of_nonneg (hg _)] at h
  rwa [rootCore_uniformMean_lift] at h

theorem rootCoreFilteredKernel_nonneg (b a K k : ℕ) (psi : List ℕ+ → ℝ)
    (hpsi : ∀ w, 0 ≤ psi w) (g : ZMod (3 ^ k) → ℝ) (hg : ∀ z, 0 ≤ g z)
    (y : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) :
    0 ≤ ndRootCoreFilteredKernel b a K k psi g y :=
  Finset.sum_nonneg fun w _ => mul_nonneg (hpsi _) (rootCoreTransportWord_nonneg b a K k g hg w y)

theorem rootCoreFilteredKernel_fullMean_eq (b a K k : ℕ) (psi : List ℕ+ → ℝ)
    (g : ZMod (3 ^ k) → ℝ) (hg : ∀ z, 0 ≤ g z) :
    ndTernaryUniformMean (ndGeom2ShiftedWideSymmetricHorizon b + k)
        (ndRootCoreFilteredKernel b a K k psi g) =
      (∑ w : ndShiftedReferenceSelectedWords b a K,
        psi w.val * (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) *
          ndTernaryUniformMean k g := by
  unfold ndTernaryUniformMean ndRootCoreFilteredKernel
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum]
  have h := rootCoreTransportWord_fullMean_eq b a K k g hg w
  unfold ndTernaryUniformMean at h
  calc
    _ = psi w.val * (ndTernaryUniformScale _ * ∑ y, ndRootCoreTransportWord b a K k g w y) := by ring
    _ = _ := by rw [h]; ring

theorem referencePrefixParent_isUnit {d : ℕ} (hd : 0 < d)
    (t : ℕ) (word : List ℕ+) (z : ZMod (3 ^ t)) :
    IsUnit (ndReferencePrefixParent d t word z) := by
  have hp : ndThreeUnitResidue (Tao.taoZModThreeProjection (show d ≤ t + d by omega)
      (ndReferencePrefixParent d t word z)) := by
    rw [referencePrefixParent_projection]
    exact ndThreeUnitResidue_taoSection7OffsetZMod hd word
  have hu := (ndThreeUnitResidue_projection_iff hd (show d ≤ t + d by omega) _).2 hp
  exact (ndThreeUnitResidue_iff_isUnit (by omega : 0 < t + d) _).mp hu

theorem rootCoreTransportWord_natCast_eq_zero_of_not_unit
    (b a K k : ℕ) (g : ZMod (3 ^ k) → ℝ)
    (w : ndShiftedReferenceSelectedWords b a K) (N : ℕ)
    (hN : ¬ IsUnit (N : ZMod (3 ^ 1))) :
    ndRootCoreTransportWord b a K k g w
      (N : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) = 0 := by
  classical
  have he := (mem_shiftedReferenceSelectedWords_iff b a K w.val).mp w.property
  have hd : 0 < w.val.length := by
    have h := (Finset.mem_Icc.mp he.1.1).1
    unfold ndGeom2ShiftedWideSymmetricLower ndGeom2ShiftedWideSymmetricWidth at h
    omega
  unfold ndRootCoreTransportWord
  rw [referencePrefixTransportAt_apply_natCast, referenceWordTransport_eq_sum]
  have hz : ∀ z : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k - w.val.length)),
      ndReferencePrefixParent w.val.length _ w.val z ≠
        (N : ZMod (3 ^ ((ndGeom2ShiftedWideSymmetricHorizon b + k - w.val.length) + w.val.length))) := by
    intro z hh
    have hu := referencePrefixParent_isUnit hd _ w.val z
    rw [hh] at hu
    have hup := (ndThreeUnitResidue_iff_isUnit (by omega) _).mpr hu
    have hlow := (ndThreeUnitResidue_projection_iff (by omega : 0 < 1)
      (by omega : 1 ≤ (ndGeom2ShiftedWideSymmetricHorizon b + k - w.val.length) + w.val.length) _).mp hup
    rw [Tao.taoZModThreeProjection_natCast] at hlow
    exact hN ((ndThreeUnitResidue_iff_isUnit (by omega : 0 < 1) _).mp hlow)
  simp only [hz, ite_false, Finset.sum_const_zero, mul_zero]

theorem rootCoreFilteredKernel_natCast_eq_zero_of_not_unit
    (b a K k : ℕ) (psi : List ℕ+ → ℝ)
    (g : ZMod (3 ^ k) → ℝ) (N : ℕ) (hN : ¬ IsUnit (N : ZMod (3 ^ 1))) :
    ndRootCoreFilteredKernel b a K k psi g
      (N : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon b + k))) = 0 := by
  unfold ndRootCoreFilteredKernel
  apply Finset.sum_eq_zero
  intro w _
  rw [rootCoreTransportWord_natCast_eq_zero_of_not_unit b a K k g w N hN, mul_zero]

private theorem rootCore_prefix_submass_sum (q : ℕ) (w : List ℕ+) (hw : w.length ≤ q) :
    (∑ y : ZMod (3 ^ q), Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
      (fun full => full.take w.length = w) (Tao.taoSection7OffsetZMod q) y) =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight w : ℤ)) := by
  rw [sum_taoGatedSubmass_eq_sourceEventProbability]
  change ((Tao.geom2PNatListPMF q).toOuterMeasure
    ((fun full => full.take w.length) ⁻¹' {w})).toReal = _
  rw [geom2PNatListPMF_take_event_outerMeasure_toReal hw,
    (Tao.geom2PNatListPMF w.length).toOuterMeasure_apply_singleton]
  exact referencePrefix_atom_eq w

theorem rootCoreSelectedWords_atom_sum_eq_probability (b m K : ℕ) :
    (∑ w : ndRootCoreSelectedWords b m K,
      (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) =
      ndRootCoreStripBoundedCrossingProbability b m K := by
  classical
  let q := ndGeom2ShiftedWideSymmetricHorizon b
  let S := ndRootCoreSelectedWords b m K
  let E : List ℕ+ → Prop := fun full => ∃ w : S, full.take w.val.length = w.val
  have hdis (w v : S) (hne : w ≠ v) (full : List ℕ+)
      (hw : full.take w.val.length = w.val) (hv : full.take v.val.length = v.val) : False := by
    let w' : ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K :=
      ⟨w.val, (Finset.mem_filter.mp w.property).1⟩
    let v' : ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K :=
      ⟨v.val, (Finset.mem_filter.mp v.property).1⟩
    apply shiftedReferenceSelectedWords_prefix_disjoint b _ K w' v' _ full hw hv
    intro he
    have hv : w.val = v.val := congrArg (fun z => z.val) he
    exact hne (Subtype.ext hv)
  have hsel (y : ZMod (3 ^ q)) :
      Tao.taoGatedSubmass (Tao.geom2PNatListPMF q) E (Tao.taoSection7OffsetZMod q) y =
        ∑ w : S, Tao.taoGatedSubmass (Tao.geom2PNatListPMF q)
          (fun full => full.take w.val.length = w.val) (Tao.taoSection7OffsetZMod q) y := by
    simpa only [E, Finset.mem_univ, true_and] using
      Tao.taoGatedSubmass_finset_union_eq_sum (Tao.geom2PNatListPMF q)
        (Finset.univ : Finset S) (fun w full => full.take w.val.length = w.val)
        (Tao.taoSection7OffsetZMod q) (fun w _ v _ hne full hw hv => hdis w v hne full hw hv) y
  have h := Tao.taoGatedSubmass_sum_add_rejected_eq_one
    (Tao.geom2PNatListPMF q) E (Tao.taoSection7OffsetZMod q)
  simp_rw [hsel] at h
  rw [Finset.sum_comm] at h
  have hlen (w : S) : w.val.length ≤ q :=
    shiftedReferenceSelectedWords_length_le_horizon b _ K
      ⟨w.val, (Finset.mem_filter.mp w.property).1⟩
  simp_rw [rootCore_prefix_submass_sum q _ (hlen _)] at h
  rw [show Tao.taoGatedRejectedMass (Tao.geom2PNatListPMF q) E
      (Tao.taoSection7OffsetZMod q) = 1 - ndRootCoreStripBoundedCrossingProbability b m K from
    rootCore_rejectedMass_eq_one_sub_probability b m K q le_rfl] at h
  linarith only [h]

def ndRootCoreWordFilter (b m : ℕ) (w : List ℕ+) : ℝ :=
  if b ≤ w.length + m ∧ w.length ≤ b + m then 1 else 0

theorem rootCoreWordFilter_nonneg (b m : ℕ) (w : List ℕ+) : 0 ≤ ndRootCoreWordFilter b m w := by
  unfold ndRootCoreWordFilter
  split_ifs <;> norm_num

theorem rootCoreWordFilter_atom_sum_eq_probability (b m K : ℕ) :
    (∑ w : ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K,
      ndRootCoreWordFilter b m w.val * (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) =
        ndRootCoreStripBoundedCrossingProbability b m K := by
  classical
  rw [← rootCoreSelectedWords_atom_sum_eq_probability]
  rw [← Finset.sum_subtype
    (ndShiftedReferenceSelectedWords b (ndGeom2ShiftedWideSymmetricShiftRadius b) K)
    (fun _ => Iff.rfl) (fun w => ndRootCoreWordFilter b m w *
      (2 : ℝ) ^ (-(Tao.taoTupleWeight w : ℤ))),
    ← Finset.sum_subtype (ndRootCoreSelectedWords b m K) (fun _ => Iff.rfl)
      (fun w => (2 : ℝ) ^ (-(Tao.taoTupleWeight w : ℤ)))]
  simp only [ndRootCoreSelectedWords, Finset.sum_filter,
    ndRootCoreWordFilter, ite_mul, one_mul, zero_mul]

def ndRootCoreBackwardConductor (b k : ℕ) : ℕ → ℕ
  | 0 => k
  | n + 1 => ndGeom2ShiftedWideSymmetricHorizon b + ndRootCoreBackwardConductor (b + b / 100) k n

def ndRootCoreBackwardMark (b : ℕ) (cap width : ℕ → ℕ) (k : ℕ) :
    (n : ℕ) → ZMod (3 ^ ndRootCoreBackwardConductor b k n) → ℝ
  | 0 => ndSyracuseUnitReferenceDensity k
  | n + 1 => ndRootCoreFilteredKernel b (ndGeom2ShiftedWideSymmetricShiftRadius b) (cap 0)
      (ndRootCoreBackwardConductor (b + b / 100) k n) (ndRootCoreWordFilter b (width b))
      (ndRootCoreBackwardMark (b + b / 100) (ndGeom2RootSideCapTail cap) width k n)

def ndRootCoreProbabilityProduct (b : ℕ) (cap width : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ndRootCoreStripBoundedCrossingProbability b (width b) (cap 0) *
      ndRootCoreProbabilityProduct (b + b / 100) (ndGeom2RootSideCapTail cap) width n

theorem rootCoreBackwardMark_nonneg (b : ℕ) (cap width : ℕ → ℕ) (k n : ℕ)
    (y : ZMod (3 ^ ndRootCoreBackwardConductor b k n)) :
    0 ≤ ndRootCoreBackwardMark b cap width k n y := by
  induction n generalizing b cap with
  | zero => exact ndSyracuseUnitReferenceDensity_nonneg k y
  | succ n ih =>
      exact rootCoreFilteredKernel_nonneg _ _ _ _ _
        (rootCoreWordFilter_nonneg _ _) _ (fun z => ih _ _ z) y

theorem rootCoreBackwardMark_natCast_eq_zero_of_not_unit (b : ℕ) (cap width : ℕ → ℕ)
    {k : ℕ} (hk : 1 ≤ k) (n N : ℕ) (hN : ¬ IsUnit (N : ZMod (3 ^ 1))) :
    ndRootCoreBackwardMark b cap width k n (N : ZMod (3 ^ ndRootCoreBackwardConductor b k n)) = 0 := by
  cases n with
  | zero => exact unitReferenceDensity_natCast_eq_zero_of_not_unit hk N hN
  | succ n => exact rootCoreFilteredKernel_natCast_eq_zero_of_not_unit _ _ _ _ _ _ N hN

theorem rootCoreBackwardMark_fullMean_eq (b : ℕ) (cap width : ℕ → ℕ) (k n : ℕ) :
    ndTernaryUniformMean (ndRootCoreBackwardConductor b k n)
        (ndRootCoreBackwardMark b cap width k n) =
      (2 / 3 : ℝ) * ndRootCoreProbabilityProduct b cap width n := by
  induction n generalizing b cap with
  | zero => simpa only [ndRootCoreBackwardMark, ndRootCoreBackwardConductor,
      ndRootCoreProbabilityProduct, mul_one] using unitReferenceDensity_fullMean_eq k
  | succ n ih =>
      change ndTernaryUniformMean _ (ndRootCoreFilteredKernel _ _ _ _ _ _) = _
      rw [rootCoreFilteredKernel_fullMean_eq _ _ _ _ _ _ (rootCoreBackwardMark_nonneg _ _ _ _ _),
        rootCoreWordFilter_atom_sum_eq_probability, ih]
      simp only [ndRootCoreProbabilityProduct]
      ring

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def forwardCoreMarkedMass (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n k : ℕ) (theta : U.state.Label → ℝ) : ℝ := by
  classical
  letI := (U.forwardIterate cap n).state.labelFintype
  exact ∑ z, if U.forwardCore cap width n z then
    (U.forwardIterate cap n).state.outerWeight z * theta (U.forwardAncestor cap n z) *
      ndSyracuseUnitReferenceDensity k ((U.forwardIterate cap n).state.root z : ZMod (3 ^ k)) else 0

theorem forwardCoreMarkedMass_eq_backwardMark
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) (theta : U.state.Label → ℝ) :
    U.forwardCoreMarkedMass cap width n k theta =
      letI := U.state.labelFintype;
      ∑ i, U.state.outerWeight i * theta i * ndRootCoreBackwardMark U.floor cap width k n
        (U.state.root i : ZMod (3 ^ ndRootCoreBackwardConductor U.floor k n)) := by
  classical
  induction n generalizing U cap with
  | zero =>
      simp only [forwardCoreMarkedMass, forwardCore, forwardIterate, forwardAncestor,
        ndRootCoreBackwardMark, ndRootCoreBackwardConductor]
      apply Finset.sum_congr
      · let := U.state.labelFintype
        ext i
        exact iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)
      · intro i _; exact ite_eq_left True.intro
  | succ n ih =>
      let := U.state.labelFintype
      let V := U.next (cap 0)
      let := V.state.labelFintype
      let theta' (z : V.state.Label) := theta (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) *
        ndRootCoreWordFilter U.floor (width U.floor)
          (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z)
      have hstep : U.forwardCoreMarkedMass cap width (n + 1) k theta =
          V.forwardCoreMarkedMass (ndGeom2RootSideCapTail cap) width n k theta' := by
        unfold forwardCoreMarkedMass
        apply Finset.sum_congr rfl
        intro z _
        simp only [forwardCore, forwardAncestor, forwardIterate,
          theta', ndRootCoreWordFilter,
          forwardFirstIncidence, V]
        erw [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]
        split_ifs <;> simp_all
        have rearrange (P Q R : Prop) [Decidable (P ∧ Q ∧ R)] [Decidable R]
            [Decidable (P ∧ Q)] (x : ℝ) :
            (if P ∧ Q ∧ R then x else 0) =
              (if R then (if P ∧ Q then x else 0) else 0) := by
          by_cases hr : R <;> simp [hr]
        refine @rearrange ?_ ?_ ?_ ?_ ?_ ?_ ?_
      rw [hstep, ih V (ndGeom2RootSideCapTail cap) theta']
      let q := ndRootCoreBackwardConductor V.floor k n
      let g := ndRootCoreBackwardMark V.floor (ndGeom2RootSideCapTail cap) width k n
      have h := sum_unitIncidence_word_mark_eq_filteredKernel
        U.state.rootSideUniformFloorAllLabels U.state.root (fun i => U.state.outerWeight i * theta i)
        U.floor (ndGeom2ShiftedWideSymmetricShiftRadius U.floor) (cap 0) q U.state.root_odd
        (by have h := U.floor_twoHundred; omega)
        (fun i => (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i))
        (ndRootCoreWordFilter U.floor (width U.floor)) g
        (rootCoreBackwardMark_natCast_eq_zero_of_not_unit V.floor (ndGeom2RootSideCapTail cap) width hk n)
      have heq : (∑ i : V.state.Label, V.state.outerWeight i * theta' i *
          g (V.state.root i : ZMod (3 ^ q))) =
          ∑ i : {i : U.state.Label // i ∈ U.state.rootSideUniformFloorAllLabels},
            U.state.outerWeight i.val * theta i.val *
              ndRootCoreFilteredKernel U.floor (ndGeom2ShiftedWideSymmetricShiftRadius U.floor) (cap 0) q
                (ndRootCoreWordFilter U.floor (width U.floor)) g
                (U.state.root i.val : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon U.floor + q))) := by
        rw [← h]
        apply Finset.sum_congr rfl
        intro z _
        dsimp only [V, next, NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNext,
          NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextWeight,
          NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorUnitNextRoot,
          theta', ndGeom2PredictableRootSideUnitChildIncidenceWeight]
        ring
      change (∑ i : V.state.Label, V.state.outerWeight i * theta' i *
        g (V.state.root i : ZMod (3 ^ q))) = _
      rw [heq]
      change (∑ i : {i : U.state.Label // i ∈ (Finset.univ : Finset U.state.Label)}, _) = _
      exact (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) (fun i =>
        U.state.outerWeight i * theta i * ndRootCoreBackwardMark U.floor cap width k (n + 1)
          (U.state.root i : ZMod (3 ^ ndRootCoreBackwardConductor U.floor k (n + 1))))).symm

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

private theorem rootCore_floor_le_rootBase {b M : ℕ} (hM : Odd M) (hl : 16 ^ b ≤ M) :
    b ≤ ndA5QOneRootDyadicBase M := by
  have h := hl.trans_lt (rootDyadicBase_bounds hM.pos).2
  have h' := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 16)).mp h
  omega

def ndRootCoreSingletonState (b M : ℕ) (hb : 200 ≤ b) (hM : Odd M) (hl : 16 ^ b ≤ M) :
    NDGeom2ShiftedWideSymmetricRootSideUniformFloorState where
  state := {
    Label := Unit
    labelFintype := inferInstance
    root := fun _ => M
    base := fun _ => ndA5QOneRootDyadicBase M
    outerWeight := fun _ => 1
    weight_nonneg := fun _ => by norm_num
    root_odd := fun _ => hM
    base_eq := fun _ => rfl
    base_twoHundred := fun _ => hb.trans (rootCore_floor_le_rootBase hM hl) }
  floor := b
  floor_twoHundred := hb
  floor_le_base := fun _ => rootCore_floor_le_rootBase hM hl

theorem rootCoreSingletonState_denominator_eq_one
    (b M : ℕ) (hb : 200 ≤ b) (hM : Odd M) (hl : 16 ^ b ≤ M) :
    (ndRootCoreSingletonState b M hb hM hl).denominator = 1 := by
  change ndGeom2PredictableOuterDenominator (Finset.univ : Finset Unit) (fun _ => (1 : ℝ)) = 1
  simp [ndGeom2PredictableOuterDenominator]

theorem rootCoreSingletonState_markedMass_eq_backwardMark
    (b M : ℕ) (hb : 200 ≤ b) (hM : Odd M) (hl : 16 ^ b ≤ M)
    (cap width : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    (ndRootCoreSingletonState b M hb hM hl).forwardCoreMarkedMass cap width n k (fun _ => 1) =
      ndRootCoreBackwardMark b cap width k n (M : ZMod (3 ^ ndRootCoreBackwardConductor b k n)) := by
  rw [NDGeom2ShiftedWideSymmetricRootSideUniformFloorState.forwardCoreMarkedMass_eq_backwardMark
    _ _ _ _ _ hk]
  change (∑ _i : Unit, (1 : ℝ) * 1 * ndRootCoreBackwardMark b cap width k n
    (M : ZMod (3 ^ ndRootCoreBackwardConductor b k n))) = _
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
    one_smul]

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalDepthShiftTail
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def ndTerminalDepthShiftGood (b a s : ℕ) : Prop :=
  2 * s + ndBalancedTotal (b - s) + ndGeom2ShiftedWideSymmetricShiftRadius b ≤
    2 * b + ndBalancedTotal (s - b) + a + b / 8

theorem terminalDepthShift_firstCrossing_predecessor_lt
    {b a s : ℕ} {word : List ℕ+} (hlen : word.length = s)
    (hfirst : ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word) :
    Tao.taoTupleWeight (word.take (s - 1)) + ndBalancedTotal (b - s) +
        ndGeom2ShiftedWideSymmetricShiftRadius b <
      2 * b + ndBalancedTotal (s - b) + a := by
  have h := ndGeom2ShiftedWideSymmetric_firstCrossing_overshoot_succ_le_terminal hlen hfirst
  have hw := Tao.taoTupleWeight_eq_dropLast_add_terminalValue word
  rw [List.dropLast_eq_take, hlen] at hw
  omega

theorem terminalDepthShift_bad_firstCrossing_abs_tail
    {b a s : ℕ} (hb : 200 ≤ b) {word : List ℕ+} (hlen : word.length = s)
    (hfirst : ndGeom2ShiftedWideSymmetricFirstCrossingAt b a s word)
    (hbad : ¬ndTerminalDepthShiftGood b a s) :
    (b : ℝ) / 16 < |Tao.taoGeom2CenteredListWeight (word.take (s - 1))| := by
  have hp := terminalDepthShift_firstCrossing_predecessor_lt hlen hfirst
  have hs := (Finset.mem_Icc.mp hfirst.1).1
  unfold ndTerminalDepthShiftGood at hbad
  have hnat : 16 * Tao.taoTupleWeight (word.take (s - 1)) + b < 32 * (s - 1) := by
    omega
  have hreal : (16 : ℝ) * Tao.taoTupleWeight (word.take (s - 1)) + b <
      32 * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  apply lt_of_lt_of_le _ (neg_le_abs _)
  unfold Tao.taoGeom2CenteredListWeight
  rw [List.length_take, hlen, Nat.min_eq_left (Nat.sub_le _ _)]
  linarith only [hreal]

private theorem terminalDepthShift_event_ne_top {Ω : Type*} (p : PMF Ω) (E : Set Ω) :
    p.toOuterMeasure E ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (by
    calc
      _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
      _ = 1 := (p.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _))

theorem terminalDepthShift_prefix_absTailMass_le
    {b t : ℕ} (hb : 0 < b) (ht : 0 < t)
    (htH : t ≤ ndGeom2ShiftedWideSymmetricHorizon b) :
    ((Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
      {full | (b : ℝ) / 16 < |Tao.taoGeom2CenteredListWeight (full.take t)|}).toReal ≤
      2 * Real.exp (-(b : ℝ) / 16384) := by
  change ((Tao.geom2PNatListPMF (ndGeom2ShiftedWideSymmetricHorizon b)).toOuterMeasure
    ((fun full => full.take t) ⁻¹' {w | (b : ℝ) / 16 < |Tao.taoGeom2CenteredListWeight w|})).toReal ≤ _
  rw [geom2PNatListPMF_take_event_outerMeasure_toReal htH]
  have htail := Tao.geom2PNatListPMF_centeredWeight_absTail_le_min ht
    (by positivity : (0 : ℝ) < (b : ℝ) / 16)
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have ht2 : (t : ℝ) ≤ 2 * b := by
    have hh := ndGeom2ShiftedWideSymmetricWidth_le_base b
    unfold ndGeom2ShiftedWideSymmetricHorizon at htH
    exact_mod_cast (show t ≤ 2 * b by omega)
  have hexp : (b : ℝ) / 16384 ≤
      min (((b : ℝ) / 16) ^ 2 / (32 * (t : ℝ))) (((b : ℝ) / 16) / 8) := by
    apply le_min
    · apply (le_div_iff₀ (by positivity : 0 < 32 * (t : ℝ))).2
      have hm := mul_le_mul_of_nonneg_left ht2 hbR.le
      nlinarith only [hm]
    · linarith only [hbR]
  exact htail.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hexp])) (by norm_num))

def ndTerminalDepthShiftRejectedWords (b a K : ℕ) : Finset (List ℕ+) := by
  classical
  exact (ndShiftedReferenceSelectedWords b a K).filter
    fun w => ¬ndTerminalDepthShiftGood b a w.length

theorem terminalDepthShift_rejected_word_mass_le
    {b : ℕ} (hb : 200 ≤ b) (a K : ℕ) :
    (∑ w : ndTerminalDepthShiftRejectedWords b a K,
      (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) ≤
      (4 * (b : ℝ) + 4) * Real.exp (-(b : ℝ) / 16384) := by
  classical
  let I := ndTerminalDepthShiftRejectedWords b a K
  let H := ndGeom2ShiftedWideSymmetricHorizon b
  let p := Tao.geom2PNatListPMF H
  let F := fun w : I => {full : List ℕ+ | full.take w.val.length = w.val}
  let T := Finset.Icc 1 H
  let E := fun t => {full : List ℕ+ | (b : ℝ) / 16 <
    |Tao.taoGeom2CenteredListWeight (full.take t)|}
  have hword (w : I) : w.val ∈ ndShiftedReferenceSelectedWords b a K :=
    (Finset.mem_filter.mp w.property).1
  have hlen (w : I) : w.val.length ≤ H :=
    shiftedReferenceSelectedWords_length_le_horizon b a K ⟨w.val, hword w⟩
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset I)) F := by
    intro w _ v _ hne
    change Disjoint (F w) (F v)
    rw [Set.disjoint_left]
    intro full hw hv
    exact shiftedReferenceSelectedWords_prefix_disjoint b a K
      ⟨w.val, hword w⟩ ⟨v.val, hword v⟩
      (by intro heq; exact hne (Subtype.ext (congrArg (fun z => z.val) heq))) full hw hv
  have hmass (w : I) : (p.toOuterMeasure (F w)).toReal =
      (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ)) := by
    change ((Tao.geom2PNatListPMF H).toOuterMeasure
      ((fun full => full.take w.val.length) ⁻¹' {w.val})).toReal = _
    rw [geom2PNatListPMF_take_event_outerMeasure_toReal (hlen w),
      PMF.toOuterMeasure_apply_singleton, referencePrefix_atom_eq]
  have hsum : (∑ w : I, (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) =
      (p.toOuterMeasure (⋃ w ∈ (Finset.univ : Finset I), F w)).toReal := by
    rw [Tao.taoPMFToOuterMeasure_biUnion_finset_eq_sum p _ _ hdis,
      ENNReal.toReal_sum (fun w _ => terminalDepthShift_event_ne_top p (F w))]
    exact Finset.sum_congr rfl (fun w _ => (hmass w).symm)
  have hsub : (⋃ w ∈ (Finset.univ : Finset I), F w) ⊆ ⋃ t ∈ T, E t := by
    intro full hf
    obtain ⟨w, hf⟩ := Set.mem_iUnion.mp hf
    obtain ⟨_, hw⟩ := Set.mem_iUnion.mp hf
    have he := (mem_shiftedReferenceSelectedWords_iff b a K w.val).mp (hword w)
    have hd := terminalDepthShift_bad_firstCrossing_abs_tail hb rfl he.1
      (Finset.mem_filter.mp w.property).2
    have hs := Finset.mem_Icc.mp he.1.1
    have ht : w.val.length - 1 ∈ T := by
      apply Finset.mem_Icc.mpr
      dsimp [H]
      unfold ndGeom2ShiftedWideSymmetricLower ndGeom2ShiftedWideSymmetricWidth at hs
      constructor <;> omega
    have htake : w.val.take (w.val.length - 1) = full.take (w.val.length - 1) := by
      have h := congrArg (List.take (w.val.length - 1)) hw
      simpa only [List.take_take, Nat.min_eq_left (Nat.sub_le _ _)] using h.symm
    rw [htake] at hd
    exact Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨ht, hd⟩⟩
  rw [hsum]
  have hu := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr fun t _ => terminalDepthShift_event_ne_top p (E t))
    (MeasureTheory.measure_biUnion_finset_le (μ := p.toOuterMeasure) T E)
  rw [ENNReal.toReal_sum (fun t _ => terminalDepthShift_event_ne_top p (E t))] at hu
  calc
    _ ≤ (p.toOuterMeasure (⋃ t ∈ T, E t)).toReal :=
      ENNReal.toReal_mono (terminalDepthShift_event_ne_top p _) (p.toOuterMeasure.mono hsub)
    _ ≤ ∑ t ∈ T, (p.toOuterMeasure (E t)).toReal := hu
    _ ≤ ∑ _t ∈ T, 2 * Real.exp (-(b : ℝ) / 16384) := by
      apply Finset.sum_le_sum
      intro t ht
      exact terminalDepthShift_prefix_absTailMass_le (by omega)
        (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      have hc : (T.card : ℝ) ≤ 2 * (b : ℝ) + 2 := by
        have hwide := ndGeom2ShiftedWideSymmetricWidth_le_base b
        dsimp [T, H]
        rw [Nat.card_Icc]
        exact_mod_cast (show ndGeom2ShiftedWideSymmetricHorizon b + 1 - 1 ≤ 2 * b + 2 by
          unfold ndGeom2ShiftedWideSymmetricHorizon; omega)
      have hm := mul_le_mul_of_nonneg_right hc
        (by positivity : 0 ≤ 2 * Real.exp (-(b : ℝ) / 16384))
      nlinarith only [hm]

def ndTerminalDepthShiftBadFilter (b a : ℕ) (w : List ℕ+) : ℝ := by
  classical
  exact if ndTerminalDepthShiftGood b a w.length then 0 else 1

theorem terminalDepthShiftBadFilter_nonneg (b a : ℕ) (w : List ℕ+) :
    0 ≤ ndTerminalDepthShiftBadFilter b a w := by
  classical
  unfold ndTerminalDepthShiftBadFilter
  split_ifs <;> norm_num

theorem terminalDepthShiftBadFilter_atom_sum_le
    {b : ℕ} (hb : 200 ≤ b) (a K : ℕ) :
    (∑ w : ndShiftedReferenceSelectedWords b a K,
      ndTerminalDepthShiftBadFilter b a w.val *
        (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) ≤
      (4 * (b : ℝ) + 4) * Real.exp (-(b : ℝ) / 16384) := by
  classical
  have heq : (∑ w : ndShiftedReferenceSelectedWords b a K,
      ndTerminalDepthShiftBadFilter b a w.val * (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ))) =
      ∑ w : ndTerminalDepthShiftRejectedWords b a K,
        (2 : ℝ) ^ (-(Tao.taoTupleWeight w.val : ℤ)) := by
    rw [← Finset.sum_subtype (ndShiftedReferenceSelectedWords b a K) (fun _ => Iff.rfl)
      (fun w => ndTerminalDepthShiftBadFilter b a w * (2 : ℝ) ^ (-(Tao.taoTupleWeight w : ℤ))),
      ← Finset.sum_subtype (ndTerminalDepthShiftRejectedWords b a K) (fun _ => Iff.rfl)
        (fun w => (2 : ℝ) ^ (-(Tao.taoTupleWeight w : ℤ)))]
    simp only [ndTerminalDepthShiftRejectedWords, Finset.sum_filter,
      ndTerminalDepthShiftBadFilter, ite_mul, one_mul, zero_mul, ite_not]
  rw [heq]
  exact terminalDepthShift_rejected_word_mass_le hb a K

theorem terminalDepthShift_badKernel_fullMean_le
    {b : ℕ} (hb : 200 ≤ b) (a K k : ℕ) :
    ndTernaryUniformMean (ndGeom2ShiftedWideSymmetricHorizon b + k)
      (ndRootCoreFilteredKernel b a K k (ndTerminalDepthShiftBadFilter b a)
        (ndSyracuseUnitReferenceDensity k)) ≤
      (2 / 3 : ℝ) * ((4 * (b : ℝ) + 4) * Real.exp (-(b : ℝ) / 16384)) := by
  rw [rootCoreFilteredKernel_fullMean_eq b a K k _ _ (ndSyracuseUnitReferenceDensity_nonneg k),
    unitReferenceDensity_fullMean_eq]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_right
    (terminalDepthShiftBadFilter_atom_sum_le hb a K) (by norm_num : (0 : ℝ) ≤ 2 / 3)

theorem terminalDepthShift_loss_le_inverse_sixth
    {b : ℕ} (hb : 1 ≤ b) :
    (4 * (b : ℝ) + 4) * Real.exp (-(b : ℝ) / 16384) ≤
      (8 * (Nat.factorial 7 : ℝ) * 16384 ^ 7) / (b : ℝ) ^ 6 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  let x := (b : ℝ) / 16384
  have hx : 0 < x := by dsimp [x]; positivity
  have ht := Real.pow_div_factorial_le_exp x hx.le 7
  have he : Real.exp (-x) ≤ (Nat.factorial 7 : ℝ) / x ^ 7 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx _)).mpr
    rw [one_mul, mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < Nat.factorial 7)).mp ht
  calc
    _ ≤ (8 * (b : ℝ)) * ((Nat.factorial 7 : ℝ) / x ^ 7) := by
      exact mul_le_mul (by linarith) (by simpa only [x, neg_div] using he)
        (Real.exp_pos _).le (by positivity)
    _ = _ := by dsimp [x]; field_simp

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricCoreVariation
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def forwardLastIncidenceEquiv (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) :
    (U.forwardIterate cap (n + 1)).state.Label ≃ ((U.forwardIterate cap n).next (cap n)).state.Label :=
  Equiv.cast (congrArg (fun V => V.state.Label) (U.forwardIterate_succ_eq_next cap n))

def forwardLastParent (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap (n + 1)).state.Label) :
    (U.forwardIterate cap n).state.Label :=
  ndGeom2PredictableRootSideUnitChildIncidenceLabel (U.forwardLastIncidenceEquiv cap n z)

theorem forwardFirstIncidence_lastParent_eq
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap (n + 2)).state.Label) :
    U.forwardFirstIncidence cap n (U.forwardLastParent cap (n + 1) z) =
      U.forwardFirstIncidence cap (n + 1) z := by
  induction n generalizing U cap with
  | zero => rfl
  | succ n ih =>
      change ndGeom2PredictableRootSideUnitChildIncidenceLabel
        ((U.next (cap 0)).forwardFirstIncidence (ndGeom2RootSideCapTail cap) n
          ((U.next (cap 0)).forwardLastParent (ndGeom2RootSideCapTail cap) (n + 1) z)) =
        ndGeom2PredictableRootSideUnitChildIncidenceLabel
          ((U.next (cap 0)).forwardFirstIncidence (ndGeom2RootSideCapTail cap) (n + 1) z)
      exact congrArg ndGeom2PredictableRootSideUnitChildIncidenceLabel
        (ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap) z)

theorem forwardCore_iff_last_parent_and_strip
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap (n + 1)).state.Label) :
    U.forwardCore cap width (n + 1) z ↔
      U.forwardCore cap width n (U.forwardLastParent cap n z) ∧
        let b := (U.forwardIterate cap n).floor;
        let d := ndGeom2PredictableRootSideUnitChildIncidenceDepth (U.forwardLastIncidenceEquiv cap n z);
        b ≤ d + width b ∧ d ≤ b + width b := by
  induction n generalizing U cap with
  | zero =>
      change (_ ∧ _ ∧ True) ↔ True ∧ (_ ∧ _)
      simp only [and_true, true_and]
      rfl
  | succ n ih =>
      have ht := ih (U.next (cap 0)) (ndGeom2RootSideCapTail cap) z
      have hf := U.forwardFirstIncidence_lastParent_eq cap n z
      simp only [forwardCore]
      rw [hf]
      change (_ ∧ _ ∧ (U.next (cap 0)).forwardCore (ndGeom2RootSideCapTail cap) width (n + 1) z) ↔
        (_ ∧ _ ∧ (U.next (cap 0)).forwardCore (ndGeom2RootSideCapTail cap) width n
          ((U.next (cap 0)).forwardLastParent (ndGeom2RootSideCapTail cap) n z)) ∧ _
      rw [ht]
      tauto

private theorem core_state_cast_weight
    {V W : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState} (h : V = W) (z : V.state.Label) :
    W.state.outerWeight (Equiv.cast (congrArg (fun T => T.state.Label) h) z) = V.state.outerWeight z := by
  cases h
  rfl

private theorem core_state_cast_root
    {V W : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState} (h : V = W) (z : V.state.Label) :
    W.state.root (Equiv.cast (congrArg (fun T => T.state.Label) h) z) = V.state.root z := by
  cases h
  rfl

theorem forwardLastIncidence_weight_eq
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap (n + 1)).state.Label) :
    ndGeom2PredictableRootSideUnitChildIncidenceWeight (U.forwardIterate cap n).state.outerWeight
      (U.forwardLastIncidenceEquiv cap n z) = (U.forwardIterate cap (n + 1)).state.outerWeight z :=
  core_state_cast_weight (U.forwardIterate_succ_eq_next cap n) z

theorem forwardLastIncidence_source_eq
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ) (z : (U.forwardIterate cap (n + 1)).state.Label) :
    ndGeom2PredictableRootSideUnitChildIncidenceSource (U.forwardLastIncidenceEquiv cap n z) =
      (U.forwardIterate cap (n + 1)).state.root z :=
  core_state_cast_root (U.forwardIterate_succ_eq_next cap n) z

def forwardCoreOuterWeight (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) (i : (U.forwardIterate cap n).state.Label) : ℝ := by
  classical
  exact if U.forwardCore cap width n i then (U.forwardIterate cap n).state.outerWeight i else 0

theorem forwardCoreMarkedMass_succ_eq_kernel
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n k : ℕ) (hk : 1 ≤ k) :
    U.forwardCoreMarkedMass cap width (n + 1) k (fun _ => 1) =
      let V := U.forwardIterate cap n;
      letI := V.state.labelFintype;
      ∑ i, U.forwardCoreOuterWeight cap width n i *
        ndRootCoreFilteredKernel V.floor (ndGeom2ShiftedWideSymmetricShiftRadius V.floor) (cap n) k
          (ndRootCoreWordFilter V.floor (width V.floor)) (ndSyracuseUnitReferenceDensity k)
          (V.state.root i : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon V.floor + k))) := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  let := (V.next (cap n)).state.labelFintype
  let := (U.forwardIterate cap (n + 1)).state.labelFintype
  let f (z : (V.next (cap n)).state.Label) :=
    ndGeom2PredictableRootSideUnitChildIncidenceWeight (U.forwardCoreOuterWeight cap width n) z *
      ndRootCoreWordFilter V.floor (width V.floor)
        (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) *
      ndSyracuseUnitReferenceDensity k
        (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))
  have hs : U.forwardCoreMarkedMass cap width (n + 1) k (fun _ => 1) =
      ∑ z : (V.next (cap n)).state.Label, f z := by
    unfold forwardCoreMarkedMass
    apply Fintype.sum_equiv (U.forwardLastIncidenceEquiv cap n)
    intro z
    rw [U.forwardCore_iff_last_parent_and_strip cap width n z,
      ← U.forwardLastIncidence_weight_eq cap n z, ← U.forwardLastIncidence_source_eq cap n z]
    simp only [f, forwardCoreOuterWeight, ndGeom2PredictableRootSideUnitChildIncidenceWeight,
      ndRootCoreWordFilter,
      forwardLastParent, V, mul_one]
    erw [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length]
    split_ifs <;> simp_all
  have hf := sum_unitIncidence_word_mark_eq_filteredKernel
    V.state.rootSideUniformFloorAllLabels V.state.root (U.forwardCoreOuterWeight cap width n)
    V.floor (ndGeom2ShiftedWideSymmetricShiftRadius V.floor) (cap n) k V.state.root_odd
    (by have h := V.floor_twoHundred; omega)
    (fun i => (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base i)).trans (V.state.rootLower i))
    (ndRootCoreWordFilter V.floor (width V.floor)) (ndSyracuseUnitReferenceDensity k)
    (unitReferenceDensity_natCast_eq_zero_of_not_unit hk)
  rw [hs]
  change (∑ z : (V.next (cap n)).state.Label, f z) = _ at hf
  rw [hf]
  change (∑ i : {i : V.state.Label // i ∈ (Finset.univ : Finset V.state.Label)}, _) = _
  exact (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) (fun i =>
    U.forwardCoreOuterWeight cap width n i * ndRootCoreFilteredKernel V.floor
      (ndGeom2ShiftedWideSymmetricShiftRadius V.floor) (cap n) k
      (ndRootCoreWordFilter V.floor (width V.floor)) (ndSyracuseUnitReferenceDensity k)
      (V.state.root i : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon V.floor + k))))).symm

theorem forwardCoreHistogram_pairing
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (g : ZMod (3 ^ q) → ℝ) :
    (∑ y, U.forwardCoreHistogram cap width n q y * g y) =
      letI := (U.forwardIterate cap n).state.labelFintype;
      ∑ i, U.forwardCoreOuterWeight cap width n i *
        g ((U.forwardIterate cap n).state.root i : ZMod (3 ^ q)) := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  unfold forwardCoreHistogram
  simp_rw [Finset.sum_filter, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : U.forwardCore cap width n i
  · simp [hi, forwardCoreOuterWeight]
  · simp [hi, forwardCoreOuterWeight]

theorem forwardCoreHistogram_referenceMark_pairing
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n k q : ℕ) (hkq : k ≤ q) :
    (∑ y, U.forwardCoreHistogram cap width n q y * ndSyracuseUnitReferenceDensity k
      (Tao.taoZModThreeProjection hkq y)) = U.forwardCoreMarkedMass cap width n k (fun _ => 1) := by
  classical
  rw [U.forwardCoreHistogram_pairing]
  simp only [Tao.taoZModThreeProjection_natCast]
  unfold forwardCoreMarkedMass forwardCoreOuterWeight
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> ring

theorem forwardCoreMarkedMass_increment_eq_histogram
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n k ell : ℕ) (hk : 1 ≤ k)
    (hell : ell ≤ ndGeom2ShiftedWideSymmetricHorizon (U.forwardIterate cap n).floor + k) :
    U.forwardCoreMarkedMass cap width (n + 1) k (fun _ => 1) -
      U.forwardCoreMarkedMass cap width n ell (fun _ => 1) =
      let b := (U.forwardIterate cap n).floor;
      ∑ y, U.forwardCoreHistogram cap width n (ndGeom2ShiftedWideSymmetricHorizon b + k) y *
        (ndRootCoreFilteredKernel b (ndGeom2ShiftedWideSymmetricShiftRadius b) (cap n) k
          (ndRootCoreWordFilter b (width b)) (ndSyracuseUnitReferenceDensity k) y -
          ndSyracuseUnitReferenceDensity ell (Tao.taoZModThreeProjection hell y)) := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, U.forwardCoreHistogram_referenceMark_pairing cap width n ell _ hell,
    U.forwardCoreMarkedMass_succ_eq_kernel cap width n k hk, U.forwardCoreHistogram_pairing]

theorem forwardCoreHistogram_nonneg
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (y : ZMod (3 ^ q)) :
    0 ≤ U.forwardCoreHistogram cap width n q y :=
  Finset.sum_nonneg fun i _ => (U.forwardIterate cap n).state.weight_nonneg i

def coreCapacityBudget (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) : ℝ :=
  U.denominator * (((2 * U.coreWidthSum cap width n + 1) *
    (ndRootCoreCapSum cap n + 4 * n + 1) : ℕ) : ℝ) *
      ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor *
        (9 / 16 : ℝ) ^ (U.forwardIterate cap n).floor)

theorem coreCapacityBudget_nonneg (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) : 0 ≤ U.coreCapacityBudget cap width n := by
  let := U.state.labelFintype
  have hD : 0 ≤ U.denominator := Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  unfold coreCapacityBudget
  positivity

theorem abs_coreHistogram_pairing_le_capacity_fullL1
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (hq : q ≤ 2 * (U.forwardIterate cap n).floor)
    (g : ZMod (3 ^ q) → ℝ) :
    |∑ y, U.forwardCoreHistogram cap width n q y * g y| ≤
      U.coreCapacityBudget cap width n * ndTernaryUniformMean q (fun y => |g y|) := by
  have hqpos : (0 : ℝ) < 3 ^ q := by positivity
  have hcap (y : ZMod (3 ^ q)) : U.forwardCoreHistogram cap width n q y ≤
      U.coreCapacityBudget cap width n / (3 : ℝ) ^ q := by
    apply (le_div_iff₀ hqpos).mpr
    simpa only [coreCapacityBudget, mul_comm] using
      U.threePow_mul_forwardCoreHistogram_le_rootUniform cap width n q hq y
  calc
    _ ≤ ∑ y, |U.forwardCoreHistogram cap width n q y * g y| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, U.forwardCoreHistogram cap width n q y * |g y| := by
      simp only [abs_mul, abs_of_nonneg (U.forwardCoreHistogram_nonneg cap width n q _)]
    _ ≤ ∑ y, U.coreCapacityBudget cap width n / (3 : ℝ) ^ q * |g y| :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcap y) (abs_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold ndTernaryUniformMean ndTernaryUniformScale
      push_cast
      ring

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def coreMarkedSequence (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) : ℝ :=
  U.forwardCoreMarkedMass cap width n ((U.forwardIterate cap n).floor / 4) (fun _ => 1)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricCoreSummedVariation
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators Topology

open Filter

noncomputable section

def ndRootCoreWidth (b : ℕ) : ℕ := ⌈(b : ℝ) ^ (3 / 5 : ℝ)⌉₊

theorem rootCoreWidth_lower (b : ℕ) :
    (b : ℝ) ^ (3 / 5 : ℝ) ≤ (ndRootCoreWidth b : ℝ) := Nat.le_ceil _

theorem rootCoreWidth_upper {b : ℕ} (hb : 1 ≤ b) :
    (ndRootCoreWidth b : ℝ) ≤ 2 * (b : ℝ) ^ (3 / 5 : ℝ) := by
  have h := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg b) (3 / 5 : ℝ))
  have hp : 1 ≤ (b : ℝ) ^ (3 / 5 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hb) (by norm_num)
  change (ndRootCoreWidth b : ℝ) < _ at h
  linarith

theorem rootCoreWidth_guard {b : ℕ} (hb : 32 ^ 5 ≤ b) :
    16 ≤ ndRootCoreWidth b ∧ ndRootCoreWidth b ≤ ndGeom2ShiftedWideSymmetricWidth b := by
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hb32 : (32 : ℝ) ^ 5 ≤ b := by exact_mod_cast hb
  have h3 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 32 ^ 5) hb32 (by norm_num : (0 : ℝ) ≤ 3 / 5)
  have h2 := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 32 ^ 5) hb32 (by norm_num : (0 : ℝ) ≤ 2 / 5)
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 32)] at h3 h2
  norm_num at h3 h2
  have hprod : (b : ℝ) ^ (3 / 5 : ℝ) * (b : ℝ) ^ (2 / 5 : ℝ) = b := by
    rw [← Real.rpow_add (by exact_mod_cast (by omega : 0 < b))]
    norm_num
  have hp := Real.rpow_nonneg hb0 (3 / 5 : ℝ)
  have hhalf : 2 * (b : ℝ) ^ (3 / 5 : ℝ) ≤ b := by nlinarith
  have hceil := Nat.ceil_lt_add_one hp
  have hlo := rootCoreWidth_lower b
  change (ndRootCoreWidth b : ℝ) < _ at hceil
  have hnat : 2 * ndRootCoreWidth b < b + 2 := by
    exact_mod_cast (show 2 * (ndRootCoreWidth b : ℝ) < (b : ℝ) + 2 by linarith)
  constructor
  · exact_mod_cast (show (16 : ℝ) ≤ ndRootCoreWidth b by linarith)
  · unfold ndGeom2ShiftedWideSymmetricWidth
    omega

def ndRootCoreGrowth : ℝ := 2013 / 2000

theorem rootCoreGrowth_ge_one : 1 ≤ ndRootCoreGrowth := by norm_num [ndRootCoreGrowth]

theorem rootCore_fractional_growth_le :
    (101 / 100 : ℝ) ^ (3 / 5 : ℝ) ≤ ndRootCoreGrowth := by
  have hp : ((101 / 100 : ℝ) ^ (3 / 5 : ℝ)) ^ 5 = (101 / 100 : ℝ) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  by_contra hn
  have hh := pow_lt_pow_left₀ (lt_of_not_ge hn) (by norm_num [ndRootCoreGrowth]) (by decide : 5 ≠ 0)
  rw [hp] at hh
  norm_num [ndRootCoreGrowth] at hh

theorem rootCore_mixing_ratio_lt_one :
    ndRootCoreGrowth * (200 / 201 : ℝ) ^ 6 < 1 := by norm_num [ndRootCoreGrowth]

set_option maxRecDepth 4096 in
theorem rootCore_cap_ratio_lt_one :
    ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ) < 1 := by
  have he : ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ 100 = (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have hp : (ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ 100 < 1 := by
    rw [mul_pow, he]
    norm_num [ndRootCoreGrowth]
  by_contra hn
  have hh : 1 ≤ (ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ 100 :=
    one_le_pow₀ (le_of_not_gt hn)
  linarith

theorem rootCore_strip_failure_le_inverse_sixth {b : ℕ} (hb : 1 ≤ b) :
    (4 * (b : ℝ) + 4) * Real.exp (-((ndRootCoreWidth b : ℝ) ^ 2 / (576 * (b : ℝ)))) ≤
      (8 * (Nat.factorial 35 : ℝ) * 576 ^ 35) / (b : ℝ) ^ 6 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  let x : ℝ := (b : ℝ) ^ (1 / 5 : ℝ) / 576
  have hx : 0 < x := by dsimp [x]; positivity
  have hsquare : ((b : ℝ) ^ (3 / 5 : ℝ)) ^ 2 = (b : ℝ) ^ (1 / 5 : ℝ) * b := by
    rw [← Real.rpow_mul_natCast hb0.le]
    have he := Real.rpow_add hb0 (1 / 5 : ℝ) 1
    norm_num at he ⊢
    exact he
  have hlo := rootCoreWidth_lower b
  have hq : x ≤ (ndRootCoreWidth b : ℝ) ^ 2 / (576 * (b : ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hb0.le _) hlo 2
    rw [hsquare] at hh
    dsimp [x]
    nlinarith
  have ht := Real.pow_div_factorial_le_exp x hx.le 35
  have hfac : (0 : ℝ) < Nat.factorial 35 := by positivity
  have hexp : Real.exp (-x) ≤ (Nat.factorial 35 : ℝ) / x ^ 35 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply (div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx _)).mpr
    rw [one_mul]
    rw [mul_comm]
    exact (div_le_iff₀ hfac).mp ht
  have hp : x ^ 35 = (b : ℝ) ^ 7 / 576 ^ 35 := by
    dsimp [x]
    rw [div_pow, ← Real.rpow_mul_natCast hb0.le]
    norm_num
  calc
    _ ≤ (4 * (b : ℝ) + 4) * Real.exp (-x) := by gcongr
    _ ≤ (8 * (b : ℝ)) * ((Nat.factorial 35 : ℝ) / x ^ 35) := by gcongr; linarith
    _ = _ := by rw [hp]; field_simp

theorem rootCoreCapSum_eq_sum (cap : ℕ → ℕ) (n : ℕ) :
    ndRootCoreCapSum cap n = ∑ j ∈ Finset.range n, cap j := by
  induction n generalizing cap with
  | zero => simp [ndRootCoreCapSum]
  | succ n ih =>
      rw [ndRootCoreCapSum, ih, Finset.sum_range_succ']
      exact add_comm _ _

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem core_forward_floor_geometric_lower
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ) :
    (U.floor : ℝ) * (201 / 200 : ℝ) ^ n ≤ ((U.forwardIterate cap n).floor : ℝ) := by
  have h := U.geometricIntervalStoppedIterate_real_floor_lower cap 0 n
  rw [U.geometricIntervalStoppedIterate_floor_eq_iterate] at h
  simpa only [U.forwardIterate_eq_iterate] using h

theorem core_forward_floor_geometric_upper
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ) :
    ((U.forwardIterate cap n).floor : ℝ) ≤ (U.floor : ℝ) * (101 / 100 : ℝ) ^ n := by
  induction n with
  | zero => simp [forwardIterate]
  | succ n ih =>
      rw [U.forwardIterate_succ_eq_next cap n]
      change (((U.forwardIterate cap n).floor + (U.forwardIterate cap n).floor / 100 : ℕ) : ℝ) ≤ _
      have hd : (((U.forwardIterate cap n).floor / 100 : ℕ) : ℝ) * 100 ≤
          (U.forwardIterate cap n).floor := by
        exact_mod_cast Nat.div_mul_le_self (U.forwardIterate cap n).floor 100
      push_cast
      rw [pow_succ]
      nlinarith

theorem coreWidthSum_eq_sum
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap width : ℕ → ℕ) (n : ℕ) :
    U.coreWidthSum cap width n = ∑ j ∈ Finset.range n, width (U.forwardIterate cap j).floor := by
  induction n generalizing U cap with
  | zero => simp [coreWidthSum]
  | succ n ih =>
      rw [coreWidthSum, ih, Finset.sum_range_succ']
      exact add_comm _ _

theorem coreWidth_at_forward_le
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ) :
    (ndRootCoreWidth (U.forwardIterate cap n).floor : ℝ) ≤
      2 * (U.floor : ℝ) ^ (3 / 5 : ℝ) * ndRootCoreGrowth ^ n := by
  have h := rootCoreWidth_upper (b := (U.forwardIterate cap n).floor)
    (by have hh := (U.forwardIterate cap n).floor_twoHundred; omega)
  have hg := Real.rpow_le_rpow (Nat.cast_nonneg _) (U.core_forward_floor_geometric_upper cap n)
    (by norm_num : (0 : ℝ) ≤ 3 / 5)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
    ← Real.rpow_natCast_mul (by norm_num), mul_comm (n : ℝ),
    Real.rpow_mul_natCast (by norm_num)] at hg
  have hp := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 100) _)
    rootCore_fractional_growth_le n
  calc
    _ ≤ 2 * (U.floor : ℝ) ^ (3 / 5 : ℝ) * ((101 / 100 : ℝ) ^ (3 / 5 : ℝ)) ^ n := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem coreWidthSum_le_geometric
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ) :
    (U.coreWidthSum cap ndRootCoreWidth n : ℝ) ≤
      2 * (U.floor : ℝ) ^ (3 / 5 : ℝ) * (n : ℝ) * ndRootCoreGrowth ^ n := by
  rw [U.coreWidthSum_eq_sum]
  push_cast
  calc
    _ ≤ ∑ _j ∈ Finset.range n, 2 * (U.floor : ℝ) ^ (3 / 5 : ℝ) * ndRootCoreGrowth ^ n := by
      apply Finset.sum_le_sum
      intro j hj
      exact (U.coreWidth_at_forward_le cap j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ rootCoreGrowth_ge_one
          (Finset.mem_range.mp hj).le) (by positivity))
    _ = _ := by simp; ring

theorem coreCapacityBudget_le_geometric
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (L : ℕ) (hc : ∀ n, cap n ≤ L * (n + 1)) (n : ℕ) :
    U.coreCapacityBudget cap ndRootCoreWidth n ≤
      U.denominator * ((4 * (U.floor : ℝ) ^ (3 / 5 : ℝ) + 1) * (L + 5) *
        ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor)) *
      ((n + 1 : ℕ) : ℝ) ^ 3 * ndRootCoreGrowth ^ n := by
  have hw := U.coreWidthSum_le_geometric cap n
  have hk : ndRootCoreCapSum cap n ≤ L * (n + 1) ^ 2 := by
    rw [rootCoreCapSum_eq_sum]
    calc
      _ ≤ ∑ _j ∈ Finset.range n, L * (n + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hc j).trans (Nat.mul_le_mul_left L (by have h := Finset.mem_range.mp hj; omega))
      _ ≤ _ := by simp; nlinarith
  have hkr : ((ndRootCoreCapSum cap n + 4 * n + 1 : ℕ) : ℝ) ≤
      (L + 5 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h : (ndRootCoreCapSum cap n : ℝ) ≤ (L : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hk
    push_cast at h ⊢
    nlinarith [sq_nonneg (n : ℝ), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hr : 1 ≤ ndRootCoreGrowth ^ n := one_le_pow₀ rootCoreGrowth_ge_one
  have hwr : ((2 * U.coreWidthSum cap ndRootCoreWidth n + 1 : ℕ) : ℝ) ≤
      (4 * (U.floor : ℝ) ^ (3 / 5 : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) * ndRootCoreGrowth ^ n := by
    have hp := Real.rpow_nonneg (Nat.cast_nonneg U.floor) (3 / 5 : ℝ)
    have hn := Nat.cast_nonneg (α := ℝ) n
    push_cast
    nlinarith
  have he : (9 / 16 : ℝ) ^ (U.forwardIterate cap n).floor ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hD : 0 ≤ U.denominator := by
    let := U.state.labelFintype
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  unfold coreCapacityBudget
  push_cast
  calc
    _ ≤ U.denominator *
        (((4 * (U.floor : ℝ) ^ (3 / 5 : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) * ndRootCoreGrowth ^ n) *
        ((L + 5 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2)) *
        ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hD
        exact mul_le_mul (by simpa using hwr) (by simpa using hkr)
          (by positivity) (by positivity)
      · exact add_le_add_right (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ 16 ^ U.floor)) _
      · positivity
      · positivity
    _ = _ := by push_cast; ring

theorem core_inverse_floor_le_geometric
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ) :
    1 / ((U.forwardIterate cap n).floor : ℝ) ≤
      (1 / (U.floor : ℝ)) * (200 / 201 : ℝ) ^ n := by
  have hseed : (0 : ℝ) < U.floor := by exact_mod_cast (by have h := U.floor_twoHundred; omega : 0 < U.floor)
  calc
    _ ≤ 1 / ((U.floor : ℝ) * (201 / 200 : ℝ) ^ n) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (U.core_forward_floor_geometric_lower cap n)
    _ = _ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv _ ((201 / 200 : ℝ) ^ n), ← inv_pow]
      norm_num

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem rootCore_cap_failure_le_geometric
    (cap : ℕ → ℕ) (K0 : ℕ) (hc : ∀ n, K0 + n / 100 ≤ cap n) (n : ℕ) :
    (1 / 2 : ℝ) ^ (cap n + 1) ≤
      (1 / 2 : ℝ) ^ K0 * ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n := by
  have hn : 100 * K0 + n ≤ 100 * (cap n + 1) := by have h := hc n; omega
  have he : (K0 : ℝ) + (n : ℝ) / 100 ≤ ((cap n + 1 : ℕ) : ℝ) := by
    have hh : 100 * (K0 : ℝ) + (n : ℝ) ≤ 100 * ((cap n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  calc
    _ = (1 / 2 : ℝ) ^ (((cap n + 1 : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ ((K0 : ℝ) + (n : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
    _ = _ := by
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      rw [show (n : ℝ) / 100 = (1 / 100 : ℝ) * n by ring,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]

def ndRootCoreStripConstant : ℝ := 8 * (Nat.factorial 35 : ℝ) * 576 ^ 35

theorem rootCore_quarter_error_le {b : ℕ} (hb : 200 ≤ b) {C : ℝ} (hC : 0 ≤ C) :
    C / (((b + b / 100) / 4 : ℕ) : ℝ) ^ 6 + C / ((b / 4 : ℕ) : ℝ) ^ 6 +
      (4 * (b : ℝ) + 4) * Real.exp (-((ndRootCoreWidth b : ℝ) ^ 2 / (576 * (b : ℝ)))) ≤
      (2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6 := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hk0 : (0 : ℝ) < ((b / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b / 4)
  have hb8 : (b : ℝ) ≤ 8 * ((b / 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : b ≤ 8 * (b / 4))
  have hrec : 1 / ((b / 4 : ℕ) : ℝ) ≤ 8 / (b : ℝ) := by
    exact (div_le_div_iff₀ hk0 hb0).mpr (by simpa only [one_mul] using hb8)
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((b / 4 : ℕ) : ℝ)) hrec 6
  have hpow : C / ((b / 4 : ℕ) : ℝ) ^ 6 ≤ C * (8 / (b : ℝ)) ^ 6 := by
    simpa only [div_pow, one_pow, mul_one_div] using mul_le_mul_of_nonneg_left hp hC
  have hn : C / (((b + b / 100) / 4 : ℕ) : ℝ) ^ 6 ≤ C / ((b / 4 : ℕ) : ℝ) ^ 6 := by
    apply div_le_div_of_nonneg_left hC (pow_pos hk0 _)
    apply pow_le_pow_left₀ hk0.le
    exact_mod_cast (by omega : b / 4 ≤ (b + b / 100) / 4)
  have he := rootCore_strip_failure_le_inverse_sixth (b := b) (by omega)
  change _ ≤ ndRootCoreStripConstant / (b : ℝ) ^ 6 at he
  calc
    _ ≤ 2 * (C * (8 / (b : ℝ)) ^ 6) + ndRootCoreStripConstant / (b : ℝ) ^ 6 := by linarith
    _ = _ := by rw [div_pow]; ring

def ndRootCoreVariationMajorant (b L K0 : ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  ((4 * (b : ℝ) ^ (3 / 5 : ℝ) + 1) * (L + 5) *
    ((2 : ℝ) ^ (b + 1) + (16 : ℝ) ^ b)) * (2 / 3 : ℝ) *
    ((n + 1 : ℕ) : ℝ) ^ 3 *
    (((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6) *
      (ndRootCoreGrowth * (200 / 201 : ℝ) ^ 6) ^ n +
      (1 / 2 : ℝ) ^ K0 * (ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n)

theorem rootCoreVariationMajorant_nonneg (b L K0 n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ ndRootCoreVariationMajorant b L K0 C n := by
  unfold ndRootCoreVariationMajorant ndRootCoreStripConstant ndRootCoreGrowth
  positivity

private theorem summable_core_succ_cube_geometric {r : ℝ} (hr : |r| < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 * r ^ n) := by
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 (by simpa using hr : ‖r‖ < 1)
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 (by simpa using hr : ‖r‖ < 1)
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by simpa using hr : ‖r‖ < 1)
  have h0 := summable_geometric_of_norm_lt_one (by simpa using hr : ‖r‖ < 1)
  convert ((h3.add (h2.mul_left 3)).add (h1.mul_left 3)).add h0 using 1
  ext n
  push_cast
  ring

theorem summable_rootCoreVariationMajorant (b L K0 : ℕ) (C : ℝ) :
    Summable (ndRootCoreVariationMajorant b L K0 C) := by
  have hm := summable_core_succ_cube_geometric (r := ndRootCoreGrowth * (200 / 201 : ℝ) ^ 6)
    (by rw [abs_of_nonneg (by norm_num [ndRootCoreGrowth])]; exact rootCore_mixing_ratio_lt_one)
  have hc := summable_core_succ_cube_geometric (r := ndRootCoreGrowth * (1 / 2 : ℝ) ^ (1 / 100 : ℝ))
    (by rw [abs_of_nonneg (by unfold ndRootCoreGrowth; positivity)]; exact rootCore_cap_ratio_lt_one)
  convert ((hm.mul_left ((2 * C * 8 ^ 6 + ndRootCoreStripConstant) / (b : ℝ) ^ 6)).add
    (hc.mul_left ((1 / 2 : ℝ) ^ K0))).mul_left
    (((4 * (b : ℝ) ^ (3 / 5 : ℝ) + 1) * (L + 5) *
      ((2 : ℝ) ^ (b + 1) + (16 : ℝ) ^ b)) * (2 / 3 : ℝ)) using 1
  ext n
  unfold ndRootCoreVariationMajorant
  ring

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem forward_core_width_guard
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (hb : 32 ^ 5 ≤ U.floor)
    (cap : ℕ → ℕ) (n : ℕ) :
    16 ≤ ndRootCoreWidth (U.forwardIterate cap n).floor ∧
      ndRootCoreWidth (U.forwardIterate cap n).floor ≤ ndGeom2ShiftedWideSymmetricWidth (U.forwardIterate cap n).floor := by
  apply rootCoreWidth_guard
  have hg := U.core_forward_floor_geometric_lower cap n
  have hp : 1 ≤ (201 / 200 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hle : (U.floor : ℝ) ≤ (U.forwardIterate cap n).floor := by
    nlinarith [Nat.cast_nonneg (α := ℝ) U.floor]
  exact hb.trans (by exact_mod_cast hle)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def ndRootCoreVariationTail (b L K0 : ℕ) (C : ℝ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, ndRootCoreVariationMajorant b L K0 C (N + j)

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem rootCoreProbabilityProduct_eq_prod_forward
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap width : ℕ → ℕ) (n : ℕ) :
    ndRootCoreProbabilityProduct U.floor cap width n =
      ∏ j ∈ Finset.range n, ndRootCoreStripBoundedCrossingProbability
        (U.forwardIterate cap j).floor (width (U.forwardIterate cap j).floor) (cap j) := by
  induction n generalizing U cap with
  | zero => simp [ndRootCoreProbabilityProduct]
  | succ n ih =>
      change _ * ndRootCoreProbabilityProduct (U.next (cap 0)).floor _ width n = _
      rw [ih, Finset.prod_range_succ']
      exact mul_comm _ _

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalShiftImageRate
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators Topology

open Filter

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullTerminalShift_le_add_rootSpan
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e : ℕ} (he : U.rootSpan e) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i))
    (i j : U.state.Label) :
    U.fullTerminalShift X hX hi i ≤ U.fullTerminalShift X hX hi j + e := by
  let a := U.fullTerminalShift X hX hi
  have hspeci := U.fullTerminalShift_spec X hX hi i
  have hspecj := U.fullTerminalShift_spec X hX hi j
  by_contra hn
  have hgap : a j + e + 1 ≤ a i := by dsimp [a]; omega
  have hpow : 2 ^ (a j + e + 1) ≤ 2 ^ a i := Nat.pow_le_pow_right (by norm_num) hgap
  have hnum : 2 * (2 ^ a j * 4 ^ U.floor * U.state.root j) ≤
      2 ^ a i * 4 ^ U.floor * U.state.root i := by
    calc
      _ ≤ 2 * (2 ^ a j * 4 ^ U.floor * (2 ^ e * U.state.root i)) := by gcongr; exact he j i
      _ = 2 ^ (a j + e + 1) * 4 ^ U.floor * U.state.root i := by rw [pow_succ, pow_add]; ring
      _ ≤ _ := by gcongr
  have hscale : 2 * ndGeom2ShiftedWideSymmetricPhysicalLowerScale U.floor (a j) (U.state.root j) ≤
      ndGeom2ShiftedWideSymmetricPhysicalLowerScale U.floor (a i) (U.state.root i) := by
    unfold ndGeom2ShiftedWideSymmetricPhysicalLowerScale
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast hnum
  dsimp only [a] at hscale
  linarith [hspeci.2.2, hspecj.2.1]

def fullTerminalShiftImage
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i)) : Finset ℕ := by
  classical
  letI := U.state.labelFintype
  exact Finset.univ.image (U.fullTerminalShift X hX hi)

theorem fullTerminalShiftImage_card_le
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    {e : ℕ} (he : U.rootSpan e) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i)) :
    (U.fullTerminalShiftImage X hX hi).card ≤ e + 1 := by
  classical
  let := U.state.labelFintype
  let S := U.fullTerminalShiftImage X hX hi
  by_cases hs : S.Nonempty
  · have hmin := Finset.min'_mem S hs
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmin
    have hsub : S ⊆ Finset.Icc (S.min' hs) (S.min' hs + e) := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      apply Finset.mem_Icc.mpr
      refine ⟨Finset.min'_le _ _ ha, ?_⟩
      rw [← hj]
      exact U.fullTerminalShift_le_add_rootSpan he X hX hi i j
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · have hh : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change S.card ≤ _
    rw [hh]
    simp

theorem mem_fullTerminalShiftImage
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i))
    (i : U.state.Label) : U.fullTerminalShift X hX hi i ∈ U.fullTerminalShiftImage X hX hi := by
  classical
  let := U.state.labelFintype
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem fullTerminalShiftImage_subset_legal
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : U.state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin U.floor (U.state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax U.floor (U.state.root i)) :
    U.fullTerminalShiftImage X hX hi ⊆ ndGeom2ShiftedWideSymmetricShiftIndices U.floor := by
  classical
  let := U.state.labelFintype
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  exact (U.fullTerminalShift_spec X hX hi i).1

theorem abs_core_adaptive_pairing_le_image_capacity
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n q : ℕ) (hq : q ≤ 2 * (U.forwardIterate cap n).floor)
    (S : Finset ℕ) (sigma : (U.forwardIterate cap n).state.Label → ℕ)
    (hS : ∀ i, sigma i ∈ S) (F : ℕ → ZMod (3 ^ q) → ℝ)
    {u : ℝ} (_hu : 0 ≤ u) (hF : ∀ a ∈ S, ndTernaryUniformMean q (fun y => |F a y|) ≤ u) :
    letI := (U.forwardIterate cap n).state.labelFintype;
    |∑ i, U.forwardCoreOuterWeight cap width n i *
      F (sigma i) ((U.forwardIterate cap n).state.root i : ZMod (3 ^ q))| ≤
      (S.card : ℝ) * U.coreCapacityBudget cap width n * u := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  have hw (i) : 0 ≤ U.forwardCoreOuterWeight cap width n i := by
    unfold forwardCoreOuterWeight
    split_ifs
    · exact (U.forwardIterate cap n).state.weight_nonneg i
    · exact le_rfl
  calc
    _ ≤ ∑ i, U.forwardCoreOuterWeight cap width n i *
        |F (sigma i) ((U.forwardIterate cap n).state.root i : ZMod (3 ^ q))| := by
      simpa only [abs_mul, abs_of_nonneg (hw _)] using Finset.abs_sum_le_sum_abs
        (fun i => U.forwardCoreOuterWeight cap width n i * F (sigma i)
          ((U.forwardIterate cap n).state.root i : ZMod (3 ^ q))) Finset.univ
    _ ≤ ∑ i, U.forwardCoreOuterWeight cap width n i *
        ∑ a ∈ S, |F a ((U.forwardIterate cap n).state.root i : ZMod (3 ^ q))| := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw i)
      exact Finset.single_le_sum
        (f := fun a => |F a ((U.forwardIterate cap n).state.root i : ZMod (3 ^ q))|)
        (fun a _ => abs_nonneg _) (hS i)
    _ = ∑ a ∈ S, ∑ y, U.forwardCoreHistogram cap width n q y * |F a y| := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact (U.forwardCoreHistogram_pairing cap width n q (fun y => |F a y|)).symm
    _ ≤ ∑ _a ∈ S, U.coreCapacityBudget cap width n * u := by
      apply Finset.sum_le_sum
      intro a ha
      apply (le_abs_self _).trans
      apply (U.abs_coreHistogram_pairing_le_capacity_fullL1 cap width n q hq (fun y => |F a y|)).trans
      simpa only [abs_abs] using mul_le_mul_of_nonneg_left (hF a ha) (U.coreCapacityBudget_nonneg cap width n)
    _ = _ := by simp; ring

def forwardCoreTerminalUnitMass
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) : ℝ := by
  classical
  let V := U.forwardIterate cap n
  letI := V.state.labelFintype
  exact ∑ i : V.state.Label,
    ∑ z : NDGeom2PredictableRootSideUnitChildIncidence ({i} : Finset V.state.Label)
      V.state.root V.floor (V.fullTerminalShift X hX hi i) K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight (U.forwardCoreOuterWeight cap width n) z *
        ndSyracuseUnitReferenceDensity k (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))

theorem forwardCoreTerminalUnitMass_eq_native_kernel
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (hk : 1 ≤ k) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    U.forwardCoreTerminalUnitMass cap width n K k X hX hi =
      let V := U.forwardIterate cap n;
      letI := V.state.labelFintype;
      ∑ i, U.forwardCoreOuterWeight cap width n i *
        ndShiftedReferenceMarkedKernel V.floor (V.fullTerminalShift X hX hi i) K k
          (V.state.root i : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon V.floor + k))) := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  unfold forwardCoreTerminalUnitMass
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_unitIncidence_referenceMark_eq_original_parent_kernel ({i} : Finset V.state.Label)
    V.state.root (U.forwardCoreOuterWeight cap width n) V.floor (V.fullTerminalShift X hX hi i) K k
    V.state.root_odd (by have h := V.floor_twoHundred; omega)
    (fun j => (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base j)).trans (V.state.rootLower j)) hk]
  rw [← Finset.sum_subtype ({i} : Finset V.state.Label) (fun _ => Iff.rfl)
    (fun j => U.forwardCoreOuterWeight cap width n j *
      ndShiftedReferenceMarkedKernel V.floor (V.fullTerminalShift X hX hi i) K k
        (V.state.root j : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon V.floor + k))))]
  simp [V]

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

def ndRootTerminalVariationMajorant (b e L K0 : ℕ) (C : ℝ) (n : ℕ) : ℝ :=
  ((e + L + 4 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * ndRootCoreVariationMajorant b L K0 C n

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalDepthShiftMarkedLoss
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators Topology

open Filter

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

local instance (b a s : ℕ) : Decidable (ndTerminalDepthShiftGood b a s) :=
  Classical.propDecidable _

def forwardCoreTerminalBadDepthShiftUnitMass
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) : ℝ := by
  classical
  let V := U.forwardIterate cap n
  letI := V.state.labelFintype
  exact ∑ i : V.state.Label,
    ∑ z : NDGeom2PredictableRootSideUnitChildIncidence ({i} : Finset V.state.Label)
      V.state.root V.floor (V.fullTerminalShift X hX hi i) K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight (U.forwardCoreOuterWeight cap width n) z *
        ndTerminalDepthShiftBadFilter V.floor (V.fullTerminalShift X hX hi i)
          (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z) *
        ndSyracuseUnitReferenceDensity k
          (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k))

theorem forwardCoreTerminalBadDepthShiftUnitMass_eq_native_kernel
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (hk : 1 ≤ k) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    U.forwardCoreTerminalBadDepthShiftUnitMass cap width n K k X hX hi =
      let V := U.forwardIterate cap n;
      letI := V.state.labelFintype;
      ∑ i, U.forwardCoreOuterWeight cap width n i *
        ndRootCoreFilteredKernel V.floor (V.fullTerminalShift X hX hi i) K k
          (ndTerminalDepthShiftBadFilter V.floor (V.fullTerminalShift X hX hi i))
          (ndSyracuseUnitReferenceDensity k)
          (V.state.root i : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon V.floor + k))) := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  unfold forwardCoreTerminalBadDepthShiftUnitMass
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_unitIncidence_word_mark_eq_filteredKernel ({i} : Finset V.state.Label)
    V.state.root (U.forwardCoreOuterWeight cap width n) V.floor (V.fullTerminalShift X hX hi i) K k
    V.state.root_odd (by have h := V.floor_twoHundred; omega)
    (fun j => (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base j)).trans (V.state.rootLower j))
    (ndTerminalDepthShiftBadFilter V.floor (V.fullTerminalShift X hX hi i))
    (ndSyracuseUnitReferenceDensity k) (unitReferenceDensity_natCast_eq_zero_of_not_unit hk)]
  rw [← Finset.sum_subtype ({i} : Finset V.state.Label) (fun _ => Iff.rfl)
    (fun j => U.forwardCoreOuterWeight cap width n j *
      ndRootCoreFilteredKernel V.floor (V.fullTerminalShift X hX hi i) K k
        (ndTerminalDepthShiftBadFilter V.floor (V.fullTerminalShift X hX hi i))
        (ndSyracuseUnitReferenceDensity k)
        (V.state.root j : ZMod (3 ^ (ndGeom2ShiftedWideSymmetricHorizon V.floor + k))))]
  simp [V]

theorem forwardCoreTerminalBadDepthShiftUnitMass_le
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k e : ℕ)
    (he : (U.forwardIterate cap n).rootSpan e) (hk : 1 ≤ k)
    (hq : ndGeom2ShiftedWideSymmetricHorizon (U.forwardIterate cap n).floor + k ≤
      2 * (U.forwardIterate cap n).floor)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    U.forwardCoreTerminalBadDepthShiftUnitMass cap width n K k X hX hi ≤
      (e + 1 : ℝ) * U.coreCapacityBudget cap width n * ((2 / 3 : ℝ) *
        ((4 * ((U.forwardIterate cap n).floor : ℝ) + 4) *
          Real.exp (-((U.forwardIterate cap n).floor : ℝ) / 16384))) := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  let q := ndGeom2ShiftedWideSymmetricHorizon V.floor + k
  let S := V.fullTerminalShiftImage X hX hi
  let F (a : ℕ) := ndRootCoreFilteredKernel V.floor a K k
    (ndTerminalDepthShiftBadFilter V.floor a) (ndSyracuseUnitReferenceDensity k)
  let u := (2 / 3 : ℝ) * ((4 * (V.floor : ℝ) + 4) * Real.exp (-(V.floor : ℝ) / 16384))
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hF (a : ℕ) (_ha : a ∈ S) : ndTernaryUniformMean q (fun y => |F a y|) ≤ u := by
    have hn (y) : 0 ≤ F a y := rootCoreFilteredKernel_nonneg V.floor a K k _
      (terminalDepthShiftBadFilter_nonneg _ _) _ (ndSyracuseUnitReferenceDensity_nonneg _) y
    simp_rw [abs_of_nonneg (hn _)]
    exact terminalDepthShift_badKernel_fullMean_le V.floor_twoHundred a K k
  have h := U.abs_core_adaptive_pairing_le_image_capacity cap width n q hq S
    (V.fullTerminalShift X hX hi) (V.mem_fullTerminalShiftImage X hX hi) F hu hF
  rw [U.forwardCoreTerminalBadDepthShiftUnitMass_eq_native_kernel cap width n K k hk X hX hi]
  apply (le_abs_self _).trans
  apply h.trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast V.fullTerminalShiftImage_card_le he X hX hi)
      (U.coreCapacityBudget_nonneg cap width n)) hu

theorem forward_quarter_terminalBadDepthShiftUnitMass_le
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (e : ℕ) (he : U.rootSpan e) (n K : ℕ)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    U.forwardCoreTerminalBadDepthShiftUnitMass cap width n K
        ((U.forwardIterate cap n).floor / 4) X hX hi ≤
      (rootSpanBudget e cap n + 1 : ℝ) * U.coreCapacityBudget cap width n * ((2 / 3 : ℝ) *
        ((4 * ((U.forwardIterate cap n).floor : ℝ) + 4) *
          Real.exp (-((U.forwardIterate cap n).floor : ℝ) / 16384))) := by
  have hs : (U.forwardIterate cap n).rootSpan (rootSpanBudget e cap n) := by
    simpa only [U.forwardIterate_eq_iterate] using U.iterate_rootSpan he cap n
  have hb := (U.forwardIterate cap n).floor_twoHundred
  have hq : ndGeom2ShiftedWideSymmetricHorizon (U.forwardIterate cap n).floor +
      (U.forwardIterate cap n).floor / 4 ≤ 2 * (U.forwardIterate cap n).floor := by
    unfold ndGeom2ShiftedWideSymmetricHorizon ndGeom2ShiftedWideSymmetricWidth
    omega
  exact U.forwardCoreTerminalBadDepthShiftUnitMass_le cap width n K _ _ hs (by omega) hq X hX hi

theorem terminalDepthShift_loss_le_existing_strip_constant {b : ℕ} (hb : 1 ≤ b) :
    (4 * (b : ℝ) + 4) * Real.exp (-(b : ℝ) / 16384) ≤
      ndRootCoreStripConstant / (b : ℝ) ^ 6 := by
  apply (terminalDepthShift_loss_le_inverse_sixth hb).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num [ndRootCoreStripConstant, Nat.factorial]

theorem forward_terminalBadDepthShiftUnitMass_le_summable_majorant
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (e L : ℕ) (he : U.rootSpan e)
    (hcap : ∀ n, cap n ≤ L * (n + 1)) (n K : ℕ)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    U.forwardCoreTerminalBadDepthShiftUnitMass cap ndRootCoreWidth n K
        ((U.forwardIterate cap n).floor / 4) X hX hi ≤
      U.denominator * ndRootTerminalVariationMajorant U.floor e L 0 0 n := by
  let V := U.forwardIterate cap n
  have hr := U.forward_quarter_terminalBadDepthShiftUnitMass_le cap ndRootCoreWidth e he n K X hX hi
  have hbudget := U.coreCapacityBudget_le_geometric cap L hcap n
  have herr := terminalDepthShift_loss_le_existing_strip_constant
    (show 1 ≤ V.floor by have := V.floor_twoHundred; omega)
  have hi6 : 1 / (V.floor : ℝ) ^ 6 ≤
      (1 / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n := by
    have hh := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / (V.floor : ℝ))
      (U.core_inverse_floor_le_geometric cap n) 6
    simpa only [div_pow, one_pow, mul_pow, ← pow_mul, Nat.mul_comm] using hh
  have hh := mul_le_mul_of_nonneg_left hi6
    (by unfold ndRootCoreStripConstant; positivity : 0 ≤ ndRootCoreStripConstant)
  simp only [← mul_assoc, mul_one_div] at hh
  have her : (4 * (V.floor : ℝ) + 4) * Real.exp (-(V.floor : ℝ) / 16384) ≤
      (ndRootCoreStripConstant / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n +
        ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n := by
    have hp : 0 ≤ ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n := by positivity
    linarith only [herr, hh, hp]
  have hspan : (rootSpanBudget e cap n + 1 : ℝ) ≤
      ((e + L + 4 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have hs := rootSpanBudget_le_quadratic e L cap hcap n
    have hn : rootSpanBudget e cap n + 1 ≤ (e + L + 4) * (n + 1) ^ 2 := by
      have hp : 1 ≤ (n + 1) ^ 2 := by
        simpa using Nat.pow_le_pow_left (show 1 ≤ n + 1 by omega) 2
      nlinarith only [hs, hp]
    exact_mod_cast hn
  have hD : 0 ≤ U.denominator := by
    let := U.state.labelFintype
    exact Finset.sum_nonneg fun i _ => U.state.weight_nonneg i
  have hGrowth : 0 ≤ ndRootCoreGrowth := by norm_num [ndRootCoreGrowth]
  calc
    _ ≤ (((e + L + 4 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
      (U.denominator * ((4 * (U.floor : ℝ) ^ (3 / 5 : ℝ) + 1) * (L + 5) *
        ((2 : ℝ) ^ (U.floor + 1) + (16 : ℝ) ^ U.floor)) *
        ((n + 1 : ℕ) : ℝ) ^ 3 * ndRootCoreGrowth ^ n) * ((2 / 3 : ℝ) *
        ((ndRootCoreStripConstant / (U.floor : ℝ) ^ 6) * ((200 / 201 : ℝ) ^ 6) ^ n +
          ((1 / 2 : ℝ) ^ (1 / 100 : ℝ)) ^ n)) := by
      apply hr.trans
      apply mul_le_mul
      · exact mul_le_mul hspan hbudget (U.coreCapacityBudget_nonneg cap ndRootCoreWidth n)
          (by positivity)
      · exact mul_le_mul_of_nonneg_left her (by norm_num)
      · positivity
      · positivity
    _ = _ := by
      unfold ndRootTerminalVariationMajorant ndRootCoreVariationMajorant
      simp only [mul_pow, pow_zero, one_mul]
      ring

def forwardCoreTerminalGoodDepthShiftUnitMass
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) : ℝ :=
  U.forwardCoreTerminalUnitMass cap width n K k X hX hi -
    U.forwardCoreTerminalBadDepthShiftUnitMass cap width n K k X hX hi

private theorem terminal_good_mask_sub (p : Prop) [Decidable p] (x y : ℝ) :
    x * y - x * (if p then 0 else 1) * y = if p then x * y else 0 := by
  split_ifs <;> ring

private theorem terminal_good_fiber_sub {ι : Type*} [Fintype ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (p : ∀ i, κ i → Prop) [∀ i z, Decidable (p i z)] (x y : ∀ i, κ i → ℝ) :
    (∑ i, ∑ z, x i z * y i z) -
      (∑ i, ∑ z, x i z * (if p i z then 0 else 1) * y i z) =
      ∑ i, ∑ z, if p i z then x i z * y i z else 0 := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => terminal_good_mask_sub _ _ _

theorem forwardCoreTerminalGoodDepthShiftUnitMass_eq_sum
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    let V := U.forwardIterate cap n;
    letI := V.state.labelFintype;
    U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi =
      ∑ i : V.state.Label,
        ∑ z : NDGeom2PredictableRootSideUnitChildIncidence ({i} : Finset V.state.Label)
          V.state.root V.floor (V.fullTerminalShift X hX hi i) K,
          if ndTerminalDepthShiftGood V.floor (V.fullTerminalShift X hX hi i)
            (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z).length then
            ndGeom2PredictableRootSideUnitChildIncidenceWeight (U.forwardCoreOuterWeight cap width n) z *
              ndSyracuseUnitReferenceDensity k
                (ndGeom2PredictableRootSideUnitChildIncidenceSource z : ZMod (3 ^ k)) else 0 := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  have h := terminal_good_fiber_sub (ι := V.state.Label)
    (κ := fun i => NDGeom2PredictableRootSideUnitChildIncidence ({i} : Finset V.state.Label)
      V.state.root V.floor (V.fullTerminalShift X hX hi i) K)
    (fun i z =>
      ndTerminalDepthShiftGood V.floor (V.fullTerminalShift X hX hi i)
        (ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord
          (root := V.state.root) (b := V.floor) (a := V.fullTerminalShift X hX hi i) (K := K) z).length)
    (fun i z => ndGeom2PredictableRootSideUnitChildIncidenceWeight
      (root := V.state.root) (b := V.floor) (a := V.fullTerminalShift X hX hi i) (K := K)
      (U.forwardCoreOuterWeight cap width n) z)
    (fun i z => ndSyracuseUnitReferenceDensity k
      (ndGeom2PredictableRootSideUnitChildIncidenceSource
        (root := V.state.root) (b := V.floor) (a := V.fullTerminalShift X hX hi i) (K := K)
        z : ZMod (3 ^ k)))
  exact h

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end
