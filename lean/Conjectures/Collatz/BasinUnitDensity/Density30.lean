import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Conjectures.Collatz.BasinUnitDensity.Density29

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalCapOneCompression
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

def ndTerminalSourceFan (j x : ℕ) : ℕ :=
  ((fun y : ℕ => 4 * y + 1)^[j]) x

theorem terminalSourceFan_cleared (j x : ℕ) :
    3 * ndTerminalSourceFan j x + 1 = 4 ^ j * (3 * x + 1) := by
  induction j with
  | zero => simp [ndTerminalSourceFan]
  | succ j ih =>
    change 3 * ((fun y : ℕ => 4 * y + 1)^[j + 1]) x + 1 = _
    rw [Function.iterate_succ_apply']
    change 3 * (4 * ndTerminalSourceFan j x + 1) + 1 = _
    rw [pow_succ]
    nlinarith [ih]

theorem exists_terminal_head_compressed_source
    {tail : List ℕ+} {v : ℕ+} {x r j : ℕ}
    (hr : Odd r) (hj : 2 * j < (v : ℕ))
    (haff : Tao.taoAffList (v :: tail) (x : ℚ) = (r : ℚ)) :
    ∃ x0 : ℕ, Odd x0 ∧ x = ndTerminalSourceFan j x0 ∧
      Tao.taoAffList (⟨(v : ℕ) - 2 * j, by omega⟩ :: tail)
        (x0 : ℚ) = (r : ℚ) := by
  obtain ⟨hx, hvalues, _⟩ := Tao.taoAffList_oddNat_decode (v :: tail) x r hr haff
  have hv : Tao.syracuseExponent x = (v : ℕ) := by
    have hhead := List.cons.inj hvalues
    exact congrArg (fun a : ℕ+ => (a : ℕ)) hhead.1
  have hfactor : 3 * x + 1 = 2 ^ (v : ℕ) * Tao.syracuse x := by
    rw [← hv, Tao.two_pow_syracuseExponent_mul_syracuse]
  let B := 2 ^ ((v : ℕ) - 2 * j) * Tao.syracuse x
  have hB : 4 ^ j * B = 3 * x + 1 := by
    rw [hfactor]
    dsimp [B]
    have hvsplit : (v : ℕ) = 2 * j + ((v : ℕ) - 2 * j) := by omega
    conv_rhs => rw [hvsplit, pow_add]
    rw [pow_mul]
    norm_num
    ring
  have hmod : B % 3 = 1 := by
    have hm := congrArg (fun z : ℕ => z % 3) hB
    simpa [Nat.mul_mod, Nat.add_mod, Nat.pow_mod] using hm
  have hB0 : 3 * (B / 3) + 1 = B := by omega
  let x0 := B / 3
  have hhead0 : Tao.taoSingleAff
      ⟨(v : ℕ) - 2 * j, by omega⟩ (x0 : ℚ) = (Tao.syracuse x : ℚ) := by
    unfold Tao.taoSingleAff
    apply (div_eq_iff (by positivity)).2
    have hnat : 3 * x0 + 1 = Tao.syracuse x * 2 ^ ((v : ℕ) - 2 * j) := by
      simpa [x0, B, Nat.mul_comm] using hB0
    exact_mod_cast hnat
  have hhead : Tao.taoSingleAff v (x : ℚ) = (Tao.syracuse x : ℚ) := by
    unfold Tao.taoSingleAff
    apply (div_eq_iff (by positivity)).2
    exact_mod_cast hfactor.trans (Nat.mul_comm _ _)
  have haff0 : Tao.taoAffList
      (⟨(v : ℕ) - 2 * j, by omega⟩ :: tail) (x0 : ℚ) = (r : ℚ) := by
    change Tao.taoAffList tail (Tao.taoSingleAff _ _) = _
    rw [hhead0, ← hhead]
    exact haff
  refine ⟨x0, (Tao.taoAffList_oddNat_decode _ x0 r hr haff0).choose, ?_, haff0⟩
  have hfan := terminalSourceFan_cleared j x0
  have hB0' : 3 * x0 + 1 = B := hB0
  rw [hB0'] at hfan
  omega

theorem exists_first_crossing_cap_one_compression
    {b a s K : ℕ} {word : List ℕ+} (hlen : word.length = s)
    (hevent : ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
      b a s K word) :
    ∃ (pre : List ℕ+) (v0 : ℕ+) (j : ℕ),
      j ≤ K / 2 ∧ pre.length + 1 = s ∧
      word = pre ++ [ndPNatAddNat (2 * j) v0] ∧
      ndGeom2ShiftedWideSymmetricFirstCrossingBoundedOvershootAt
        b a s 1 (pre ++ [v0]) := by
  have hfirst := hevent.1
  have hsB := Finset.mem_Icc.mp hfirst.1
  have hs : 0 < s := by omega
  obtain ⟨pre, v, hw⟩ : ∃ pre : List ℕ+, ∃ v : ℕ+, word = pre ++ [v] := by
    rcases List.eq_nil_or_concat' word with h | h
    · simp [h] at hlen
      omega
    · exact h
  subst word
  have hpre : pre.length = s - 1 := by
    simp only [List.length_append, List.length_singleton] at hlen
    omega
  let O := Tao.taoTupleWeight (pre ++ [v]) + ndBalancedTotal (b - s) +
    ndGeom2ShiftedWideSymmetricShiftRadius b -
    (2 * b + ndBalancedTotal (s - b) + a)
  have hhit := hfirst.2.1.2
  change ndGeom2ShiftedWideSymmetricHit b a s (pre ++ [v]) at hhit
  unfold ndGeom2ShiftedWideSymmetricHit at hhit
  rw [show (pre ++ [v]).take s = pre ++ [v] by rw [← hlen, List.take_length]] at hhit
  have hsum : Tao.taoTupleWeight (pre ++ [v]) + ndBalancedTotal (b - s) +
      ndGeom2ShiftedWideSymmetricShiftRadius b =
      2 * b + ndBalancedTotal (s - b) + a + O := by dsimp [O]; omega
  have hv := ndGeom2ShiftedWideSymmetric_firstCrossing_overshoot_succ_le_terminal
    hlen hfirst
  have hterminal : Tao.geom2PNatListTerminalValue (pre ++ [v]) = (v : ℕ) := by
    simp [Tao.geom2PNatListTerminalValue]
  rw [hterminal] at hv
  have hK : O ≤ K := by
    have h := hevent.2
    unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot at h
    omega
  let j := O / 2
  have hjv : 2 * j < (v : ℕ) := by dsimp [j]; omega
  let v0 : ℕ+ := ⟨(v : ℕ) - 2 * j, by omega⟩
  have hv0 : v = ndPNatAddNat (2 * j) v0 := by
    apply Subtype.ext
    change (v : ℕ) = 2 * j + (v0 : ℕ)
    dsimp [v0]
    omega
  have hw0 : Tao.taoTupleWeight (pre ++ [v]) =
      Tao.taoTupleWeight (pre ++ [v0]) + 2 * j := by
    simp only [Tao.taoTupleWeight_append, Tao.taoTupleWeight_cons,
      Tao.taoTupleWeight_nil, add_zero]
    dsimp [v0]
    omega
  have hlen0 : (pre ++ [v0]).length = s := by simpa using hlen
  have hhit0 : ndGeom2ShiftedWideSymmetricHit b a s (pre ++ [v0]) := by
    unfold ndGeom2ShiftedWideSymmetricHit
    rw [show (pre ++ [v0]).take s = pre ++ [v0] by rw [← hlen0, List.take_length]]
    dsimp [j] at hw0
    omega
  have hbefore (t : ℕ) (ht : t < s) :=
    ndGeom2ShiftedWideSymmetricHit_append_terminal_iff_of_lt
      (b := b) (a := a) v v0 hpre hs ht
  have hmiss0 : ¬ndGeom2ShiftedWideSymmetricHit b a
      (ndGeom2ShiftedWideSymmetricLower b) (pre ++ [v0]) := by
    intro h
    exact hfirst.2.1.1 ((hbefore _ (by omega)).2 h)
  refine ⟨pre, v0, j, by dsimp [j]; omega, by omega, by rw [← hv0], ?_⟩
  constructor
  · refine ⟨hfirst.1, ⟨hmiss0, hhit0⟩, ?_⟩
    intro t ht hts hthit
    exact hfirst.2.2 t ht hts ⟨hfirst.2.1.1, (hbefore t hts).2 hthit.2⟩
  · unfold ndGeom2ShiftedWideSymmetricBoundedOvershoot
    dsimp [j] at hw0
    omega

def ndTerminalEvenRaise (j : ℕ) (word : List ℕ+) : List ℕ+ :=
  (match word.reverse with
    | [] => []
    | v :: tail => ndPNatAddNat (2 * j) v :: tail).reverse

theorem terminalEvenRaise_append (j : ℕ) (pre : List ℕ+) (v : ℕ+) :
    ndTerminalEvenRaise j (pre ++ [v]) = pre ++ [ndPNatAddNat (2 * j) v] := by
  simp [ndTerminalEvenRaise]

theorem terminalEvenRaise_atom (j : ℕ) (pre : List ℕ+) (v : ℕ+) :
    (Tao.geom2PNatListPMF (pre ++ [v]).length
      (ndTerminalEvenRaise j (pre ++ [v]))).toReal =
      (1 / 4 : ℝ) ^ j * (Tao.geom2PNatListPMF (pre ++ [v]).length
        (pre ++ [v])).toReal := by
  rw [terminalEvenRaise_append]
  have hlen : (pre ++ [ndPNatAddNat (2 * j) v]).length = (pre ++ [v]).length := by simp
  rw [← hlen, Tao.geom2PNatListPMF_apply_length_toReal_eq_weight]
  rw [hlen, Tao.geom2PNatListPMF_apply_length_toReal_eq_weight]
  simp only [Tao.taoTupleWeight_append, Tao.taoTupleWeight_cons,
    Tao.taoTupleWeight_nil, add_zero, ndPNatAddNat_coe]
  rw [show Tao.taoTupleWeight pre + (2 * j + (v : ℕ)) =
      2 * j + (Tao.taoTupleWeight pre + (v : ℕ)) by omega, pow_add, pow_mul]
  norm_num

theorem exists_physical_terminal_cap_one_compression
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K) :
    ∃ (z0 : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1)
      (j : Fin (K / 2 + 1)),
      ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z0 ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z0 ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z =
        ndTerminalEvenRaise j.val
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z0) ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z =
        ndTerminalSourceFan j.val
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z0) ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z =
        (1 / 4 : ℝ) ^ j.val *
          ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z0 := by
  classical
  rcases z with ⟨i, ⟨s, hs⟩, word, hword⟩
  let z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K :=
    ⟨i, ⟨s, hs⟩, word, hword⟩
  obtain ⟨hlen, hevent, _⟩ :=
    mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mp hword
  obtain ⟨pre, v0, j, hj, hpre, hw, hevent0⟩ :=
    exists_first_crossing_cap_one_compression hlen hevent
  have haff := (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource_odd_and_affine
    hrootOdd hbase hroot z).2
  change Tao.taoAffList word.reverse
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℚ) = (root i : ℚ) at haff
  rw [hw, List.reverse_append, List.reverse_singleton, List.singleton_append] at haff
  have hv : 2 * j < (ndPNatAddNat (2 * j) v0 : ℕ) := by
    change 2 * j < 2 * j + (v0 : ℕ)
    exact Nat.lt_add_of_pos_right v0.2
  obtain ⟨x0, hx0, hsource, haff0⟩ :=
    exists_terminal_head_compressed_source (hrootOdd i) hv haff
  have hv0 : (⟨(ndPNatAddNat (2 * j) v0 : ℕ) - 2 * j, by omega⟩ : ℕ+) = v0 := by
    apply Subtype.ext
    simp [ndPNatAddNat_coe]
    rfl
  rw [hv0] at haff0
  have haff0' : Tao.taoAffList (pre ++ [v0]).reverse (x0 : ℚ) = (root i : ℚ) := by
    simpa using haff0
  have hlen0 : (pre ++ [v0]).length = s := by simpa using hpre
  have hoffset : Tao.taoSection7OffsetZMod s (pre ++ [v0]) = (root i : ZMod (3 ^ s)) := by
    have h := Tao.taoAffineOffsetZMod_eq_of_taoAffList_eq
      (N := ⟨x0, hx0⟩) (show (pre ++ [v0]).reverse.length = s by simpa using hlen0) haff0'
    rw [Tao.taoAffineOffsetZMod_reverse_eq_taoSection7OffsetZMod hlen0] at h
    exact h.symm
  let z0 : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1 :=
    ⟨i, ⟨s, hs⟩, pre ++ [v0],
      mem_ndGeom2ShiftedWideSymmetricRootSideBoundedOvershootWordFinset_iff.mpr
        ⟨hlen0, hevent0, hoffset⟩⟩
  have hsource0 : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z0 = x0 :=
    Tao.taoAffineSourceCandidate_eq_of_taoAffList_eq
      (show (pre ++ [v0]).reverse.length = s by simpa using hlen0) haff0'
  refine ⟨z0, ⟨j, by omega⟩, rfl, rfl, ?_, ?_, ?_⟩
  · change word = ndTerminalEvenRaise j (pre ++ [v0])
    rw [terminalEvenRaise_append]
    exact hw
  · change ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z = _
    rw [hsource0]
    exact hsource
  · change (3 : ℝ) ^ s * (Tao.geom2PNatListPMF s word).toReal =
      (1 / 4 : ℝ) ^ j * ((3 : ℝ) ^ s *
        (Tao.geom2PNatListPMF s (pre ++ [v0])).toReal)
    rw [hw, ← terminalEvenRaise_append]
    rw [← hlen0, terminalEvenRaise_atom]
    ring

def ndPhysicalTerminalCompression
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K) :
    NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1 ×
      Fin (K / 2 + 1) :=
  let h := exists_physical_terminal_cap_one_compression hrootOdd hbase hroot z
  ⟨h.choose, h.choose_spec.choose⟩

theorem physicalTerminalCompression_spec
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K) :
    let p := ndPhysicalTerminalCompression hrootOdd hbase hroot z
    ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel p.1 ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z =
        ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth p.1 ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord z =
        ndTerminalEvenRaise p.2.val
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord p.1) ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z =
        ndTerminalSourceFan p.2.val
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource p.1) ∧
      ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom z =
        (1 / 4 : ℝ) ^ p.2.val *
          ndGeom2PredictableRootSideBoundedOvershootIncidenceAtom p.1 :=
  (exists_physical_terminal_cap_one_compression hrootOdd hbase hroot z).choose_spec.choose_spec

theorem physicalTerminalCompression_injective
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i) :
    Function.Injective (ndPhysicalTerminalCompression (shift := shift) (K := K)
      hrootOdd hbase hroot) := by
  intro z w heq
  have hz := physicalTerminalCompression_spec hrootOdd hbase hroot z
  have hw := physicalTerminalCompression_spec hrootOdd hbase hroot w
  dsimp only at hz hw
  rw [heq] at hz
  exact ndGeom2PredictableRootSideBoundedOvershootIncidence_ext
    (hz.1.trans hw.1.symm) (hz.2.1.trans hw.2.1.symm)
    (hz.2.2.1.trans hw.2.2.1.symm)

theorem physicalTerminalCompression_weighted_mark
    {Label : Type*} {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i)
    (outerWeight : Label → ℝ) (g : ℕ → ℝ)
    (z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K) :
    let p := ndPhysicalTerminalCompression hrootOdd hbase hroot z
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
        g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) =
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight p.1 *
        ((1 / 4 : ℝ) ^ p.2.val * g (ndTerminalSourceFan p.2.val
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource p.1))) := by
  have h := physicalTerminalCompression_spec hrootOdd hbase hroot z
  dsimp only
  unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
  rw [h.1, h.2.2.2.1, h.2.2.2.2]
  ring

theorem physical_terminal_mark_le_cap_one_fan
    {Label : Type*} [Fintype Label] {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i)
    (outerWeight : Label → ℝ) (hw : ∀ i, 0 ≤ outerWeight i)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
        g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) ≤
    ∑ z0 : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z0 *
        ∑ j : Fin (K / 2 + 1), (1 / 4 : ℝ) ^ j.val *
          g (ndTerminalSourceFan j.val
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z0)) := by
  classical
  let f := ndPhysicalTerminalCompression (shift := shift) (K := K) hrootOdd hbase hroot
  let G : (NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1 ×
      Fin (K / 2 + 1)) → ℝ := fun p =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight p.1 *
      ((1 / 4 : ℝ) ^ p.2.val * g (ndTerminalSourceFan p.2.val
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource p.1)))
  have hG : ∀ p, 0 ≤ G p := by
    intro p
    exact mul_nonneg (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg
      outerWeight hw p.1) (mul_nonneg (by positivity) (hg _))
  calc
    _ = ∑ z, G (f z) := Finset.sum_congr rfl fun z _ =>
      physicalTerminalCompression_weighted_mark hrootOdd hbase hroot outerWeight g z
    _ = ∑ p ∈ Finset.univ.image f, G p :=
      (Finset.sum_image fun z _ w _ h =>
        physicalTerminalCompression_injective hrootOdd hbase hroot h).symm
    _ ≤ ∑ p, G p := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun p _ _ => hG p)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z0 _
      dsimp [G]
      rw [Finset.mul_sum]

def ndTerminalUnitPhysicalMap
    {Label : Type*} [DecidableEq Label] (root shift : Label → ℕ) (b K : ℕ)
    (z : Σ i : Label, NDGeom2PredictableRootSideUnitChildIncidence
      ({i} : Finset Label) root b (shift i) K) :
    NDGeom2PredictableRootSideBoundedOvershootIncidence Label root (fun _ => b) shift K := by
  rcases z with ⟨i, ⟨⟨j, hj⟩, s, u, w⟩⟩
  have hji : j = i := Finset.mem_singleton.mp hj
  subst j
  let z : NDGeom2PredictableRootSideUnitChildIncidence ({i} : Finset Label)
      root b (shift i) K := ⟨⟨i, hj⟩, s, u, w⟩
  exact ⟨i, s, (ndGeom2PredictableRootSideUnitChildIncidence.toPhysical z).2.2⟩

theorem terminalUnitPhysicalMap_spec
    {Label : Type*} [DecidableEq Label] (root shift : Label → ℕ) (b K : ℕ)
    (z : Σ i : Label, NDGeom2PredictableRootSideUnitChildIncidence
      ({i} : Finset Label) root b (shift i) K) :
    ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel
        (ndTerminalUnitPhysicalMap root shift b K z) = z.1 ∧
    ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth
        (ndTerminalUnitPhysicalMap root shift b K z) =
      ndGeom2PredictableRootSideUnitChildIncidenceDepth z.2 ∧
    ndGeom2PredictableRootSideBoundedOvershootIncidenceRootSideWord
        (ndTerminalUnitPhysicalMap root shift b K z) =
      ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z.2 ∧
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource
        (ndTerminalUnitPhysicalMap root shift b K z) =
      ndGeom2PredictableRootSideUnitChildIncidenceSource z.2 ∧
    ∀ outerWeight : Label → ℝ,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight
          (ndTerminalUnitPhysicalMap root shift b K z) =
        ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z.2 := by
  rcases z with ⟨i, ⟨⟨j, hj⟩, s, u, w⟩⟩
  have hji : j = i := Finset.mem_singleton.mp hj
  subst j
  exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem terminalUnitPhysicalMap_injective
    {Label : Type*} [DecidableEq Label] {root shift : Label → ℕ} {b K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hroot : ∀ i, 16 ^ b ≤ root i) :
    Function.Injective (ndTerminalUnitPhysicalMap root shift b K) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ heq
  have hz := terminalUnitPhysicalMap_spec root shift b K ⟨i, z⟩
  have hw := terminalUnitPhysicalMap_spec root shift b K ⟨j, w⟩
  dsimp only at hz hw
  have hij : i = j := by
    rw [← hz.1, ← hw.1, heq]
  subst j
  have hzw : z = w := by
    apply ndGeom2PredictableRootSideUnitChildIncidence_toPhysical_injective hrootOdd hb hroot
    apply ndGeom2PredictableRootSideBoundedOvershootIncidence_ext
    · exact (Finset.mem_singleton.mp z.1.2).trans (Finset.mem_singleton.mp w.1.2).symm
    · change ndGeom2PredictableRootSideUnitChildIncidenceDepth z =
        ndGeom2PredictableRootSideUnitChildIncidenceDepth w
      rw [← hz.2.1, ← hw.2.1, heq]
    · change ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord z =
        ndGeom2PredictableRootSideUnitChildIncidenceRootSideWord w
      rw [← hz.2.2.1, ← hw.2.2.1, heq]
  subst w
  rfl

theorem singleton_unit_terminal_mark_le_physical
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    (root shift : Label → ℕ) (b K : ℕ)
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hroot : ∀ i, 16 ^ b ≤ root i)
    (outerWeight : Label → ℝ) (hw : ∀ i, 0 ≤ outerWeight i)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ i : Label, ∑ z : NDGeom2PredictableRootSideUnitChildIncidence
      ({i} : Finset Label) root b (shift i) K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
        g (ndGeom2PredictableRootSideUnitChildIncidenceSource z)) ≤
    ∑ z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
        g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  classical
  let f := ndTerminalUnitPhysicalMap root shift b K
  let G : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K → ℝ := fun z =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
      g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
  have hG : ∀ z, 0 ≤ G z := fun z =>
    mul_nonneg (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg
      outerWeight hw z) (hg _)
  calc
    _ = ∑ z : Σ i : Label, NDGeom2PredictableRootSideUnitChildIncidence
        ({i} : Finset Label) root b (shift i) K,
        ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z.2 *
          g (ndGeom2PredictableRootSideUnitChildIncidenceSource z.2) :=
      (Fintype.sum_sigma _).symm
    _ = ∑ z, G (f z) := by
      apply Finset.sum_congr rfl
      intro z _
      have h := terminalUnitPhysicalMap_spec root shift b K z
      dsimp [G, f]
      rw [h.2.2.2.1, h.2.2.2.2]
    _ = ∑ z ∈ Finset.univ.image f, G z :=
      (Finset.sum_image fun z _ w _ h =>
        terminalUnitPhysicalMap_injective hrootOdd hb hroot h).symm
    _ ≤ ∑ z, G z := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun z _ _ => hG z)

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem forwardCoreTerminalUnitMass_le_full_cap_one_fan
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    let V := U.forwardIterate cap n
    letI := V.state.labelFintype
    U.forwardCoreTerminalUnitMass cap width n K k X hX hi ≤
      ∑ z : V.FullTerminalIncidence X hX hi,
        ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
          (U.forwardCoreOuterWeight cap width n) z *
          ∑ j : Fin (K / 2 + 1), (1 / 4 : ℝ) ^ j.val *
            ndSyracuseUnitReferenceDensity k
              (ndTerminalSourceFan j.val
                (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) : ZMod (3 ^ k)) := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  let g := fun x : ℕ => ndSyracuseUnitReferenceDensity k (x : ZMod (3 ^ k))
  have hg : ∀ x, 0 ≤ g x := by intro x; exact ndSyracuseUnitReferenceDensity_nonneg _ _
  have hw : ∀ i, 0 ≤ U.forwardCoreOuterWeight cap width n i := by
    intro i
    unfold forwardCoreOuterWeight
    split_ifs
    · exact V.state.weight_nonneg i
    · exact le_rfl
  have hr : ∀ i, 16 ^ V.floor ≤ V.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base i)).trans (V.state.rootLower i)
  exact (singleton_unit_terminal_mark_le_physical V.state.root
    (V.fullTerminalShift X hX hi) V.floor K V.state.root_odd
    (by have := V.floor_twoHundred; omega) hr
    (U.forwardCoreOuterWeight cap width n) hw g hg).trans
    (physical_terminal_mark_le_cap_one_fan V.state.root_odd
      (fun _ => by have := V.floor_twoHundred; omega) hr
      (U.forwardCoreOuterWeight cap width n) hw g hg)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalWeightedCensus
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem terminal_source_residue_sum_le
    (S : Finset ℕ) (q : ℕ) (X : ℝ) (hX : 0 < X)
    (hQ : ((3 ^ q : ℕ) : ℝ) ≤ X)
    (hS : ∀ x ∈ S, (x : ℝ) < 32 * X)
    (psi : ZMod (3 ^ q) → ℝ) (hp : ∀ y, 0 ≤ psi y) :
    (∑ x ∈ S, psi (x : ZMod (3 ^ q))) ≤
      33 * X * ndTernaryUniformMean q psi := by
  classical
  let Q := 3 ^ q
  let N := Nat.ceil (32 * X / (Q : ℝ))
  let cell : ℕ → ℕ × ZMod Q := fun x => (x / Q, (x : ZMod Q))
  have hQpos : (0 : ℝ) < Q := by dsimp [Q]; positivity
  have hinj : Function.Injective cell := by
    intro x y h
    have hd : x / Q = y / Q := congrArg Prod.fst h
    have hm : x % Q = y % Q := by
      have hv := congrArg (fun p : ℕ × ZMod Q => p.2.val) h
      simpa [cell, ZMod.val_natCast] using hv
    calc
      x = x % Q + Q * (x / Q) := (Nat.mod_add_div x Q).symm
      _ = y % Q + Q * (y / Q) := by rw [hm, hd]
      _ = y := Nat.mod_add_div y Q
  have hsub : S.image cell ⊆ (Finset.range N).product Finset.univ := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_range.mpr ?_, Finset.mem_univ _⟩
    apply Nat.lt_ceil.mpr
    apply (lt_div_iff₀ hQpos).2
    have hd : ((x / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self x Q
    exact hd.trans_lt (hS x hx)
  have hsum : 0 ≤ ∑ y, psi y := Finset.sum_nonneg fun y _ => hp y
  have hN : (N : ℝ) ≤ 32 * X / (Q : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  calc
    _ = ∑ c ∈ S.image cell, psi c.2 := by
      rw [Finset.sum_image]
      exact fun x _ y _ h => hinj h
    _ ≤ ∑ c ∈ (Finset.range N).product Finset.univ, psi c.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => hp c.2)
    _ = (N : ℝ) * ∑ y, psi y := by
      calc
        _ = ∑ _x ∈ Finset.range N, ∑ y : ZMod Q, psi y := Finset.sum_product _ _ _
        _ = _ := by simp [Q]
    _ ≤ (32 * X / (Q : ℝ) + 1) * ∑ y, psi y := mul_le_mul_of_nonneg_right hN hsum
    _ ≤ (33 * X / (Q : ℝ)) * ∑ y, psi y := by
      apply mul_le_mul_of_nonneg_right _ hsum
      apply (le_div_iff₀ hQpos).2
      rw [add_mul, div_mul_cancel₀ _ hQpos.ne', one_mul]
      change (Q : ℝ) ≤ X at hQ
      nlinarith
    _ = _ := by unfold ndTernaryUniformMean ndTernaryUniformScale; dsimp [Q]; ring

def ndTerminalResidueFan (q j : ℕ) (y : ZMod (3 ^ q)) : ZMod (3 ^ q) :=
  ((fun z : ZMod (3 ^ q) => 4 * z + 1)^[j]) y

theorem terminalResidueFan_natCast (q j x : ℕ) :
    ndTerminalResidueFan q j (x : ZMod (3 ^ q)) =
      (ndTerminalSourceFan j x : ZMod (3 ^ q)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [ndTerminalResidueFan, ndTerminalSourceFan,
      Function.iterate_succ_apply', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at ih ⊢
    rw [ih]
    simp

theorem terminalResidueFan_bijective (q j : ℕ) :
    Function.Bijective (ndTerminalResidueFan q j) := by
  have h4 : IsUnit (4 : ZMod (3 ^ q)) := by
    have h := (Tao.taoCor63TwoPowUnit q 2).isUnit
    norm_num [Tao.taoCor63TwoPowUnit_coe] at h
    exact h
  have hstep : Function.Bijective (fun z : ZMod (3 ^ q) => 4 * z + 1) := by
    have hinj : Function.Injective (fun z : ZMod (3 ^ q) => 4 * z + 1) := by
      intro x y h
      exact h4.mul_left_cancel (add_right_cancel h)
    exact ⟨hinj, Finite.surjective_of_injective hinj⟩
  exact hstep.iterate j

theorem terminalResidueFan_fullMean (q j : ℕ) (f : ZMod (3 ^ q) → ℝ) :
    ndTernaryUniformMean q (fun y => f (ndTerminalResidueFan q j y)) =
      ndTernaryUniformMean q f := by
  unfold ndTernaryUniformMean
  rw [(terminalResidueFan_bijective q j).sum_comp f]

theorem terminal_fan_coeff_sum_le (J : ℕ) :
    (∑ j : Fin J, (1 / 4 : ℝ) ^ j.val) ≤ 4 / 3 := by
  rw [Fin.sum_univ_eq_sum_range]
  have h := geom_sum_mul_of_le_one (show (1 / 4 : ℝ) ≤ 1 by norm_num) J
  have hp : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ J := by positivity
  nlinarith

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullTerminal_weighted_source_charge
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ m : ℕ, (Tao.syracuse^[m]) (U.state.root i) = 1)
    (X : ℝ) (hX : 0 < X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ))
    (psi : ℕ → ℝ) (hp : ∀ x, 0 ≤ psi x) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) ≤
      (U.parentSourcePotential / X) *
        ∑ x ∈ U.fullTerminalSources cap n shift K, psi x := by
  classical
  let := U.state.labelFintype
  let := (U.forwardIterate cap n).state.labelFintype
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  let P := fun i : U.state.Label => (U.state.root i : ℝ) * U.state.outerWeight i
  let cell := fun z : U.FullTerminalAt cap n shift K =>
    (fullTerminalAncestor z, ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
  let sources := U.fullTerminalSources cap n shift K
  have hinj : Function.Injective cell := by
    intro z w h
    exact fullTerminal_eq_of_successfulSeed_ancestor_source_eq hseedNeOne hseedHitsOne
      (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hsub : Finset.univ.image cell ⊆ Finset.univ.product sources := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨z, hz, rfl⟩⟩
  have hmul : X * (∑ z, W z * psi (cell z).2) ≤
      U.parentSourcePotential * ∑ x ∈ sources, psi x := by
    calc
      _ = ∑ z, (X * W z) * psi (cell z).2 := by rw [Finset.mul_sum]; simp [mul_assoc]
      _ ≤ ∑ z, P (cell z).1 * psi (cell z).2 := by
        apply Finset.sum_le_sum
        intro z _
        apply mul_le_mul_of_nonneg_right _ (hp _)
        exact (mul_le_mul_of_nonneg_right (hsource z)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
            (U.forwardIterate cap n).state.weight_nonneg z)).trans
          (U.fullTerminal_source_mul_weight_le_frozenOwner cap n shift K z)
      _ = ∑ c ∈ Finset.univ.image cell, P c.1 * psi c.2 := by
        rw [Finset.sum_image]; exact fun a _ b _ h => hinj h
      _ ≤ ∑ c ∈ Finset.univ.product sources, P c.1 * psi c.2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro c _ _
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (U.state.weight_nonneg c.1)) (hp _)
      _ = _ := by
        calc
          _ = ∑ i : U.state.Label, ∑ x ∈ sources, P i * psi x := Finset.sum_product _ _ _
          _ = _ := by
            simp only [← Finset.mul_sum, ← Finset.sum_mul]
            unfold parentSourcePotential ndGeom2PredictableRootSideParentSourcePotential
              NDGeom2ShiftedWideSymmetricRegenerativeState.rootSideUniformFloorAllLabels
            rfl
  have hdiv := (le_div_iff₀ hX).2 (by simpa [mul_comm] using hmul)
  simpa [W, cell, sources, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv

theorem fullTerminal_weighted_residue_census
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ m : ℕ, (Tao.syracuse^[m]) (U.state.root i) = 1)
    (q : ℕ) (X : ℝ) (hX : 0 < X) (hQ : ((3 ^ q : ℕ) : ℝ) ≤ X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (psi : ZMod (3 ^ q) → ℝ) (hp : ∀ y, 0 ≤ psi y) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ZMod (3 ^ q))) ≤
      33 * U.parentSourcePotential * ndTernaryUniformMean q psi := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  have hc := U.fullTerminal_weighted_source_charge cap n shift K hseedNeOne hseedHitsOne
    X hX (fun z => (hsource z).1) (fun x => psi (x : ZMod (3 ^ q))) (fun x => hp _)
  have hs := terminal_source_residue_sum_le (U.fullTerminalSources cap n shift K) q X hX hQ
    (fun x hx => by obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx; exact (hsource z).2) psi hp
  calc
    _ ≤ _ := hc
    _ ≤ (U.parentSourcePotential / X) * (33 * X * ndTernaryUniformMean q psi) :=
      mul_le_mul_of_nonneg_left hs (div_nonneg U.frozenSourcePotential_nonneg hX.le)
    _ = _ := by field_simp

theorem terminal_conductor_room_of_pos_mark
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (hk : k ≤ (U.forwardIterate cap n).floor)
    (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i))
    (hT : 0 < U.forwardCoreTerminalUnitMass cap width n K k X hX hi) :
    ((3 ^ k : ℕ) : ℝ) < X := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  have hfan := U.forwardCoreTerminalUnitMass_le_full_cap_one_fan cap width n K k X hX hi
  obtain ⟨z⟩ : Nonempty (V.FullTerminalIncidence X hX hi) := by
    by_contra h
    have : IsEmpty (V.FullTerminalIncidence X hX hi) := not_nonempty_iff.mp h
    have hz : U.forwardCoreTerminalUnitMass cap width n K k X hX hi ≤ 0 := by
      simpa using hfan
    linarith
  have hb := V.floor_twoHundred
  have hr : ∀ i, 16 ^ V.floor ≤ V.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base i)).trans (V.state.rootLower i)
  have hbound := ndGeom2RootSideCommonFloor_capOne_source_bounds V.state.root_odd
    (by omega) hr z
  have hshift := V.fullTerminalShift_spec X hX hi
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
  have hupper : (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X := by
    nlinarith [hbound.2, hshift.2.2]
  have hlower : 16 ^ V.floor ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z :=
    (Nat.pow_le_pow_right (by norm_num) (show V.floor ≤
      V.state.base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) + V.floor / 100 by
        have := V.floor_le_base (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z); omega)).trans
      (ndGeom2RootSideCommonFloorShifted_sourceLower V.state.root_odd hb
        V.floor_le_base V.state.rootLower z)
  have h32 : 32 ≤ 2 ^ V.floor := by
    have h := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 5 ≤ V.floor by omega)
    simpa using h
  have hpower : 32 * 3 ^ k ≤ 16 ^ V.floor := by
    calc
      _ ≤ 2 ^ V.floor * 3 ^ V.floor := Nat.mul_le_mul h32
        (Nat.pow_le_pow_right (by norm_num) hk)
      _ = 6 ^ V.floor := by rw [← mul_pow]; norm_num
      _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _
  have hnat := hpower.trans hlower
  have hreal : (32 : ℝ) * ((3 ^ k : ℕ) : ℝ) ≤
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) := by exact_mod_cast hnat
  linarith

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalMaskedCensus
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

open Filter

noncomputable section

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem fullTerminal_subweight_fan_two_conductor_bound_of_height
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K J : ℕ)
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ t : ℕ, (Tao.syracuse^[t]) (U.state.root i) = 1)
    (v : U.FullTerminalAt cap n shift K → ℝ)
    (hv : ∀ z, 0 ≤ v z)
    (hvw : ∀ z, v z ≤ ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z)
    (m k : ℕ) (hmk : m ≤ k) (X : ℝ) (hX : 0 < X)
    (hQ : ((3 ^ k : ℕ) : ℝ) ≤ X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) ∧
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ) < 32 * X)
    (epsilon : ℝ) (he : 0 ≤ epsilon)
    (hL1 : ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|) ≤ epsilon)
    (H : ℝ) (hH : 0 ≤ H)
    (hheight : ∀ y, ndSyracuseUnitReferenceDensity m y ≤ H) :
    letI := (U.forwardIterate cap n).state.labelFintype
    (∑ z : U.FullTerminalAt cap n shift K, v z *
        ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) : ZMod (3 ^ k))) ≤
      (4 / 3 : ℝ) * H * (∑ z, v z) +
        44 * U.parentSourcePotential * epsilon := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  let source := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z
  let delta := fun y : ZMod (3 ^ k) => |ndSyracuseUnitReferenceDensity k y -
    ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|
  have hmass : 0 ≤ ∑ z, v z := Finset.sum_nonneg fun z _ => hv z
  have hstep (j : ℕ) :
      (∑ z, v z * ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j (source z) : ZMod (3 ^ k))) ≤
      H * (∑ z, v z) + 33 * U.parentSourcePotential * epsilon := by
    let psi := fun y : ZMod (3 ^ k) => delta (ndTerminalResidueFan k j y)
    have hp : ∀ y, 0 ≤ psi y := fun _ => abs_nonneg _
    have hmean : ndTernaryUniformMean k psi ≤ epsilon := by
      rw [show psi = (fun y => delta (ndTerminalResidueFan k j y)) from rfl,
        terminalResidueFan_fullMean]
      exact hL1
    have hc := U.fullTerminal_weighted_residue_census cap n shift K hseedNeOne hseedHitsOne
      k X hX hQ hsource psi hp
    have hc' : (∑ z, v z * psi (source z : ZMod (3 ^ k))) ≤
        33 * U.parentSourcePotential * epsilon := by
      apply le_trans (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_right (hvw z) (hp _)))
      exact hc.trans (mul_le_mul_of_nonneg_left hmean
        (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg))
    have hpoint (x : ℕ) : ndSyracuseUnitReferenceDensity k
        (ndTerminalSourceFan j x : ZMod (3 ^ k)) ≤ H + psi (x : ZMod (3 ^ k)) := by
      dsimp [psi, delta]
      rw [terminalResidueFan_natCast]
      have hb := hheight
        (Tao.taoZModThreeProjection hmk (ndTerminalSourceFan j x : ZMod (3 ^ k)))
      have ha := le_abs_self (ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j x : ZMod (3 ^ k)) -
        ndSyracuseUnitReferenceDensity m
          (Tao.taoZModThreeProjection hmk (ndTerminalSourceFan j x : ZMod (3 ^ k))))
      linarith
    calc
      _ ≤ ∑ z, v z * (H + psi (source z : ZMod (3 ^ k))) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hpoint _) (hv z)
      _ = H * (∑ z, v z) + ∑ z, v z * psi (source z : ZMod (3 ^ k)) := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm]
      _ ≤ _ := add_le_add_right hc' _
  let B := H * (∑ z, v z) + 33 * U.parentSourcePotential * epsilon
  have hB : 0 ≤ B := add_nonneg (mul_nonneg hH hmass)
    (mul_nonneg (mul_nonneg (by norm_num) U.frozenSourcePotential_nonneg) he)
  calc
    _ = ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val *
        ∑ z, v z * ndSyracuseUnitReferenceDensity k
          (ndTerminalSourceFan j.val (source z) : ZMod (3 ^ k)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro z _
      dsimp [source]
      ring
    _ ≤ ∑ j : Fin J, (1 / 4 : ℝ) ^ j.val * B :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hstep _) (by positivity)
    _ = (∑ j : Fin J, (1 / 4 : ℝ) ^ j.val) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (4 / 3 : ℝ) * B := mul_le_mul_of_nonneg_right (terminal_fan_coeff_sum_le J) hB
    _ = _ := by dsimp [B]; ring

theorem fullCoreTerminalWeight_eq_ite
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    letI := Classical.propDecidable;
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardCoreOuterWeight cap width n) z =
      if U.forwardCore cap width n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
      then ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z else 0 := by
  classical
  unfold ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight forwardCoreOuterWeight
  split_ifs <;> simp

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricTerminalDepthShiftCensus
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

open Filter

noncomputable section

theorem physical_terminal_depth_mark_le_cap_one_fan
    {Label : Type*} [Fintype Label] {root base shift : Label → ℕ} {K : ℕ}
    (hrootOdd : ∀ i, Odd (root i)) (hbase : ∀ i, 9 ≤ base i)
    (hroot : ∀ i, 16 ^ base i ≤ root i)
    (outerWeight : Label → ℝ) (hw : ∀ i, 0 ≤ outerWeight i)
    (psi : Label → ℕ → ℝ) (hpsi : ∀ i s, 0 ≤ psi i s)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ z : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) *
        g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) ≤
    ∑ z0 : NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1,
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z0 *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z0)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z0)) *
        ∑ j : Fin (K / 2 + 1), (1 / 4 : ℝ) ^ j.val *
          g (ndTerminalSourceFan j.val
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z0)) := by
  classical
  let f := ndPhysicalTerminalCompression (shift := shift) (K := K) hrootOdd hbase hroot
  let G : (NDGeom2PredictableRootSideBoundedOvershootIncidence Label root base shift 1 ×
      Fin (K / 2 + 1)) → ℝ := fun p =>
    (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight p.1 *
      psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel p.1)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth p.1)) *
      ((1 / 4 : ℝ) ^ p.2.val * g (ndTerminalSourceFan p.2.val
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource p.1)))
  have hG : ∀ p, 0 ≤ G p := by
    intro p
    exact mul_nonneg
      (mul_nonneg (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg
        outerWeight hw p.1) (hpsi _ _)) (mul_nonneg (by positivity) (hg _))
  calc
    _ = ∑ z, G (f z) := by
      apply Finset.sum_congr rfl
      intro z _
      have hs := physicalTerminalCompression_spec hrootOdd hbase hroot z
      have ht := physicalTerminalCompression_weighted_mark hrootOdd hbase hroot outerWeight g z
      dsimp only at hs ht
      dsimp only [G, f]
      calc
        _ = psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) *
            (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
              g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)) := by ring
        _ = _ := by rw [ht, hs.1, hs.2.1]; ring
    _ = ∑ p ∈ Finset.univ.image f, G p :=
      (Finset.sum_image fun z _ w _ h =>
        physicalTerminalCompression_injective hrootOdd hbase hroot h).symm
    _ ≤ ∑ p, G p := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun p _ _ => hG p)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro z0 _
      dsimp [G]
      rw [Finset.mul_sum]

theorem singleton_unit_terminal_depth_mark_le_physical
    {Label : Type*} [Fintype Label] [DecidableEq Label]
    (root shift : Label → ℕ) (b K : ℕ)
    (hrootOdd : ∀ i, Odd (root i)) (hb : 9 ≤ b)
    (hroot : ∀ i, 16 ^ b ≤ root i)
    (outerWeight : Label → ℝ) (hw : ∀ i, 0 ≤ outerWeight i)
    (psi : Label → ℕ → ℝ) (hpsi : ∀ i s, 0 ≤ psi i s)
    (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ i : Label, ∑ z : NDGeom2PredictableRootSideUnitChildIncidence
      ({i} : Finset Label) root b (shift i) K,
      ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z *
        psi i (ndGeom2PredictableRootSideUnitChildIncidenceDepth z) *
        g (ndGeom2PredictableRootSideUnitChildIncidenceSource z)) ≤
    ∑ z : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K,
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
        psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
          (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) *
        g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
  classical
  let f := ndTerminalUnitPhysicalMap root shift b K
  let G : NDGeom2PredictableRootSideBoundedOvershootIncidence
      Label root (fun _ => b) shift K → ℝ := fun z =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight outerWeight z *
      psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z)
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z) *
      g (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z)
  have hG : ∀ z, 0 ≤ G z := fun z =>
    mul_nonneg (mul_nonneg (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg
      outerWeight hw z) (hpsi _ _)) (hg _)
  calc
    _ = ∑ z : Σ i : Label, NDGeom2PredictableRootSideUnitChildIncidence
        ({i} : Finset Label) root b (shift i) K,
        ndGeom2PredictableRootSideUnitChildIncidenceWeight outerWeight z.2 *
          psi z.1 (ndGeom2PredictableRootSideUnitChildIncidenceDepth z.2) *
          g (ndGeom2PredictableRootSideUnitChildIncidenceSource z.2) :=
      (Fintype.sum_sigma _).symm
    _ = ∑ z, G (f z) := by
      apply Finset.sum_congr rfl
      intro z _
      have h := terminalUnitPhysicalMap_spec root shift b K z
      dsimp [G, f]
      rw [h.1, h.2.1, h.2.2.2.1, h.2.2.2.2]
    _ = ∑ z ∈ Finset.univ.image f, G z :=
      (Finset.sum_image fun z _ w _ h =>
        terminalUnitPhysicalMap_injective hrootOdd hb hroot h).symm
    _ ≤ ∑ z, G z := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun z _ _ => hG z)

def ndTerminalDepthShiftIndicator (b a s : ℕ) : ℝ := by
  classical
  exact if ndTerminalDepthShiftGood b a s then 1 else 0

theorem terminalDepthShiftIndicator_nonneg (b a s : ℕ) :
    0 ≤ ndTerminalDepthShiftIndicator b a s := by
  unfold ndTerminalDepthShiftIndicator
  split_ifs <;> norm_num

theorem terminalDepthShiftIndicator_le_one (b a s : ℕ) :
    ndTerminalDepthShiftIndicator b a s ≤ 1 := by
  unfold ndTerminalDepthShiftIndicator
  split_ifs <;> norm_num

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

private theorem core_outer_nonneg
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ) (i : (U.forwardIterate cap n).state.Label) :
    0 ≤ U.forwardCoreOuterWeight cap width n i := by
  unfold forwardCoreOuterWeight
  split_ifs
  · exact (U.forwardIterate cap n).state.weight_nonneg i
  · exact le_rfl

def fullGoodCoreTerminalWeight (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) : ℝ :=
  ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight (U.forwardCoreOuterWeight cap width n) z *
    ndTerminalDepthShiftIndicator (U.forwardIterate cap n).floor
      (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
      (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)

theorem fullGoodCoreTerminalWeight_nonneg
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) : 0 ≤ U.fullGoodCoreTerminalWeight cap width n shift K z :=
  mul_nonneg (ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
    (U.core_outer_nonneg cap width n) z) (terminalDepthShiftIndicator_nonneg _ _ _)

theorem fullGoodCoreTerminalWeight_le_original
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (z : U.FullTerminalAt cap n shift K) :
    U.fullGoodCoreTerminalWeight cap width n shift K z ≤
      ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
        (U.forwardIterate cap n).state.outerWeight z := by
  have hw := ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
    (U.core_outer_nonneg cap width n) z
  apply (mul_le_mul_of_nonneg_left (terminalDepthShiftIndicator_le_one _ _ _) hw).trans
  rw [mul_one, U.fullCoreTerminalWeight_eq_ite]
  split_ifs
  · exact le_rfl
  · exact ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
      (U.forwardIterate cap n).state.weight_nonneg z

def fullGoodCoreTerminalMass (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ) : ℝ := by
  classical
  letI := (U.forwardIterate cap n).state.labelFintype
  exact ∑ z : U.FullTerminalAt cap n shift K, U.fullGoodCoreTerminalWeight cap width n shift K z

def fullGoodCoreTerminalSources (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ) : Finset ℕ := by
  classical
  letI := (U.forwardIterate cap n).state.labelFintype
  exact (Finset.univ.filter fun z : U.FullTerminalAt cap n shift K =>
    U.forwardCore cap width n (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z) ∧
      ndTerminalDepthShiftGood (U.forwardIterate cap n).floor
        (shift (ndGeom2PredictableRootSideBoundedOvershootIncidenceLabel z))
        (ndGeom2PredictableRootSideBoundedOvershootIncidenceDepth z)).image
    ndGeom2PredictableRootSideBoundedOvershootIncidenceSource

theorem fullGoodCoreTerminalSources_subset_fullTerminalSources
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ) :
    U.fullGoodCoreTerminalSources cap width n shift K ⊆ U.fullTerminalSources cap n shift K := by
  classical
  exact Finset.image_mono _ (Finset.filter_subset _ _)

theorem forwardGoodDepthShiftUnitMass_le_full_cap_one_fan
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    let V := U.forwardIterate cap n;
    letI := V.state.labelFintype;
    U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi ≤
      ∑ z : V.FullTerminalIncidence X hX hi,
        U.fullGoodCoreTerminalWeight cap width n (V.fullTerminalShift X hX hi) 1 z *
          ∑ j : Fin (K / 2 + 1), (1 / 4 : ℝ) ^ j.val *
            ndSyracuseUnitReferenceDensity k
              (ndTerminalSourceFan j.val
                (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) : ZMod (3 ^ k)) := by
  classical
  let V := U.forwardIterate cap n
  let := V.state.labelFintype
  let g := fun x : ℕ => ndSyracuseUnitReferenceDensity k (x : ZMod (3 ^ k))
  let psi := fun i s => ndTerminalDepthShiftIndicator V.floor (V.fullTerminalShift X hX hi i) s
  have hg : ∀ x, 0 ≤ g x := by intro x; exact ndSyracuseUnitReferenceDensity_nonneg _ _
  have hp : ∀ i s, 0 ≤ psi i s := fun _ _ => terminalDepthShiftIndicator_nonneg _ _ _
  have hr : ∀ i, 16 ^ V.floor ≤ V.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (V.floor_le_base i)).trans (V.state.rootLower i)
  have h := (singleton_unit_terminal_depth_mark_le_physical V.state.root
    (V.fullTerminalShift X hX hi) V.floor K V.state.root_odd
    (by have := V.floor_twoHundred; omega) hr
    (U.forwardCoreOuterWeight cap width n) (U.core_outer_nonneg cap width n) psi hp g hg).trans
    (physical_terminal_depth_mark_le_cap_one_fan V.state.root_odd
      (fun _ => by have := V.floor_twoHundred; omega) hr
      (U.forwardCoreOuterWeight cap width n) (U.core_outer_nonneg cap width n) psi hp g hg)
  rw [U.forwardCoreTerminalGoodDepthShiftUnitMass_eq_sum]
  simpa only [ndGeom2PredictableRootSideUnitChildIncidence_rootSideWord_length,
    fullGoodCoreTerminalWeight, psi, ndTerminalDepthShiftIndicator, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, g] using h

theorem forwardGoodDepthShiftUnitMass_le_original
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n K k : ℕ) (X : ℝ) (hX : 0 < X)
    (hi : ∀ i : (U.forwardIterate cap n).state.Label,
      ndGeom2ShiftedWideSymmetricPhysicalIntervalMin (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i) < X ∧
      X ≤ ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.forwardIterate cap n).floor
        ((U.forwardIterate cap n).state.root i)) :
    U.forwardCoreTerminalGoodDepthShiftUnitMass cap width n K k X hX hi ≤
      U.forwardCoreTerminalUnitMass cap width n K k X hX hi := by
  apply sub_le_self
  classical
  unfold forwardCoreTerminalBadDepthShiftUnitMass
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (ndGeom2PredictableRootSideUnitChildIncidenceWeight_nonneg _
      (fun j _ => U.core_outer_nonneg cap width n j) z)
      (terminalDepthShiftBadFilter_nonneg _ _ _)) (ndSyracuseUnitReferenceDensity_nonneg _ _)

theorem fullGoodCoreTerminal_mass_mul_lower_le_frozenPotential_mul_card
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap width : ℕ → ℕ) (n : ℕ)
    (shift : (U.forwardIterate cap n).state.Label → ℕ) (K : ℕ)
    (hseedNeOne : ∀ i, U.state.root i ≠ 1)
    (hseedHitsOne : ∀ i, ∃ t : ℕ, (Tao.syracuse^[t]) (U.state.root i) = 1)
    (X : ℝ) (hX : 0 < X)
    (hsource : ∀ z : U.FullTerminalAt cap n shift K,
      X ≤ (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z : ℝ)) :
    X * U.fullGoodCoreTerminalMass cap width n shift K ≤
      U.parentSourcePotential * (U.fullGoodCoreTerminalSources cap width n shift K).card := by
  classical
  let := (U.forwardIterate cap n).state.labelFintype
  let S := U.fullGoodCoreTerminalSources cap width n shift K
  let psi := fun x : ℕ => if x ∈ S then (1 : ℝ) else 0
  let W := fun z : U.FullTerminalAt cap n shift K =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight
      (U.forwardIterate cap n).state.outerWeight z
  have hW : ∀ z, 0 ≤ W z := fun z =>
    ndGeom2PredictableRootSideBoundedOvershootIncidenceWeight_nonneg _
      (U.forwardIterate cap n).state.weight_nonneg z
  have hp : ∀ x, 0 ≤ psi x := by intro x; dsimp [psi]; split_ifs <;> norm_num
  have hm : U.fullGoodCoreTerminalMass cap width n shift K ≤
      ∑ z, W z * psi (ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z) := by
    apply Finset.sum_le_sum
    intro z _
    unfold fullGoodCoreTerminalWeight
    rw [U.fullCoreTerminalWeight_eq_ite]
    unfold ndTerminalDepthShiftIndicator
    split_ifs with hc hg hg
    · have hs : ndGeom2PredictableRootSideBoundedOvershootIncidenceSource z ∈ S :=
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hg⟩, rfl⟩
      simp only [psi, ite_eq_left hs, mul_one]
      exact le_rfl
    all_goals simpa only [mul_zero, zero_mul] using mul_nonneg (hW z) (hp _)
  have hsum : (∑ x ∈ U.fullTerminalSources cap n shift K, psi x) = (S.card : ℝ) := by
    calc
      _ = ∑ x ∈ S, psi x := by
        symm
        apply Finset.sum_subset (U.fullGoodCoreTerminalSources_subset_fullTerminalSources cap width n shift K)
        intro x _ hx
        simp only [psi, S, ite_eq_right hx]
      _ = _ := by simp [psi]
  have hc := U.fullTerminal_weighted_source_charge cap n shift K hseedNeOne hseedHitsOne
    X hX hsource psi hp
  rw [hsum] at hc
  have h := hm.trans hc
  rw [div_mul_eq_mul_div] at h
  exact (by simpa only [mul_comm X] using (le_div_iff₀ hX).mp h)

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.Geom2ShiftedWideSymmetricExplicitConductor
section
namespace Erdos1135.ND.PositiveDensity

noncomputable section

def ndExplicitQuadraticMixingAt (Cmix : ℝ) (m : ℕ) : Prop :=
  ∀ k : ℕ, ∀ hmk : m ≤ k,
    ndTernaryUniformMean k (fun y => |ndSyracuseUnitReferenceDensity k y -
      ndSyracuseUnitReferenceDensity m (Tao.taoZModThreeProjection hmk y)|) ≤
        Cmix / (m : ℝ) ^ 2

theorem explicitConductor_error_le_half {P Cmix a : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hsquare : 88 * P * Cmix ≤ a * (m : ℝ) ^ 2) :
    44 * P * (Cmix / (m : ℝ) ^ 2) ≤ a / 2 := by
  have hmPos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)).2
  linarith only [hsquare]

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.PredecessorAnalyticSupport
section
/-
Copyright (c) 2026 Lech Mazur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Analytic estimates used by the general-target predecessor theorem. -/

namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem self_le_ndA5PreviousPhysicalCollapseSource (m : ℕ) :
    m ≤ ndA5PreviousPhysicalCollapseSource m := by
  induction m with
  | zero => simp [ndA5PreviousPhysicalCollapseSource]
  | succ m ih =>
      rw [ndA5PreviousPhysicalCollapseSource_succ]
      omega

theorem unitReferenceDensity_finite_upper (m : ℕ) (y : ZMod (3 ^ m)) :
    ndSyracuseUnitReferenceDensity m y ≤ (2 / 3 : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
  have h := Finset.single_le_sum (f := ndSyracuseUnitReferenceDensity m)
    (fun z _ => ndSyracuseUnitReferenceDensity_nonneg m z) (Finset.mem_univ y)
  have hm := unitReferenceDensity_fullMean_eq m
  unfold ndTernaryUniformMean ndTernaryUniformScale at hm
  have hsum : (∑ z, ndSyracuseUnitReferenceDensity m z) =
      (2 / 3 : ℝ) * ((3 ^ m : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((3 ^ m : ℕ) : ℝ) := by positivity
    field_simp at hm
    nlinarith
  exact h.trans_eq hsum

theorem explicitMixing_quadratic {C : ℝ} (hC : 0 ≤ C)
    (hmix : Tao.syracFineScaleMixingAt 6 C) {m : ℕ} (hm : 1 ≤ m) :
    ndExplicitQuadraticMixingAt C m := by
  intro k hmk
  rw [unitReferenceDensity_fullL1_eq_twoThirds_oscillation hmk]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 :=
    pow_le_pow_right₀ hmR (by decide)
  calc
    _ ≤ (2 / 3 : ℝ) * (C / (m : ℝ) ^ 6) :=
      mul_le_mul_of_nonneg_left (hmix k m hm hmk) (by norm_num)
    _ ≤ C / (m : ℝ) ^ 6 := mul_le_of_le_one_left (by positivity) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left hC (by positivity) hpow

def ndExplicitRootIntervalHeight (b L M N : ℕ) : ℕ :=
  2 ^ ((2 * N + 4) * b * 2 ^ N + N * (L * (N + 1) + 1)) * M

namespace NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

theorem explicitConductor_quarter_room
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (m n : ℕ) (hn : 2 * m ≤ n) :
    m ≤ (U.forwardIterate cap n).floor / 4 ∧
      (U.forwardIterate cap n).floor / 4 ≤ (U.forwardIterate cap n).floor := by
  have hf : U.floor + 2 * n ≤ (U.forwardIterate cap n).floor := by
    have h := U.floor_add_two_mul_le_geometricIntervalStoppedIterate_floor cap 0 n
    rw [U.geometricIntervalStoppedIterate_floor_eq_iterate cap 0 n] at h
    simpa only [U.forwardIterate_eq_iterate cap n] using h
  constructor
  · omega
  · exact Nat.div_le_self _ _

theorem iterate_floor_le_explicit_twoPow
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState) (cap : ℕ → ℕ) (n : ℕ) :
    (U.iterate cap n).floor ≤ U.floor * 2 ^ n := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    change (U.iterate cap n).floor + (U.iterate cap n).floor / 100 ≤ _
    have hd := Nat.div_le_self (U.iterate cap n).floor 100
    rw [pow_succ]
    nlinarith

theorem next_root_le_explicit_twoPow
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (K : ℕ) (z : (U.next K).state.Label) :
    (U.next K).state.root z ≤ 2 ^ (K + 1 + 2 * U.floor) *
      U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) := by
  have hlower : ∀ i, 16 ^ U.floor ≤ U.state.root i := fun i =>
    (Nat.pow_le_pow_right (by norm_num) (U.floor_le_base i)).trans (U.state.rootLower i)
  have h := ndGeom2PredictableRootSideUnitChildIncidence_threePow_mul_source_le_twoPow_capSucc_mul_fourPow_mul_parent
    U.state.root_odd (by have h := U.floor_twoHundred; omega) hlower z
  calc
    _ ≤ 3 ^ U.floor * (U.next K).state.root z := by
      have hp : 1 ≤ 3 ^ U.floor := one_le_pow₀ (by decide)
      simpa only [one_mul] using Nat.mul_le_mul_right ((U.next K).state.root z) hp
    _ ≤ 2 ^ (K + 1) * 4 ^ U.floor *
        U.state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) := h
    _ = _ := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]

theorem iterate_root_le_explicit_twoPow
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (L M : ℕ) (hcap : ∀ n, cap n ≤ L * (n + 1))
    (hroot : ∀ i, U.state.root i ≤ M) (n : ℕ) :
    ∀ i : (U.iterate cap n).state.Label,
      (U.iterate cap n).state.root i ≤
        2 ^ (n * (L * (n + 1) + 1 + 2 * U.floor * 2 ^ n)) * M := by
  induction n with
  | zero => simpa [iterate] using hroot
  | succ n ih =>
    intro z
    have hf := U.iterate_floor_le_explicit_twoPow cap n
    have hc := hcap n
    have hexp : cap n + 1 + 2 * (U.iterate cap n).floor +
        n * (L * (n + 1) + 1 + 2 * U.floor * 2 ^ n) ≤
        (n + 1) * (L * (n + 1 + 1) + 1 + 2 * U.floor * 2 ^ (n + 1)) := by
      rw [pow_succ]
      nlinarith
    calc
      _ ≤ 2 ^ (cap n + 1 + 2 * (U.iterate cap n).floor) *
          (U.iterate cap n).state.root (ndGeom2PredictableRootSideUnitChildIncidenceLabel z) :=
        (U.iterate cap n).next_root_le_explicit_twoPow (cap n) z
      _ ≤ 2 ^ (cap n + 1 + 2 * (U.iterate cap n).floor) *
          (2 ^ (n * (L * (n + 1) + 1 + 2 * U.floor * 2 ^ n)) * M) :=
        Nat.mul_le_mul_left _ (ih _)
      _ = 2 ^ (cap n + 1 + 2 * (U.iterate cap n).floor +
          n * (L * (n + 1) + 1 + 2 * U.floor * 2 ^ n)) * M := by rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) hexp)

theorem physicalIntervalMax_le_explicit_twoPow {b root : ℕ} (hb : 200 ≤ b) :
    ndGeom2ShiftedWideSymmetricPhysicalIntervalMax b root ≤ ((2 ^ (4 * b) * root : ℕ) : ℝ) := by
  have hrad := ten_mul_ndGeom2ShiftedWideSymmetricShiftRadius_le_three_mul_add_five hb
  have hr : ndGeom2ShiftedWideSymmetricShiftRadius b ≤ b := by omega
  unfold ndGeom2ShiftedWideSymmetricPhysicalIntervalMax ndGeom2ShiftedWideSymmetricPhysicalLowerScale
  have hden : (1 : ℝ) ≤ ((4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ 4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b by
      have hp : 0 < 4 * 2 ^ ndGeom2ShiftedWideSymmetricShiftRadius b * 3 ^ b := by positivity
      omega)
  apply le_trans (div_le_self (by positivity) hden)
  exact_mod_cast (show 2 ^ (2 * ndGeom2ShiftedWideSymmetricShiftRadius b) * 4 ^ b * root ≤
      2 ^ (4 * b) * root by
    apply Nat.mul_le_mul_right
    calc
      _ = 2 ^ (2 * ndGeom2ShiftedWideSymmetricShiftRadius b + 2 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega))

theorem iterate_physicalIntervalMax_le_explicit
    (U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState)
    (cap : ℕ → ℕ) (L M : ℕ) (hcap : ∀ n, cap n ≤ L * (n + 1))
    (hroot : ∀ i, U.state.root i ≤ M) (n : ℕ) (i : (U.iterate cap n).state.Label) :
    ndGeom2ShiftedWideSymmetricPhysicalIntervalMax (U.iterate cap n).floor
      ((U.iterate cap n).state.root i) ≤
      ((2 ^ ((2 * n + 4) * U.floor * 2 ^ n + n * (L * (n + 1) + 1)) * M : ℕ) : ℝ) := by
  have hf := U.iterate_floor_le_explicit_twoPow cap n
  have hr := U.iterate_root_le_explicit_twoPow cap L M hcap hroot n i
  apply le_trans (physicalIntervalMax_le_explicit_twoPow (U.iterate cap n).floor_twoHundred)
  exact_mod_cast (show 2 ^ (4 * (U.iterate cap n).floor) * (U.iterate cap n).state.root i ≤ _ by
    calc
      _ ≤ 2 ^ (4 * (U.iterate cap n).floor) *
          (2 ^ (n * (L * (n + 1) + 1 + 2 * U.floor * 2 ^ n)) * M) := Nat.mul_le_mul_left _ hr
      _ = 2 ^ (4 * (U.iterate cap n).floor + n * (L * (n + 1) + 1 + 2 * U.floor * 2 ^ n)) * M := by
        rw [pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) (by nlinarith)))

end NDGeom2ShiftedWideSymmetricRootSideUniformFloorState

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.GeneralTargetResidueCoverage
section
namespace Erdos1135.ND.PositiveDensity

def ndGeneralTargetRoot (r k : ℕ) : ℕ :=
  (3 * r + 1) * ndA5PreviousPhysicalCollapseSource k + r

theorem generalTargetRoot_cleared (r k : ℕ) :
    3 * ndGeneralTargetRoot r k + 1 = 4 ^ k * (3 * r + 1) := by
  have h := three_mul_ndA5PreviousPhysicalCollapseSource_add_one k
  unfold ndGeneralTargetRoot
  nlinarith

theorem generalTargetRoot_ge_index (r k : ℕ) : k ≤ ndGeneralTargetRoot r k := by
  have h := self_le_ndA5PreviousPhysicalCollapseSource k
  unfold ndGeneralTargetRoot
  nlinarith

theorem generalTargetRoot_odd (r k : ℕ) (hk : 0 < k) : Odd (ndGeneralTargetRoot r k) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hc := three_mul_ndA5PreviousPhysicalCollapseSource_add_one (j + 1)
  have hform : ndGeneralTargetRoot r (j + 1) =
      4 ^ (j + 1) * r + ndA5PreviousPhysicalCollapseSource (j + 1) := by
    unfold ndGeneralTargetRoot
    nlinarith
  obtain ⟨t, ht⟩ := ndA5PreviousPhysicalCollapseSource_odd j
  refine ⟨2 * 4 ^ j * r + t, ?_⟩
  rw [hform, pow_succ, ht]
  ring

theorem generalTargetRoot_residue_injective (r q : ℕ) :
    Function.Injective (fun m : Fin (3 ^ q) =>
      (⟨ndGeneralTargetRoot r m % 3 ^ q, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ q))) := by
  intro m n he
  have hmod : Nat.ModEq (3 ^ q) (ndGeneralTargetRoot r m) (ndGeneralTargetRoot r n) :=
    congrArg Fin.val he
  have hc : Nat.Coprime (3 ^ q) (3 * r + 1) := by
    apply Nat.Coprime.pow_left
    simpa only [Nat.add_comm] using (Nat.coprime_add_mul_left_right 3 1 r).mpr
      (Nat.coprime_one_right 3)
  have hm : Nat.ModEq (3 ^ q) (ndA5PreviousPhysicalCollapseSource m)
      (ndA5PreviousPhysicalCollapseSource n) :=
    Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' r hmod)
  exact ndCollapseSource_residue_injective q (Fin.ext hm)

theorem generalTargetRoot_residue_surjective (r q : ℕ) :
    Function.Surjective (fun m : Fin (3 ^ q) =>
      (⟨ndGeneralTargetRoot r m % 3 ^ q, Nat.mod_lt _ (by positivity)⟩ : Fin (3 ^ q))) :=
  Finite.surjective_of_injective (generalTargetRoot_residue_injective r q)

theorem generalTargetRoot_modEq_of_period (r q m t : ℕ) :
    Nat.ModEq (3 ^ q) (ndGeneralTargetRoot r m)
      (ndGeneralTargetRoot r (m + t * 3 ^ q)) := by
  have h := (ndCollapseSource_modEq_of_add_iff q m (t * 3 ^ q)).2
    (Nat.dvd_mul_left _ _)
  exact (h.mul_left (3 * r + 1)).add_right r

theorem exists_generalTargetRoot_start {a : ℕ} (_ha : 0 < a) (hthree : ¬ 3 ∣ a) :
    ∃ r e : ℕ, 0 < e ∧ 3 * r + 1 = 2 ^ e * a := by
  have hmod : a % 3 = 1 ∨ a % 3 = 2 := by
    have hlt := Nat.mod_lt a (by norm_num : 0 < 3)
    have hn : a % 3 ≠ 0 := by simpa only [Nat.dvd_iff_mod_eq_zero] using hthree
    omega
  rcases hmod with h | h
  · refine ⟨(4 * a) / 3, 2, by norm_num, ?_⟩
    have hm : (4 * a) % 3 = 1 := by simp [Nat.mul_mod, h]
    norm_num
    omega
  · refine ⟨(2 * a) / 3, 1, by norm_num, ?_⟩
    have hm : (2 * a) % 3 = 1 := by simp [Nat.mul_mod, h]
    norm_num
    omega

theorem generalTargetRoot_reaches {a r e k : ℕ}
    (hstart : 3 * r + 1 = 2 ^ e * a) (hk : 0 < k) :
    Erdos1135.Reaches (ndGeneralTargetRoot r k) a := by
  have ho := generalTargetRoot_odd r k hk
  have hc : 3 * ndGeneralTargetRoot r k + 1 = 2 ^ (2 * k + e) * a := by
    rw [generalTargetRoot_cleared, hstart, pow_add, pow_mul]
    norm_num
    ring
  refine ⟨2 * k + e + 1, ?_⟩
  rw [Function.iterate_add_apply, Function.iterate_one,
    Erdos1135.collatzStep_eq_three_mul_add_one_of_not_even (Nat.not_even_iff_odd.mpr ho), hc]
  exact Tao.collatz_iterate_powTwo_mul (2 * k + e) a

theorem generalTargetRoot_syracuse (r k : ℕ) :
    Tao.syracuse (ndGeneralTargetRoot r k) = Tao.syracuse r := by
  rw [Tao.syracuse_eq_ordCompl_two, generalTargetRoot_cleared,
    show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  exact Nat.ordCompl_self_pow_mul (3 * r + 1) (2 * k) Nat.prime_two

theorem exists_large_nonreturning_predecessor_in_residue
    {a : ℕ} (ha : 0 < a) (hthree : ¬ 3 ∣ a)
    (q X : ℕ) (y : Fin (3 ^ q)) :
    ∃ R : ℕ, X < R ∧ Odd R ∧ Erdos1135.Reaches R a ∧ R % 3 ^ q = y ∧
      ∀ k : ℕ, 0 < k → (Tao.syracuse^[k]) R ≠ R := by
  obtain ⟨r, e, he, hstart⟩ := exists_generalTargetRoot_start ha hthree
  obtain ⟨B, hB⟩ := exists_bound_predecessor_no_return Tao.syracuse (Tao.syracuse r)
  obtain ⟨m, hm⟩ := generalTargetRoot_residue_surjective r q y
  let k := (m : ℕ) + (max B X + 1) * 3 ^ q
  have hk : max B X < k := by
    have hq : 1 ≤ 3 ^ q := by
      have hp : 0 < 3 ^ q := by positivity
      omega
    have h := Nat.mul_le_mul_left (max B X + 1) hq
    dsimp only [k]
    omega
  have hR := hk.trans_le (generalTargetRoot_ge_index r k)
  have hmod := generalTargetRoot_modEq_of_period r q m (max B X + 1)
  change ndGeneralTargetRoot r m % 3 ^ q = ndGeneralTargetRoot r k % 3 ^ q at hmod
  have hy : ndGeneralTargetRoot r k % 3 ^ q = y :=
    hmod.symm.trans (congrArg Fin.val hm)
  refine ⟨ndGeneralTargetRoot r k, (le_max_right B X).trans_lt hR,
    generalTargetRoot_odd r k (by omega), generalTargetRoot_reaches hstart (by omega), hy, ?_⟩
  exact hB _ ((le_max_left B X).trans_lt hR)
    ⟨1, by simpa using generalTargetRoot_syracuse r k⟩

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitPolynomialGeometricTail
section
namespace Erdos1135.ND.PositiveDensity

open scoped BigOperators

noncomputable section

theorem polynomialGeometric_moment_le (d : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * r ^ n) ∧
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * r ^ n) ≤
        (d.factorial : ℝ) / (1 - r) ^ (d + 1) := by
  have hr : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hbound (n : ℕ) :
      ((n + 1 : ℕ) : ℝ) ^ d * r ^ n ≤
        (d.factorial : ℝ) * ((n + d).choose d : ℝ) * r ^ n := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 _)
    exact_mod_cast (show (n + 1) ^ d ≤ d.factorial * (n + d).choose d by
      rw [← Nat.ascFactorial_eq_factorial_mul_choose]
      exact Nat.pow_succ_le_ascFactorial (n + 1) d)
  have hs := (summable_choose_mul_geometric_of_norm_lt_one d hr).mul_left
    (d.factorial : ℝ)
  have hf : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * r ^ n) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hbound
      (by simpa only [mul_assoc] using hs)
  refine ⟨hf, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, (d.factorial : ℝ) * (((n + d).choose d : ℝ) * r ^ n) :=
      hf.tsum_le_tsum (fun n => by simpa only [mul_assoc] using hbound n) hs
    _ = _ := by rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one d hr]; ring

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalGeom4Moment
section
namespace Erdos1135.ND.PositiveDensity

open Tao

open scoped BigOperators

noncomputable section

theorem explicitRenewal_geom4_moment (A : ℕ) :
    taoSection7Geom4PolynomialMoment A ≤ (A.factorial : ℝ) * 4 ^ A := by
  have hmoment := (polynomialGeometric_moment_le A
    (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)).2
  have heq : taoSection7Geom4PolynomialMoment A = (1 / 4 : ℝ) *
      ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ A * (3 / 4 : ℝ) ^ k := by
    unfold taoSection7Geom4PolynomialMoment
    rw [← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [Equiv.pnatEquivNat_symm_apply]
    have hmass : (geom4PNat k.succPNat).toReal = (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := by
      simpa using geom4PNat_apply_nat_succ_toReal k
    rw [hmass]
    have hk : ((k.succPNat : ℕ+) : ℕ) = k + 1 := rfl
    rw [hk]
    ring
  rw [heq]
  apply (mul_le_mul_of_nonneg_left hmoment (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans
  apply le_of_eq
  norm_num only [show (1 - (3 / 4 : ℝ)) = 1 / 4 by norm_num]
  rw [div_pow, one_pow, pow_succ]
  field_simp

theorem explicitRenewal_geom4_moment_pow (A : ℕ) :
    taoSection7Geom4PolynomialMoment A ≤ (4 * (A : ℝ)) ^ A := by
  have hfact : (A.factorial : ℝ) ≤ (A : ℝ) ^ A := by
    exact_mod_cast Nat.factorial_le_pow A
  calc
    _ ≤ (A.factorial : ℝ) * 4 ^ A := explicitRenewal_geom4_moment A
    _ ≤ (A : ℝ) ^ A * 4 ^ A := mul_le_mul_of_nonneg_right hfact (by positivity)
    _ = _ := by rw [mul_pow]; ring

end

end Erdos1135.ND.PositiveDensity
end

-- Upstream module Erdos1135.ND.PositiveDensity.ExplicitCanonicalFirstPassagePointwise
section
namespace Erdos1135.ND.PositiveDensity

open Tao Tao.TaoSection7Lemma77

open scoped BigOperators

noncomputable section

theorem explicitRenewal_log_bounds :
    (1 / 21 : ℝ) ≤ Real.log (21 / 20 : ℝ) ∧
      Real.log (21 / 20 : ℝ) ≤ 1 / 20 := by
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
    norm_num at h ⊢
    linarith
  · have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 21 / 20)
    norm_num at h ⊢
    exact h

theorem explicitRenewal_exp_neg_le {delta : ℝ} (hdelta : 1 / 42 ≤ delta) :
    Real.exp (-delta) ≤ (42 / 43 : ℝ) := by
  rw [Real.exp_neg]
  rw [← one_div]
  apply (div_le_iff₀ (Real.exp_pos delta)).mpr
  have h := Real.add_one_le_exp delta
  nlinarith

theorem explicitRenewal_exp_neg_mul_le {delta : ℝ} (hdelta : 1 / 42 ≤ delta)
    (n : ℕ) : Real.exp (-(delta * (n : ℝ))) ≤ (42 / 43 : ℝ) ^ n := by
  rw [show -(delta * (n : ℝ)) = (n : ℝ) * (-delta) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (explicitRenewal_exp_neg_le hdelta) n

theorem explicitRenewal_shifted_exp_tsum_le {delta : ℝ}
    (hdelta : 1 / 42 ≤ delta) :
    (∑' q : ℕ, Real.exp (-(delta * ((q + 1 : ℕ) : ℝ)))) ≤ 43 := by
  have hd : 0 < delta := by linarith
  have hs : Summable (fun q : ℕ => Real.exp (-(delta * ((q + 1 : ℕ) : ℝ)))) := by
    simpa [Function.comp_def, Nat.succ_eq_add_one] using
      (lemma77ExpNegMulNat_summable hd).comp_injective Nat.succ_injective
  obtain ⟨hg, hb⟩ := polynomialGeometric_moment_le 0
    (by norm_num : (0 : ℝ) ≤ 42 / 43) (by norm_num : (42 / 43 : ℝ) < 1)
  simp only [pow_zero, one_mul] at hg hb
  have hpoint (q : ℕ) : Real.exp (-(delta * ((q + 1 : ℕ) : ℝ))) ≤
      (42 / 43 : ℝ) ^ q := by
    apply le_trans (b := Real.exp (-(delta * (q : ℝ)))) _
      (explicitRenewal_exp_neg_mul_le hdelta q)
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith
  exact (hs.tsum_le_tsum hpoint hg).trans (by norm_num at hb ⊢; exact hb)

theorem explicitRenewal_heightScaleConvolution_le {delta : ℝ}
    (hdelta : 1 / 42 ≤ delta) (s : ℕ) :
    (∑ lp ∈ Finset.range (s + 1),
      Real.exp (-(delta * (lp : ℝ))) *
        ((1 + ((s - lp : ℕ) : ℝ)) ^ (-(1 / 2 : ℝ)))) ≤
      (43 : ℝ) ^ 2 * ((1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))) := by
  let H : ℝ := (1 + (s : ℝ)) ^ (-(1 / 2 : ℝ))
  have hH : 0 ≤ H := Real.rpow_nonneg (by positivity) _
  obtain ⟨hs, hb⟩ := polynomialGeometric_moment_le 1
    (by norm_num : (0 : ℝ) ≤ 42 / 43) (by norm_num : (42 / 43 : ℝ) < 1)
  simp only [pow_one] at hs hb
  have hsum : (∑ lp ∈ Finset.range (s + 1),
      ((lp + 1 : ℕ) : ℝ) * (42 / 43 : ℝ) ^ lp) ≤ (43 : ℝ) ^ 2 := by
    exact (hs.sum_le_tsum (Finset.range (s + 1)) (by intro i _; positivity)).trans
      (by norm_num at hb ⊢; exact hb)
  calc
    _ ≤ ∑ lp ∈ Finset.range (s + 1),
        (((lp + 1 : ℕ) : ℝ) * (42 / 43 : ℝ) ^ lp) * H := by
      apply Finset.sum_le_sum
      intro lp hlp
      have hscale := lemma77VerticalSmoothing733_heightScaleTerm_le s lp
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hlp))
      calc
        _ ≤ Real.exp (-(delta * (lp : ℝ))) * ((1 + (lp : ℝ)) * H) :=
          mul_le_mul_of_nonneg_left hscale (Real.exp_pos _).le
        _ ≤ (42 / 43 : ℝ) ^ lp * ((1 + (lp : ℝ)) * H) :=
          mul_le_mul_of_nonneg_right (explicitRenewal_exp_neg_mul_le hdelta lp)
            (mul_nonneg (by positivity) hH)
        _ = _ := by push_cast; ring
    _ = (∑ lp ∈ Finset.range (s + 1),
        ((lp + 1 : ℕ) : ℝ) * (42 / 43 : ℝ) ^ lp) * H := by rw [Finset.sum_mul]
    _ ≤ (43 : ℝ) ^ 2 * H := mul_le_mul_of_nonneg_right hsum hH

theorem explicitRenewal_verticalSmoothing :
    Lemma77VerticalSmoothing733Input (1 / 2) 1 (Real.log (21 / 20 : ℝ))
      (43 ^ 2) (Real.log (21 / 20 : ℝ)) := by
  let alpha : ℝ := Real.log (21 / 20 : ℝ)
  have hlo : (1 / 21 : ℝ) ≤ alpha := explicitRenewal_log_bounds.1
  have hhi : alpha ≤ (1 / 20 : ℝ) := explicitRenewal_log_bounds.2
  have ha : 0 < alpha := by linarith
  refine ⟨⟨ha, by positivity, ha⟩, ?_⟩
  intro j s
  have hh := lemma77VerticalSmoothing733KernelSum_le_heightKernel_of_heightScale
    (C := (1 / 2 : ℝ)) (c := 1) (beta := alpha) (K := (43 : ℝ) ^ 2)
    (c33 := alpha) (by norm_num) (by norm_num) (by positivity) ha
    (by linarith) (by linarith) (by nlinarith [sq_nonneg (alpha - 1 / 20)])
    (by nlinarith [sq_nonneg (alpha - 1 / 20)])
    (explicitRenewal_heightScaleConvolution_le (by linarith : 1 / 42 ≤ alpha / 2)) j s
  convert hh using 1
  norm_num [alpha]

theorem explicitRenewal_horizontalConvolution :
    Lemma77HorizontalConvolution732Input (Real.log (21 / 20 : ℝ))
      (43 ^ 2) (Real.log (21 / 20 : ℝ)) (2 ^ 21) (1 / 128) := by
  let alpha : ℝ := Real.log (21 / 20 : ℝ)
  have hlo : (1 / 21 : ℝ) ≤ alpha := explicitRenewal_log_bounds.1
  have ha : 0 < alpha := by linarith
  have h2 : 2 * (1 / 128 : ℝ) ≤ alpha := by linarith
  have h4 : 4 * (1 / 128 : ℝ) ≤ alpha := by linarith
  refine ⟨⟨ha, by positivity, by norm_num⟩, ?_, ?_⟩
  · intro j s
    simpa [neg_mul] using lemma77HorizontalConvolution732Kernel_summable
      (C := (43 : ℝ) ^ 2) (by positivity) ha ha (by norm_num : (0 : ℝ) < 1 / 128)
      h2 h4 j s
  · intro j s
    have hA := explicitRenewal_shifted_exp_tsum_le (by linarith : 1 / 42 ≤ alpha)
    have hB := explicitRenewal_shifted_exp_tsum_le (by linarith : 1 / 42 ≤ alpha / 2)
    apply le_trans (lemma77HorizontalConvolution732KernelTsum_le_heightKernel
      (C := (43 : ℝ) ^ 2) (by positivity) ha ha (by norm_num : (0 : ℝ) < 1 / 128)
      h2 h4 j s)
    apply lemma77HeightPotentialKernel_const_mono
    norm_num at hA hB ⊢
    nlinarith

theorem explicitRenewal_endpointPMF_le
    (start : TaoSection7RenewalPoint) (s r : ℕ) (ell : ℤ) (hell : (s : ℤ) < ell) :
    lemma77CanonicalFirstPassageEndpointPMF start s (r, ell) ≤
      ENNReal.ofReal (lemma77PointwiseEndpointKernel
        ((1 / 128 : ℝ) ^ 2) (1 / 128) (15 * 2 ^ 21) (Real.log (21 / 20 : ℝ))
        s r (relativeVerticalOvershoot s ell)) := by
  let alpha : ℝ := Real.log (21 / 20 : ℝ)
  let hheight := lemma77HeightPotentialInput_oneHalf_one
  have h733 := explicitRenewal_verticalSmoothing
  have h732 := explicitRenewal_horizontalConvolution
  have htail : Lemma77TerminalHoldPointTailInput (15 : ℝ) alpha :=
    lemma77TerminalHoldPointTailInput_log_21_div_20
  have hcompat := lemma77TerminalExponentCompatible_of_gamma_eq_alpha
    (alpha := alpha) (beta := alpha) (gamma := alpha) rfl le_rfl
  have hcmp := lemma77ScaledEndpointAssemblyKernelComparisonInput_natural
    htail.constants.1 h732.constants.2.1 h732.constants.2.2 htail.constants.2.le
  let overshoot := relativeVerticalOvershoot s ell
  have hover : 0 ≤ overshoot := (relativeVerticalOvershoot_pos_of_lt hell).le
  calc
    _ ≤ ENNReal.ofReal (lemma77EndpointTerminalSplitMass start r s overshoot) :=
      lemma77CanonicalFirstPassageEndpointPMF_apply_le_ofReal_terminalSplitMass start s r ell
    _ ≤ ENNReal.ofReal (lemma77PointwiseEndpointKernel
        ((1 / 128 : ℝ) ^ 2) (1 / 128) (15 * 2 ^ 21) alpha s r overshoot) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ 15 * lemma77EndpointAssemblyMass alpha alpha alpha start (r : ℤ) s overshoot :=
          lemma77EndpointTerminalSplitMass_le_assembly_of_tail
            hheight h733 h732 htail hcompat start r s overshoot hover
        _ ≤ 15 * lemma77SignedPointwiseEndpointKernel (2 ^ 21) (1 / 128) alpha
            s (r : ℤ) overshoot :=
          mul_le_mul_of_nonneg_left
            (lemma77EndpointAssemblyMass_le_signedPointwiseKernel
              hheight h733 h732 start (r : ℤ) s overshoot) htail.constants.1
        _ ≤ _ := hcmp.scaled_signed_kernel_le_pointwise s r overshoot hover

end

end Erdos1135.ND.PositiveDensity
end
