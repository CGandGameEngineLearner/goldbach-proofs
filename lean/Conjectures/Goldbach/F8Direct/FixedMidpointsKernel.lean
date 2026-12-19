import Conjectures.Goldbach.F8Direct.FixedFastMul
import Conjectures.Goldbach.F8Direct.FixedExpKernel
import Conjectures.Goldbach.F8Direct.EMFrozenTail
import Conjectures.Goldbach.F8Direct.EMEndpointCorrections
import Conjectures.Goldbach.F8Direct.HorizontalFixedCorridor

namespace F8Direct.FixedMidpoints
open FixedPoint FixedFastMul

theorem add_div_le_of_scaled {D a e b : ℝ} (hD : 0 < D)
    (h : a + D * e ≤ D * b) : a / D + e ≤ b := by
  have hdiv : (a + D * e) / D ≤ b :=
    (div_le_iff₀ hD).2 (by simpa only [mul_comm D b] using h)
  have heq : (a + D * e) / D = a / D + e := by
    field_simp [hD.ne']
  rw [heq] at hdiv
  exact hdiv

theorem add_le_div_of_scaled {D a e b : ℝ} (hD : 0 < D)
    (h : D * a + D * e ≤ b) : a + e ≤ b / D := by
  have hmul : D * (a + e) ≤ b := by
    calc
      D * (a + e) = D * a + D * e := by ring
      _ ≤ b := h
  exact (le_div_iff₀ hD).2 (by simpa only [mul_comm D (a + e)] using hmul)

section
structure TermData where
  invSqrt : Bounds
  logB : Bounds
  cosB : Bounds
  uB : Bounds
  vB : Bounds
deriving DecidableEq

structure PairData where
  p1 : TermData
  p2 : TermData
deriving DecidableEq

abbrev GridAcc := List (Bounds × Bounds)

def zeroGridAcc : GridAcc := List.replicate 32 (⟨0, 0⟩, ⟨0, 0⟩)

def addTermGrid (t1 t2 : TermData) : Nat → Bounds → Bounds → GridAcc → GridAcc
  | 0, _, _, _ => []
  | _ + 1, _, _, [] => []
  | k + 1, w1, w2, (vAcc, dAcc) :: rest =>
    let re1 := mulBoundsE w1 t1.cosB
    let re2 := mulBoundsE w2 t2.cosB
    let vStep := addBoundsE re1 (negBoundsE re2)
    let d1 := negBoundsE (mulBoundsE t1.logB re1)
    let d2 := negBoundsE (mulBoundsE t2.logB re2)
    let dStep := addBoundsE d1 (negBoundsE d2)
    (addBoundsE vAcc vStep, addBoundsE dAcc dStep) ::
      addTermGrid t1 t2 k (mulBoundsE w1 t1.vB) (mulBoundsE w2 t2.vB) rest

def accumFrom : List PairData → GridAcc → GridAcc
  | [], acc => acc
  | p :: ps, acc =>
    let w1 := mulBoundsE p.p1.invSqrt p.p1.uB
    let w2 := mulBoundsE p.p2.invSqrt p.p2.uB
    accumFrom ps (addTermGrid p.p1 p.p2 32 w1 w2 acc)

def combineGrids : GridAcc → GridAcc → GridAcc
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (addBoundsE x.1 y.1, addBoundsE x.2 y.2) :: combineGrids xs ys

structure TailTermData where
  invSqrt : Bounds
  logB : Bounds
  cosB : Bounds
  sinB : Bounds
  uB : Bounds
  vB : Bounds
deriving DecidableEq

def tailGridAux (t1 t2 : TailTermData) (q1 q2 : FixedEndpoint.Box) : Nat → Bounds → Bounds → GridAcc
  | 0, _, _ => []
  | k + 1, w1, w2 =>
    let hp1 : FixedEndpoint.Box := ⟨mulBoundsE w1 t1.cosB, negBoundsE (mulBoundsE w1 t1.sinB)⟩
    let hp2 : FixedEndpoint.Box := ⟨mulBoundsE w2 t2.cosB, negBoundsE (mulBoundsE w2 t2.sinB)⟩
    let ft1 := boxMulE hp1 q1
    let ft2 := boxMulE hp2 q2
    let vStep := addBoundsE ft1.re (negBoundsE ft2.re)
    let d1 := negBoundsE (mulBoundsE t1.logB ft1.re)
    let d2 := negBoundsE (mulBoundsE t2.logB ft2.re)
    let dStep := addBoundsE d1 (negBoundsE d2)
    (vStep, dStep) :: tailGridAux t1 t2 q1 q2 k (mulBoundsE w1 t1.vB) (mulBoundsE w2 t2.vB)

def tailGrid (t1 t2 : TailTermData) (q1 q2 : FixedEndpoint.Box) : GridAcc :=
  tailGridAux t1 t2 q1 q2 32 (mulBoundsE t1.invSqrt t1.uB) (mulBoundsE t2.invSqrt t2.uB)

def checkCorridorRows : List (Int × Int) → GridAcc → Bool
  | [], [] => true
  | (low, slp) :: rs, (vB, dB) :: gs =>
    decide (low * 68000 ≤ vB.lo * 68000 - 9 * FixedConstants.scale ∧
      (-slp) * 17000 + 21 * FixedConstants.scale ≤ dB.lo * 17000 ∧
      dB.hi * 17000 + 21 * FixedConstants.scale ≤ slp * 17000) &&
    checkCorridorRows rs gs
  | _, _ => false
end

noncomputable section

def sigmaOf (j : Nat) : ℝ := 1 / 2 + (2 * (j : ℝ) + 1) * (3 / 256)

theorem sigmaOf_midpoint (j : Fin 32) : sigmaOf j.val = CorridorGrid.midpoint j := rfl

theorem wpow_zero {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ * Real.exp (-((3 / 256 : ℝ) * Real.log x)) = x ^ (-(sigmaOf 0)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hx.le, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx,
    ← Real.exp_add]
  congr 1
  dsimp [sigmaOf]
  ring

theorem wpow_succ {x : ℝ} (hx : 0 < x) (k : Nat) :
    x ^ (-(sigmaOf k)) * Real.exp (-((3 / 128 : ℝ) * Real.log x)) = x ^ (-(sigmaOf (k + 1))) := by
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx, ← Real.exp_add]
  congr 1
  dsimp [sigmaOf]
  push_cast
  ring

def TermValid (n : Nat) (t : TermData) : Prop :=
  0 < n ∧
  Contains FixedConstants.scale t.invSqrt (Real.sqrt (n : ℝ))⁻¹ ∧
  Contains FixedConstants.scale t.logB (Real.log (n : ℝ)) ∧
  Contains FixedConstants.scale t.cosB (Real.cos (1000 * Real.log (n : ℝ))) ∧
  Contains FixedConstants.scale t.uB (Real.exp (-((3 / 256 : ℝ) * Real.log (n : ℝ)))) ∧
  Contains FixedConstants.scale t.vB (Real.exp (-((3 / 128 : ℝ) * Real.log (n : ℝ))))

def PairValid (m : Nat) (p : PairData) : Prop :=
  TermValid (3 * m + 1) p.p1 ∧ TermValid (3 * m + 2) p.p2

def PairsValid (start : Nat) : List PairData → Prop
  | [] => True
  | p :: ps => PairValid start p ∧ PairsValid (start + 1) ps

def pairVal (m j : Nat) : ℝ :=
  (EM10.horizontalPower (3 * (m : ℝ) + 1) (sigmaOf j) -
    EM10.horizontalPower (3 * (m : ℝ) + 2) (sigmaOf j)).re

def pairD1 (m j : Nat) : ℝ :=
  (-((Real.log (3 * (m : ℝ) + 1) : ℝ) : ℂ) *
      EM10.horizontalPower (3 * (m : ℝ) + 1) (sigmaOf j) -
   -((Real.log (3 * (m : ℝ) + 2) : ℝ) : ℂ) *
      EM10.horizontalPower (3 * (m : ℝ) + 2) (sigmaOf j)).re

def gridValSum (start count j : Nat) : ℝ :=
  ((List.range' start count).map (fun m => pairVal m j)).sum

def gridD1Sum (start count j : Nat) : ℝ :=
  ((List.range' start count).map (fun m => pairD1 m j)).sum

theorem gridValSum_append (start a b j : Nat) :
    gridValSum start (a + b) j = gridValSum start a j + gridValSum (start + a) b j := by
  simp only [gridValSum, ← List.range'_append_1, List.map_append, List.sum_append]

theorem gridD1Sum_append (start a b j : Nat) :
    gridD1Sum start (a + b) j = gridD1Sum start a j + gridD1Sum (start + a) b j := by
  simp only [gridD1Sum, ← List.range'_append_1, List.map_append, List.sum_append]

theorem finiteCharacter_re_eq (j : Nat) :
    (EM10.finiteCharacter (sigmaOf j)).re = gridValSum 0 400 j := by
  unfold EM10.finiteCharacter gridValSum pairVal
  rw [← List.range_eq_range']
  have hr : ∀ n : Nat, ∀ f : Nat → ℂ,
      (∑ m ∈ Finset.range n, f m).re = ((List.range n).map (fun m => (f m).re)).sum := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.sum_range_succ, Complex.add_re, ih]
  rw [hr]

theorem finiteCharacterD1_re_eq (j : Nat) :
    (EM10.finiteCharacterD1 (sigmaOf j)).re = gridD1Sum 0 400 j := by
  unfold EM10.finiteCharacterD1 gridD1Sum pairD1
  rw [← List.range_eq_range']
  have hr : ∀ n : Nat, ∀ f : Nat → ℂ,
      (∑ m ∈ Finset.range n, f m).re = ((List.range n).map (fun m => (f m).re)).sum := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, List.sum_range_succ, Complex.add_re, ih]
  rw [hr]

def GridContainsFrom (start count j0 : Nat) (g : GridAcc) : Prop :=
  ∀ idx, idx < g.length →
    Contains FixedConstants.scale (g.getD idx (⟨0, 0⟩, ⟨0, 0⟩)).1 (gridValSum start count (j0 + idx)) ∧
    Contains FixedConstants.scale (g.getD idx (⟨0, 0⟩, ⟨0, 0⟩)).2 (gridD1Sum start count (j0 + idx))

theorem zeroGridAcc_sound (start : Nat) :
    zeroGridAcc.length = 32 ∧ GridContainsFrom start 0 0 zeroGridAcc := by
  refine ⟨by simp [zeroGridAcc], ?_⟩
  intro idx hidx
  have hlt : idx < 32 := by simpa [zeroGridAcc] using hidx
  have hget : zeroGridAcc.getD idx (⟨0, 0⟩, ⟨0, 0⟩) = (⟨0, 0⟩, ⟨0, 0⟩) := by
    unfold zeroGridAcc
    exact List.getD_replicate (x := ((⟨0, 0⟩ : Bounds), (⟨0, 0⟩ : Bounds))) (i := idx) (n := 32) hlt
  rw [hget]
  simp [gridValSum, gridD1Sum, Contains]

theorem addTermGrid_sound (start cnt m : Nat) (hm : m = start + cnt)
    {p : PairData} (hp : PairValid m p) :
    ∀ (k j0 : Nat) (w1 w2 : Bounds) (acc : GridAcc),
      acc.length = k →
      Contains FixedConstants.scale w1 (((3 * (m : ℝ) + 1)) ^ (-(sigmaOf j0))) →
      Contains FixedConstants.scale w2 (((3 * (m : ℝ) + 2)) ^ (-(sigmaOf j0))) →
      GridContainsFrom start cnt j0 acc →
      (addTermGrid p.p1 p.p2 k w1 w2 acc).length = k ∧
      GridContainsFrom start (cnt + 1) j0 (addTermGrid p.p1 p.p2 k w1 w2 acc) := by
  intro k
  induction k with
  | zero =>
    intro j0 w1 w2 acc hlen _ _ _
    cases acc with
    | nil =>
      refine ⟨rfl, ?_⟩
      intro idx hidx
      exact (Nat.not_lt_zero _ hidx).elim
    | cons _ _ => cases hlen
  | succ k ih =>
    intro j0 w1 w2 acc hlen hw1 hw2 hacc
    cases acc with
    | nil => cases hlen
    | cons hd rest =>
      rcases hd with ⟨vAcc, dAcc⟩
      have hrest : rest.length = k := by simpa using hlen
      have hacc0 := hacc 0 (by simp)
      have haccRest : GridContainsFrom start cnt (j0 + 1) rest := by
        intro r hr
        have h' := hacc (r + 1) (by simpa using Nat.succ_lt_succ hr)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'
      have hn1R : (0 : ℝ) < 3 * (m : ℝ) + 1 := by positivity
      have hn2R : (0 : ℝ) < 3 * (m : ℝ) + 2 := by positivity
      have hcast1 : ((3 * m + 1 : Nat) : ℝ) = 3 * (m : ℝ) + 1 := by push_cast; ring
      have hcast2 : ((3 * m + 2 : Nat) : ℝ) = 3 * (m : ℝ) + 2 := by push_cast; ring
      have hv_step : Contains FixedConstants.scale
          (addBoundsE (mulBoundsE w1 p.p1.cosB) (negBoundsE (mulBoundsE w2 p.p2.cosB)))
          (pairVal m j0) := by
        have hc1 := hp.1.2.2.2.1
        have hc2 := hp.2.2.2.2.1
        rw [hcast1] at hc1
        rw [hcast2] at hc2
        have hm1 := mulBoundsE_sound hw1 hc1
        have hm2 := mulBoundsE_sound hw2 hc2
        rw [← EM10.horizontalPower_re hn1R (sigmaOf j0)] at hm1
        rw [← EM10.horizontalPower_re hn2R (sigmaOf j0)] at hm2
        simpa only [pairVal, Complex.sub_re, Complex.add_re, Complex.neg_re, sub_eq_add_neg] using
          addBoundsE_sound hm1 (negBoundsE_sound hm2)
      have hd_step : Contains FixedConstants.scale
          (addBoundsE (negBoundsE (mulBoundsE p.p1.logB (mulBoundsE w1 p.p1.cosB)))
            (negBoundsE (negBoundsE (mulBoundsE p.p2.logB (mulBoundsE w2 p.p2.cosB)))))
          (pairD1 m j0) := by
        have hl1 := hp.1.2.2.1
        have hl2 := hp.2.2.2.1
        have hc1 := hp.1.2.2.2.1
        have hc2 := hp.2.2.2.2.1
        rw [hcast1] at hl1 hc1
        rw [hcast2] at hl2 hc2
        have hm1 := mulBoundsE_sound hw1 hc1
        have hm2 := mulBoundsE_sound hw2 hc2
        have hdr1 := negBoundsE_sound (mulBoundsE_sound hl1 hm1)
        have hdr2 := negBoundsE_sound (mulBoundsE_sound hl2 hm2)
        have hdr1' : Contains FixedConstants.scale
            (negBoundsE (mulBoundsE p.p1.logB (mulBoundsE w1 p.p1.cosB)))
            (-((Real.log (3 * (m : ℝ) + 1) : ℝ) : ℂ) *
              EM10.horizontalPower (3 * (m : ℝ) + 1) (sigmaOf j0)).re := by
          rw [EM10.horizontalPower_derivative_re hn1R (sigmaOf j0)]
          simpa [neg_mul] using hdr1
        have hdr2' : Contains FixedConstants.scale
            (negBoundsE (mulBoundsE p.p2.logB (mulBoundsE w2 p.p2.cosB)))
            (-((Real.log (3 * (m : ℝ) + 2) : ℝ) : ℂ) *
              EM10.horizontalPower (3 * (m : ℝ) + 2) (sigmaOf j0)).re := by
          rw [EM10.horizontalPower_derivative_re hn2R (sigmaOf j0)]
          simpa [neg_mul] using hdr2
        simpa only [pairD1, Complex.sub_re, Complex.add_re, Complex.neg_re, sub_eq_add_neg] using
          addBoundsE_sound hdr1' (negBoundsE_sound hdr2')
      have hw1_next : Contains FixedConstants.scale (mulBoundsE w1 p.p1.vB)
          (((3 * (m : ℝ) + 1)) ^ (-(sigmaOf (j0 + 1)))) := by
        have hv1 := hp.1.2.2.2.2.2
        rw [hcast1] at hv1
        rw [← wpow_succ hn1R j0]
        exact mulBoundsE_sound hw1 hv1
      have hw2_next : Contains FixedConstants.scale (mulBoundsE w2 p.p2.vB)
          (((3 * (m : ℝ) + 2)) ^ (-(sigmaOf (j0 + 1)))) := by
        have hv2 := hp.2.2.2.2.2.2
        rw [hcast2] at hv2
        rw [← wpow_succ hn2R j0]
        exact mulBoundsE_sound hw2 hv2
      have hih := ih (j0 + 1) (mulBoundsE w1 p.p1.vB) (mulBoundsE w2 p.p2.vB) rest
        hrest hw1_next hw2_next haccRest
      refine ⟨by simp [addTermGrid, hih.1], ?_⟩
      intro idx hidx
      cases idx with
      | zero =>
        have hv_sum : gridValSum start (cnt + 1) (j0 + 0) =
            gridValSum start cnt (j0 + 0) + pairVal m j0 := by
          rw [gridValSum_append, hm]
          simp [gridValSum, List.range']
        have hd_sum : gridD1Sum start (cnt + 1) (j0 + 0) =
            gridD1Sum start cnt (j0 + 0) + pairD1 m j0 := by
          rw [gridD1Sum_append, hm]
          simp [gridD1Sum, List.range']
        rw [hv_sum, hd_sum]
        exact ⟨addBoundsE_sound hacc0.1 hv_step, addBoundsE_sound hacc0.2 hd_step⟩
      | succ r =>
        have hr_lt : r < (addTermGrid p.p1 p.p2 k (mulBoundsE w1 p.p1.vB) (mulBoundsE w2 p.p2.vB) rest).length := by
          simpa [addTermGrid] using Nat.lt_of_succ_lt_succ hidx
        have h' := hih.2 r hr_lt
        simpa [addTermGrid, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'

theorem accumFrom_sound (start cnt : Nat) (acc : GridAcc) (ps : List PairData)
    (hlen : acc.length = 32)
    (hacc : GridContainsFrom start cnt 0 acc)
    (hps : PairsValid (start + cnt) ps) :
    (accumFrom ps acc).length = 32 ∧
    GridContainsFrom start (cnt + ps.length) 0 (accumFrom ps acc) := by
  induction ps generalizing cnt acc with
  | nil =>
    simpa [accumFrom] using ⟨hlen, hacc⟩
  | cons p ps ih =>
    rcases hps with ⟨hp, hps'⟩
    have hn1R : (0 : ℝ) < 3 * ((start + cnt : Nat) : ℝ) + 1 := by positivity
    have hn2R : (0 : ℝ) < 3 * ((start + cnt : Nat) : ℝ) + 2 := by positivity
    have hcast1 : ((3 * (start + cnt) + 1 : Nat) : ℝ) = 3 * ((start + cnt : Nat) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((3 * (start + cnt) + 2 : Nat) : ℝ) = 3 * ((start + cnt : Nat) : ℝ) + 2 := by push_cast; ring
    have hs1 := hp.1.2.1
    have hu1 := hp.1.2.2.2.2.1
    rw [hcast1] at hs1 hu1
    have hw1 : Contains FixedConstants.scale (mulBoundsE p.p1.invSqrt p.p1.uB)
        (((3 * ((start + cnt : Nat) : ℝ) + 1)) ^ (-(sigmaOf 0))) := by
      rw [← wpow_zero hn1R]
      exact mulBoundsE_sound hs1 hu1
    have hs2 := hp.2.2.1
    have hu2 := hp.2.2.2.2.2.1
    rw [hcast2] at hs2 hu2
    have hw2 : Contains FixedConstants.scale (mulBoundsE p.p2.invSqrt p.p2.uB)
        (((3 * ((start + cnt : Nat) : ℝ) + 2)) ^ (-(sigmaOf 0))) := by
      rw [← wpow_zero hn2R]
      exact mulBoundsE_sound hs2 hu2
    obtain ⟨hlen', hacc'⟩ := addTermGrid_sound start cnt (start + cnt) rfl hp 32 0
      (mulBoundsE p.p1.invSqrt p.p1.uB) (mulBoundsE p.p2.invSqrt p.p2.uB) acc hlen hw1 hw2 hacc
    have hrec := ih (cnt + 1) (addTermGrid p.p1 p.p2 32 (mulBoundsE p.p1.invSqrt p.p1.uB)
      (mulBoundsE p.p2.invSqrt p.p2.uB) acc) hlen' hacc' (by simpa [Nat.add_assoc] using hps')
    simpa [accumFrom, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec

theorem combineGrids_sound {s1 c1 s2 c2 j0 : Nat} {g1 g2 : GridAcc}
    (hs : s2 = s1 + c1)
    (hl1 : g1.length = g2.length)
    (hg1 : GridContainsFrom s1 c1 j0 g1)
    (hg2 : GridContainsFrom s2 c2 j0 g2) :
    (combineGrids g1 g2).length = g1.length ∧
    GridContainsFrom s1 (c1 + c2) j0 (combineGrids g1 g2) := by
  induction g1 generalizing g2 j0 with
  | nil =>
    cases g2 with
    | nil =>
      refine ⟨rfl, ?_⟩
      intro idx hidx
      exact (Nat.not_lt_zero _ hidx).elim
    | cons _ _ => cases hl1
  | cons x xs ih =>
    cases g2 with
    | nil => cases hl1
    | cons y ys =>
      have hl' : xs.length = ys.length := by simpa using hl1
      have hg1_0 := hg1 0 (by simp)
      have hg2_0 := hg2 0 (by simp)
      have hg1' : GridContainsFrom s1 c1 (j0 + 1) xs := by
        intro r hr
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hg1 (r + 1) (by simpa using Nat.succ_lt_succ hr)
      have hg2' : GridContainsFrom s2 c2 (j0 + 1) ys := by
        intro r hr
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          hg2 (r + 1) (by simpa using Nat.succ_lt_succ hr)
      have hih := ih hl' hg1' hg2'
      refine ⟨by simp [combineGrids, hih.1], ?_⟩
      intro idx hidx
      cases idx with
      | zero =>
        rw [gridValSum_append, gridD1Sum_append, ← hs]
        exact ⟨addBoundsE_sound hg1_0.1 hg2_0.1, addBoundsE_sound hg1_0.2 hg2_0.2⟩
      | succ r =>
        have hr_lt : r < (combineGrids xs ys).length := by
          simpa [combineGrids] using Nat.lt_of_succ_lt_succ hidx
        simpa [combineGrids, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hih.2 r hr_lt

def TailTermValid (n : Nat) (t : TailTermData) : Prop :=
  0 < n ∧
  Contains FixedConstants.scale t.invSqrt (Real.sqrt (n : ℝ))⁻¹ ∧
  Contains FixedConstants.scale t.logB (Real.log (n : ℝ)) ∧
  Contains FixedConstants.scale t.cosB (Real.cos (1000 * Real.log (n : ℝ))) ∧
  Contains FixedConstants.scale t.sinB (Real.sin (1000 * Real.log (n : ℝ))) ∧
  Contains FixedConstants.scale t.uB (Real.exp (-((3 / 256 : ℝ) * Real.log (n : ℝ)))) ∧
  Contains FixedConstants.scale t.vB (Real.exp (-((3 / 128 : ℝ) * Real.log (n : ℝ))))

def TailGridContains (j0 : Nat) (g : GridAcc) : Prop :=
  ∀ idx, idx < g.length →
    Contains FixedConstants.scale (g.getD idx (⟨0, 0⟩, ⟨0, 0⟩)).1
      (EM10.frozenTail 1 (sigmaOf (j0 + idx)) - EM10.frozenTail 2 (sigmaOf (j0 + idx))).re ∧
    Contains FixedConstants.scale (g.getD idx (⟨0, 0⟩, ⟨0, 0⟩)).2
      (EM10.frozenTailD1 1 (sigmaOf (j0 + idx)) - EM10.frozenTailD1 2 (sigmaOf (j0 + idx))).re

theorem tailGridAux_sound {t1 t2 : TailTermData} {q1 q2 : FixedEndpoint.Box}
    (ht1 : TailTermValid 1201 t1) (ht2 : TailTermValid 1202 t2)
    (hq1 : FixedEndpoint.Encloses q1 (EM10.horizontalCorrection (1 / 3) (1 / 2)))
    (hq2 : FixedEndpoint.Encloses q2 (EM10.horizontalCorrection (2 / 3) (1 / 2))) :
    ∀ (k j0 : Nat) (w1 w2 : Bounds),
      Contains FixedConstants.scale w1 ((1201 : ℝ) ^ (-(sigmaOf j0))) →
      Contains FixedConstants.scale w2 ((1202 : ℝ) ^ (-(sigmaOf j0))) →
      (tailGridAux t1 t2 q1 q2 k w1 w2).length = k ∧
      TailGridContains j0 (tailGridAux t1 t2 q1 q2 k w1 w2) := by
  intro k
  induction k with
  | zero =>
    intro j0 w1 w2 _ _
    refine ⟨rfl, ?_⟩
    intro idx hidx
    exact (Nat.not_lt_zero _ hidx).elim
  | succ k ih =>
    intro j0 w1 w2 hw1 hw2
    have hn1 : (0 : ℝ) < (1201 : ℝ) := by norm_num
    have hn2 : (0 : ℝ) < (1202 : ℝ) := by norm_num
    have hp1 : FixedEndpoint.Encloses ⟨mulBoundsE w1 t1.cosB, negBoundsE (mulBoundsE w1 t1.sinB)⟩
        (EM10.horizontalPower (1200 + 1) (sigmaOf j0)) := by
      norm_num
      constructor
      · rw [EM10.horizontalPower_re hn1 (sigmaOf j0)]
        exact mulBoundsE_sound hw1 ht1.2.2.2.1
      · rw [EM10.horizontalPower_im hn1 (sigmaOf j0)]
        exact negBoundsE_sound (mulBoundsE_sound hw1 ht1.2.2.2.2.1)
    have hp2 : FixedEndpoint.Encloses ⟨mulBoundsE w2 t2.cosB, negBoundsE (mulBoundsE w2 t2.sinB)⟩
        (EM10.horizontalPower (1200 + 2) (sigmaOf j0)) := by
      norm_num
      constructor
      · rw [EM10.horizontalPower_re hn2 (sigmaOf j0)]
        exact mulBoundsE_sound hw2 ht2.2.2.2.1
      · rw [EM10.horizontalPower_im hn2 (sigmaOf j0)]
        exact negBoundsE_sound (mulBoundsE_sound hw2 ht2.2.2.2.2.1)
    have hft1 : FixedEndpoint.Encloses (boxMulE ⟨mulBoundsE w1 t1.cosB, negBoundsE (mulBoundsE w1 t1.sinB)⟩ q1)
        (EM10.frozenTail 1 (sigmaOf j0)) := by
      unfold EM10.frozenTail
      exact box_mulE_sound hp1 hq1
    have hft2 : FixedEndpoint.Encloses (boxMulE ⟨mulBoundsE w2 t2.cosB, negBoundsE (mulBoundsE w2 t2.sinB)⟩ q2)
        (EM10.frozenTail 2 (sigmaOf j0)) := by
      unfold EM10.frozenTail
      exact box_mulE_sound hp2 hq2
    have hre_ft : Contains FixedConstants.scale
        (addBoundsE (boxMulE ⟨mulBoundsE w1 t1.cosB, negBoundsE (mulBoundsE w1 t1.sinB)⟩ q1).re
          (negBoundsE (boxMulE ⟨mulBoundsE w2 t2.cosB, negBoundsE (mulBoundsE w2 t2.sinB)⟩ q2).re))
        (EM10.frozenTail 1 (sigmaOf j0) - EM10.frozenTail 2 (sigmaOf j0)).re := by
      simpa only [Complex.sub_re, Complex.add_re, Complex.neg_re, sub_eq_add_neg] using
        addBoundsE_sound hft1.1 (negBoundsE_sound hft2.1)
    have hd1_1 : Contains FixedConstants.scale
        (negBoundsE (mulBoundsE t1.logB
          (boxMulE ⟨mulBoundsE w1 t1.cosB, negBoundsE (mulBoundsE w1 t1.sinB)⟩ q1).re))
        (EM10.frozenTailD1 1 (sigmaOf j0)).re := by
      have hm := negBoundsE_sound (mulBoundsE_sound ht1.2.2.1 hft1.1)
      unfold EM10.frozenTailD1
      norm_num
      have hlog : (Real.log (1201 : ℝ) : ℂ) = Complex.log (1201 : ℂ) :=
        Complex.ofReal_log (by norm_num)
      rw [← hlog]
      simpa only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, zero_sub, Nat.cast_ofNat] using hm
    have hd1_2 : Contains FixedConstants.scale
        (negBoundsE (mulBoundsE t2.logB
          (boxMulE ⟨mulBoundsE w2 t2.cosB, negBoundsE (mulBoundsE w2 t2.sinB)⟩ q2).re))
        (EM10.frozenTailD1 2 (sigmaOf j0)).re := by
      have hm := negBoundsE_sound (mulBoundsE_sound ht2.2.2.1 hft2.1)
      unfold EM10.frozenTailD1
      norm_num
      have hlog : (Real.log (1202 : ℝ) : ℂ) = Complex.log (1202 : ℂ) :=
        Complex.ofReal_log (by norm_num)
      rw [← hlog]
      simpa only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, zero_sub, Nat.cast_ofNat] using hm
    have hd_ft : Contains FixedConstants.scale
        (addBoundsE (negBoundsE (mulBoundsE t1.logB (boxMulE ⟨mulBoundsE w1 t1.cosB, negBoundsE (mulBoundsE w1 t1.sinB)⟩ q1).re))
          (negBoundsE (negBoundsE (mulBoundsE t2.logB (boxMulE ⟨mulBoundsE w2 t2.cosB, negBoundsE (mulBoundsE w2 t2.sinB)⟩ q2).re))))
        (EM10.frozenTailD1 1 (sigmaOf j0) - EM10.frozenTailD1 2 (sigmaOf j0)).re := by
      simpa only [Complex.sub_re, Complex.add_re, Complex.neg_re, sub_eq_add_neg] using
        addBoundsE_sound hd1_1 (negBoundsE_sound hd1_2)
    have hw1' : Contains FixedConstants.scale (mulBoundsE w1 t1.vB) ((1201 : ℝ) ^ (-(sigmaOf (j0 + 1)))) := by
      rw [← wpow_succ hn1 j0]
      exact mulBoundsE_sound hw1 ht1.2.2.2.2.2.2
    have hw2' : Contains FixedConstants.scale (mulBoundsE w2 t2.vB) ((1202 : ℝ) ^ (-(sigmaOf (j0 + 1)))) := by
      rw [← wpow_succ hn2 j0]
      exact mulBoundsE_sound hw2 ht2.2.2.2.2.2.2
    have hih := ih (j0 + 1) (mulBoundsE w1 t1.vB) (mulBoundsE w2 t2.vB) hw1' hw2'
    refine ⟨by simp [tailGridAux, hih.1], ?_⟩
    intro idx hidx
    cases idx with
    | zero => exact ⟨hre_ft, hd_ft⟩
    | succ r =>
      have hr : r < (tailGridAux t1 t2 q1 q2 k (mulBoundsE w1 t1.vB) (mulBoundsE w2 t2.vB)).length := by
        simpa [tailGridAux] using Nat.lt_of_succ_lt_succ hidx
      simpa [tailGridAux, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hih.2 r hr

theorem tailGrid_sound {t1 t2 : TailTermData} {q1 q2 : FixedEndpoint.Box}
    (ht1 : TailTermValid 1201 t1) (ht2 : TailTermValid 1202 t2)
    (hq1 : FixedEndpoint.Encloses q1 (EM10.horizontalCorrection (1 / 3) (1 / 2)))
    (hq2 : FixedEndpoint.Encloses q2 (EM10.horizontalCorrection (2 / 3) (1 / 2))) :
    (tailGrid t1 t2 q1 q2).length = 32 ∧ TailGridContains 0 (tailGrid t1 t2 q1 q2) := by
  have hn1 : (0 : ℝ) < (1201 : ℝ) := by norm_num
  have hn2 : (0 : ℝ) < (1202 : ℝ) := by norm_num
  have hw1 : Contains FixedConstants.scale (mulBoundsE t1.invSqrt t1.uB) ((1201 : ℝ) ^ (-(sigmaOf 0))) := by
    rw [← wpow_zero hn1]
    exact mulBoundsE_sound ht1.2.1 ht1.2.2.2.2.2.1
  have hw2 : Contains FixedConstants.scale (mulBoundsE t2.invSqrt t2.uB) ((1202 : ℝ) ^ (-(sigmaOf 0))) := by
    rw [← wpow_zero hn2]
    exact mulBoundsE_sound ht2.2.1 ht2.2.2.2.2.2.1
  exact tailGridAux_sound ht1 ht2 hq1 hq2 32 0 _ _ hw1 hw2

theorem checkCorridorRows_sound_aux :
    ∀ (j0 : Nat) (rs : List (Int × Int)) (gs : GridAcc),
      checkCorridorRows rs gs = true →
      ∀ idx, idx < rs.length →
        let r := rs.getD idx (0, 0)
        let g := gs.getD idx (⟨0, 0⟩, ⟨0, 0⟩)
        r.1 * 68000 ≤ g.1.lo * 68000 - 9 * FixedConstants.scale ∧
        (-r.2) * 17000 + 21 * FixedConstants.scale ≤ g.2.lo * 17000 ∧
        g.2.hi * 17000 + 21 * FixedConstants.scale ≤ r.2 * 17000 := by
  intro j0 rs
  induction rs generalizing j0 with
  | nil =>
    intro gs _ idx hidx
    exact (Nat.not_lt_zero _ hidx).elim
  | cons r rs ih =>
    intro gs hc idx hidx
    cases gs with
    | nil => cases hc
    | cons g gs =>
      rcases r with ⟨low, slp⟩
      rcases g with ⟨vB, dB⟩
      simp only [checkCorridorRows, Bool.and_eq_true, decide_eq_true_eq] at hc
      cases idx with
      | zero => exact hc.1
      | succ idx' =>
        have hlt : idx' < rs.length := Nat.lt_of_succ_lt_succ hidx
        exact ih (j0 + 1) gs hc.2 idx' hlt

theorem midpoint_certificates_of_grids {finG tailG : GridAcc}
    (hfinLen : finG.length = 32)
    (htailLen : tailG.length = 32)
    (hfin : GridContainsFrom 0 400 0 finG)
    (htail : TailGridContains 0 tailG)
    (hchk : checkCorridorRows FixedCorridorBudget.rows (combineGrids finG tailG) = true) :
    HorizontalFixedCorridor.MidpointCertificates := by
  intro j
  have hmem := CorridorGrid.midpoint_mem j
  have hrows_len : FixedCorridorBudget.rows.length = 32 := by decide
  have hcomb_len : (combineGrids finG tailG).length = 32 := by
    have : ∀ (a b : GridAcc), a.length = b.length → (combineGrids a b).length = a.length := by
      intro a
      induction a with
      | nil => intro b hb; cases b <;> simp [combineGrids] at hb ⊢
      | cons x xs ih => intro b hb; cases b with | nil => cases hb | cons y ys => simp [combineGrids, ih ys (by simpa using hb)]
    rw [this finG tailG (hfinLen.trans htailLen.symm), hfinLen]
  have hfin_j := hfin j.val (by simpa [hfinLen] using j.isLt)
  have htail_j := htail j.val (by simpa [htailLen] using j.isLt)
  have hj0 : 0 + j.val = j.val := Nat.zero_add j.val
  rw [hj0] at hfin_j htail_j
  have hcomb_at : ∀ (k : Nat) (a b : GridAcc), k < a.length → a.length = b.length →
      (combineGrids a b).getD k (⟨0, 0⟩, ⟨0, 0⟩) =
        (addBoundsE (a.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1 (b.getD k (⟨0, 0⟩, ⟨0, 0⟩)).1,
         addBoundsE (a.getD k (⟨0, 0⟩, ⟨0, 0⟩)).2 (b.getD k (⟨0, 0⟩, ⟨0, 0⟩)).2) := by
    intro k a
    induction a generalizing k with
    | nil => intro b hk _; exact (Nat.not_lt_zero _ hk).elim
    | cons x xs ih =>
      intro b hk hab
      cases b with
      | nil => cases hab
      | cons y ys =>
        cases k with
        | zero => rfl
        | succ r => exact ih r ys (Nat.lt_of_succ_lt_succ hk) (by simpa using hab)
  have hget := hcomb_at j.val finG tailG (by simpa [hfinLen] using j.isLt) (hfinLen.trans htailLen.symm)
  set vB := (combineGrids finG tailG).getD j.val (⟨0, 0⟩, ⟨0, 0⟩) |>.1
  set dB := (combineGrids finG tailG).getD j.val (⟨0, 0⟩, ⟨0, 0⟩) |>.2
  have hv_base : Contains FixedConstants.scale vB
      ((EM10.finiteCharacter (CorridorGrid.midpoint j)).re +
       (EM10.frozenTail 1 (CorridorGrid.midpoint j) - EM10.frozenTail 2 (CorridorGrid.midpoint j)).re) := by
    dsimp [vB]
    rw [hget, ← sigmaOf_midpoint j, finiteCharacter_re_eq j.val]
    exact addBoundsE_sound hfin_j.1 htail_j.1
  have hd_base : Contains FixedConstants.scale dB
      ((EM10.finiteCharacterD1 (CorridorGrid.midpoint j)).re +
       (EM10.frozenTailD1 1 (CorridorGrid.midpoint j) - EM10.frozenTailD1 2 (CorridorGrid.midpoint j)).re) := by
    dsimp [dB]
    rw [hget, ← sigmaOf_midpoint j, finiteCharacterD1_re_eq j.val]
    exact addBoundsE_sound hfin_j.2 htail_j.2
  have hineq := checkCorridorRows_sound_aux 0 FixedCorridorBudget.rows (combineGrids finG tailG)
    hchk j.val (by simpa [hrows_len] using j.isLt)
  dsimp at hineq
  have hlower_eq : FixedCorridorBudget.lower j = (FixedCorridorBudget.rows.getD j.val (0, 0)).1 := rfl
  have hslope_eq : FixedCorridorBudget.slope j = (FixedCorridorBudget.rows.getD j.val (0, 0)).2 := rfl
  rw [← hlower_eq, ← hslope_eq] at hineq
  have hscale_eq : FixedCorridorBudget.scale = FixedConstants.scale := rfl
  have hD : (0 : ℝ) < (FixedConstants.scale : ℝ) := by exact_mod_cast FixedConstants.scale_pos
  have herr_v := EM10.frozen_pair_error hmem.1 hmem.2
  have herr_vre : |((EM10.horizontalTail 1 (CorridorGrid.midpoint j) - EM10.horizontalTail 2 (CorridorGrid.midpoint j)) -
      (EM10.frozenTail 1 (CorridorGrid.midpoint j) - EM10.frozenTail 2 (CorridorGrid.midpoint j))).re| ≤ (9 / 68000 : ℝ) :=
    (Complex.abs_re_le_norm _).trans herr_v
  have herr_d := EM10.frozen_pair_derivative_error hmem.1 hmem.2
  have herr_dre : |((EM10.horizontalTailD1 1 (CorridorGrid.midpoint j) - EM10.horizontalTailD1 2 (CorridorGrid.midpoint j)) -
      (EM10.frozenTailD1 1 (CorridorGrid.midpoint j) - EM10.frozenTailD1 2 (CorridorGrid.midpoint j))).re| ≤ (21 / 17000 : ℝ) :=
    (Complex.abs_re_le_norm _).trans herr_d
  have happrox_re : (HorizontalTaylor.approx (CorridorGrid.midpoint j)).re =
      ((EM10.finiteCharacter (CorridorGrid.midpoint j)).re +
        (EM10.frozenTail 1 (CorridorGrid.midpoint j) - EM10.frozenTail 2 (CorridorGrid.midpoint j)).re) +
      ((EM10.horizontalTail 1 (CorridorGrid.midpoint j) - EM10.horizontalTail 2 (CorridorGrid.midpoint j)) -
        (EM10.frozenTail 1 (CorridorGrid.midpoint j) - EM10.frozenTail 2 (CorridorGrid.midpoint j))).re := by
    unfold HorizontalTaylor.approx
    rw [EM10.integerCharacterApprox_on_line]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have hfirst_re : (HorizontalTaylor.first (CorridorGrid.midpoint j)).re =
      ((EM10.finiteCharacterD1 (CorridorGrid.midpoint j)).re +
        (EM10.frozenTailD1 1 (CorridorGrid.midpoint j) - EM10.frozenTailD1 2 (CorridorGrid.midpoint j)).re) +
      ((EM10.horizontalTailD1 1 (CorridorGrid.midpoint j) - EM10.horizontalTailD1 2 (CorridorGrid.midpoint j)) -
        (EM10.frozenTailD1 1 (CorridorGrid.midpoint j) - EM10.frozenTailD1 2 (CorridorGrid.midpoint j))).re := by
    unfold HorizontalTaylor.first
    simp only [Complex.add_re, Complex.sub_re]
    ring
  have hi1 : ((FixedCorridorBudget.lower j : ℝ) * 68000 ≤
      (vB.lo : ℝ) * 68000 - 9 * (FixedConstants.scale : ℝ)) := by exact_mod_cast hineq.1
  have hi2 : ((-((FixedCorridorBudget.slope j : ℝ))) * 17000 + 21 * (FixedConstants.scale : ℝ) ≤
      (dB.lo : ℝ) * 17000) := by exact_mod_cast hineq.2.1
  have hi3 : ((dB.hi : ℝ) * 17000 + 21 * (FixedConstants.scale : ℝ) ≤
      (FixedCorridorBudget.slope j : ℝ) * 17000) := by exact_mod_cast hineq.2.2
  have hv_abs := abs_le.mp herr_vre
  have hd_abs := abs_le.mp herr_dre
  let valueBase : ℝ :=
    (EM10.finiteCharacter (CorridorGrid.midpoint j)).re +
      (EM10.frozenTail 1 (CorridorGrid.midpoint j) -
        EM10.frozenTail 2 (CorridorGrid.midpoint j)).re
  let derivativeBase : ℝ :=
    (EM10.finiteCharacterD1 (CorridorGrid.midpoint j)).re +
      (EM10.frozenTailD1 1 (CorridorGrid.midpoint j) -
        EM10.frozenTailD1 2 (CorridorGrid.midpoint j)).re
  rw [hscale_eq]
  constructor
  · rw [happrox_re]
    change (FixedCorridorBudget.lower j : ℝ) / (FixedConstants.scale : ℝ) ≤
      valueBase +
        ((EM10.horizontalTail 1 (CorridorGrid.midpoint j) - EM10.horizontalTail 2 (CorridorGrid.midpoint j) -
          (EM10.frozenTail 1 (CorridorGrid.midpoint j) - EM10.frozenTail 2 (CorridorGrid.midpoint j))).re)
    have hbudget : (FixedCorridorBudget.lower j : ℝ) +
        (FixedConstants.scale : ℝ) * (9 / 68000 : ℝ) ≤ (vB.lo : ℝ) := by
      linarith [hi1]
    have hbase : (FixedCorridorBudget.lower j : ℝ) / (FixedConstants.scale : ℝ) +
        9 / 68000 ≤ valueBase := by
      have hgrid : (FixedCorridorBudget.lower j : ℝ) +
          (FixedConstants.scale : ℝ) * (9 / 68000 : ℝ) ≤
          (FixedConstants.scale : ℝ) * valueBase := by
        calc
          _ ≤ (vB.lo : ℝ) := hbudget
          _ ≤ (FixedConstants.scale : ℝ) * valueBase := by simpa [valueBase] using hv_base.1
      exact add_div_le_of_scaled hD hgrid
    have herr := hv_abs.1
    linarith [hbase, herr]
  · rw [abs_le]
    constructor
    · rw [hfirst_re]
      have hbudget : -((FixedCorridorBudget.slope j : ℝ)) +
          (FixedConstants.scale : ℝ) * (21 / 17000 : ℝ) ≤ (dB.lo : ℝ) := by
        linarith [hi2]
      have hbase : -((FixedCorridorBudget.slope j : ℝ) / (FixedConstants.scale : ℝ)) +
          21 / 17000 ≤ derivativeBase := by
        have hgrid : -((FixedCorridorBudget.slope j : ℝ)) +
            (FixedConstants.scale : ℝ) * (21 / 17000 : ℝ) ≤
            (FixedConstants.scale : ℝ) * derivativeBase := by
          calc
            _ ≤ (dB.lo : ℝ) := hbudget
            _ ≤ (FixedConstants.scale : ℝ) * derivativeBase := by simpa [derivativeBase] using hd_base.1
        simpa only [neg_div] using add_div_le_of_scaled hD hgrid
      have herr := hd_abs.1
      linarith [hbase, herr]
    · rw [hfirst_re]
      change derivativeBase +
          ((EM10.horizontalTailD1 1 (CorridorGrid.midpoint j) - EM10.horizontalTailD1 2 (CorridorGrid.midpoint j) -
            (EM10.frozenTailD1 1 (CorridorGrid.midpoint j) - EM10.frozenTailD1 2 (CorridorGrid.midpoint j))).re) ≤
          (FixedCorridorBudget.slope j : ℝ) / (FixedConstants.scale : ℝ)
      have hbudget : (dB.hi : ℝ) +
          (FixedConstants.scale : ℝ) * (21 / 17000 : ℝ) ≤
          (FixedCorridorBudget.slope j : ℝ) := by
        linarith [hi3]
      have hbase : derivativeBase + 21 / 17000 ≤
          (FixedCorridorBudget.slope j : ℝ) / (FixedConstants.scale : ℝ) := by
        have hgrid : (FixedConstants.scale : ℝ) * derivativeBase +
            (FixedConstants.scale : ℝ) * (21 / 17000 : ℝ) ≤
            (FixedCorridorBudget.slope j : ℝ) := by
          have hd : (FixedConstants.scale : ℝ) * derivativeBase ≤ (dB.hi : ℝ) := by
            simpa [derivativeBase] using hd_base.2
          linarith [hbudget, hd]
        exact add_le_div_of_scaled hD hgrid
      have herr := hd_abs.2
      linarith [herr, hbase]


end
end F8Direct.FixedMidpoints


