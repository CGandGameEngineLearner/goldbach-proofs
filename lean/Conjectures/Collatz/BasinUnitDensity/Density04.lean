import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic
import Mathlib.Topology.Order.MonotoneConvergence
import Conjectures.Collatz.BasinUnitDensity.Density03

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Fourier.Section7SourceDomain
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7SourceWhiteWCutoff
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) (J : ℕ) :
    ℕ → ℤ → Prop :=
  fun j l =>
    ∃ hj : 0 < j,
      j ≤ J ∧
        taoSection7SourceWhitePoint n xi epsilon
          ({ j := ⟨j, hj⟩, l := l } : TaoSection7Point)

theorem taoSection7SourceWhiteWCutoff_raw
    {n J j : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ} {l : ℤ}
    (h : taoSection7SourceWhiteWCutoff n xi epsilon J j l) :
    taoSection7SourceWhiteW n xi epsilon j l := by
  rcases h with ⟨hj, _hJ, hwhite⟩
  exact ⟨hj, by simpa [taoSection7SourceWhitePoint] using hwhite⟩

theorem taoSection7SourceWhiteWCutoff_false_of_lt
    {n J j : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ} {l : ℤ}
    (hJ : J < j) :
    ¬ taoSection7SourceWhiteWCutoff n xi epsilon J j l := by
  rintro ⟨_hj, hjJ, _hwhite⟩
  omega

theorem taoSection7WhiteHitPenalty_cutoff_take_eq
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) (J : ℕ) (bs : List ℕ) :
    taoSection7WhiteHitPenalty epsilon
        (taoSection7SourceWhiteWCutoff n xi epsilon J) (bs.take J) =
      taoSection7WhiteHitPenalty epsilon
        (taoSection7SourceWhiteWCutoff n xi epsilon J) bs := by
  exact taoSection7WhiteHitPenalty_take_eq_of_false_after _ _ J bs
    (fun j l hj => taoSection7SourceWhiteWCutoff_false_of_lt hj)

theorem taoSection7SourceFThreeFactor_hit_bound_cutoff
    (n : ℕ) (xi : ZMod (3 ^ n)) {epsilon : ℝ} (J : ℕ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1) :
    ∀ j s b,
      b = 3 ∧
          taoSection7SourceWhiteWCutoff n xi epsilon J j (Int.ofNat (s + b)) →
        taoSection7SourceFThreeFactor n xi j s b ≤
          Real.exp (-(epsilon ^ 3)) := by
  intro j s b hhit
  exact taoSection7SourceFThreeFactor_hit_bound n xi hepsilon0 hepsilon1
    j s b ⟨hhit.1, taoSection7SourceWhiteWCutoff_raw hhit.2⟩

theorem taoSection7SourceFThreeFactorProduct_take_sourceBlocks_le_qfinite_cutoff
    (n : ℕ) (xi : ZMod (3 ^ n)) {epsilon : ℝ} (J : ℕ)
    (hepsilon0 : 0 ≤ epsilon) (hepsilon1 : epsilon ≤ 1)
    (pre : List ℕ) (pres : List (List ℕ))
    (hpre : taoSection7NoThree pre)
    (hpres : ∀ q ∈ pres, taoSection7NoThree q) :
    taoSection7FactorProduct (taoSection7SourceFThreeFactor n xi)
        ((taoSection7SourceBlocks (pre :: pres)).take J) ≤
      taoSection7QFinite epsilon
        (taoSection7SourceWhiteRenewal
          (taoSection7SourceWhiteWCutoff n xi epsilon J))
        (taoSection7SourceHitPoint (1 : ℕ+) 0 pre)
        (taoSection7HoldIncrementsOfPrefixes pres) := by
  calc
    _ ≤ taoSection7WhiteHitPenalty epsilon
          (taoSection7SourceWhiteWCutoff n xi epsilon J)
          ((taoSection7SourceBlocks (pre :: pres)).take J) := by
      exact taoSection7FactorProduct_le_penalty
        (taoSection7SourceFThreeFactor_nonneg n xi)
        (taoSection7SourceFThreeFactor_hit_bound_cutoff
          n xi J hepsilon0 hepsilon1)
        (fun j s b _hmiss =>
          taoSection7SourceFThreeFactor_le_one n xi j s b) _
    _ = taoSection7WhiteHitPenalty epsilon
          (taoSection7SourceWhiteWCutoff n xi epsilon J)
          (taoSection7SourceBlocks (pre :: pres)) :=
      taoSection7WhiteHitPenalty_cutoff_take_eq n xi epsilon J _
    _ = _ := taoSection7WhiteHitPenalty_blocks_eq_qfinite
      epsilon _ pre pres hpre hpres

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Probability.PascalPrimeList
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7PascalPrimeSourcePMF : PMF ℕ :=
  taoSection7PascalPrimePMF.map fun n => n + 2

theorem taoSection7PascalPrimeSourcePMF_zero :
    taoSection7PascalPrimeSourcePMF 0 = 0 := by
  rw [taoSection7PascalPrimeSourcePMF, PMF.map_apply]
  simp

theorem taoSection7PascalPrimeSourcePMF_one :
    taoSection7PascalPrimeSourcePMF 1 = 0 := by
  rw [taoSection7PascalPrimeSourcePMF, PMF.map_apply]
  simp

theorem taoSection7PascalPrimeSourcePMF_eq_zero_of_lt_two
    {b : ℕ} (hb : b < 2) :
    taoSection7PascalPrimeSourcePMF b = 0 := by
  rcases b with _ | b
  · exact taoSection7PascalPrimeSourcePMF_zero
  rcases b with _ | b
  · exact taoSection7PascalPrimeSourcePMF_one
  · omega

theorem taoSection7PascalPrimeSourcePMF_add_two (n : ℕ) :
    taoSection7PascalPrimeSourcePMF (n + 2) =
      taoSection7PascalPrimePMF n := by
  rw [taoSection7PascalPrimeSourcePMF, PMF.map_apply]
  rw [tsum_eq_single n]
  · simp
  · intro m hm
    have hmn : n ≠ m := by
      intro h
      exact hm h.symm
    simp [hmn]

theorem taoSection7PascalPrimeSourcePMF_three :
    taoSection7PascalPrimeSourcePMF 3 = 0 := by
  rw [show (3 : ℕ) = 1 + 2 by norm_num,
    taoSection7PascalPrimeSourcePMF_add_two]
  have htoReal : (taoSection7PascalPrimePMF 1).toReal = 0 :=
    taoSection7PascalPrimePMF_one_toReal
  rcases (ENNReal.toReal_eq_zero_iff (taoSection7PascalPrimePMF 1)).mp htoReal with
    hzero | htop
  · exact hzero
  · exact False.elim ((PMF.apply_ne_top taoSection7PascalPrimePMF 1) htop)

theorem taoSection7PascalPrimeSourcePMF_apply_toReal (b : ℕ) :
    (taoSection7PascalPrimeSourcePMF b).toReal =
      taoSection7PascalPrimeSourceMass b := by
  rcases b with _ | b
  · rw [taoSection7PascalPrimeSourcePMF_zero,
      taoSection7PascalPrimeSourceMass_zero]
    norm_num
  rcases b with _ | n
  · rw [taoSection7PascalPrimeSourcePMF_one,
      taoSection7PascalPrimeSourceMass_one]
    norm_num
  · rw [taoSection7PascalPrimeSourcePMF_add_two,
      taoSection7PascalPrimePMF_apply_toReal,
      taoSection7PascalPrimeSourceMass_add_two]

theorem taoSection7PascalPrimeSourcePMF_ne_zero_ge_two
    {b : ℕ} (hb : taoSection7PascalPrimeSourcePMF b ≠ 0) :
    2 ≤ b := by
  by_contra hlt
  exact hb (taoSection7PascalPrimeSourcePMF_eq_zero_of_lt_two (Nat.lt_of_not_ge hlt))

theorem taoSection7PascalPrimeSourcePMF_ne_zero_ne_three
    {b : ℕ} (hb : taoSection7PascalPrimeSourcePMF b ≠ 0) :
    b ≠ 3 := by
  intro hb3
  exact hb (by simpa [hb3] using taoSection7PascalPrimeSourcePMF_three)

noncomputable def taoSection7PascalPrimeSourceListMass (bs : List ℕ) : ℝ :=
  (bs.map fun b => (taoSection7PascalPrimeSourcePMF b).toReal).prod

noncomputable def taoSection7PascalPrimeSourceListPMF : ℕ → PMF (List ℕ)
  | 0 => PMF.pure []
  | n + 1 => taoSection7PascalPrimeSourcePMF.bind fun b =>
      (taoSection7PascalPrimeSourceListPMF n).map fun bs => b :: bs

theorem taoSection7PascalPrimeSourceListPMF_zero_apply_cons
    (b : ℕ) (bs : List ℕ) :
    taoSection7PascalPrimeSourceListPMF 0 (b :: bs) = 0 := by
  simp [taoSection7PascalPrimeSourceListPMF]

theorem taoSection7PascalPrimeSourceListPMF_succ_apply_cons
    (n b : ℕ) (bs : List ℕ) :
    taoSection7PascalPrimeSourceListPMF (n + 1) (b :: bs) =
      taoSection7PascalPrimeSourcePMF b *
        taoSection7PascalPrimeSourceListPMF n bs := by
  classical
  rw [taoSection7PascalPrimeSourceListPMF, PMF.bind_apply]
  have hmap : ∀ b' : ℕ,
      ((taoSection7PascalPrimeSourceListPMF n).map fun cs => b' :: cs) (b :: bs) =
        if b = b' then taoSection7PascalPrimeSourceListPMF n bs else 0 := by
    intro b'
    rw [PMF.map_apply]
    by_cases h : b = b'
    · subst h
      rw [tsum_eq_single bs]
      · simp
      · intro cs hcs
        have hc : ¬ b :: bs = b :: cs := by
          intro hcons
          exact hcs (List.cons.inj hcons).2.symm
        simp [hc]
    · have hnone : ∀ cs : List ℕ, ¬ b :: bs = b' :: cs := by
        intro cs hcons
        exact h (List.cons.inj hcons).1
      simp [h, hnone]
  calc
    (∑' b' : ℕ,
        taoSection7PascalPrimeSourcePMF b' *
          ((taoSection7PascalPrimeSourceListPMF n).map fun cs => b' :: cs) (b :: bs))
        = ∑' b' : ℕ,
            taoSection7PascalPrimeSourcePMF b' *
              (if b = b' then taoSection7PascalPrimeSourceListPMF n bs else 0) := by
          apply tsum_congr
          intro b'
          rw [hmap b']
    _ = taoSection7PascalPrimeSourcePMF b *
          taoSection7PascalPrimeSourceListPMF n bs := by
          rw [tsum_eq_single b]
          · simp
          · intro b' hb'
            simp [hb'.symm]

theorem taoSection7PascalPrimeSourceListPMF_succ_apply_nil (n : ℕ) :
    taoSection7PascalPrimeSourceListPMF (n + 1) [] = 0 := by
  classical
  rw [taoSection7PascalPrimeSourceListPMF, PMF.bind_apply]
  simp [PMF.map_apply]

theorem taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne
    (n : ℕ) (bs : List ℕ) (h : bs.length ≠ n) :
    taoSection7PascalPrimeSourceListPMF n bs = 0 := by
  induction n generalizing bs with
  | zero =>
      cases bs with
      | nil => exact (h rfl).elim
      | cons b bs => simp [taoSection7PascalPrimeSourceListPMF]
  | succ n ih =>
      cases bs with
      | nil =>
          exact taoSection7PascalPrimeSourceListPMF_succ_apply_nil n
      | cons b bs =>
          rw [taoSection7PascalPrimeSourceListPMF_succ_apply_cons]
          have htail : bs.length ≠ n := by
            intro hs
            exact h (by simp [hs])
          rw [ih bs htail, mul_zero]

theorem taoSection7PascalPrimeSourceListPMF_apply_ne_zero_allGeTwo
    {n : ℕ} {bs : List ℕ}
    (h : taoSection7PascalPrimeSourceListPMF n bs ≠ 0) :
    taoSection7AllGeTwo bs := by
  induction n generalizing bs with
  | zero =>
      cases bs with
      | nil =>
          intro b hb
          cases hb
      | cons b bs =>
          exact False.elim (h (taoSection7PascalPrimeSourceListPMF_zero_apply_cons b bs))
  | succ n ih =>
      cases bs with
      | nil =>
          intro b hb
          cases hb
      | cons b bs =>
          have hprod :
              taoSection7PascalPrimeSourcePMF b *
                  taoSection7PascalPrimeSourceListPMF n bs ≠ 0 := by
            simpa [taoSection7PascalPrimeSourceListPMF_succ_apply_cons] using h
          have hb : taoSection7PascalPrimeSourcePMF b ≠ 0 := by
            intro hbzero
            exact hprod (by rw [hbzero, zero_mul])
          have htail : taoSection7PascalPrimeSourceListPMF n bs ≠ 0 := by
            intro hzero
            exact hprod (by rw [hzero, mul_zero])
          intro x hx
          simp at hx
          rcases hx with rfl | hx
          · exact taoSection7PascalPrimeSourcePMF_ne_zero_ge_two hb
          · exact ih htail x hx

theorem taoSection7PascalPrimeSourceListPMF_apply_ne_zero_noThree
    {n : ℕ} {bs : List ℕ}
    (h : taoSection7PascalPrimeSourceListPMF n bs ≠ 0) :
    taoSection7NoThree bs := by
  induction n generalizing bs with
  | zero =>
      cases bs with
      | nil =>
          intro b hb
          cases hb
      | cons b bs =>
          exact False.elim (h (taoSection7PascalPrimeSourceListPMF_zero_apply_cons b bs))
  | succ n ih =>
      cases bs with
      | nil =>
          intro b hb
          cases hb
      | cons b bs =>
          have hprod :
              taoSection7PascalPrimeSourcePMF b *
                  taoSection7PascalPrimeSourceListPMF n bs ≠ 0 := by
            simpa [taoSection7PascalPrimeSourceListPMF_succ_apply_cons] using h
          have hb : taoSection7PascalPrimeSourcePMF b ≠ 0 := by
            intro hbzero
            exact hprod (by rw [hbzero, zero_mul])
          have htail : taoSection7PascalPrimeSourceListPMF n bs ≠ 0 := by
            intro hzero
            exact hprod (by rw [hzero, mul_zero])
          intro x hx
          simp at hx
          rcases hx with rfl | hx
          · exact taoSection7PascalPrimeSourcePMF_ne_zero_ne_three hb
          · exact ih htail x hx

theorem taoSection7PascalPrimeSourceListPMF_apply_length_toReal
    (bs : List ℕ) :
    (taoSection7PascalPrimeSourceListPMF bs.length bs).toReal =
      taoSection7PascalPrimeSourceListMass bs := by
  induction bs with
  | nil =>
      simp [taoSection7PascalPrimeSourceListPMF,
        taoSection7PascalPrimeSourceListMass]
  | cons b bs ih =>
      rw [List.length_cons, taoSection7PascalPrimeSourceListPMF_succ_apply_cons]
      rw [ENNReal.toReal_mul, ih]
      simp [taoSection7PascalPrimeSourceListMass]

theorem taoSection7PascalPrimeSourceListMass_eq_sourcePathMass
    (bs : List ℕ) :
    taoSection7PascalPrimeSourceListMass bs =
      taoSection7PascalPrimeSourcePathMass bs := by
  induction bs with
  | nil =>
      simp [taoSection7PascalPrimeSourceListMass,
        taoSection7PascalPrimeSourcePathMass]
  | cons b bs ih =>
      simp [taoSection7PascalPrimeSourceListMass,
        taoSection7PascalPrimeSourcePathMass,
        taoSection7PascalPrimeSourcePMF_apply_toReal]

theorem taoSection7PascalPrimeSourceListPMF_apply_length_toReal_eq_sourcePathMass
    (bs : List ℕ) :
    (taoSection7PascalPrimeSourceListPMF bs.length bs).toReal =
      taoSection7PascalPrimeSourcePathMass bs := by
  rw [taoSection7PascalPrimeSourceListPMF_apply_length_toReal,
    taoSection7PascalPrimeSourceListMass_eq_sourcePathMass]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldPMF
section
namespace Erdos1135

namespace Tao

def taoSection7HoldTerminalSum (pre : List ℕ) : ℕ :=
  pre.sum + 3

def taoSection7HoldPointOfPrefix (m : ℕ) (pre : List ℕ) :
    TaoSection7RenewalPoint :=
  { j := ⟨m + 1, Nat.succ_pos m⟩
    l := Int.ofNat (taoSection7HoldTerminalSum pre) }

@[simp] theorem taoSection7HoldPointOfPrefix_l (m : ℕ) (pre : List ℕ) :
    (taoSection7HoldPointOfPrefix m pre).l =
      Int.ofNat (taoSection7HoldTerminalSum pre) :=
  rfl

noncomputable def taoSection7HoldPMF : PMF TaoSection7RenewalPoint :=
  geom4Nat.bind fun m =>
    (taoSection7PascalPrimeSourceListPMF m).map
      fun pre => taoSection7HoldPointOfPrefix m pre

noncomputable def taoSection7HoldSourcePrefixPMF : PMF (ℕ × List ℕ) :=
  geom4Nat.bind fun m =>
    (taoSection7PascalPrimeSourceListPMF m).map fun pre => (m, pre)

theorem taoSection7HoldPMF_eq_sourcePrefixPMF_map :
    taoSection7HoldPMF =
      taoSection7HoldSourcePrefixPMF.map
        (fun x => taoSection7HoldPointOfPrefix x.1 x.2) := by
  unfold taoSection7HoldPMF taoSection7HoldSourcePrefixPMF
  rw [PMF.map_bind]
  congr
  funext m
  rw [PMF.map_comp]
  rfl

theorem taoSection7HoldSourcePrefixPMF_apply
    (m : ℕ) (pre : List ℕ) :
    taoSection7HoldSourcePrefixPMF (m, pre) =
      geom4Nat m * taoSection7PascalPrimeSourceListPMF m pre := by
  rw [taoSection7HoldSourcePrefixPMF, PMF.bind_apply]
  rw [tsum_eq_single m]
  · congr 1
    rw [PMF.map_apply]
    rw [tsum_eq_single pre]
    · simp
    · intro pre' hpre'
      have hpair : ¬ (m, pre) = (m, pre') := by
        intro h
        exact hpre' (Prod.ext_iff.mp h).2.symm
      simp [hpair]
  · intro m' hm'
    have hmap_zero :
        ((taoSection7PascalPrimeSourceListPMF m').map fun pre' => (m', pre'))
          (m, pre) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro pre'
      have hpair : ¬ (m, pre) = (m', pre') := by
        intro h
        exact hm' (Prod.ext_iff.mp h).1.symm
      simp [hpair]
    rw [hmap_zero, mul_zero]

theorem taoSection7HoldSourcePrefixPMF_apply_toReal
    (m : ℕ) (pre : List ℕ) :
    (taoSection7HoldSourcePrefixPMF (m, pre)).toReal =
      taoSection7Geom4MissMass m *
        (taoSection7PascalPrimeSourceListPMF m pre).toReal := by
  rw [taoSection7HoldSourcePrefixPMF_apply]
  rw [ENNReal.toReal_mul]
  rw [geom4Nat_apply_toReal]
  rfl

theorem taoSection7HoldPMF_apply_eq_zero_of_l_neg
    {h : TaoSection7RenewalPoint} (hl : h.l < 0) :
    taoSection7HoldPMF h = 0 := by
  rw [taoSection7HoldPMF, PMF.bind_apply, tsum_eq_zero_iff]
  intro m
  have hmap_zero :
      ((taoSection7PascalPrimeSourceListPMF m).map
        fun pre => taoSection7HoldPointOfPrefix m pre) h = 0 := by
    rw [PMF.map_apply, tsum_eq_zero_iff]
    intro pre
    have hnot : h ≠ taoSection7HoldPointOfPrefix m pre := by
      intro heq
      have hnonneg : (0 : ℤ) ≤ (taoSection7HoldPointOfPrefix m pre).l := by
        rw [taoSection7HoldPointOfPrefix_l]
        exact Int.natCast_nonneg _
      rw [← heq] at hnonneg
      exact (not_lt_of_ge hnonneg) hl
    simp [hnot]
  simp [hmap_zero]

def taoSection7HoldPMF_map_j_eq_geom4PNat : Prop :=
  taoSection7HoldPMF.map (fun p => p.j) = geom4PNat

theorem taoSection7HoldPMF_map_j_eq_geom4PNat_checked :
    taoSection7HoldPMF_map_j_eq_geom4PNat := by
  unfold taoSection7HoldPMF_map_j_eq_geom4PNat taoSection7HoldPMF geom4PNat
  rw [PMF.map_bind]
  congr
  funext m
  rw [PMF.map_comp]
  exact PMF.map_const (taoSection7PascalPrimeSourceListPMF m) (Nat.succPNat m)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldExpectation
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

theorem pmf_map_tsum_mul_ofReal_bounded
    {α β : Type*} (p : PMF α) (f : α → β) (W : β → ℝ) :
    (∑' b : β, p.map f b * ENNReal.ofReal (W b)) =
      ∑' a : α, p a * ENNReal.ofReal (W (f a)) := by
  classical
  calc
    (∑' b : β, p.map f b * ENNReal.ofReal (W b)) =
        ∑' b : β, (∑' a : α, if b = f a then p a else 0) *
          ENNReal.ofReal (W b) := by
      apply tsum_congr
      intro b
      rw [PMF.map_apply]
    _ = ∑' b : β, ∑' a : α,
        (if b = f a then p a else 0) * ENNReal.ofReal (W b) := by
      apply tsum_congr
      intro b
      rw [ENNReal.tsum_mul_right]
    _ = ∑' a : α, ∑' b : β,
        (if b = f a then p a else 0) * ENNReal.ofReal (W b) := by
      rw [tsum_comm]
    _ = ∑' a : α, p a * ENNReal.ofReal (W (f a)) := by
      apply tsum_congr
      intro a
      rw [tsum_eq_single (f a)]
      · simp
      · intro b hb
        simp [hb]

theorem pmf_map_weighted_tsum_toReal_eq_of_bounded01
    {α β : Type*} (p : PMF α) (f : α → β) (W : β → ℝ)
    (hW0 : ∀ b, 0 ≤ W b) (hW1 : ∀ b, W b ≤ 1) :
    (Summable fun b : β => (p.map f b).toReal * W b) ∧
    (Summable fun a : α => (p a).toReal * W (f a)) ∧
    (∑' b : β, (p.map f b).toReal * W b) =
      ∑' a : α, (p a).toReal * W (f a) := by
  classical
  let gB : β → ENNReal := fun b => p.map f b * ENNReal.ofReal (W b)
  let gA : α → ENNReal := fun a => p a * ENNReal.ofReal (W (f a))
  have hENN : (∑' b : β, gB b) = ∑' a : α, gA a := by
    simpa [gB, gA] using pmf_map_tsum_mul_ofReal_bounded p f W
  have hAfin : (∑' a : α, gA a) ≠ ⊤ := by
    have hle : (∑' a : α, gA a) ≤ ∑' a : α, p a := by
      apply tsum_le_tsum
      intro a
      have hweight : ENNReal.ofReal (W (f a)) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal (hW1 (f a))
      simpa [gA] using
        mul_le_mul_of_nonneg_left hweight (show 0 ≤ p a from bot_le)
    rw [PMF.tsum_coe] at hle
    intro htop
    rw [htop] at hle
    exact (not_le_of_gt ENNReal.one_lt_top) hle
  have hBfin : (∑' b : β, gB b) ≠ ⊤ := by
    rw [hENN]
    exact hAfin
  have hsumB : Summable fun b : β => (gB b).toReal :=
    ENNReal.summable_toReal hBfin
  have hsumA : Summable fun a : α => (gA a).toReal :=
    ENNReal.summable_toReal hAfin
  have htermB : ∀ b : β, (p.map f b).toReal * W b = (gB b).toReal := by
    intro b
    simp [gB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 b)]
  have htermA : ∀ a : α, (p a).toReal * W (f a) = (gA a).toReal := by
    intro a
    simp [gA, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hW0 (f a))]
  refine ⟨hsumB.congr (fun b => (htermB b).symm),
    hsumA.congr (fun a => (htermA a).symm), ?_⟩
  calc
    (∑' b : β, (p.map f b).toReal * W b) =
        ∑' b : β, (gB b).toReal := tsum_congr htermB
    _ = (∑' b : β, gB b).toReal := by
      rw [ENNReal.tsum_toReal_eq]
      intro b
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
    _ = (∑' a : α, gA a).toReal := by rw [hENN]
    _ = ∑' a : α, (gA a).toReal := by
      rw [ENNReal.tsum_toReal_eq]
      intro a
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top
    _ = ∑' a : α, (p a).toReal * W (f a) :=
      tsum_congr (fun a => (htermA a).symm)

theorem taoSection7HoldPMF_summable_toReal :
    Summable fun h : TaoSection7RenewalPoint => (taoSection7HoldPMF h).toReal := by
  exact ENNReal.summable_toReal taoSection7HoldPMF.tsum_coe_ne_top

theorem taoSection7HoldPMF_tsum_toReal :
    (∑' h : TaoSection7RenewalPoint, (taoSection7HoldPMF h).toReal) = 1 := by
  simpa using
    (ENNReal.tsum_toReal_eq
      (f := fun h : TaoSection7RenewalPoint => taoSection7HoldPMF h)
      (fun h => taoSection7HoldPMF.apply_ne_top h)).symm

noncomputable def taoSection7HoldExpectationFull
    (F : TaoSection7RenewalPoint → ℝ) : ℝ :=
  ∑' h : TaoSection7RenewalPoint, (taoSection7HoldPMF h).toReal * F h

theorem taoSection7HoldExpectationFull_summable_of_bounded01
    {F : TaoSection7RenewalPoint → ℝ}
    (hF0 : ∀ h, 0 ≤ F h) (hF1 : ∀ h, F h ≤ 1) :
    Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal * F h := by
  refine Summable.of_norm_bounded taoSection7HoldPMF_summable_toReal ?_
  intro h
  have hmass : 0 ≤ (taoSection7HoldPMF h).toReal := ENNReal.toReal_nonneg
  have hFabs : |F h| ≤ 1 := by
    rw [abs_of_nonneg (hF0 h)]
    exact hF1 h
  calc
    ‖(taoSection7HoldPMF h).toReal * F h‖
        = (taoSection7HoldPMF h).toReal * |F h| := by
          simp [Real.norm_eq_abs, abs_of_nonneg hmass]
    _ ≤ (taoSection7HoldPMF h).toReal * 1 := by
          exact mul_le_mul_of_nonneg_left hFabs hmass
    _ = (taoSection7HoldPMF h).toReal := by ring

theorem taoSection7HoldExpectationFull_le_one_of_bounded01
    {F : TaoSection7RenewalPoint → ℝ}
    (hF0 : ∀ h, 0 ≤ F h) (hF1 : ∀ h, F h ≤ 1) :
    taoSection7HoldExpectationFull F ≤ 1 := by
  unfold taoSection7HoldExpectationFull
  calc
    (∑' h : TaoSection7RenewalPoint, (taoSection7HoldPMF h).toReal * F h)
        ≤ ∑' h : TaoSection7RenewalPoint, (taoSection7HoldPMF h).toReal := by
          exact
            (taoSection7HoldExpectationFull_summable_of_bounded01 hF0 hF1).tsum_le_tsum
              (by
                intro h
                have hmass : 0 ≤ (taoSection7HoldPMF h).toReal :=
                  ENNReal.toReal_nonneg
                calc
                  (taoSection7HoldPMF h).toReal * F h
                      ≤ (taoSection7HoldPMF h).toReal * 1 := by
                        exact mul_le_mul_of_nonneg_left (hF1 h) hmass
                  _ = (taoSection7HoldPMF h).toReal := by ring)
              taoSection7HoldPMF_summable_toReal
    _ = 1 := taoSection7HoldPMF_tsum_toReal

theorem taoSection7HoldExpectationFull_mono_of_bounded01
    {F G : TaoSection7RenewalPoint → ℝ}
    (hF0 : ∀ h, 0 ≤ F h) (hF1 : ∀ h, F h ≤ 1)
    (hG0 : ∀ h, 0 ≤ G h) (hG1 : ∀ h, G h ≤ 1)
    (hFG : ∀ h, F h ≤ G h) :
    taoSection7HoldExpectationFull F ≤ taoSection7HoldExpectationFull G := by
  unfold taoSection7HoldExpectationFull
  exact
    (taoSection7HoldExpectationFull_summable_of_bounded01 hF0 hF1).tsum_le_tsum
      (by
        intro h
        exact mul_le_mul_of_nonneg_left (hFG h) ENNReal.toReal_nonneg)
      (taoSection7HoldExpectationFull_summable_of_bounded01 hG0 hG1)

theorem taoSection7HoldExpectationFull_tendsto_of_bounded01
    {F : ℕ → TaoSection7RenewalPoint → ℝ}
    {G : TaoSection7RenewalPoint → ℝ}
    (hlim : ∀ h,
      Filter.Tendsto (fun K : ℕ => F K h) Filter.atTop (𝓝 (G h)))
    (hF0 : ∀ K h, 0 ≤ F K h)
    (hF1 : ∀ K h, F K h ≤ 1) :
    Filter.Tendsto
      (fun K : ℕ => taoSection7HoldExpectationFull (fun h => F K h))
      Filter.atTop
      (𝓝 (taoSection7HoldExpectationFull G)) := by
  unfold taoSection7HoldExpectationFull
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun h : TaoSection7RenewalPoint => (taoSection7HoldPMF h).toReal)
    taoSection7HoldPMF_summable_toReal ?_ ?_
  · intro h
    exact (hlim h).const_mul (taoSection7HoldPMF h).toReal
  · exact Filter.Eventually.of_forall fun K h => by
      have hmass : 0 ≤ (taoSection7HoldPMF h).toReal := ENNReal.toReal_nonneg
      have hFabs : |F K h| ≤ 1 := by
        rw [abs_of_nonneg (hF0 K h)]
        exact hF1 K h
      calc
        ‖(taoSection7HoldPMF h).toReal * F K h‖
            = |(taoSection7HoldPMF h).toReal * F K h| := Real.norm_eq_abs _
        _ = (taoSection7HoldPMF h).toReal * |F K h| := by
            rw [abs_mul, abs_of_nonneg hmass]
        _ ≤ (taoSection7HoldPMF h).toReal * 1 := by
            exact mul_le_mul_of_nonneg_left hFabs hmass
        _ = (taoSection7HoldPMF h).toReal := by ring

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.HoldIID
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

noncomputable def taoSection7HoldListPMF : ℕ → PMF (List TaoSection7RenewalPoint)
  | 0 => PMF.pure []
  | n + 1 => taoSection7HoldPMF.bind fun h =>
      (taoSection7HoldListPMF n).map fun hs => h :: hs

noncomputable def taoSection7HoldSourcePrefixListPMF :
    ℕ → PMF (List (ℕ × List ℕ))
  | 0 => PMF.pure []
  | n + 1 => taoSection7HoldSourcePrefixPMF.bind fun x =>
      (taoSection7HoldSourcePrefixListPMF n).map fun xs => x :: xs

theorem taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq
    (N : ℕ) :
    (taoSection7HoldSourcePrefixListPMF N).map
      (fun xs => xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2) =
    taoSection7HoldListPMF N := by
  induction N with
  | zero =>
      change PMF.map (fun xs : List (ℕ × List ℕ) =>
          xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2) (PMF.pure []) =
        PMF.pure ([] : List TaoSection7RenewalPoint)
      rw [← PMF.bind_pure_comp]
      rw [PMF.pure_bind]
      rfl
  | succ N ih =>
      change PMF.map (fun xs : List (ℕ × List ℕ) =>
            xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2)
          (taoSection7HoldSourcePrefixPMF.bind fun x =>
            (taoSection7HoldSourcePrefixListPMF N).map fun xs => x :: xs) =
        taoSection7HoldPMF.bind fun h =>
          (taoSection7HoldListPMF N).map fun hs => h :: hs
      rw [PMF.map_bind]
      rw [taoSection7HoldPMF_eq_sourcePrefixPMF_map]
      rw [PMF.bind_map]
      congr
      funext x
      calc
        PMF.map (fun xs : List (ℕ × List ℕ) =>
            xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2)
            (PMF.map (fun xs : List (ℕ × List ℕ) => x :: xs)
              (taoSection7HoldSourcePrefixListPMF N))
            = PMF.map
                ((fun xs : List (ℕ × List ℕ) =>
                  xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2) ∘
                    (fun xs : List (ℕ × List ℕ) => x :: xs))
                (taoSection7HoldSourcePrefixListPMF N) := by
              rw [PMF.map_comp]
        _ = PMF.map
              (fun xs : List (ℕ × List ℕ) =>
                taoSection7HoldPointOfPrefix x.1 x.2 ::
                  xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2)
              (taoSection7HoldSourcePrefixListPMF N) := by
              apply congrArg
                (fun f => PMF.map f (taoSection7HoldSourcePrefixListPMF N))
              funext xs
              simp [Function.comp_apply]
        _ = PMF.map
              ((fun hs : List TaoSection7RenewalPoint =>
                  taoSection7HoldPointOfPrefix x.1 x.2 :: hs) ∘
                (fun xs : List (ℕ × List ℕ) =>
                  xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2))
              (taoSection7HoldSourcePrefixListPMF N) := rfl
        _ = PMF.map
              (fun hs : List TaoSection7RenewalPoint =>
                  taoSection7HoldPointOfPrefix x.1 x.2 :: hs)
              (PMF.map
                (fun xs : List (ℕ × List ℕ) =>
                  xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2)
                (taoSection7HoldSourcePrefixListPMF N)) := by
              rw [← PMF.map_comp]
        _ = PMF.map
              (fun hs : List TaoSection7RenewalPoint =>
                  taoSection7HoldPointOfPrefix x.1 x.2 :: hs)
              (taoSection7HoldListPMF N) := by
              rw [ih]

theorem taoSection7HoldSourcePrefixListPMF_zero_apply_cons
    (x : ℕ × List ℕ) (xs : List (ℕ × List ℕ)) :
    taoSection7HoldSourcePrefixListPMF 0 (x :: xs) = 0 := by
  simp [taoSection7HoldSourcePrefixListPMF]

theorem taoSection7HoldSourcePrefixListPMF_succ_apply_cons
    (n : ℕ) (x : ℕ × List ℕ) (xs : List (ℕ × List ℕ)) :
    taoSection7HoldSourcePrefixListPMF (n + 1) (x :: xs) =
      taoSection7HoldSourcePrefixPMF x *
        taoSection7HoldSourcePrefixListPMF n xs := by
  classical
  rw [taoSection7HoldSourcePrefixListPMF, PMF.bind_apply]
  have hmap : ∀ x' : ℕ × List ℕ,
      ((taoSection7HoldSourcePrefixListPMF n).map fun ys => x' :: ys) (x :: xs) =
        if x = x' then taoSection7HoldSourcePrefixListPMF n xs else 0 := by
    intro x'
    rw [PMF.map_apply]
    by_cases hx : x = x'
    · subst hx
      rw [tsum_eq_single xs]
      · simp
      · intro ys hys
        have hc : ¬ x :: xs = x :: ys := by
          intro hcons
          exact hys (List.cons.inj hcons).2.symm
        simp [hc]
    · have hnone : ∀ ys : List (ℕ × List ℕ), ¬ x :: xs = x' :: ys := by
        intro ys hcons
        exact hx (List.cons.inj hcons).1
      simp [hx, hnone]
  calc
    (∑' x' : ℕ × List ℕ,
        taoSection7HoldSourcePrefixPMF x' *
          ((taoSection7HoldSourcePrefixListPMF n).map fun ys => x' :: ys) (x :: xs))
        = ∑' x' : ℕ × List ℕ,
            taoSection7HoldSourcePrefixPMF x' *
              (if x = x' then taoSection7HoldSourcePrefixListPMF n xs else 0) := by
          apply tsum_congr
          intro x'
          rw [hmap x']
    _ = taoSection7HoldSourcePrefixPMF x *
          taoSection7HoldSourcePrefixListPMF n xs := by
          rw [tsum_eq_single x]
          · simp
          · intro x' hx'
            simp [hx'.symm]

theorem taoSection7HoldSourcePrefixListPMF_succ_apply_nil (n : ℕ) :
    taoSection7HoldSourcePrefixListPMF (n + 1) [] = 0 := by
  classical
  rw [taoSection7HoldSourcePrefixListPMF, PMF.bind_apply]
  simp [PMF.map_apply]

theorem taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
    (n : ℕ) (xs : List (ℕ × List ℕ)) (h : xs.length ≠ n) :
    taoSection7HoldSourcePrefixListPMF n xs = 0 := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => exact (h rfl).elim
      | cons x xs => exact taoSection7HoldSourcePrefixListPMF_zero_apply_cons x xs
  | succ n ih =>
      cases xs with
      | nil =>
          exact taoSection7HoldSourcePrefixListPMF_succ_apply_nil n
      | cons x xs =>
          rw [taoSection7HoldSourcePrefixListPMF_succ_apply_cons]
          have htail : xs.length ≠ n := by
            intro hlen
            exact h (by simp [hlen])
          rw [ih xs htail, mul_zero]

theorem taoSection7HoldListPMF_zero_apply_nil :
    taoSection7HoldListPMF 0 [] = 1 := by
  simp [taoSection7HoldListPMF]

theorem taoSection7HoldListPMF_zero_apply_cons
    (h : TaoSection7RenewalPoint) (hs : List TaoSection7RenewalPoint) :
    taoSection7HoldListPMF 0 (h :: hs) = 0 := by
  simp [taoSection7HoldListPMF]

theorem taoSection7HoldListPMF_succ_apply_cons
    (n : ℕ) (h : TaoSection7RenewalPoint) (hs : List TaoSection7RenewalPoint) :
    taoSection7HoldListPMF (n + 1) (h :: hs) =
      taoSection7HoldPMF h * taoSection7HoldListPMF n hs := by
  classical
  rw [taoSection7HoldListPMF, PMF.bind_apply]
  have hmap : ∀ h' : TaoSection7RenewalPoint,
      ((taoSection7HoldListPMF n).map fun ts => h' :: ts) (h :: hs) =
        if h = h' then taoSection7HoldListPMF n hs else 0 := by
    intro h'
    rw [PMF.map_apply]
    by_cases hh : h = h'
    · subst hh
      rw [tsum_eq_single hs]
      · simp
      · intro ts hts
        have hc : ¬ h :: hs = h :: ts := by
          intro hcons
          exact hts (List.cons.inj hcons).2.symm
        simp [hc]
    · have hnone : ∀ ts : List TaoSection7RenewalPoint, ¬ h :: hs = h' :: ts := by
        intro ts hcons
        exact hh (List.cons.inj hcons).1
      simp [hh, hnone]
  calc
    (∑' h' : TaoSection7RenewalPoint,
        taoSection7HoldPMF h' *
          ((taoSection7HoldListPMF n).map fun ts => h' :: ts) (h :: hs))
        = ∑' h' : TaoSection7RenewalPoint,
            taoSection7HoldPMF h' *
              (if h = h' then taoSection7HoldListPMF n hs else 0) := by
          apply tsum_congr
          intro h'
          rw [hmap h']
    _ = taoSection7HoldPMF h * taoSection7HoldListPMF n hs := by
          rw [tsum_eq_single h]
          · simp
          · intro h' hh'
            simp [hh'.symm]

theorem taoSection7HoldListPMF_succ_apply_nil (n : ℕ) :
    taoSection7HoldListPMF (n + 1) [] = 0 := by
  classical
  rw [taoSection7HoldListPMF, PMF.bind_apply]
  simp [PMF.map_apply]

theorem taoSection7HoldListPMF_apply_eq_zero_of_length_ne
    (n : ℕ) (hs : List TaoSection7RenewalPoint) (h : hs.length ≠ n) :
    taoSection7HoldListPMF n hs = 0 := by
  induction n generalizing hs with
  | zero =>
      cases hs with
      | nil => exact (h rfl).elim
      | cons h hs => simp [taoSection7HoldListPMF]
  | succ n ih =>
      cases hs with
      | nil =>
          exact taoSection7HoldListPMF_succ_apply_nil n
      | cons h hs =>
          rw [taoSection7HoldListPMF_succ_apply_cons]
          have htail : hs.length ≠ n := by
            intro hlen
            exact h (by simp [hlen])
          rw [ih hs htail, mul_zero]

theorem taoSection7HoldListPMF_map_take_eq
    (K L : ℕ) :
    (taoSection7HoldListPMF (K + L)).map (fun hs => hs.take K) =
      taoSection7HoldListPMF K := by
  induction K with
  | zero =>
      rw [Nat.zero_add]
      change PMF.map (fun hs : List TaoSection7RenewalPoint => hs.take 0)
          (taoSection7HoldListPMF L) = PMF.pure []
      exact PMF.map_const (taoSection7HoldListPMF L) ([] : List TaoSection7RenewalPoint)
  | succ K ih =>
      rw [Nat.succ_add]
      change PMF.map (fun hs : List TaoSection7RenewalPoint => hs.take (K + 1))
          (taoSection7HoldPMF.bind fun h =>
            (taoSection7HoldListPMF (K + L)).map fun hs => h :: hs) =
        taoSection7HoldPMF.bind fun h =>
          (taoSection7HoldListPMF K).map fun hs => h :: hs
      rw [PMF.map_bind]
      congr
      funext h
      calc
        PMF.map (fun hs : List TaoSection7RenewalPoint => hs.take (K + 1))
            (PMF.map (fun hs : List TaoSection7RenewalPoint => h :: hs)
              (taoSection7HoldListPMF (K + L)))
            = PMF.map
                ((fun hs : List TaoSection7RenewalPoint => hs.take (K + 1)) ∘
                  (fun hs : List TaoSection7RenewalPoint => h :: hs))
                (taoSection7HoldListPMF (K + L)) := by
              rw [PMF.map_comp]
        _ = PMF.map (fun hs : List TaoSection7RenewalPoint => h :: hs.take K)
              (taoSection7HoldListPMF (K + L)) := by
              apply congrArg
                (fun f => PMF.map f (taoSection7HoldListPMF (K + L)))
              funext hs
              rw [Function.comp_apply]
              rw [List.take_cons (Nat.succ_pos K)]
              simp
        _ = PMF.map ((fun hs : List TaoSection7RenewalPoint => h :: hs) ∘
                (fun hs : List TaoSection7RenewalPoint => hs.take K))
              (taoSection7HoldListPMF (K + L)) := rfl
        _ = PMF.map (fun hs : List TaoSection7RenewalPoint => h :: hs)
              (PMF.map (fun hs : List TaoSection7RenewalPoint => hs.take K)
                (taoSection7HoldListPMF (K + L))) := by
              rw [← PMF.map_comp]
        _ = PMF.map (fun hs : List TaoSection7RenewalPoint => h :: hs)
              (taoSection7HoldListPMF K) := by
              rw [ih]

theorem taoSection7HoldListPMF_map_take_drop_eq
    (K N : ℕ) :
    (taoSection7HoldListPMF (K + N)).map
        (fun full => (full.take K, full.drop K)) =
      (taoSection7HoldListPMF K).bind fun pre =>
        (taoSection7HoldListPMF N).map fun future => (pre, future) := by
  induction K with
  | zero =>
      rw [Nat.zero_add]
      change
        (taoSection7HoldListPMF N).map
            (fun full => (full.take 0, full.drop 0)) =
          (PMF.pure []).bind fun pre =>
            (taoSection7HoldListPMF N).map fun future => (pre, future)
      rw [PMF.pure_bind]
      apply congrArg (fun f => (taoSection7HoldListPMF N).map f)
      funext full
      simp
  | succ K ih =>
      rw [Nat.succ_add]
      change
        (taoSection7HoldPMF.bind fun h =>
            (taoSection7HoldListPMF (K + N)).map fun hs => h :: hs).map
            (fun full => (full.take (K + 1), full.drop (K + 1))) =
          (taoSection7HoldPMF.bind fun h =>
            (taoSection7HoldListPMF K).map fun hs => h :: hs).bind fun pre =>
              (taoSection7HoldListPMF N).map fun future => (pre, future)
      rw [PMF.map_bind, PMF.bind_bind]
      congr
      funext h
      calc
        ((taoSection7HoldListPMF (K + N)).map fun hs => h :: hs).map
            (fun full => (full.take (K + 1), full.drop (K + 1))) =
            (taoSection7HoldListPMF (K + N)).map
              (fun hs => (h :: hs.take K, hs.drop K)) := by
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (taoSection7HoldListPMF (K + N)).map f)
                funext hs
                simp [Function.comp_apply]
        _ = ((taoSection7HoldListPMF (K + N)).map
              (fun hs => (hs.take K, hs.drop K))).map
              (fun pair => (h :: pair.1, pair.2)) := by
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (taoSection7HoldListPMF (K + N)).map f)
                funext hs
                rfl
        _ = ((taoSection7HoldListPMF K).bind fun pre =>
              (taoSection7HoldListPMF N).map fun future =>
                (pre, future)).map
              (fun pair => (h :: pair.1, pair.2)) := by
                rw [ih]
        _ = (taoSection7HoldListPMF K).bind fun pre =>
              (taoSection7HoldListPMF N).map fun future =>
                (h :: pre, future) := by
                rw [PMF.map_bind]
                congr
                funext pre
                rw [PMF.map_comp]
                apply congrArg
                  (fun f => (taoSection7HoldListPMF N).map f)
                funext future
                rfl
        _ = ((taoSection7HoldListPMF K).map fun pre => h :: pre).bind
              (fun pre =>
                (taoSection7HoldListPMF N).map fun future =>
                  (pre, future)) := by
                rw [PMF.bind_map]
                rfl

theorem taoSection7HoldListPMF_map_take_eq_of_le
    {K N : ℕ} (hK : K ≤ N) :
    (taoSection7HoldListPMF N).map (fun hs => hs.take K) =
      taoSection7HoldListPMF K := by
  rw [← Nat.add_sub_of_le hK]
  exact taoSection7HoldListPMF_map_take_eq K (N - K)

theorem taoSection7HoldListPMF_map_take_apply_toReal_eq_of_le
    {K N : ℕ} (hK : K ≤ N)
    (hs : List TaoSection7RenewalPoint) :
    (((taoSection7HoldListPMF N).map
        (fun full : List TaoSection7RenewalPoint => full.take K)) hs).toReal =
      (taoSection7HoldListPMF K hs).toReal := by
  rw [taoSection7HoldListPMF_map_take_eq_of_le hK]

theorem taoSection7HoldSourcePrefixListPMF_map_take_holdPoint_eq_of_le
    {n N : ℕ} (hn : n ≤ N) :
    (taoSection7HoldSourcePrefixListPMF N).map
      (fun xs =>
        (xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2).take n) =
    taoSection7HoldListPMF n := by
  change PMF.map
      ((fun hs : List TaoSection7RenewalPoint => hs.take n) ∘
        (fun xs : List (ℕ × List ℕ) =>
          xs.map fun x => taoSection7HoldPointOfPrefix x.1 x.2))
      (taoSection7HoldSourcePrefixListPMF N) = taoSection7HoldListPMF n
  rw [← PMF.map_comp]
  rw [taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq]
  exact taoSection7HoldListPMF_map_take_eq_of_le hn

theorem taoSection7HoldListPMF_apply_eq_zero_of_exists_l_neg
    {n : ℕ} {hs : List TaoSection7RenewalPoint}
    (hbad : ∃ h, h ∈ hs ∧ h.l < 0) :
    taoSection7HoldListPMF n hs = 0 := by
  induction n generalizing hs with
  | zero =>
      cases hs with
      | nil =>
          rcases hbad with ⟨h, hmem, _hl⟩
          cases hmem
      | cons h hs =>
          exact taoSection7HoldListPMF_zero_apply_cons h hs
  | succ n ih =>
      cases hs with
      | nil =>
          rcases hbad with ⟨h, hmem, _hl⟩
          cases hmem
      | cons h hs =>
          rw [taoSection7HoldListPMF_succ_apply_cons]
          rcases hbad with ⟨hbad, hmem, hneg⟩
          rcases List.mem_cons.mp hmem with rfl | htail
          · rw [taoSection7HoldPMF_apply_eq_zero_of_l_neg hneg, zero_mul]
          · have htail_zero :
                taoSection7HoldListPMF n hs = 0 :=
              ih ⟨hbad, htail, hneg⟩
            rw [htail_zero, mul_zero]

theorem taoSection7HoldListPMF_toReal_eq_zero_of_exists_l_neg
    {n : ℕ} {hs : List TaoSection7RenewalPoint}
    (hbad : ∃ h, h ∈ hs ∧ h.l < 0) :
    (taoSection7HoldListPMF n hs).toReal = 0 := by
  rw [taoSection7HoldListPMF_apply_eq_zero_of_exists_l_neg hbad]
  rfl

noncomputable def taoSection7HoldListMass
    (hs : List TaoSection7RenewalPoint) : ℝ :=
  (hs.map fun h => (taoSection7HoldPMF h).toReal).prod

theorem taoSection7HoldListPMF_apply_length_toReal
    (hs : List TaoSection7RenewalPoint) :
    (taoSection7HoldListPMF hs.length hs).toReal =
      taoSection7HoldListMass hs := by
  induction hs with
  | nil =>
      simp [taoSection7HoldListPMF, taoSection7HoldListMass]
  | cons h hs ih =>
      rw [List.length_cons, taoSection7HoldListPMF_succ_apply_cons]
      rw [ENNReal.toReal_mul, ih]
      simp [taoSection7HoldListMass]

theorem taoSection7HoldListPMF_ne_zero_all_l_nonneg
    {n : ℕ} {hs : List TaoSection7RenewalPoint}
    (hmass : (taoSection7HoldListPMF n hs).toReal ≠ 0) :
    ∀ h, h ∈ hs → 0 ≤ h.l := by
  intro h hmem
  by_contra hnonneg
  exact hmass
    (taoSection7HoldListPMF_toReal_eq_zero_of_exists_l_neg
      (n := n) (hs := hs) ⟨h, hmem, lt_of_not_ge hnonneg⟩)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QExpectation
section
open scoped BigOperators

namespace Erdos1135

namespace Tao

def TaoSection7QBounded01
    (Q : TaoSection7RenewalPoint → ℝ) : Prop :=
  ∀ p, 0 ≤ Q p ∧ Q p ≤ 1

noncomputable def taoSection7FullHoldQRecursionRHS
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (Q : TaoSection7RenewalPoint → ℝ)
    (p : TaoSection7RenewalPoint) : ℝ :=
  taoSection7QWhiteFactor epsilon W p *
    taoSection7HoldExpectationFull (fun h => Q (p + h))

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QFiniteApprox
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

private theorem pmf_toReal_summable {α : Type*} (p : PMF α) :
    Summable fun a : α => (p a).toReal := by
  refine ENNReal.summable_toReal ?_
  rw [PMF.tsum_coe p]
  norm_num

private theorem pmf_toReal_tsum {α : Type*} (p : PMF α) :
    (∑' a : α, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq]
  · rw [PMF.tsum_coe p]
    norm_num
  · intro a
    exact PMF.apply_ne_top p a

theorem taoSection7HoldListPMF_summable_toReal
    (K : ℕ) :
    Summable fun hs : List TaoSection7RenewalPoint =>
      (taoSection7HoldListPMF K hs).toReal :=
  pmf_toReal_summable (taoSection7HoldListPMF K)

theorem taoSection7HoldListPMF_tsum_toReal
    (K : ℕ) :
    (∑' hs : List TaoSection7RenewalPoint,
      (taoSection7HoldListPMF K hs).toReal) = 1 :=
  pmf_toReal_tsum (taoSection7HoldListPMF K)

noncomputable def taoSection7QFiniteTerminalOneApprox
    (K : ℕ) (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) : ℝ :=
  ∑' hs : List TaoSection7RenewalPoint,
    (taoSection7HoldListPMF K hs).toReal *
      taoSection7QFinite epsilon W p hs

theorem taoSection7QFiniteTerminalOneApprox_summable
    {K : ℕ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) (p : TaoSection7RenewalPoint) :
    Summable fun hs : List TaoSection7RenewalPoint =>
      (taoSection7HoldListPMF K hs).toReal *
        taoSection7QFinite epsilon W p hs := by
  have hmass :
      Summable fun hs : List TaoSection7RenewalPoint =>
        (taoSection7HoldListPMF K hs).toReal :=
    taoSection7HoldListPMF_summable_toReal K
  refine Summable.of_norm_bounded hmass ?_
  intro hs
  have hm0 : 0 ≤ (taoSection7HoldListPMF K hs).toReal := ENNReal.toReal_nonneg
  have hq0 : 0 ≤ taoSection7QFinite epsilon W p hs :=
    taoSection7QFinite_nonneg epsilon W p hs
  have hq1 : taoSection7QFinite epsilon W p hs ≤ 1 :=
    taoSection7QFinite_le_one hepsilon W p hs
  have hqabs : |taoSection7QFinite epsilon W p hs| ≤ 1 :=
    abs_le.mpr ⟨by linarith [hq0], hq1⟩
  calc
    ‖(taoSection7HoldListPMF K hs).toReal *
        taoSection7QFinite epsilon W p hs‖
        = |(taoSection7HoldListPMF K hs).toReal *
            taoSection7QFinite epsilon W p hs| := Real.norm_eq_abs _
    _ = (taoSection7HoldListPMF K hs).toReal *
          |taoSection7QFinite epsilon W p hs| := by
        rw [abs_mul, abs_of_nonneg hm0]
    _ ≤ (taoSection7HoldListPMF K hs).toReal * 1 := by
        exact mul_le_mul_of_nonneg_left hqabs hm0
    _ = (taoSection7HoldListPMF K hs).toReal := by ring

theorem taoSection7QFiniteTerminalOneApprox_nonneg
    (K : ℕ) (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    0 ≤ taoSection7QFiniteTerminalOneApprox K epsilon W p := by
  unfold taoSection7QFiniteTerminalOneApprox
  exact tsum_nonneg fun hs =>
    mul_nonneg ENNReal.toReal_nonneg
      (taoSection7QFinite_nonneg epsilon W p hs)

theorem taoSection7QFiniteTerminalOneApprox_le_one
    {K : ℕ} {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) (p : TaoSection7RenewalPoint) :
    taoSection7QFiniteTerminalOneApprox K epsilon W p ≤ 1 := by
  unfold taoSection7QFiniteTerminalOneApprox
  have hterm :
      Summable fun hs : List TaoSection7RenewalPoint =>
        (taoSection7HoldListPMF K hs).toReal *
          taoSection7QFinite epsilon W p hs :=
    taoSection7QFiniteTerminalOneApprox_summable hepsilon W p
  have hmass :
      Summable fun hs : List TaoSection7RenewalPoint =>
        (taoSection7HoldListPMF K hs).toReal :=
    taoSection7HoldListPMF_summable_toReal K
  calc
    (∑' hs : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF K hs).toReal *
          taoSection7QFinite epsilon W p hs)
        ≤ ∑' hs : List TaoSection7RenewalPoint,
            (taoSection7HoldListPMF K hs).toReal := by
          exact hterm.tsum_le_tsum
            (fun hs => by
              have hm0 : 0 ≤ (taoSection7HoldListPMF K hs).toReal :=
                ENNReal.toReal_nonneg
              have hq1 : taoSection7QFinite epsilon W p hs ≤ 1 :=
                taoSection7QFinite_le_one hepsilon W p hs
              calc
                (taoSection7HoldListPMF K hs).toReal *
                    taoSection7QFinite epsilon W p hs
                    ≤ (taoSection7HoldListPMF K hs).toReal * 1 := by
                    exact mul_le_mul_of_nonneg_left hq1 hm0
                _ = (taoSection7HoldListPMF K hs).toReal := by ring)
            hmass
    _ = 1 := taoSection7HoldListPMF_tsum_toReal K

theorem taoSection7QFiniteTerminalOneApprox_zero
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QFiniteTerminalOneApprox 0 epsilon W p =
      taoSection7QWhiteFactor epsilon W p := by
  unfold taoSection7QFiniteTerminalOneApprox
  rw [tsum_eq_single ([] : List TaoSection7RenewalPoint)]
  · simp [taoSection7HoldListPMF_zero_apply_nil, taoSection7QFinite_nil]
  · intro hs hne
    cases hs with
    | nil => exact (hne rfl).elim
    | cons h hs =>
        rw [taoSection7HoldListPMF_zero_apply_cons]
        simp

theorem taoSection7QFinite_append_le_left
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) :
    ∀ (p : TaoSection7RenewalPoint)
      (xs ys : List TaoSection7RenewalPoint),
      taoSection7QFinite epsilon W p (xs ++ ys) ≤
        taoSection7QFinite epsilon W p xs := by
  intro p xs
  induction xs generalizing p with
  | nil =>
      intro ys
      cases ys with
      | nil =>
          rfl
      | cons h hs =>
          rw [List.nil_append, taoSection7QFinite_cons, taoSection7QFinite_nil]
          calc
            taoSection7QWhiteFactor epsilon W p *
                taoSection7QFinite epsilon W (p + h) hs
                ≤ taoSection7QWhiteFactor epsilon W p * 1 := by
                exact mul_le_mul_of_nonneg_left
                  (taoSection7QFinite_le_one hepsilon W (p + h) hs)
                  (taoSection7QWhiteFactor_nonneg epsilon W p)
            _ = taoSection7QWhiteFactor epsilon W p := by ring
  | cons h xs ih =>
      intro ys
      rw [List.cons_append, taoSection7QFinite_cons, taoSection7QFinite_cons]
      exact mul_le_mul_of_nonneg_left (ih (p + h) ys)
        (taoSection7QWhiteFactor_nonneg epsilon W p)

theorem taoSection7_tsum_list_eq_tsum_cons_of_nil_zero
    {f : List TaoSection7RenewalPoint → ℝ} (h0 : f [] = 0) :
    (∑' hs : List TaoSection7RenewalPoint, f hs) =
      ∑' x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint,
        f (x.1 :: x.2) := by
  classical
  let g : TaoSection7RenewalPoint × List TaoSection7RenewalPoint →
      List TaoSection7RenewalPoint := fun x => x.1 :: x.2
  have hg : Function.Injective g := by
    intro x y hxy
    cases x with
    | mk xh xt =>
        cases y with
        | mk yh yt =>
            simp [g] at hxy ⊢
            exact hxy
  have hsupp : Function.support f ⊆ Set.range g := by
    intro hs hhs
    cases hs with
    | nil =>
        exfalso
        exact hhs h0
    | cons h hs =>
        exact ⟨(h, hs), rfl⟩
  exact (hg.tsum_eq (f := f) hsupp).symm

theorem taoSection7HoldPMF_mul_holdListPMF_summable_toReal
    (K : ℕ) :
    Summable fun x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint =>
      (taoSection7HoldPMF x.1).toReal *
        (taoSection7HoldListPMF K x.2).toReal := by
  have hf : Summable fun h : TaoSection7RenewalPoint =>
      (taoSection7HoldPMF h).toReal := taoSection7HoldPMF_summable_toReal
  have hg : Summable fun hs : List TaoSection7RenewalPoint =>
      (taoSection7HoldListPMF K hs).toReal :=
    taoSection7HoldListPMF_summable_toReal K
  exact Summable.mul_of_nonneg
    (f := fun h : TaoSection7RenewalPoint => (taoSection7HoldPMF h).toReal)
    (g := fun hs : List TaoSection7RenewalPoint =>
      (taoSection7HoldListPMF K hs).toReal)
    hf hg
    (fun _h => ENNReal.toReal_nonneg)
    (fun _hs => ENNReal.toReal_nonneg)

theorem taoSection7HoldPMF_mul_holdListPMF_mul_QFinite_summable
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (K : ℕ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    Summable fun x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint =>
      (taoSection7HoldPMF x.1).toReal *
        (taoSection7HoldListPMF K x.2).toReal *
        taoSection7QFinite epsilon W (p + x.1) x.2 := by
  have hmass :
      Summable fun x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint =>
        (taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal :=
    taoSection7HoldPMF_mul_holdListPMF_summable_toReal K
  refine Summable.of_norm_bounded hmass ?_
  intro x
  have hm0 : 0 ≤ (taoSection7HoldPMF x.1).toReal *
      (taoSection7HoldListPMF K x.2).toReal :=
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hq0 : 0 ≤ taoSection7QFinite epsilon W (p + x.1) x.2 :=
    taoSection7QFinite_nonneg epsilon W (p + x.1) x.2
  have hq1 : taoSection7QFinite epsilon W (p + x.1) x.2 ≤ 1 :=
    taoSection7QFinite_le_one hepsilon W (p + x.1) x.2
  have hqabs : |taoSection7QFinite epsilon W (p + x.1) x.2| ≤ 1 := by
    rw [abs_of_nonneg hq0]
    exact hq1
  calc
    ‖(taoSection7HoldPMF x.1).toReal *
        (taoSection7HoldListPMF K x.2).toReal *
        taoSection7QFinite epsilon W (p + x.1) x.2‖
        = |((taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal) *
          taoSection7QFinite epsilon W (p + x.1) x.2| := by
            rw [Real.norm_eq_abs]
    _ = ((taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal) *
          |taoSection7QFinite epsilon W (p + x.1) x.2| := by
            rw [abs_mul, abs_of_nonneg hm0]
    _ ≤ ((taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal) * 1 := by
            exact mul_le_mul_of_nonneg_left hqabs hm0
    _ = (taoSection7HoldPMF x.1).toReal *
          (taoSection7HoldListPMF K x.2).toReal := by ring

theorem taoSection7QFiniteTerminalOneApprox_succ
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (K : ℕ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QFiniteTerminalOneApprox (K + 1) epsilon W p =
      taoSection7QWhiteFactor epsilon W p *
        taoSection7HoldExpectationFull
          (fun h => taoSection7QFiniteTerminalOneApprox K epsilon W (p + h)) := by
  unfold taoSection7QFiniteTerminalOneApprox
  unfold taoSection7HoldExpectationFull
  have hnil :
      (taoSection7HoldListPMF (K + 1) ([] : List TaoSection7RenewalPoint)).toReal *
          taoSection7QFinite epsilon W p [] = 0 := by
    rw [taoSection7HoldListPMF_succ_apply_nil]
    simp
  calc
    (∑' hs : List TaoSection7RenewalPoint,
        (taoSection7HoldListPMF (K + 1) hs).toReal *
          taoSection7QFinite epsilon W p hs)
        = ∑' x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint,
            (taoSection7HoldListPMF (K + 1) (x.1 :: x.2)).toReal *
              taoSection7QFinite epsilon W p (x.1 :: x.2) := by
          exact taoSection7_tsum_list_eq_tsum_cons_of_nil_zero
            (f := fun hs : List TaoSection7RenewalPoint =>
              (taoSection7HoldListPMF (K + 1) hs).toReal *
                taoSection7QFinite epsilon W p hs)
            hnil
    _ = ∑' x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint,
          taoSection7QWhiteFactor epsilon W p *
            ((taoSection7HoldPMF x.1).toReal *
              (taoSection7HoldListPMF K x.2).toReal *
              taoSection7QFinite epsilon W (p + x.1) x.2) := by
          apply tsum_congr
          intro x
          rw [taoSection7HoldListPMF_succ_apply_cons]
          rw [taoSection7QFinite_cons]
          rw [ENNReal.toReal_mul]
          ring
    _ = taoSection7QWhiteFactor epsilon W p *
          (∑' x : TaoSection7RenewalPoint × List TaoSection7RenewalPoint,
            (taoSection7HoldPMF x.1).toReal *
              (taoSection7HoldListPMF K x.2).toReal *
              taoSection7QFinite epsilon W (p + x.1) x.2) := by
          rw [tsum_mul_left]
    _ = taoSection7QWhiteFactor epsilon W p *
          (∑' h : TaoSection7RenewalPoint,
            (taoSection7HoldPMF h).toReal *
              (∑' hs : List TaoSection7RenewalPoint,
                (taoSection7HoldListPMF K hs).toReal *
                  taoSection7QFinite epsilon W (p + h) hs)) := by
          congr 1
          have hsum :=
            taoSection7HoldPMF_mul_holdListPMF_mul_QFinite_summable
              hepsilon K W p
          have hfiber :
              ∀ h : TaoSection7RenewalPoint,
              Summable fun hs : List TaoSection7RenewalPoint =>
                (taoSection7HoldPMF h).toReal *
                    (taoSection7HoldListPMF K hs).toReal *
                    taoSection7QFinite epsilon W (p + h) hs := by
            intro h
            have hterm :
                Summable fun hs : List TaoSection7RenewalPoint =>
                  (taoSection7HoldListPMF K hs).toReal *
                    taoSection7QFinite epsilon W (p + h) hs :=
              taoSection7QFiniteTerminalOneApprox_summable hepsilon W (p + h)
            simpa [mul_assoc] using hterm.mul_left (taoSection7HoldPMF h).toReal
          rw [Summable.tsum_prod' hsum hfiber]
          apply tsum_congr
          intro h
          simpa [mul_assoc] using
            (tsum_mul_left
              (a := (taoSection7HoldPMF h).toReal)
              (f := fun hs : List TaoSection7RenewalPoint =>
                (taoSection7HoldListPMF K hs).toReal *
                  taoSection7QFinite epsilon W (p + h) hs))
    _ = taoSection7QWhiteFactor epsilon W p *
          (∑' h : TaoSection7RenewalPoint,
            (taoSection7HoldPMF h).toReal *
              (∑' hs : List TaoSection7RenewalPoint,
                (taoSection7HoldListPMF K hs).toReal *
                  taoSection7QFinite epsilon W (p + h) hs)) := by
          rfl

theorem taoSection7QFiniteTerminalOneApprox_succ_le
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (K : ℕ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QFiniteTerminalOneApprox (K + 1) epsilon W p ≤
      taoSection7QFiniteTerminalOneApprox K epsilon W p := by
  induction K generalizing p with
  | zero =>
      rw [taoSection7QFiniteTerminalOneApprox_succ hepsilon 0 W p]
      rw [taoSection7QFiniteTerminalOneApprox_zero]
      have hExpLe :
          taoSection7HoldExpectationFull
              (fun h : TaoSection7RenewalPoint =>
                taoSection7QFiniteTerminalOneApprox 0 epsilon W (p + h)) ≤ 1 :=
        taoSection7HoldExpectationFull_le_one_of_bounded01
          (fun h =>
            taoSection7QFiniteTerminalOneApprox_nonneg 0 epsilon W (p + h))
          (fun h =>
            taoSection7QFiniteTerminalOneApprox_le_one (K := 0) hepsilon W (p + h))
      calc
        taoSection7QWhiteFactor epsilon W p *
            taoSection7HoldExpectationFull
              (fun h : TaoSection7RenewalPoint =>
                taoSection7QFiniteTerminalOneApprox 0 epsilon W (p + h))
            ≤ taoSection7QWhiteFactor epsilon W p * 1 := by
              exact mul_le_mul_of_nonneg_left hExpLe
                (taoSection7QWhiteFactor_nonneg epsilon W p)
        _ = taoSection7QWhiteFactor epsilon W p := by ring
  | succ K ih =>
      rw [taoSection7QFiniteTerminalOneApprox_succ hepsilon (K + 1) W p]
      rw [taoSection7QFiniteTerminalOneApprox_succ hepsilon K W p]
      exact mul_le_mul_of_nonneg_left
        (taoSection7HoldExpectationFull_mono_of_bounded01
          (fun h =>
            taoSection7QFiniteTerminalOneApprox_nonneg (K + 1) epsilon W (p + h))
          (fun h =>
            taoSection7QFiniteTerminalOneApprox_le_one (K := K + 1)
              hepsilon W (p + h))
          (fun h =>
            taoSection7QFiniteTerminalOneApprox_nonneg K epsilon W (p + h))
          (fun h =>
            taoSection7QFiniteTerminalOneApprox_le_one (K := K)
              hepsilon W (p + h))
          (fun h => ih (p + h)))
        (taoSection7QWhiteFactor_nonneg epsilon W p)

theorem taoSection7QFiniteTerminalOneApprox_add_le_left
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (K L : ℕ) (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7QFiniteTerminalOneApprox (K + L) epsilon W p ≤
      taoSection7QFiniteTerminalOneApprox K epsilon W p := by
  induction L with
  | zero =>
      rw [Nat.add_zero]
  | succ L ih =>
      rw [Nat.add_succ]
      exact
        (taoSection7QFiniteTerminalOneApprox_succ_le
          hepsilon (K + L) W p).trans ih

def TaoSection7ActualQFiniteLimitStatement
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop)
    (Q : TaoSection7RenewalPoint → ℝ) : Prop :=
  ∀ p : TaoSection7RenewalPoint,
    Filter.Tendsto
      (fun K : ℕ => taoSection7QFiniteTerminalOneApprox K epsilon W p)
      Filter.atTop
      (𝓝 (Q p))

theorem taoSection7ActualQ_nonneg_of_finiteLimit
    {epsilon : ℝ} {W : TaoSection7RenewalPoint → Prop}
    {Q : TaoSection7RenewalPoint → ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (p : TaoSection7RenewalPoint) :
    0 ≤ Q p := by
  exact ge_of_tendsto (hQ p)
    (Filter.Eventually.of_forall fun K =>
      taoSection7QFiniteTerminalOneApprox_nonneg K epsilon W p)

theorem taoSection7ActualQ_le_one_of_finiteLimit
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint → Prop}
    {Q : TaoSection7RenewalPoint → ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (p : TaoSection7RenewalPoint) :
    Q p ≤ 1 := by
  exact le_of_tendsto (hQ p)
    (Filter.Eventually.of_forall fun K =>
      taoSection7QFiniteTerminalOneApprox_le_one hepsilon W p)

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QActualRecursion
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

theorem taoSection7ActualQ_fullHoldQRecursion_of_finiteLimit
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    {W : TaoSection7RenewalPoint → Prop}
    {Q : TaoSection7RenewalPoint → ℝ}
    (hQ : TaoSection7ActualQFiniteLimitStatement epsilon W Q)
    (p : TaoSection7RenewalPoint) :
    Q p = taoSection7FullHoldQRecursionRHS epsilon W Q p := by
  let A : ℕ → TaoSection7RenewalPoint → ℝ :=
    fun K q => taoSection7QFiniteTerminalOneApprox K epsilon W q
  have hshift :
      Filter.Tendsto (fun K : ℕ => A (K + 1) p)
        Filter.atTop (𝓝 (Q p)) := by
    exact (hQ p).comp (Filter.tendsto_add_atTop_nat 1)
  have hleft :
      Filter.Tendsto
        (fun K : ℕ =>
          taoSection7QWhiteFactor epsilon W p *
            taoSection7HoldExpectationFull (fun h => A K (p + h)))
        Filter.atTop (𝓝 (Q p)) := by
    refine hshift.congr' ?_
    exact Filter.Eventually.of_forall fun K => by
      dsimp [A]
      exact taoSection7QFiniteTerminalOneApprox_succ hepsilon K W p
  have hexp :
      Filter.Tendsto
        (fun K : ℕ =>
          taoSection7HoldExpectationFull (fun h => A K (p + h)))
        Filter.atTop
        (𝓝 (taoSection7HoldExpectationFull (fun h => Q (p + h)))) := by
    refine taoSection7HoldExpectationFull_tendsto_of_bounded01 ?_ ?_ ?_
    · intro h
      exact hQ (p + h)
    · intro K h
      exact taoSection7QFiniteTerminalOneApprox_nonneg K epsilon W (p + h)
    · intro K h
      exact taoSection7QFiniteTerminalOneApprox_le_one (K := K) hepsilon W (p + h)
  have hright :
      Filter.Tendsto
        (fun K : ℕ =>
          taoSection7QWhiteFactor epsilon W p *
            taoSection7HoldExpectationFull (fun h => A K (p + h)))
        Filter.atTop
        (𝓝 (taoSection7FullHoldQRecursionRHS epsilon W Q p)) := by
    unfold taoSection7FullHoldQRecursionRHS
    exact tendsto_const_nhds.mul hexp
  exact tendsto_nhds_unique hleft hright

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.QActualLimit
section
open scoped BigOperators Topology

namespace Erdos1135

namespace Tao

theorem taoSection7QFiniteTerminalOneApprox_antitone
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    Antitone fun K : ℕ =>
      taoSection7QFiniteTerminalOneApprox K epsilon W p := by
  intro K L hKL
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hKL
  exact taoSection7QFiniteTerminalOneApprox_add_le_left hepsilon K D W p

noncomputable def taoSection7ActualQFiniteLimit
    (epsilon : ℝ) (W : TaoSection7RenewalPoint → Prop) :
    TaoSection7RenewalPoint → ℝ :=
  fun p => ⨅ K : ℕ, taoSection7QFiniteTerminalOneApprox K epsilon W p

theorem taoSection7ActualQFiniteLimit_statement
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) :
    TaoSection7ActualQFiniteLimitStatement epsilon W
      (taoSection7ActualQFiniteLimit epsilon W) := by
  intro p
  unfold taoSection7ActualQFiniteLimit
  refine tendsto_atTop_ciInf
    (taoSection7QFiniteTerminalOneApprox_antitone hepsilon W p) ?_
  refine ⟨0, ?_⟩
  intro x hx
  rcases hx with ⟨K, rfl⟩
  exact taoSection7QFiniteTerminalOneApprox_nonneg K epsilon W p

theorem taoSection7ActualQFiniteLimit_bounded01
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop) :
    TaoSection7QBounded01 (taoSection7ActualQFiniteLimit epsilon W) := by
  intro p
  have hQ := taoSection7ActualQFiniteLimit_statement hepsilon W
  exact
    ⟨taoSection7ActualQ_nonneg_of_finiteLimit hQ p,
      taoSection7ActualQ_le_one_of_finiteLimit hepsilon hQ p⟩

theorem taoSection7ActualQFiniteLimit_fullHoldQRecursion
    {epsilon : ℝ} (hepsilon : 0 ≤ epsilon)
    (W : TaoSection7RenewalPoint → Prop)
    (p : TaoSection7RenewalPoint) :
    taoSection7ActualQFiniteLimit epsilon W p =
      taoSection7FullHoldQRecursionRHS epsilon W
        (taoSection7ActualQFiniteLimit epsilon W) p := by
  exact taoSection7ActualQ_fullHoldQRecursion_of_finiteLimit hepsilon
    (taoSection7ActualQFiniteLimit_statement hepsilon W) p

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SourceActualQ
section
namespace Erdos1135

namespace Tao

noncomputable def taoSection7SourceActualW
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) :
    TaoSection7RenewalPoint → Prop :=
  taoSection7SourceWhiteRenewal
    (taoSection7SourceWhiteWCutoff n xi epsilon (n / 2))

noncomputable def taoSection7SourceActualQ
    (n : ℕ) (xi : ZMod (3 ^ n)) (epsilon : ℝ) :
    TaoSection7RenewalPoint → ℝ :=
  taoSection7ActualQFiniteLimit epsilon
    (taoSection7SourceActualW n xi epsilon)

theorem taoSection7SourceActualQ_finiteLimit
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    TaoSection7ActualQFiniteLimitStatement epsilon
      (taoSection7SourceActualW n xi epsilon)
      (taoSection7SourceActualQ n xi epsilon) :=
  taoSection7ActualQFiniteLimit_statement hepsilon
    (taoSection7SourceActualW n xi epsilon)

theorem taoSection7SourceActualQ_bounded01
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) :
    TaoSection7QBounded01
      (taoSection7SourceActualQ n xi epsilon) :=
  taoSection7ActualQFiniteLimit_bounded01 hepsilon
    (taoSection7SourceActualW n xi epsilon)

theorem taoSection7SourceActualQ_nonneg
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (p : TaoSection7RenewalPoint) :
    0 ≤ taoSection7SourceActualQ n xi epsilon p :=
  (taoSection7SourceActualQ_bounded01
    (n := n) (xi := xi) hepsilon p).1

theorem taoSection7SourceActualQ_fullHoldQRecursion
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (p : TaoSection7RenewalPoint) :
    taoSection7SourceActualQ n xi epsilon p =
      taoSection7FullHoldQRecursionRHS epsilon
        (taoSection7SourceActualW n xi epsilon)
        (taoSection7SourceActualQ n xi epsilon) p :=
  taoSection7ActualQFiniteLimit_fullHoldQRecursion hepsilon
    (taoSection7SourceActualW n xi epsilon) p

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SourceCutoffStabilization
section
namespace Erdos1135

namespace Tao

open scoped Topology

private theorem taoSection7HoldExpectationFull_one :
    taoSection7HoldExpectationFull
        (fun _h : TaoSection7RenewalPoint => (1 : ℝ)) = 1 := by
  unfold taoSection7HoldExpectationFull
  simpa using taoSection7HoldPMF_tsum_toReal

theorem taoSection7SourceActualW_false_of_cutoff_lt
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    {p : TaoSection7RenewalPoint}
    (hp : n / 2 < (p.j : ℕ)) :
    ¬ taoSection7SourceActualW n xi epsilon p := by
  unfold taoSection7SourceActualW taoSection7SourceWhiteRenewal
  exact taoSection7SourceWhiteWCutoff_false_of_lt hp

theorem taoSection7QFiniteTerminalOneApprox_source_eq_one_of_cutoff_lt
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (K : ℕ)
    (p : TaoSection7RenewalPoint)
    (hp : n / 2 < (p.j : ℕ)) :
    taoSection7QFiniteTerminalOneApprox K epsilon
        (taoSection7SourceActualW n xi epsilon) p = 1 := by
  induction K generalizing p with
  | zero =>
      rw [taoSection7QFiniteTerminalOneApprox_zero]
      simp [taoSection7QWhiteFactor,
        taoSection7SourceActualW_false_of_cutoff_lt hp]
  | succ K ih =>
      rw [taoSection7QFiniteTerminalOneApprox_succ hepsilon]
      have hfactor :
          taoSection7QWhiteFactor epsilon
              (taoSection7SourceActualW n xi epsilon) p = 1 := by
        simp [taoSection7QWhiteFactor,
          taoSection7SourceActualW_false_of_cutoff_lt hp]
      rw [hfactor]
      have hnext :
          (fun h : TaoSection7RenewalPoint =>
              taoSection7QFiniteTerminalOneApprox K epsilon
                (taoSection7SourceActualW n xi epsilon) (p + h)) =
            fun _h => 1 := by
        funext h
        apply ih
        have hj :
            (p.j : ℕ) < ((p + h).j : ℕ) := by
          simp [PNat.add_coe]
        omega
      rw [hnext, taoSection7HoldExpectationFull_one]
      norm_num

theorem taoSection7QFiniteTerminalOneApprox_source_add_eq_left_of_le
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon) (K D : ℕ)
    (p : TaoSection7RenewalPoint)
    (horizon : n / 2 ≤ (p.j : ℕ) + K) :
    taoSection7QFiniteTerminalOneApprox (K + D) epsilon
        (taoSection7SourceActualW n xi epsilon) p =
      taoSection7QFiniteTerminalOneApprox K epsilon
        (taoSection7SourceActualW n xi epsilon) p := by
  induction K generalizing p with
  | zero =>
      cases D with
      | zero => simp
      | succ D =>
          rw [Nat.zero_add,
            taoSection7QFiniteTerminalOneApprox_succ hepsilon,
            taoSection7QFiniteTerminalOneApprox_zero]
          have hnext :
              (fun h : TaoSection7RenewalPoint =>
                  taoSection7QFiniteTerminalOneApprox D epsilon
                    (taoSection7SourceActualW n xi epsilon) (p + h)) =
                fun _h => 1 := by
            funext h
            apply taoSection7QFiniteTerminalOneApprox_source_eq_one_of_cutoff_lt
              hepsilon
            have hj : (p.j : ℕ) < ((p + h).j : ℕ) := by
              simp [PNat.add_coe]
            omega
          rw [hnext, taoSection7HoldExpectationFull_one]
          ring
  | succ K ih =>
      have hindex : K + 1 + D = (K + D) + 1 := by omega
      rw [hindex,
        taoSection7QFiniteTerminalOneApprox_succ hepsilon,
        taoSection7QFiniteTerminalOneApprox_succ hepsilon]
      congr 1
      unfold taoSection7HoldExpectationFull
      apply tsum_congr
      intro h
      congr 1
      apply ih
      have hj : (p.j : ℕ) < ((p + h).j : ℕ) := by
        simp [PNat.add_coe]
      omega

theorem taoSection7SourceActualQ_eq_terminalOneApprox_of_le
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (p : TaoSection7RenewalPoint) (K : ℕ)
    (horizon : n / 2 ≤ (p.j : ℕ) + K) :
    taoSection7SourceActualQ n xi epsilon p =
      taoSection7QFiniteTerminalOneApprox K epsilon
        (taoSection7SourceActualW n xi epsilon) p := by
  have hconst :
      Filter.Tendsto
        (fun L : ℕ =>
          taoSection7QFiniteTerminalOneApprox L epsilon
            (taoSection7SourceActualW n xi epsilon) p)
        Filter.atTop
        (𝓝 (taoSection7QFiniteTerminalOneApprox K epsilon
          (taoSection7SourceActualW n xi epsilon) p)) :=
    tendsto_atTop_of_eventually_const (i₀ := K) fun L hKL => by
      obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hKL
      exact taoSection7QFiniteTerminalOneApprox_source_add_eq_left_of_le
        (xi := xi) hepsilon K D p horizon
  exact tendsto_nhds_unique
    (taoSection7SourceActualQ_finiteLimit hepsilon p) hconst

theorem taoSection7SourceActualQ_eq_one_of_cutoff_lt
    {n : ℕ} {xi : ZMod (3 ^ n)} {epsilon : ℝ}
    (hepsilon : 0 ≤ epsilon)
    (p : TaoSection7RenewalPoint)
    (hp : n / 2 < (p.j : ℕ)) :
    taoSection7SourceActualQ n xi epsilon p = 1 := by
  rw [taoSection7SourceActualQ_eq_terminalOneApprox_of_le
      hepsilon p 0 (by omega),
    taoSection7QFiniteTerminalOneApprox_zero]
  simp [taoSection7QWhiteFactor,
    taoSection7SourceActualW_false_of_cutoff_lt hp]

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.SourceRegeneration
section
namespace Erdos1135

namespace Tao

private theorem taoSection7Geom4MissMass_succ_regeneration (m : ℕ) :
    taoSection7Geom4MissMass (m + 1) =
      (3 / 4 : ℝ) * taoSection7Geom4MissMass m := by
  unfold taoSection7Geom4MissMass
  rw [pow_succ]
  ring

private theorem taoSection7HoldSourcePrefixPMF_apply_eq_zero_of_length_ne
    (m : ℕ) (pre : List ℕ) (h : pre.length ≠ m) :
    taoSection7HoldSourcePrefixPMF (m, pre) = 0 := by
  rw [taoSection7HoldSourcePrefixPMF_apply,
    taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne m pre h,
    mul_zero]

private theorem taoSection7HoldSourcePrefixPMF_succ_three
    (m : ℕ) (pre : List ℕ) :
    taoSection7HoldSourcePrefixPMF (m + 1, 3 :: pre) = 0 := by
  rw [taoSection7HoldSourcePrefixPMF_apply,
    taoSection7PascalPrimeSourceListPMF_succ_apply_cons,
    taoSection7PascalPrimeSourcePMF_three,
    zero_mul, mul_zero]

private theorem taoSection7HoldSourcePrefixPMF_succ_cons_toReal
    (m b : ℕ) (pre : List ℕ) (hb : b ≠ 3) :
    (taoSection7HoldSourcePrefixPMF (m + 1, b :: pre)).toReal =
      (taoSection7PascalSourcePMF b).toReal *
        (taoSection7HoldSourcePrefixPMF (m, pre)).toReal := by
  rw [taoSection7HoldSourcePrefixPMF_apply_toReal,
    taoSection7HoldSourcePrefixPMF_apply_toReal,
    taoSection7PascalPrimeSourceListPMF_succ_apply_cons,
    ENNReal.toReal_mul,
    taoSection7Geom4MissMass_succ_regeneration,
    taoSection7PascalPrimeSourcePMF_apply_toReal,
    taoSection7PascalPrimeSourceMass_of_ne_three hb,
    taoSection7PascalSourcePMF_apply_toReal]
  ring

private noncomputable def taoSection7HoldSourcePrefixRegeneratedPMF :
    PMF (ℕ × List ℕ) :=
  taoSection7PascalSourcePMF.bind fun b =>
    if b = 3 then
      PMF.pure (0, [])
    else
      taoSection7HoldSourcePrefixPMF.map fun x =>
        (x.1 + 1, b :: x.2)

private theorem taoSection7HoldSourcePrefixPMF_map_miss_apply
    (c m b : ℕ) (pre : List ℕ) :
    (taoSection7HoldSourcePrefixPMF.map
        (fun x => (x.1 + 1, c :: x.2))) (m + 1, b :: pre) =
      if b = c then taoSection7HoldSourcePrefixPMF (m, pre) else 0 := by
  classical
  rw [PMF.map_apply]
  by_cases hbc : b = c
  · subst c
    rw [tsum_eq_single (m, pre)]
    · simp
    · rintro ⟨k, xs⟩ hne
      have hpair : ¬(m + 1, b :: pre) = (k + 1, b :: xs) := by
        intro h
        have hk : m = k := by
          have := congrArg Prod.fst h
          omega
        have hxs : pre = xs := (List.cons.inj (congrArg Prod.snd h)).2
        exact hne (Prod.ext hk hxs).symm
      simp [hpair]
  · rw [ite_eq_right hbc, tsum_eq_zero_iff]
    rintro ⟨k, xs⟩
    have hpair : ¬(m + 1, b :: pre) = (k + 1, c :: xs) := by
      intro h
      exact hbc (List.cons.inj (congrArg Prod.snd h)).1
    simp [hpair]

private theorem taoSection7HoldSourcePrefixRegeneratedPMF_succ_cons_apply
    (m b : ℕ) (pre : List ℕ) :
    taoSection7HoldSourcePrefixRegeneratedPMF (m + 1, b :: pre) =
      if b = 3 then 0 else
        taoSection7PascalSourcePMF b *
          taoSection7HoldSourcePrefixPMF (m, pre) := by
  classical
  rw [taoSection7HoldSourcePrefixRegeneratedPMF, PMF.bind_apply]
  by_cases hb : b = 3
  · subst b
    rw [ite_eq_left rfl, tsum_eq_zero_iff]
    intro c
    by_cases hc : c = 3
    · subst c
      simp
    · rw [ite_eq_right hc, taoSection7HoldSourcePrefixPMF_map_miss_apply]
      simp [Ne.symm hc]
  · rw [ite_eq_right hb, tsum_eq_single b]
    · rw [ite_eq_right hb, taoSection7HoldSourcePrefixPMF_map_miss_apply]
      simp
    · intro c hcb
      by_cases hc : c = 3
      · subst c
        simp
      · rw [ite_eq_right hc, taoSection7HoldSourcePrefixPMF_map_miss_apply]
        simp [Ne.symm hcb]

private theorem taoSection7HoldSourcePrefixRegeneratedPMF_zero_nil_apply :
    taoSection7HoldSourcePrefixRegeneratedPMF (0, []) =
      taoSection7PascalSourcePMF 3 := by
  classical
  rw [taoSection7HoldSourcePrefixRegeneratedPMF, PMF.bind_apply,
    tsum_eq_single 3]
  · simp
  · intro c hc
    by_cases hc3 : c = 3
    · exact (hc hc3).elim
    · rw [ite_eq_right hc3]
      have hmap :
          (taoSection7HoldSourcePrefixPMF.map fun x =>
            (x.1 + 1, c :: x.2)) (0, []) = 0 := by
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro x
        have hpair : ¬(0, []) = (x.1 + 1, c :: x.2) := by
          intro h
          have := congrArg Prod.fst h
          omega
        simp [hpair]
      rw [hmap, mul_zero]

private theorem taoSection7HoldSourcePrefixRegeneratedPMF_zero_cons_apply
    (b : ℕ) (pre : List ℕ) :
    taoSection7HoldSourcePrefixRegeneratedPMF (0, b :: pre) = 0 := by
  classical
  rw [taoSection7HoldSourcePrefixRegeneratedPMF, PMF.bind_apply,
    tsum_eq_zero_iff]
  intro c
  by_cases hc3 : c = 3
  · subst c
    simp
  · rw [ite_eq_right hc3]
    have hmap :
        (taoSection7HoldSourcePrefixPMF.map fun x =>
          (x.1 + 1, c :: x.2)) (0, b :: pre) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro x
      have hpair : ¬(0, b :: pre) = (x.1 + 1, c :: x.2) := by
        intro h
        have := congrArg Prod.fst h
        omega
      simp [hpair]
    rw [hmap, mul_zero]

private theorem taoSection7HoldSourcePrefixRegeneratedPMF_succ_nil_apply
    (m : ℕ) :
    taoSection7HoldSourcePrefixRegeneratedPMF (m + 1, []) = 0 := by
  classical
  rw [taoSection7HoldSourcePrefixRegeneratedPMF, PMF.bind_apply,
    tsum_eq_zero_iff]
  intro c
  by_cases hc3 : c = 3
  · subst c
    simp
  · rw [ite_eq_right hc3]
    have hmap :
        (taoSection7HoldSourcePrefixPMF.map fun x =>
          (x.1 + 1, c :: x.2)) (m + 1, []) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro x
      have hpair : ¬(m + 1, []) = (x.1 + 1, c :: x.2) := by
        intro h
        have hfalse : False := by
          simpa using congrArg (fun y : ℕ × List ℕ => y.2) h
        exact hfalse.elim
      simp [hpair]
    rw [hmap, mul_zero]

theorem taoSection7HoldSourcePrefixPMF_eq_pascalSource_bind :
    taoSection7HoldSourcePrefixPMF =
      taoSection7PascalSourcePMF.bind fun b =>
        if b = 3 then
          PMF.pure (0, [])
        else
          taoSection7HoldSourcePrefixPMF.map fun x =>
            (x.1 + 1, b :: x.2) := by
  classical
  change taoSection7HoldSourcePrefixPMF =
    taoSection7HoldSourcePrefixRegeneratedPMF
  apply PMF.ext
  rintro ⟨m, pre⟩
  cases m with
  | zero =>
      cases pre with
      | nil =>
          rw [taoSection7HoldSourcePrefixRegeneratedPMF_zero_nil_apply]
          apply (ENNReal.toReal_eq_toReal_iff'
            (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
          rw [taoSection7HoldSourcePrefixPMF_apply_toReal,
            taoSection7PascalSourcePMF_three_toReal]
          norm_num [taoSection7Geom4MissMass,
            taoSection7PascalPrimeSourceListPMF]
      | cons b pre =>
          rw [taoSection7HoldSourcePrefixPMF_apply_eq_zero_of_length_ne,
            taoSection7HoldSourcePrefixRegeneratedPMF_zero_cons_apply]
          simp
  | succ m =>
      cases pre with
      | nil =>
          rw [taoSection7HoldSourcePrefixPMF_apply_eq_zero_of_length_ne,
            taoSection7HoldSourcePrefixRegeneratedPMF_succ_nil_apply]
          simp
      | cons b pre =>
          rw [taoSection7HoldSourcePrefixRegeneratedPMF_succ_cons_apply]
          by_cases hb : b = 3
          · subst b
            rw [ite_eq_left rfl, taoSection7HoldSourcePrefixPMF_succ_three]
          · rw [ite_eq_right hb]
            apply (ENNReal.toReal_eq_toReal_iff'
              (PMF.apply_ne_top _ _)
              (ENNReal.mul_ne_top
                (PMF.apply_ne_top _ _)
                (PMF.apply_ne_top _ _))).mp
            rw [ENNReal.toReal_mul]
            exact taoSection7HoldSourcePrefixPMF_succ_cons_toReal m b pre hb

def taoSection7RawPrefixOfHoldBlocks
    (J : ℕ) (xs : List (ℕ × List ℕ)) : List ℕ :=
  (taoSection7SourceBlocks (xs.map Prod.snd)).take J

@[simp] theorem taoSection7RawPrefixOfHoldBlocks_hit
    (J : ℕ) (xs : List (ℕ × List ℕ)) :
    taoSection7RawPrefixOfHoldBlocks (J + 1) ((0, []) :: xs) =
      3 :: taoSection7RawPrefixOfHoldBlocks J xs := by
  simp [taoSection7RawPrefixOfHoldBlocks, taoSection7SourceBlocks]

@[simp] theorem taoSection7RawPrefixOfHoldBlocks_miss
    (J m b : ℕ) (pre : List ℕ) (xs : List (ℕ × List ℕ)) :
    taoSection7RawPrefixOfHoldBlocks (J + 1) ((m + 1, b :: pre) :: xs) =
      b :: taoSection7RawPrefixOfHoldBlocks J ((m, pre) :: xs) := by
  simp [taoSection7RawPrefixOfHoldBlocks, taoSection7SourceBlocks]

private theorem
    taoSection7HoldSourcePrefixListPMF_map_rawPrefix_succ_expose
    (J N : ℕ) :
    (taoSection7HoldSourcePrefixListPMF (N + 1)).map
        (taoSection7RawPrefixOfHoldBlocks (J + 1)) =
      taoSection7PascalSourcePMF.bind fun b =>
        if b = 3 then
          ((taoSection7HoldSourcePrefixListPMF N).map
              (taoSection7RawPrefixOfHoldBlocks J)).map
            (fun bs => b :: bs)
        else
          ((taoSection7HoldSourcePrefixListPMF (N + 1)).map
              (taoSection7RawPrefixOfHoldBlocks J)).map
            (fun bs => b :: bs) := by
  change
    PMF.map (taoSection7RawPrefixOfHoldBlocks (J + 1))
        (taoSection7HoldSourcePrefixPMF.bind fun x =>
          (taoSection7HoldSourcePrefixListPMF N).map fun xs => x :: xs) = _
  rw [PMF.map_bind, taoSection7HoldSourcePrefixPMF_eq_pascalSource_bind,
    PMF.bind_bind]
  apply congrArg
    (fun f : ℕ → PMF (List ℕ) => taoSection7PascalSourcePMF.bind f)
  funext b
  by_cases hb : b = 3
  · subst b
    rw [ite_eq_left rfl, PMF.pure_bind, PMF.map_comp, PMF.map_comp]
    apply congrArg
      (fun f => (taoSection7HoldSourcePrefixListPMF N).map f)
    funext xs
    simp [Function.comp_apply]
  · simp only [ite_eq_right hb]
    rw [PMF.bind_map]
    change
      taoSection7HoldSourcePrefixPMF.bind
          (fun x =>
            PMF.map (taoSection7RawPrefixOfHoldBlocks (J + 1))
              ((taoSection7HoldSourcePrefixListPMF N).map
                (fun xs => (x.1 + 1, b :: x.2) :: xs))) =
        PMF.map (fun bs => b :: bs)
          (PMF.map (taoSection7RawPrefixOfHoldBlocks J)
            (taoSection7HoldSourcePrefixPMF.bind fun x =>
              (taoSection7HoldSourcePrefixListPMF N).map
                (fun xs => x :: xs)))
    rw [PMF.map_comp, PMF.map_bind]
    apply congrArg
      (fun f : (ℕ × List ℕ) → PMF (List ℕ) =>
        taoSection7HoldSourcePrefixPMF.bind f)
    funext x
    rw [PMF.map_comp, PMF.map_comp]
    apply congrArg
      (fun f => (taoSection7HoldSourcePrefixListPMF N).map f)
    funext xs
    simp [Function.comp_apply]

theorem taoSection7HoldSourcePrefixListPMF_map_rawPrefix_eq_of_le
    (J N : ℕ) (hJN : J ≤ N) :
    (taoSection7HoldSourcePrefixListPMF N).map
        (taoSection7RawPrefixOfHoldBlocks J) =
      taoSection7PascalSourceListPMF J := by
  induction J generalizing N with
  | zero =>
      change
        (taoSection7HoldSourcePrefixListPMF N).map
            (taoSection7RawPrefixOfHoldBlocks 0) =
          PMF.pure ([] : List ℕ)
      exact PMF.map_const (taoSection7HoldSourcePrefixListPMF N) ([] : List ℕ)
  | succ J ih =>
      cases N with
      | zero => omega
      | succ N =>
          rw [taoSection7HoldSourcePrefixListPMF_map_rawPrefix_succ_expose,
            ih N (by omega), ih (N + 1) (by omega)]
          simp [taoSection7PascalSourceListPMF]

theorem taoSection7HoldSourcePrefixListPMF_map_rawPrefix_self (J : ℕ) :
    (taoSection7HoldSourcePrefixListPMF J).map
        (taoSection7RawPrefixOfHoldBlocks J) =
      taoSection7PascalSourceListPMF J :=
  taoSection7HoldSourcePrefixListPMF_map_rawPrefix_eq_of_le J J le_rfl

end Tao

end Erdos1135
end
