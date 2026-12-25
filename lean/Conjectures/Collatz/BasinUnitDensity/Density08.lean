import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.Tactic
import Conjectures.Collatz.BasinUnitDensity.Density07

/- Copyright 2026 Lech Mazur, licensed under Apache-2.0.
Adapted for version 4.36. Imports, grouping and proofs have changed.
See Density01 for the source, license and attribution notices. -/

-- Upstream module Erdos1135.Tao.Renewal.Lemma77PotentialCore
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

namespace TaoSection7Lemma77

def prefixIncrement
    {Ω : Type*}
    (start : Ω → TaoSection7RenewalPoint)
    (K : Ω → ℕ)
    (pre : Ω → List TaoSection7RenewalPoint)
    (ω : Ω) : ℕ :=
  ((taoSection7RenewalPathPoint (start ω) (pre ω) (K ω)).j : ℕ) -
    ((start ω).j : ℕ)

def prefixVerticalIncrement
    {Ω : Type*}
    (start : Ω → TaoSection7RenewalPoint)
    (K : Ω → ℕ)
    (pre : Ω → List TaoSection7RenewalPoint)
    (ω : Ω) : ℤ :=
  (taoSection7RenewalPathPoint (start ω) (pre ω) (K ω)).l -
    (start ω).l

def taoLemma22GaussianWeight (n : ℕ) (x : ℝ) : ℝ :=
  if n = 0 then
    Real.exp (-|x|)
  else
    Real.exp (-(x ^ 2 / (n : ℝ))) + Real.exp (-|x|)

def lemma77HoldPrefixIncrement
    (start : TaoSection7RenewalPoint)
    (n : ℕ)
    (hs : List TaoSection7RenewalPoint) : ℕ :=
  prefixIncrement
    (fun _ : List TaoSection7RenewalPoint => start)
    (fun _ => n)
    (fun hs => hs)
    hs

def lemma77HoldPrefixVerticalIncrement
    (start : TaoSection7RenewalPoint)
    (n : ℕ)
    (hs : List TaoSection7RenewalPoint) : ℤ :=
  prefixVerticalIncrement
    (fun _ : List TaoSection7RenewalPoint => start)
    (fun _ => n)
    (fun hs => hs)
    hs

def lemma77HoldPrefixHorizontalDelta : ℕ → List TaoSection7RenewalPoint → ℕ
  | 0, _ => 0
  | _n + 1, [] => 0
  | n + 1, h :: hs => (h.j : ℕ) + lemma77HoldPrefixHorizontalDelta n hs

theorem lemma77HoldPrefixHorizontalDelta_ge_steps
    {q : ℕ} {full : List TaoSection7RenewalPoint}
    (hq : q ≤ full.length) :
    q ≤ lemma77HoldPrefixHorizontalDelta q full := by
  induction q generalizing full with
  | zero => simp
  | succ q ih =>
      cases full with
      | nil => simp at hq
      | cons h hs =>
          have hq_tail : q ≤ hs.length := by
            simpa using Nat.le_of_succ_le_succ hq
          have hdelta := ih hq_tail
          have hj : 1 ≤ (h.j : ℕ) := h.j.2
          simp only [lemma77HoldPrefixHorizontalDelta]
          omega

theorem lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta
    (start : TaoSection7RenewalPoint) :
    ∀ (n : ℕ) (hs : List TaoSection7RenewalPoint),
      ((taoSection7RenewalPathPoint start hs n).j : ℕ) =
        (start.j : ℕ) + lemma77HoldPrefixHorizontalDelta n hs := by
  intro n
  induction n generalizing start with
  | zero =>
      intro hs
      simp [lemma77HoldPrefixHorizontalDelta]
  | succ n ih =>
      intro hs
      cases hs with
      | nil =>
          simp [lemma77HoldPrefixHorizontalDelta]
      | cons h hs =>
          have hih := ih (start + h) hs
          simp [taoSection7RenewalPathPoint,
            lemma77HoldPrefixHorizontalDelta] at hih ⊢
          omega

theorem lemma77HoldPrefixIncrement_eq_horizontalDelta
    (start : TaoSection7RenewalPoint) (n : ℕ)
    (hs : List TaoSection7RenewalPoint) :
    lemma77HoldPrefixIncrement start n hs =
      lemma77HoldPrefixHorizontalDelta n hs := by
  simp [lemma77HoldPrefixIncrement, prefixIncrement,
    lemma77RenewalPathPoint_j_eq_start_add_horizontalDelta]

theorem lemma77HoldPrefixVerticalIncrement_start_eq
    (start start' : TaoSection7RenewalPoint) (n : ℕ)
    (hs : List TaoSection7RenewalPoint) :
    lemma77HoldPrefixVerticalIncrement start n hs =
      lemma77HoldPrefixVerticalIncrement start' n hs := by
  induction n generalizing start start' hs with
  | zero =>
      simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
  | succ n ih =>
      cases hs with
      | nil =>
          simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
      | cons h hs =>
          have hih := ih (start + h) (start' + h) hs
          simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement,
            taoSection7RenewalPathPoint] at hih ⊢
          omega

theorem lemma77HoldPrefixVerticalIncrement_nonneg_of_all_l_nonneg
    (origin : TaoSection7RenewalPoint) :
    ∀ (k : ℕ) (hs : List TaoSection7RenewalPoint),
      (∀ h, h ∈ hs → 0 ≤ h.l) →
        0 ≤ lemma77HoldPrefixVerticalIncrement origin k hs := by
  intro k
  induction k generalizing origin with
  | zero =>
      intro hs _hall
      simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
  | succ k ih =>
      intro hs hall
      cases hs with
      | nil =>
          simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
      | cons h hs =>
          have hhead : 0 ≤ h.l := hall h (by simp)
          have htail : ∀ h', h' ∈ hs → 0 ≤ h'.l := by
            intro h' hh'
            exact hall h' (by simp [hh'])
          have hrec :
              0 ≤ lemma77HoldPrefixVerticalIncrement (origin + h) k hs :=
            ih (origin + h) hs htail
          dsimp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement]
            at hrec ⊢
          simp [taoSection7RenewalPathPoint] at hrec ⊢
          omega

def lemma77HoldPrefixSignedEndpointEvent
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) :
    Set (List TaoSection7RenewalPoint) :=
  {hs |
    (lemma77HoldPrefixIncrement start n hs : ℤ) = j ∧
      lemma77HoldPrefixVerticalIncrement start n hs = ell}

def lemma77HoldPrefixSignedEndpointMass
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) : ℝ :=
  ((taoSection7HoldListPMF n).toOuterMeasure
      (lemma77HoldPrefixSignedEndpointEvent start n j ell)).toReal

theorem lemma77HoldListPMF_apply_eq_zero_of_length_ne
    {n : ℕ} {hs : List TaoSection7RenewalPoint}
    (h : hs.length ≠ n) :
    taoSection7HoldListPMF n hs = 0 :=
  taoSection7HoldListPMF_apply_eq_zero_of_length_ne n hs h

theorem lemma77HoldListPMF_toReal_eq_zero_of_length_ne
    {n : ℕ} {hs : List TaoSection7RenewalPoint}
    (h : hs.length ≠ n) :
    (taoSection7HoldListPMF n hs).toReal = 0 := by
  rw [lemma77HoldListPMF_apply_eq_zero_of_length_ne h]
  simp

theorem pmf_toOuterMeasure_toReal_eq_tsum_indicator
    {α : Type*} (p : PMF α) (E : Set α) :
    (p.toOuterMeasure E).toReal =
      ∑' a : α, E.indicator (fun a => (p a).toReal) a := by
  classical
  rw [PMF.toOuterMeasure_apply]
  rw [ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    by_cases h : a ∈ E <;> simp [Set.indicator, h]
  · intro a
    by_cases h : a ∈ E <;> simp [Set.indicator, h, PMF.apply_ne_top p a]

def lemma77HoldPrefixSignedEndpointLengthEvent
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) :
    Set (List TaoSection7RenewalPoint) :=
  {hs | hs ∈ lemma77HoldPrefixSignedEndpointEvent start n j ell ∧ hs.length = n}

theorem lemma77HoldPrefixSignedEndpointMass_eq_tsum_length_fiber
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) :
    lemma77HoldPrefixSignedEndpointMass start n j ell =
      ∑' hs : {hs : List TaoSection7RenewalPoint //
          hs ∈ lemma77HoldPrefixSignedEndpointLengthEvent start n j ell},
        (taoSection7HoldListPMF n hs.1).toReal := by
  classical
  rw [lemma77HoldPrefixSignedEndpointMass,
    pmf_toOuterMeasure_toReal_eq_tsum_indicator]
  trans ∑' hs : List TaoSection7RenewalPoint,
      (lemma77HoldPrefixSignedEndpointLengthEvent start n j ell).indicator
        (fun hs : List TaoSection7RenewalPoint =>
          (taoSection7HoldListPMF n hs).toReal) hs
  · apply tsum_congr
    intro hs
    by_cases hmem :
        hs ∈ lemma77HoldPrefixSignedEndpointEvent start n j ell
    · by_cases hlen : hs.length = n
      · have hmemLen :
            hs ∈ lemma77HoldPrefixSignedEndpointLengthEvent start n j ell :=
          ⟨hmem, hlen⟩
        simp [Set.indicator, hmem, hmemLen]
      · have hnotMemLen :
            hs ∉ lemma77HoldPrefixSignedEndpointLengthEvent start n j ell := by
          intro h
          exact hlen h.2
        simp [Set.indicator, hmem, hnotMemLen,
          lemma77HoldListPMF_toReal_eq_zero_of_length_ne hlen]
    · have hnotMemLen :
          hs ∉ lemma77HoldPrefixSignedEndpointLengthEvent start n j ell := by
        intro h
        exact hmem h.1
      simp [Set.indicator, hmem, hnotMemLen]
  · exact (tsum_subtype
      (lemma77HoldPrefixSignedEndpointLengthEvent start n j ell)
      (fun hs : List TaoSection7RenewalPoint =>
        (taoSection7HoldListPMF n hs).toReal)).symm

theorem lemma77HoldPrefixSignedEndpointEvent_eq_empty_of_j_neg
    {start : TaoSection7RenewalPoint} {n : ℕ} {j ell : ℤ}
    (hj : j < 0) :
    lemma77HoldPrefixSignedEndpointEvent start n j ell = ∅ := by
  ext hs
  constructor
  · intro h
    have hnonneg : (0 : ℤ) ≤ j := by
      rw [← h.1]
      exact Int.natCast_nonneg _
    omega
  · intro h
    cases h

theorem lemma77HoldPrefixSignedEndpointMass_eq_zero_of_j_neg
    {start : TaoSection7RenewalPoint} {n : ℕ} {j ell : ℤ}
    (hj : j < 0) :
    lemma77HoldPrefixSignedEndpointMass start n j ell = 0 := by
  rw [lemma77HoldPrefixSignedEndpointMass,
    lemma77HoldPrefixSignedEndpointEvent_eq_empty_of_j_neg hj]
  simp

theorem lemma77HoldPrefixSignedEndpointMass_eq_zero_of_lt_epoch
    (start : TaoSection7RenewalPoint) {n : ℕ} {j ell : ℤ}
    (hjn : j < (n : ℤ)) :
    lemma77HoldPrefixSignedEndpointMass start n j ell = 0 := by
  rw [lemma77HoldPrefixSignedEndpointMass_eq_tsum_length_fiber]
  let : IsEmpty
      {hs : List TaoSection7RenewalPoint //
        hs ∈ lemma77HoldPrefixSignedEndpointLengthEvent start n j ell} :=
    ⟨by
      intro hs
      have hendpoint :
          (lemma77HoldPrefixIncrement start n hs.1 : ℤ) = j := hs.2.1.1
      rw [lemma77HoldPrefixIncrement_eq_horizontalDelta] at hendpoint
      have hge := lemma77HoldPrefixHorizontalDelta_ge_steps
        (q := n) (full := hs.1) (Nat.le_of_eq hs.2.2.symm)
      omega⟩
  simp

def lemma77ScalarCenteredHorizontal (j : ℤ) (s' : ℕ) : ℝ :=
  (j : ℝ) - (s' : ℝ) / 4

def lemma77HeightPotentialMass
    (start : TaoSection7RenewalPoint) (j : ℤ) (s' : ℕ) : ℝ :=
  ∑' n : ℕ, lemma77HoldPrefixSignedEndpointMass start n j (s' : ℤ)

theorem lemma77HeightPotentialMass_summable
    (start : TaoSection7RenewalPoint) (j ell : ℤ) :
    Summable (fun n => lemma77HoldPrefixSignedEndpointMass start n j ell) := by
  by_cases hj : j < 0
  · have hz : ∀ n, lemma77HoldPrefixSignedEndpointMass start n j ell = 0 := by
      intro n
      exact lemma77HoldPrefixSignedEndpointMass_eq_zero_of_j_neg hj
    simp [hz]
  · apply summable_of_ne_finset_zero (s := Finset.range (j.toNat + 1))
    intro n hn
    apply lemma77HoldPrefixSignedEndpointMass_eq_zero_of_lt_epoch
    have hj_nonneg : 0 ≤ j := le_of_not_gt hj
    have hj_cast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj_nonneg
    have hn_large : j.toNat < n := by
      simpa [Finset.mem_range] using hn
    omega

def lemma77HeightPotentialKernel
    (C c : ℝ) (j : ℤ) (s' : ℕ) : ℝ :=
  C * ((1 + (s' : ℝ)) ^ (-(1 / 2 : ℝ))) *
    taoLemma22GaussianWeight (1 + s')
      (c * ((j : ℝ) - (s' : ℝ) / 4))

theorem taoLemma22GaussianWeight_nonneg (n : ℕ) (x : ℝ) :
    0 ≤ taoLemma22GaussianWeight n x := by
  unfold taoLemma22GaussianWeight
  split <;> positivity

theorem lemma77HeightPotentialKernel_nonneg
    {C c : ℝ} (hC : 0 ≤ C) (j : ℤ) (s' : ℕ) :
    0 ≤ lemma77HeightPotentialKernel C c j s' := by
  unfold lemma77HeightPotentialKernel
  exact mul_nonneg (mul_nonneg hC (by positivity))
    (taoLemma22GaussianWeight_nonneg (1 + s')
      (c * ((j : ℝ) - (s' : ℝ) / 4)))

structure Lemma77HeightPotentialInput (C c : ℝ) : Prop where
  constants : 0 ≤ C ∧ 0 < c
  height_potential :
    ∀ start j s',
      lemma77HeightPotentialMass start j s' ≤
        lemma77HeightPotentialKernel C c j s'

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma77PascalPotential
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

def lemma77SplitAfterThree : List ℕ → List (List ℕ)
  | [] => []
  | b :: bs =>
      if b = 3 then
        [] :: lemma77SplitAfterThree bs
      else
        match lemma77SplitAfterThree bs with
        | [] => []
        | pre :: pres => (b :: pre) :: pres

@[simp]
theorem lemma77SplitAfterThree_cons_three (bs : List ℕ) :
    lemma77SplitAfterThree (3 :: bs) =
      [] :: lemma77SplitAfterThree bs := by
  simp [lemma77SplitAfterThree]

theorem lemma77SplitAfterThree_cons_of_ne_three
    {b : ℕ} (hb : b ≠ 3) (bs : List ℕ) :
    lemma77SplitAfterThree (b :: bs) =
      match lemma77SplitAfterThree bs with
      | [] => []
      | pre :: pres => (b :: pre) :: pres := by
  simp [lemma77SplitAfterThree, hb]

theorem lemma77SplitAfterThree_append_three
    (pre tail : List ℕ) (hpre : taoSection7NoThree pre) :
    lemma77SplitAfterThree (pre ++ 3 :: tail) =
      pre :: lemma77SplitAfterThree tail := by
  induction pre with
  | nil =>
      simp
  | cons b pre ih =>
      have hb : b ≠ 3 := hpre b (by simp)
      have htail : taoSection7NoThree pre := by
        intro x hx
        exact hpre x (by simp [hx])
      simp [lemma77SplitAfterThree, hb, ih htail]

theorem lemma77SplitAfterThree_sourceBlocks
    (pres : List (List ℕ))
    (hno : ∀ pre ∈ pres, taoSection7NoThree pre) :
    lemma77SplitAfterThree (taoSection7SourceBlocks pres) = pres := by
  induction pres with
  | nil =>
      rfl
  | cons pre pres ih =>
      have hpre : taoSection7NoThree pre := hno pre (by simp)
      have htail : ∀ q ∈ pres, taoSection7NoThree q := by
        intro q hq
        exact hno q (by simp [hq])
      rw [taoSection7SourceBlocks,
        lemma77SplitAfterThree_append_three pre
          (taoSection7SourceBlocks pres) hpre,
        ih htail]

theorem lemma77SplitAfterThree_noThree
    (bs : List ℕ) :
    ∀ pre ∈ lemma77SplitAfterThree bs, taoSection7NoThree pre := by
  induction bs with
  | nil =>
      simp [lemma77SplitAfterThree]
  | cons b bs ih =>
      by_cases hb : b = 3
      · subst b
        intro pre hpre
        simp only [lemma77SplitAfterThree_cons_three, List.mem_cons] at hpre
        rcases hpre with rfl | hpre
        · simp [taoSection7NoThree]
        · exact ih pre hpre
      · rw [lemma77SplitAfterThree_cons_of_ne_three hb]
        cases hs : lemma77SplitAfterThree bs with
        | nil =>
            simp
        | cons first rest =>
            intro pre hpre
            simp only [List.mem_cons] at hpre
            rcases hpre with rfl | hpre
            · have hfirst : taoSection7NoThree first :=
                ih first (by simp [hs])
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hb
              · exact hfirst x hx
            · exact ih pre (by simp [hs, hpre])

theorem lemma77SplitAfterThree_allGeTwo
    (bs : List ℕ) (h2 : taoSection7AllGeTwo bs) :
    ∀ pre ∈ lemma77SplitAfterThree bs, taoSection7AllGeTwo pre := by
  induction bs with
  | nil =>
      simp [lemma77SplitAfterThree]
  | cons b bs ih =>
      have hb2 : 2 ≤ b := h2 b (by simp)
      have htail : taoSection7AllGeTwo bs := by
        intro x hx
        exact h2 x (by simp [hx])
      by_cases hb3 : b = 3
      · subst b
        intro pre hpre
        simp only [lemma77SplitAfterThree_cons_three, List.mem_cons] at hpre
        rcases hpre with rfl | hpre
        · simp [taoSection7AllGeTwo]
        · exact ih htail pre hpre
      · rw [lemma77SplitAfterThree_cons_of_ne_three hb3]
        cases hs : lemma77SplitAfterThree bs with
        | nil =>
            simp
        | cons first rest =>
            intro pre hpre
            simp only [List.mem_cons] at hpre
            rcases hpre with rfl | hpre
            · have hfirst : taoSection7AllGeTwo first :=
                ih htail first (by simp [hs])
              intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hb2
              · exact hfirst x hx
            · exact ih htail pre (by simp [hs, hpre])

theorem lemma77_sourceBlocks_splitAfterThree_of_getLast?_eq_three :
    ∀ bs : List ℕ,
      bs.getLast? = some 3 →
        taoSection7SourceBlocks (lemma77SplitAfterThree bs) = bs := by
  intro bs
  induction bs with
  | nil =>
      simp
  | cons b bs ih =>
      cases bs with
      | nil =>
          intro hlast
          simp at hlast
          subst b
          rfl
      | cons c cs =>
          intro hlast
          have htail : (c :: cs).getLast? = some 3 := by
            simpa using hlast
          have hrec := ih htail
          have hsplit_ne : lemma77SplitAfterThree (c :: cs) ≠ [] := by
            intro hzero
            rw [hzero] at hrec
            simp [taoSection7SourceBlocks] at hrec
          by_cases hb : b = 3
          · subst b
            rw [lemma77SplitAfterThree_cons_three]
            change
              3 :: taoSection7SourceBlocks
                  (lemma77SplitAfterThree (c :: cs)) =
                3 :: c :: cs
            rw [hrec]
          · rw [lemma77SplitAfterThree_cons_of_ne_three hb]
            cases hs : lemma77SplitAfterThree (c :: cs) with
            | nil =>
                exact (hsplit_ne hs).elim
            | cons pre pres =>
                have hrec' :
                    taoSection7SourceBlocks (pre :: pres) = c :: cs := by
                  simpa [hs] using hrec
                change
                  b :: (pre ++ 3 :: taoSection7SourceBlocks pres) =
                    b :: c :: cs
                rw [← taoSection7SourceBlocks, hrec']

theorem lemma77_sourceBlocks_allGeTwo
    (pres : List (List ℕ))
    (h2 : ∀ pre ∈ pres, taoSection7AllGeTwo pre) :
    taoSection7AllGeTwo (taoSection7SourceBlocks pres) := by
  induction pres with
  | nil =>
      simp [taoSection7SourceBlocks, taoSection7AllGeTwo]
  | cons pre pres ih =>
      have hpre : taoSection7AllGeTwo pre := h2 pre (by simp)
      have htail : ∀ q ∈ pres, taoSection7AllGeTwo q := by
        intro q hq
        exact h2 q (by simp [hq])
      intro x hx
      simp only [taoSection7SourceBlocks, List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · exact hpre x hx
      · norm_num
      · exact ih htail x hx

theorem lemma77_sourceBlocks_count_three
    (pres : List (List ℕ))
    (hno : ∀ pre ∈ pres, taoSection7NoThree pre) :
    (taoSection7SourceBlocks pres).count 3 = pres.length := by
  induction pres with
  | nil =>
      rfl
  | cons pre pres ih =>
      have hpre : taoSection7NoThree pre := hno pre (by simp)
      have htail : ∀ q ∈ pres, taoSection7NoThree q := by
        intro q hq
        exact hno q (by simp [hq])
      have hthree : 3 ∉ pre := by
        intro hmem
        exact hpre 3 hmem rfl
      have hcount : pre.count 3 = 0 :=
        List.count_eq_zero_of_not_mem hthree
      simp [taoSection7SourceBlocks, List.count_append, hcount, ih htail]

theorem lemma77SplitAfterThree_length_eq_count_three
    {bs : List ℕ} (hlast : bs.getLast? = some 3) :
    (lemma77SplitAfterThree bs).length = bs.count 3 := by
  have hno := lemma77SplitAfterThree_noThree bs
  have hflat := lemma77_sourceBlocks_splitAfterThree_of_getLast?_eq_three bs hlast
  calc
    (lemma77SplitAfterThree bs).length =
        (taoSection7SourceBlocks (lemma77SplitAfterThree bs)).count 3 := by
          symm
          exact lemma77_sourceBlocks_count_three
            (lemma77SplitAfterThree bs) hno
    _ = bs.count 3 := by rw [hflat]

theorem lemma77_sourceBlocks_cons_getLast?_eq_three
    (pre : List ℕ) (pres : List (List ℕ)) :
    (taoSection7SourceBlocks (pre :: pres)).getLast? = some 3 := by
  induction pres generalizing pre with
  | nil =>
      simp [taoSection7SourceBlocks]
  | cons next pres ih =>
      have hne : taoSection7SourceBlocks (next :: pres) ≠ [] := by
        simp [taoSection7SourceBlocks]
      rw [show taoSection7SourceBlocks (pre :: next :: pres) =
          (pre ++ [3]) ++ taoSection7SourceBlocks (next :: pres) by
        simp [taoSection7SourceBlocks, List.append_assoc]]
      rw [List.getLast?_append_of_ne_nil _ hne]
      exact ih next

theorem lemma77_sourceBlocks_getLast?_eq_three_of_ne_nil
    (pres : List (List ℕ)) (hne : pres ≠ []) :
    (taoSection7SourceBlocks pres).getLast? = some 3 := by
  cases pres with
  | nil => exact (hne rfl).elim
  | cons pre pres =>
      exact lemma77_sourceBlocks_cons_getLast?_eq_three pre pres

noncomputable def lemma77RawPascalWordMass (bs : List ℕ) : ℝ :=
  (bs.map pascalGeom2PairMass).prod

@[simp]
theorem lemma77RawPascalWordMass_nil :
    lemma77RawPascalWordMass [] = 1 := by
  simp [lemma77RawPascalWordMass]

theorem lemma77RawPascalWordMass_nonneg (bs : List ℕ) :
    0 ≤ lemma77RawPascalWordMass bs := by
  unfold lemma77RawPascalWordMass
  apply List.prod_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨b, _hb, rfl⟩
  unfold pascalGeom2PairMass
  apply Finset.sum_nonneg
  intro a ha
  positivity

theorem lemma77RawPascalWordMass_append (xs ys : List ℕ) :
    lemma77RawPascalWordMass (xs ++ ys) =
      lemma77RawPascalWordMass xs * lemma77RawPascalWordMass ys := by
  simp [lemma77RawPascalWordMass, List.map_append]

theorem lemma77_finitePreHitBlockMass_prod_eq_rawPascalWordMass
    (pres : List (List ℕ))
    (h2 : ∀ pre ∈ pres, taoSection7AllGeTwo pre)
    (hno : ∀ pre ∈ pres, taoSection7NoThree pre) :
    (pres.map taoSection7FinitePreHitBlockPMFMass).prod =
      lemma77RawPascalWordMass (taoSection7SourceBlocks pres) := by
  induction pres with
  | nil =>
      simp [lemma77RawPascalWordMass, taoSection7SourceBlocks]
  | cons pre pres ih =>
      have h2pre : taoSection7AllGeTwo pre := h2 pre (by simp)
      have hnopre : taoSection7NoThree pre := hno pre (by simp)
      have h2tail : ∀ q ∈ pres, taoSection7AllGeTwo q := by
        intro q hq
        exact h2 q (by simp [hq])
      have hnotail : ∀ q ∈ pres, taoSection7NoThree q := by
        intro q hq
        exact hno q (by simp [hq])
      rw [List.map_cons, List.prod_cons,
        taoSection7FinitePreHitBlockPMFMass_eq_unconditioned h2pre hnopre,
        ih h2tail hnotail]
      simp [lemma77RawPascalWordMass, taoSection7SourceBlocks,
        taoSection7UnconditionedPreHitPathMass, List.map_append, mul_assoc]

def lemma77SourceHistory (pres : List (List ℕ)) : List (ℕ × List ℕ) :=
  pres.map fun pre => (pre.length, pre)

@[simp]
theorem lemma77SourceHistory_length (pres : List (List ℕ)) :
    (lemma77SourceHistory pres).length = pres.length := by
  simp [lemma77SourceHistory]

@[simp]
theorem lemma77SourceHistory_map_snd (pres : List (List ℕ)) :
    (lemma77SourceHistory pres).map Prod.snd = pres := by
  simp [lemma77SourceHistory, Function.comp_def]

theorem lemma77SourceHistory_map_holdPoint (pres : List (List ℕ)) :
    (lemma77SourceHistory pres).map
        (fun x => taoSection7HoldPointOfPrefix x.1 x.2) =
      taoSection7HoldIncrementsOfPrefixes pres := by
  induction pres with
  | nil => rfl
  | cons pre pres ih =>
      simp only [lemma77SourceHistory, List.map_cons,
        taoSection7HoldIncrementsOfPrefixes]
      congr 1
      apply TaoSection7RenewalPoint.ext
      · apply Subtype.ext
        change pre.length + 1 = 1 + pre.length
        omega
      · simp [taoSection7HoldPointOfPrefix,
          taoSection7HoldIncrementOfPrefix, taoSection7HoldTerminalSum]

theorem lemma77HoldPrefixHorizontalDelta_sourceHistory
    (pres : List (List ℕ)) :
    lemma77HoldPrefixHorizontalDelta pres.length
        (taoSection7HoldIncrementsOfPrefixes pres) =
      (taoSection7SourceBlocks pres).length := by
  induction pres with
  | nil => rfl
  | cons pre pres ih =>
      have ih' :
          lemma77HoldPrefixHorizontalDelta pres.length
              (pres.map taoSection7HoldIncrementOfPrefix) =
            (taoSection7SourceBlocks pres).length := by
        simpa [taoSection7HoldIncrementsOfPrefixes] using ih
      simp only [List.length_cons, taoSection7HoldIncrementsOfPrefixes,
        List.map_cons, lemma77HoldPrefixHorizontalDelta,
        taoSection7SourceBlocks, List.length_append]
      rw [ih']
      simp [taoSection7HoldIncrementOfPrefix, taoSection7ShiftIndex]
      omega

theorem lemma77HoldPrefixVerticalIncrement_sourceHistory
    (start : TaoSection7RenewalPoint) :
    ∀ pres : List (List ℕ),
      lemma77HoldPrefixVerticalIncrement start pres.length
          (taoSection7HoldIncrementsOfPrefixes pres) =
        ((taoSection7SourceBlocks pres).sum : ℤ) := by
  intro pres
  induction pres generalizing start with
  | nil =>
      simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement,
        taoSection7SourceBlocks]
  | cons pre pres ih =>
      have htail := ih
        (start + taoSection7HoldIncrementOfPrefix pre)
      simp [lemma77HoldPrefixVerticalIncrement, prefixVerticalIncrement,
        taoSection7HoldIncrementsOfPrefixes, taoSection7SourceBlocks,
        taoSection7HoldIncrementOfPrefix] at htail ⊢
      omega

theorem lemma77HoldSourcePrefixPMF_length_toReal_eq_blockMass
    (pre : List ℕ) (h2 : taoSection7AllGeTwo pre) :
    (taoSection7HoldSourcePrefixPMF (pre.length, pre)).toReal =
      taoSection7FinitePreHitBlockPMFMass pre := by
  rw [taoSection7HoldSourcePrefixPMF_apply_toReal,
    taoSection7PascalPrimeSourceListPMF_apply_length_toReal_eq_sourcePathMass,
    taoSection7FinitePreHitBlockPMFMass,
    taoSection7PascalPrimePMFSourcePathMass_eq_source h2]

theorem lemma77HoldSourcePrefixListPMF_sourceHistory_toReal
    (pres : List (List ℕ))
    (h2 : ∀ pre ∈ pres, taoSection7AllGeTwo pre) :
    (taoSection7HoldSourcePrefixListPMF pres.length
        (lemma77SourceHistory pres)).toReal =
      (pres.map taoSection7FinitePreHitBlockPMFMass).prod := by
  induction pres with
  | nil =>
      simp [lemma77SourceHistory, taoSection7HoldSourcePrefixListPMF]
  | cons pre pres ih =>
      have hpre : taoSection7AllGeTwo pre := h2 pre (by simp)
      have htail : ∀ q ∈ pres, taoSection7AllGeTwo q := by
        intro q hq
        exact h2 q (by simp [hq])
      rw [List.length_cons]
      change
        (taoSection7HoldSourcePrefixListPMF (pres.length + 1)
          ((pre.length, pre) :: lemma77SourceHistory pres)).toReal = _
      rw [taoSection7HoldSourcePrefixListPMF_succ_apply_cons,
        ENNReal.toReal_mul,
        lemma77HoldSourcePrefixPMF_length_toReal_eq_blockMass pre hpre,
        ih htail]
      rfl

theorem lemma77HoldSourcePrefixListPMF_sourceHistory_toReal_eq_rawWordMass
    (pres : List (List ℕ))
    (h2 : ∀ pre ∈ pres, taoSection7AllGeTwo pre)
    (hno : ∀ pre ∈ pres, taoSection7NoThree pre) :
    (taoSection7HoldSourcePrefixListPMF pres.length
        (lemma77SourceHistory pres)).toReal =
      lemma77RawPascalWordMass (taoSection7SourceBlocks pres) := by
  rw [lemma77HoldSourcePrefixListPMF_sourceHistory_toReal pres h2,
    lemma77_finitePreHitBlockMass_prod_eq_rawPascalWordMass pres h2 hno]

theorem lemma77HoldSourcePrefixPMF_toReal_ne_zero_support
    {m : ℕ} {pre : List ℕ}
    (h : (taoSection7HoldSourcePrefixPMF (m, pre)).toReal ≠ 0) :
    m = pre.length ∧
      taoSection7AllGeTwo pre ∧ taoSection7NoThree pre := by
  have hinner :
      (taoSection7PascalPrimeSourceListPMF m pre).toReal ≠ 0 := by
    intro hzero
    rw [taoSection7HoldSourcePrefixPMF_apply_toReal, hzero, mul_zero] at h
    exact h rfl
  have hpmf : taoSection7PascalPrimeSourceListPMF m pre ≠ 0 := by
    intro hzero
    rw [hzero] at hinner
    exact hinner rfl
  have hlen : m = pre.length := by
    by_contra hne
    exact hpmf (taoSection7PascalPrimeSourceListPMF_apply_eq_zero_of_length_ne
      m pre (fun h => hne h.symm))
  exact ⟨hlen,
    taoSection7PascalPrimeSourceListPMF_apply_ne_zero_allGeTwo hpmf,
    taoSection7PascalPrimeSourceListPMF_apply_ne_zero_noThree hpmf⟩

theorem lemma77HoldSourcePrefixListPMF_toReal_ne_zero_support
    {n : ℕ} {xs : List (ℕ × List ℕ)}
    (h : (taoSection7HoldSourcePrefixListPMF n xs).toReal ≠ 0) :
    xs.length = n ∧
      ∀ x ∈ xs,
        x.1 = x.2.length ∧
          taoSection7AllGeTwo x.2 ∧ taoSection7NoThree x.2 := by
  have hlen : xs.length = n := by
    by_contra hne
    have hzero := taoSection7HoldSourcePrefixListPMF_apply_eq_zero_of_length_ne
      n xs hne
    rw [hzero] at h
    exact h rfl
  refine ⟨hlen, ?_⟩
  induction n generalizing xs with
  | zero =>
      have hnil : xs = [] := by simpa using hlen
      subst xs
      simp
  | succ n ih =>
      cases xs with
      | nil =>
          simp at hlen
      | cons x xs =>
          have hprod :
              (taoSection7HoldSourcePrefixPMF x).toReal *
                  (taoSection7HoldSourcePrefixListPMF n xs).toReal ≠ 0 := by
            simpa [taoSection7HoldSourcePrefixListPMF_succ_apply_cons,
              ENNReal.toReal_mul] using h
          have hhead : (taoSection7HoldSourcePrefixPMF x).toReal ≠ 0 := by
            intro hzero
            exact hprod (by rw [hzero, zero_mul])
          have htail :
              (taoSection7HoldSourcePrefixListPMF n xs).toReal ≠ 0 := by
            intro hzero
            exact hprod (by rw [hzero, mul_zero])
          have hlenTail : xs.length = n := by simpa using hlen
          have hsTail :=
            ih htail hlenTail
          intro y hy
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact lemma77HoldSourcePrefixPMF_toReal_ne_zero_support hhead
          · exact hsTail y hy

theorem lemma77_eq_sourceHistory_map_snd_of_fst_eq_length
    (xs : List (ℕ × List ℕ))
    (hcanonical : ∀ x ∈ xs, x.1 = x.2.length) :
    xs = lemma77SourceHistory (xs.map Prod.snd) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hcanonical x (by simp)
      have htail : ∀ y ∈ xs, y.1 = y.2.length := by
        intro y hy
        exact hcanonical y (by simp [hy])
      rcases x with ⟨m, pre⟩
      change
        (m, pre) :: xs =
          (pre.length, pre) :: lemma77SourceHistory (xs.map Prod.snd)
      rw [← ih htail]
      simpa using hx

theorem lemma77SourceHistory_injective :
    Function.Injective lemma77SourceHistory := by
  intro pres qs h
  have hsnd := congrArg (List.map Prod.snd) h
  simpa using hsnd

theorem lemma77HoldSourcePrefixListPMF_eq_sourceHistory_of_toReal_ne_zero
    {n : ℕ} {xs : List (ℕ × List ℕ)}
    (h : (taoSection7HoldSourcePrefixListPMF n xs).toReal ≠ 0) :
    xs = lemma77SourceHistory (xs.map Prod.snd) := by
  exact lemma77_eq_sourceHistory_map_snd_of_fst_eq_length xs
    (fun x hx =>
      (lemma77HoldSourcePrefixListPMF_toReal_ne_zero_support h).2 x hx |>.1)

def Lemma77SupportedSourceHistoryFiber (n j s : ℕ) :=
  {pres : List (List ℕ) //
    pres.length = n ∧
      (∀ pre ∈ pres,
        taoSection7AllGeTwo pre ∧ taoSection7NoThree pre) ∧
      (taoSection7SourceBlocks pres).length = j ∧
      (taoSection7SourceBlocks pres).sum = s}

def Lemma77RawTerminalEpochFiber (n j s : ℕ) :=
  {bs : List ℕ //
    bs.length = j ∧ bs.sum = s ∧
      taoSection7AllGeTwo bs ∧ bs.getLast? = some 3 ∧
      (lemma77SplitAfterThree bs).length = n}

def Lemma77RawTerminalFiber (j s : ℕ) :=
  {bs : List ℕ //
    bs.length = j ∧ bs.sum = s ∧
      taoSection7AllGeTwo bs ∧ bs.getLast? = some 3}

def lemma77RawTerminalEpochSigmaToFiber (j s : ℕ) :
    ((n : Fin j) × Lemma77RawTerminalEpochFiber (n.1 + 1) j s) →
      Lemma77RawTerminalFiber j s := fun x =>
  ⟨x.2.1, ⟨x.2.2.1, ⟨x.2.2.2.1,
    ⟨x.2.2.2.2.1, x.2.2.2.2.2.1⟩⟩⟩⟩

theorem lemma77RawTerminalEpochSigmaToFiber_bijective (j s : ℕ) :
    Function.Bijective (lemma77RawTerminalEpochSigmaToFiber j s) := by
  constructor
  · rintro ⟨n, x⟩ ⟨m, y⟩ h
    have hxy : x.1 = y.1 := congrArg Subtype.val h
    have hn : n = m := by
      apply Fin.ext
      have hx := x.2.2.2.2.2
      have hy := y.2.2.2.2.2
      rw [hxy] at hx
      omega
    subst m
    have hsub : x = y := Subtype.ext hxy
    subst y
    rfl
  · intro bs
    let k := (lemma77SplitAfterThree bs.1).length
    have hmem : 3 ∈ bs.1 := by
      apply List.mem_of_mem_getLast?
      simp [bs.2.2.2.2]
    have hkpos : 0 < k := by
      rw [show k = bs.1.count 3 by
        exact lemma77SplitAfterThree_length_eq_count_three bs.2.2.2.2]
      exact List.count_pos_iff.mpr hmem
    have hkle : k ≤ j := by
      rw [show k = bs.1.count 3 by
        exact lemma77SplitAfterThree_length_eq_count_three bs.2.2.2.2]
      simpa [bs.2.1] using
        (List.count_le_length (a := 3) (l := bs.1))
    let n : Fin j := ⟨k - 1, by omega⟩
    let word : Lemma77RawTerminalEpochFiber (n.1 + 1) j s :=
      ⟨bs.1, ⟨bs.2.1, ⟨bs.2.2.1, ⟨bs.2.2.2.1,
        ⟨bs.2.2.2.2, by
          change k = k - 1 + 1
          omega⟩⟩⟩⟩⟩
    refine ⟨⟨n, word⟩, ?_⟩
    apply Subtype.ext
    rfl

noncomputable def lemma77RawTerminalEpochSigmaEquiv (j s : ℕ) :
    ((n : Fin j) × Lemma77RawTerminalEpochFiber (n.1 + 1) j s) ≃
      Lemma77RawTerminalFiber j s :=
  Equiv.ofBijective (lemma77RawTerminalEpochSigmaToFiber j s)
    (lemma77RawTerminalEpochSigmaToFiber_bijective j s)

def lemma77PositiveSourceRawHistoryEquiv (n j s : ℕ) :
    Lemma77SupportedSourceHistoryFiber (n + 1) j s ≃
      Lemma77RawTerminalEpochFiber (n + 1) j s where
  toFun pres := by
    let blocks := pres.1
    have hlen := pres.2.1
    have hsupp := pres.2.2.1
    have hj := pres.2.2.2.1
    have hs := pres.2.2.2.2
    have h2 : ∀ pre ∈ blocks, taoSection7AllGeTwo pre :=
      fun pre hp => (hsupp pre hp).1
    have hno : ∀ pre ∈ blocks, taoSection7NoThree pre :=
      fun pre hp => (hsupp pre hp).2
    have hlenBlocks : blocks.length = n + 1 := by
      simpa [blocks] using hlen
    have hne : blocks ≠ [] := by
      intro hnil
      have hzero : blocks.length = 0 := by simp [hnil]
      omega
    refine ⟨taoSection7SourceBlocks blocks, hj, hs,
      lemma77_sourceBlocks_allGeTwo blocks h2, ?_, ?_⟩
    · exact lemma77_sourceBlocks_getLast?_eq_three_of_ne_nil blocks hne
    · rw [lemma77SplitAfterThree_sourceBlocks blocks hno]
      exact hlen
  invFun bs := by
    let blocks := lemma77SplitAfterThree bs.1
    have hj := bs.2.1
    have hs := bs.2.2.1
    have h2 := bs.2.2.2.1
    have hlast := bs.2.2.2.2.1
    have hlen := bs.2.2.2.2.2
    have hflat :=
      lemma77_sourceBlocks_splitAfterThree_of_getLast?_eq_three bs.1 hlast
    refine ⟨blocks, hlen, ?_, ?_, ?_⟩
    · intro pre hp
      exact ⟨lemma77SplitAfterThree_allGeTwo bs.1 h2 pre hp,
        lemma77SplitAfterThree_noThree bs.1 pre hp⟩
    · rw [hflat]
      exact hj
    · rw [hflat]
      exact hs
  left_inv pres := by
    apply Subtype.ext
    exact lemma77SplitAfterThree_sourceBlocks pres.1
      (fun pre hp => (pres.2.2.1 pre hp).2)
  right_inv bs := by
    apply Subtype.ext
    exact lemma77_sourceBlocks_splitAfterThree_of_getLast?_eq_three
      bs.1 bs.2.2.2.2.1

def lemma77HoldSourcePrefixSignedEndpointEvent
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) :
    Set (List (ℕ × List ℕ)) :=
  {xs |
    xs.map (fun x => taoSection7HoldPointOfPrefix x.1 x.2) ∈
      lemma77HoldPrefixSignedEndpointEvent start n j ell}

theorem lemma77SourceHistory_mem_signedEndpointEvent_iff
    (start : TaoSection7RenewalPoint) (pres : List (List ℕ))
    (j s : ℕ) :
    lemma77SourceHistory pres ∈
        lemma77HoldSourcePrefixSignedEndpointEvent
          start pres.length (j : ℤ) (s : ℤ) ↔
      (taoSection7SourceBlocks pres).length = j ∧
        (taoSection7SourceBlocks pres).sum = s := by
  change
    (lemma77SourceHistory pres).map
        (fun x => taoSection7HoldPointOfPrefix x.1 x.2) ∈
      lemma77HoldPrefixSignedEndpointEvent
        start pres.length (j : ℤ) (s : ℤ) ↔ _
  rw [lemma77SourceHistory_map_holdPoint]
  change
    (lemma77HoldPrefixIncrement start pres.length
        (taoSection7HoldIncrementsOfPrefixes pres) : ℤ) = (j : ℤ) ∧
      lemma77HoldPrefixVerticalIncrement start pres.length
        (taoSection7HoldIncrementsOfPrefixes pres) = (s : ℤ) ↔ _
  rw [lemma77HoldPrefixIncrement_eq_horizontalDelta,
    lemma77HoldPrefixHorizontalDelta_sourceHistory,
    lemma77HoldPrefixVerticalIncrement_sourceHistory]
  constructor
  · intro h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · intro h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

def lemma77HoldSourcePrefixSignedEndpointMassSummand
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ)
    (xs : List (ℕ × List ℕ)) : ℝ := by
  classical
  exact
    if xs ∈ lemma77HoldSourcePrefixSignedEndpointEvent start n j ell then
      (taoSection7HoldSourcePrefixListPMF n xs).toReal
    else
      0

theorem lemma77HoldPrefixSignedEndpointMass_eq_sourcePrefixEventMass
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) :
    lemma77HoldPrefixSignedEndpointMass start n j ell =
      ((taoSection7HoldSourcePrefixListPMF n).toOuterMeasure
        (lemma77HoldSourcePrefixSignedEndpointEvent start n j ell)).toReal := by
  rw [lemma77HoldPrefixSignedEndpointMass,
    ← taoSection7HoldSourcePrefixListPMF_map_holdPoint_eq n,
    PMF.toOuterMeasure_map_apply]
  rfl

theorem lemma77HoldPrefixSignedEndpointMass_eq_tsum_sourcePrefix
    (start : TaoSection7RenewalPoint) (n : ℕ) (j ell : ℤ) :
    lemma77HoldPrefixSignedEndpointMass start n j ell =
      ∑' xs : List (ℕ × List ℕ),
        lemma77HoldSourcePrefixSignedEndpointMassSummand
          start n j ell xs := by
  rw [lemma77HoldPrefixSignedEndpointMass_eq_sourcePrefixEventMass,
    pmf_toOuterMeasure_toReal_eq_tsum_indicator]
  apply tsum_congr
  intro xs
  by_cases hmem :
      xs ∈ lemma77HoldSourcePrefixSignedEndpointEvent start n j ell
  · simp [lemma77HoldSourcePrefixSignedEndpointMassSummand,
      Set.indicator, hmem]
  · simp [lemma77HoldSourcePrefixSignedEndpointMassSummand,
      Set.indicator, hmem]

theorem lemma77SourcePrefixSummand_support_subset_sourceHistory_range
    (start : TaoSection7RenewalPoint) (n j s : ℕ) :
    Function.support
        (lemma77HoldSourcePrefixSignedEndpointMassSummand
          start n (j : ℤ) (s : ℤ)) ⊆
      Set.range lemma77SourceHistory := by
  intro xs hxs
  by_cases hmem :
      xs ∈ lemma77HoldSourcePrefixSignedEndpointEvent
        start n (j : ℤ) (s : ℤ)
  · have hmass :
        (taoSection7HoldSourcePrefixListPMF n xs).toReal ≠ 0 := by
      simpa [lemma77HoldSourcePrefixSignedEndpointMassSummand, hmem] using hxs
    refine ⟨xs.map Prod.snd, ?_⟩
    exact (lemma77HoldSourcePrefixListPMF_eq_sourceHistory_of_toReal_ne_zero
      hmass).symm
  · exfalso
    exact hxs (by simp [lemma77HoldSourcePrefixSignedEndpointMassSummand, hmem])

theorem lemma77CanonicalSourceSummand_support_subset_fiber
    (start : TaoSection7RenewalPoint) (n j s : ℕ) :
    Function.support
        (fun pres : List (List ℕ) =>
          lemma77HoldSourcePrefixSignedEndpointMassSummand
            start n (j : ℤ) (s : ℤ) (lemma77SourceHistory pres)) ⊆
      {pres |
        pres.length = n ∧
          (∀ pre ∈ pres,
            taoSection7AllGeTwo pre ∧ taoSection7NoThree pre) ∧
          (taoSection7SourceBlocks pres).length = j ∧
          (taoSection7SourceBlocks pres).sum = s} := by
  intro pres hpres
  by_cases hmem :
      lemma77SourceHistory pres ∈
        lemma77HoldSourcePrefixSignedEndpointEvent
          start n (j : ℤ) (s : ℤ)
  · have hmass :
        (taoSection7HoldSourcePrefixListPMF n
          (lemma77SourceHistory pres)).toReal ≠ 0 := by
      simpa [lemma77HoldSourcePrefixSignedEndpointMassSummand, hmem] using hpres
    have hsupp :=
      lemma77HoldSourcePrefixListPMF_toReal_ne_zero_support hmass
    have hlen : pres.length = n := by
      simpa using hsupp.1
    have hblocks :
        ∀ pre ∈ pres,
          taoSection7AllGeTwo pre ∧ taoSection7NoThree pre := by
      intro pre hp
      have hxmem : (pre.length, pre) ∈ lemma77SourceHistory pres := by
        simp [lemma77SourceHistory, hp]
      exact (hsupp.2 (pre.length, pre) hxmem).2
    have hmem' :
        lemma77SourceHistory pres ∈
          lemma77HoldSourcePrefixSignedEndpointEvent
            start pres.length (j : ℤ) (s : ℤ) := by
      simpa [hlen] using hmem
    have hcoords :=
      (lemma77SourceHistory_mem_signedEndpointEvent_iff start pres j s).1 hmem'
    exact ⟨hlen, hblocks, hcoords⟩
  · exfalso
    exact hpres (by
      simp [lemma77HoldSourcePrefixSignedEndpointMassSummand, hmem])

theorem lemma77CanonicalSourceSummand_eq_rawWordMass
    (start : TaoSection7RenewalPoint) (n j s : ℕ)
    (pres : Lemma77SupportedSourceHistoryFiber n j s) :
    lemma77HoldSourcePrefixSignedEndpointMassSummand
        start n (j : ℤ) (s : ℤ) (lemma77SourceHistory pres.1) =
      lemma77RawPascalWordMass (taoSection7SourceBlocks pres.1) := by
  have hlen := pres.2.1
  have hsupp := pres.2.2.1
  have hcoords :
      (taoSection7SourceBlocks pres.1).length = j ∧
        (taoSection7SourceBlocks pres.1).sum = s :=
    ⟨pres.2.2.2.1, pres.2.2.2.2⟩
  have hmem' :=
    (lemma77SourceHistory_mem_signedEndpointEvent_iff
      start pres.1 j s).2 hcoords
  have hmem :
      lemma77SourceHistory pres.1 ∈
        lemma77HoldSourcePrefixSignedEndpointEvent
          start n (j : ℤ) (s : ℤ) := by
    simpa [hlen] using hmem'
  rw [lemma77HoldSourcePrefixSignedEndpointMassSummand, ite_eq_left hmem]
  calc
    (taoSection7HoldSourcePrefixListPMF n
        (lemma77SourceHistory pres.1)).toReal =
        (taoSection7HoldSourcePrefixListPMF pres.1.length
          (lemma77SourceHistory pres.1)).toReal := by rw [hlen]
    _ = lemma77RawPascalWordMass (taoSection7SourceBlocks pres.1) :=
      lemma77HoldSourcePrefixListPMF_sourceHistory_toReal_eq_rawWordMass
        pres.1 (fun pre hp => (hsupp pre hp).1)
          (fun pre hp => (hsupp pre hp).2)

theorem lemma77HoldPrefixSignedEndpointMass_eq_rawTerminalEpochMass
    (start : TaoSection7RenewalPoint) (n j s : ℕ) :
    lemma77HoldPrefixSignedEndpointMass start (n + 1) (j : ℤ) (s : ℤ) =
      ∑' bs : Lemma77RawTerminalEpochFiber (n + 1) j s,
        lemma77RawPascalWordMass bs.1 := by
  let f : List (ℕ × List ℕ) → ℝ :=
    lemma77HoldSourcePrefixSignedEndpointMassSummand
      start (n + 1) (j : ℤ) (s : ℤ)
  let g : List (List ℕ) → ℝ := fun pres => f (lemma77SourceHistory pres)
  calc
    lemma77HoldPrefixSignedEndpointMass start (n + 1) (j : ℤ) (s : ℤ) =
        ∑' xs : List (ℕ × List ℕ), f xs := by
          exact lemma77HoldPrefixSignedEndpointMass_eq_tsum_sourcePrefix
            start (n + 1) (j : ℤ) (s : ℤ)
    _ = ∑' pres : List (List ℕ), g pres := by
          symm
          exact lemma77SourceHistory_injective.tsum_eq
            (lemma77SourcePrefixSummand_support_subset_sourceHistory_range
              start (n + 1) j s)
    _ = ∑' pres : Lemma77SupportedSourceHistoryFiber (n + 1) j s,
          g pres.1 := by
          symm
          exact tsum_subtype_eq_of_support_subset
            (lemma77CanonicalSourceSummand_support_subset_fiber
              start (n + 1) j s)
    _ = ∑' pres : Lemma77SupportedSourceHistoryFiber (n + 1) j s,
          lemma77RawPascalWordMass
            (taoSection7SourceBlocks pres.1) := by
          apply tsum_congr
          intro pres
          exact lemma77CanonicalSourceSummand_eq_rawWordMass
            start (n + 1) j s pres
    _ = ∑' bs : Lemma77RawTerminalEpochFiber (n + 1) j s,
          lemma77RawPascalWordMass bs.1 := by
          exact
            (lemma77PositiveSourceRawHistoryEquiv n j s).tsum_eq
              (fun bs : Lemma77RawTerminalEpochFiber (n + 1) j s =>
                lemma77RawPascalWordMass bs.1)

theorem summable_lemma77RawPascalWordMass_rawTerminalEpochFiber
    (start : TaoSection7RenewalPoint) (n j s : ℕ) :
    Summable (fun bs : Lemma77RawTerminalEpochFiber (n + 1) j s =>
      lemma77RawPascalWordMass bs.1) := by
  let f : List (ℕ × List ℕ) → ℝ :=
    lemma77HoldSourcePrefixSignedEndpointMassSummand
      start (n + 1) (j : ℤ) (s : ℤ)
  have hpmf : Summable (fun xs : List (ℕ × List ℕ) =>
      (taoSection7HoldSourcePrefixListPMF (n + 1) xs).toReal) :=
    ENNReal.summable_toReal
      (taoSection7HoldSourcePrefixListPMF (n + 1)).tsum_coe_ne_top
  have hf : Summable f := by
    have hind := hpmf.indicator
      (lemma77HoldSourcePrefixSignedEndpointEvent
        start (n + 1) (j : ℤ) (s : ℤ))
    refine hind.congr ?_
    intro xs
    by_cases hmem : xs ∈ lemma77HoldSourcePrefixSignedEndpointEvent
        start (n + 1) (j : ℤ) (s : ℤ)
    · simp [f, lemma77HoldSourcePrefixSignedEndpointMassSummand,
        Set.indicator, hmem]
    · simp [f, lemma77HoldSourcePrefixSignedEndpointMassSummand,
        Set.indicator, hmem]
  have hg : Summable (fun pres : List (List ℕ) =>
      f (lemma77SourceHistory pres)) := by
    have hiff := Function.Injective.summable_iff
      lemma77SourceHistory_injective
      (fun xs hnot => by
        by_contra hne
        exact hnot
          (lemma77SourcePrefixSummand_support_subset_sourceHistory_range
            start (n + 1) j s hne))
    exact hiff.mpr hf
  have hsub := hg.subtype
    (fun pres : List (List ℕ) =>
      pres.length = n + 1 ∧
        (∀ pre ∈ pres,
          taoSection7AllGeTwo pre ∧ taoSection7NoThree pre) ∧
        (taoSection7SourceBlocks pres).length = j ∧
        (taoSection7SourceBlocks pres).sum = s)
  have hsourceraw : Summable
      (fun pres : Lemma77SupportedSourceHistoryFiber (n + 1) j s =>
        lemma77RawPascalWordMass (taoSection7SourceBlocks pres.1)) := by
    refine hsub.congr ?_
    intro pres
    exact lemma77CanonicalSourceSummand_eq_rawWordMass
      start (n + 1) j s pres
  apply (lemma77PositiveSourceRawHistoryEquiv n j s).summable_iff.mp
  exact hsourceraw

theorem lemma77_sum_rawTerminalEpochMass_eq_rawTerminalMass
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    (∑ n ∈ Finset.range j,
      ∑' bs : Lemma77RawTerminalEpochFiber (n + 1) j s,
        lemma77RawPascalWordMass bs.1) =
      ∑' bs : Lemma77RawTerminalFiber j s,
        lemma77RawPascalWordMass bs.1 := by
  let F : ((n : Fin j) ×
      Lemma77RawTerminalEpochFiber (n.1 + 1) j s) → ℝ :=
    fun x => lemma77RawPascalWordMass x.2.1
  have hF : Summable F := by
    change Summable (fun x : ((n : Fin j) ×
      Lemma77RawTerminalEpochFiber (n.1 + 1) j s) =>
        lemma77RawPascalWordMass x.2.1)
    rw [summable_sigma_of_nonneg (fun x : ((n : Fin j) ×
      Lemma77RawTerminalEpochFiber (n.1 + 1) j s) =>
        lemma77RawPascalWordMass_nonneg x.2.1)]
    constructor
    · intro n
      exact summable_lemma77RawPascalWordMass_rawTerminalEpochFiber
        start n.1 j s
    · apply summable_of_hasFiniteSupport
      exact Set.toFinite _
  calc
    (∑ n ∈ Finset.range j,
        ∑' bs : Lemma77RawTerminalEpochFiber (n + 1) j s,
          lemma77RawPascalWordMass bs.1) =
        ∑ n : Fin j,
          ∑' bs : Lemma77RawTerminalEpochFiber (n.1 + 1) j s,
            lemma77RawPascalWordMass bs.1 := by
              rw [Finset.sum_range]
    _ = ∑' n : Fin j,
          ∑' bs : Lemma77RawTerminalEpochFiber (n.1 + 1) j s,
            lemma77RawPascalWordMass bs.1 := by
              rw [tsum_fintype]
    _ = ∑' x : ((n : Fin j) ×
          Lemma77RawTerminalEpochFiber (n.1 + 1) j s), F x := by
            exact hF.tsum_sigma.symm
    _ = ∑' bs : Lemma77RawTerminalFiber j s,
          lemma77RawPascalWordMass bs.1 := by
            simpa [F, lemma77RawTerminalEpochSigmaEquiv,
              lemma77RawTerminalEpochSigmaToFiber] using
              (lemma77RawTerminalEpochSigmaEquiv j s).tsum_eq
                (fun bs : Lemma77RawTerminalFiber j s =>
                  lemma77RawPascalWordMass bs.1)

@[simp]
theorem lemma77HoldPrefixSignedEndpointMass_zero
    (start : TaoSection7RenewalPoint) (j s : ℤ) :
    lemma77HoldPrefixSignedEndpointMass start 0 j s =
      if j = 0 ∧ s = 0 then 1 else 0 := by
  by_cases h : j = 0 ∧ s = 0
  · rcases h with ⟨rfl, rfl⟩
    simp [lemma77HoldPrefixSignedEndpointMass,
      lemma77HoldPrefixSignedEndpointEvent,
      taoSection7HoldListPMF,
      lemma77HoldPrefixIncrement,
      lemma77HoldPrefixVerticalIncrement,
      prefixIncrement, prefixVerticalIncrement]
  · have h' : ¬(0 = j ∧ 0 = s) := by
      intro hz
      exact h ⟨hz.1.symm, hz.2.symm⟩
    simp [lemma77HoldPrefixSignedEndpointMass,
      lemma77HoldPrefixSignedEndpointEvent,
      taoSection7HoldListPMF,
      lemma77HoldPrefixIncrement,
      lemma77HoldPrefixVerticalIncrement,
      prefixIncrement, prefixVerticalIncrement, h, h']

@[simp]
theorem lemma77HoldPrefixSignedEndpointMass_zero_nat
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    lemma77HoldPrefixSignedEndpointMass start 0 (j : ℤ) (s : ℤ) =
      if j = 0 ∧ s = 0 then 1 else 0 := by
  rw [lemma77HoldPrefixSignedEndpointMass_zero]
  by_cases h : j = 0 ∧ s = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

theorem lemma77HoldPrefixSignedEndpointMass_eq_zero_of_nat_j_lt_n
    (start : TaoSection7RenewalPoint) {n j s : ℕ} (hjn : j < n) :
    lemma77HoldPrefixSignedEndpointMass start n (j : ℤ) (s : ℤ) = 0 := by
  rw [lemma77HoldPrefixSignedEndpointMass_eq_tsum_length_fiber]
  let : IsEmpty
      {hs : List TaoSection7RenewalPoint //
        hs ∈ lemma77HoldPrefixSignedEndpointLengthEvent
          start n (j : ℤ) (s : ℤ)} :=
    ⟨by
      intro hs
      have hlen : hs.1.length = n := hs.2.2
      have hendpoint :
          lemma77HoldPrefixIncrement start n hs.1 = j := by
        exact_mod_cast hs.2.1.1
      rw [lemma77HoldPrefixIncrement_eq_horizontalDelta] at hendpoint
      have hge := lemma77HoldPrefixHorizontalDelta_ge_steps
        (q := n) (full := hs.1) (by omega)
      omega⟩
  simp

theorem lemma77HeightPotentialMass_eq_zero_of_j_neg
    (start : TaoSection7RenewalPoint) {j : ℤ} (hj : j < 0) (s : ℕ) :
    lemma77HeightPotentialMass start j s = 0 := by
  unfold lemma77HeightPotentialMass
  calc
    (∑' n : ℕ,
        lemma77HoldPrefixSignedEndpointMass start n j (s : ℤ)) =
        ∑' _n : ℕ, (0 : ℝ) := by
          apply tsum_congr
          intro n
          exact lemma77HoldPrefixSignedEndpointMass_eq_zero_of_j_neg hj
    _ = 0 := by simp

theorem lemma77HeightPotentialMass_eq_sum_range
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      ∑ n ∈ Finset.range (j + 1),
        lemma77HoldPrefixSignedEndpointMass start n (j : ℤ) (s : ℤ) := by
  unfold lemma77HeightPotentialMass
  rw [tsum_eq_sum (s := Finset.range (j + 1))]
  intro n hn
  have hjn : j < n := by
    simpa [Finset.mem_range] using hn
  exact lemma77HoldPrefixSignedEndpointMass_eq_zero_of_nat_j_lt_n start hjn

theorem lemma77HeightPotentialMass_eq_zeroAtom_add_rawTerminalEpochMass
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      (if j = 0 ∧ s = 0 then 1 else 0) +
        ∑ n ∈ Finset.range j,
          ∑' bs : Lemma77RawTerminalEpochFiber (n + 1) j s,
            lemma77RawPascalWordMass bs.1 := by
  rw [lemma77HeightPotentialMass_eq_sum_range,
    Finset.sum_range_succ', add_comm,
    lemma77HoldPrefixSignedEndpointMass_zero_nat]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact lemma77HoldPrefixSignedEndpointMass_eq_rawTerminalEpochMass
    start n j s

theorem lemma77HeightPotentialMass_eq_zeroAtom_add_rawTerminalMass
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      (if j = 0 ∧ s = 0 then 1 else 0) +
        ∑' bs : Lemma77RawTerminalFiber j s,
          lemma77RawPascalWordMass bs.1 := by
  rw [lemma77HeightPotentialMass_eq_zeroAtom_add_rawTerminalEpochMass,
    lemma77_sum_rawTerminalEpochMass_eq_rawTerminalMass
      (start := start) j s]

theorem lemma77HeightPotentialMass_eq_rawTerminalMass
    (start : TaoSection7RenewalPoint) {j : ℕ} (hj : 0 < j) (s : ℕ) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      ∑' bs : Lemma77RawTerminalFiber j s,
        lemma77RawPascalWordMass bs.1 := by
  rw [lemma77HeightPotentialMass_eq_zeroAtom_add_rawTerminalMass]
  simp [hj.ne']

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma77PascalComposition
section
namespace Erdos1135

namespace Tao

open scoped BigOperators

noncomputable section

namespace TaoSection7Lemma77

def Lemma77RawPrefixFiber (r t : ℕ) :=
  {pre : List ℕ //
    pre.length = r ∧ pre.sum = t ∧ taoSection7AllGeTwo pre}

noncomputable def lemma77RawTerminalDropLastEquiv (r t : ℕ) :
    Lemma77RawTerminalFiber (r + 1) (t + 3) ≃
      Lemma77RawPrefixFiber r t where
  toFun bs := by
    have hflat : bs.1.dropLast ++ [3] = bs.1 := by
      apply List.dropLast_append_getLast?
      simp [bs.2.2.2.2]
    refine ⟨bs.1.dropLast, ?_, ?_, ?_⟩
    · simp [List.length_dropLast, bs.2.1]
    · have hsum := congrArg List.sum hflat
      have hbst := bs.2.2.1
      simp at hsum
      omega
    · intro b hb
      exact bs.2.2.2.1 b (List.mem_of_mem_dropLast hb)
  invFun pre := by
    refine ⟨pre.1 ++ [3], ?_, ?_, ?_, ?_⟩
    · simp [pre.2.1]
    · simp [pre.2.2.1]
    · intro b hb
      simp only [List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact pre.2.2.2 b hb
      · norm_num
    · simp
  left_inv bs := by
    apply Subtype.ext
    apply List.dropLast_append_getLast?
    simp [bs.2.2.2.2]
  right_inv pre := by
    apply Subtype.ext
    simp

theorem lemma77RawPascalWordMass_singleton_three :
    lemma77RawPascalWordMass [3] = (1 / 4 : ℝ) := by
  simp [lemma77RawPascalWordMass, pascalGeom2PairMass_three]

theorem lemma77RawPascalWordMass_eq_dropLast_mul_quarter
    {r t : ℕ} (bs : Lemma77RawTerminalFiber (r + 1) (t + 3)) :
    lemma77RawPascalWordMass bs.1 =
      lemma77RawPascalWordMass bs.1.dropLast * (1 / 4 : ℝ) := by
  have hflat : bs.1.dropLast ++ [3] = bs.1 := by
    apply List.dropLast_append_getLast?
    simp [bs.2.2.2.2]
  calc
    lemma77RawPascalWordMass bs.1 =
        lemma77RawPascalWordMass (bs.1.dropLast ++ [3]) := by rw [hflat]
    _ = lemma77RawPascalWordMass bs.1.dropLast * (1 / 4 : ℝ) := by
      rw [lemma77RawPascalWordMass_append,
        lemma77RawPascalWordMass_singleton_three]

abbrev Lemma77OrderedPairRefinement (pre : List ℕ) :=
  (i : Fin pre.length) → Fin (pre.get i - 1)

theorem lemma77_card_orderedPairRefinement (pre : List ℕ) :
    Fintype.card (Lemma77OrderedPairRefinement pre) =
      (pre.map fun b => b - 1).prod := by
  rw [show Fintype.card (Lemma77OrderedPairRefinement pre) =
      ∏ i : Fin pre.length, (pre.get i - 1) by
    rw [Fintype.card_pi]
    simp]
  rw [← List.prod_ofFn]
  have h := List.ofFn_get (pre.map fun b => b - 1)
  simpa using congrArg List.prod h

theorem lemma77RawPascalWordMass_eq_predProd_mul_pow_sum
    (pre : List ℕ) (h2 : taoSection7AllGeTwo pre) :
    lemma77RawPascalWordMass pre =
      (((pre.map fun b => b - 1).prod : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ pre.sum := by
  induction pre with
  | nil => simp
  | cons b pre ih =>
      have hb : 2 ≤ b := h2 b (by simp)
      have htail : taoSection7AllGeTwo pre := by
        intro x hx
        exact h2 x (by simp [hx])
      rw [show lemma77RawPascalWordMass (b :: pre) =
          pascalGeom2PairMass b * lemma77RawPascalWordMass pre by
        simp [lemma77RawPascalWordMass]]
      rw [pascalGeom2PairMass_eq b hb, ih htail]
      simp only [List.map_cons, List.prod_cons, List.sum_cons,
        Nat.cast_mul, pow_add]
      ring

theorem lemma77RawPascalWordMass_eq_refinementCard_mul_pow
    (r t : ℕ) (pre : Lemma77RawPrefixFiber r t) :
    lemma77RawPascalWordMass pre.1 =
      (Fintype.card (Lemma77OrderedPairRefinement pre.1) : ℝ) *
        (1 / 2 : ℝ) ^ t := by
  rw [lemma77RawPascalWordMass_eq_predProd_mul_pow_sum pre.1 pre.2.2.2,
    lemma77_card_orderedPairRefinement, pre.2.2.1]

theorem lemma77RawPascalWordMass_mul_quarter_eq_refinementCard_mul_pow
    (r t : ℕ) (pre : Lemma77RawPrefixFiber r t) :
    lemma77RawPascalWordMass pre.1 * (1 / 4 : ℝ) =
      (Fintype.card (Lemma77OrderedPairRefinement pre.1) : ℝ) *
        (1 / 2 : ℝ) ^ (t + 2) := by
  rw [lemma77RawPascalWordMass_eq_refinementCard_mul_pow r t pre, pow_add]
  norm_num
  ring

theorem lemma77RawTerminalMass_eq_tsum_refinementCard
    (r t : ℕ) :
    (∑' bs : Lemma77RawTerminalFiber (r + 1) (t + 3),
      lemma77RawPascalWordMass bs.1) =
      ∑' pre : Lemma77RawPrefixFiber r t,
        (Fintype.card (Lemma77OrderedPairRefinement pre.1) : ℝ) *
          (1 / 2 : ℝ) ^ (t + 2) := by
  calc
    (∑' bs : Lemma77RawTerminalFiber (r + 1) (t + 3),
        lemma77RawPascalWordMass bs.1) =
        ∑' bs : Lemma77RawTerminalFiber (r + 1) (t + 3),
          lemma77RawPascalWordMass
              (lemma77RawTerminalDropLastEquiv r t bs).1 *
            (1 / 4 : ℝ) := by
              apply tsum_congr
              intro bs
              exact lemma77RawPascalWordMass_eq_dropLast_mul_quarter bs
    _ = ∑' pre : Lemma77RawPrefixFiber r t,
          lemma77RawPascalWordMass pre.1 * (1 / 4 : ℝ) := by
            exact (lemma77RawTerminalDropLastEquiv r t).tsum_eq
              (fun pre : Lemma77RawPrefixFiber r t =>
                lemma77RawPascalWordMass pre.1 * (1 / 4 : ℝ))
    _ = ∑' pre : Lemma77RawPrefixFiber r t,
          (Fintype.card (Lemma77OrderedPairRefinement pre.1) : ℝ) *
            (1 / 2 : ℝ) ^ (t + 2) := by
              apply tsum_congr
              intro pre
              exact lemma77RawPascalWordMass_mul_quarter_eq_refinementCard_mul_pow
                r t pre

def lemma77RawPrefixTuple (r t : ℕ)
    (pre : Lemma77RawPrefixFiber r t) : Fin r → ℕ :=
  fun i => pre.1.get (Fin.cast pre.2.1.symm i)

theorem lemma77RawPrefixTuple_ofFn (r t : ℕ)
    (pre : Lemma77RawPrefixFiber r t) :
    List.ofFn (lemma77RawPrefixTuple r t pre) = pre.1 := by
  apply List.ext_get
  · simp [pre.2.1]
  · intro n hleft hright
    simp [lemma77RawPrefixTuple]

def lemma77RawPrefixToAntidiagonal (r t : ℕ) :
    Lemma77RawPrefixFiber r t →
      {x // x ∈ Finset.Nat.antidiagonalTuple r t} := fun pre =>
  ⟨lemma77RawPrefixTuple r t pre,
    Finset.Nat.mem_antidiagonalTuple.mpr (by
      rw [← List.sum_ofFn, lemma77RawPrefixTuple_ofFn, pre.2.2.1])⟩

theorem lemma77RawPrefixToAntidiagonal_injective (r t : ℕ) :
    Function.Injective (lemma77RawPrefixToAntidiagonal r t) := by
  intro pre qs h
  apply Subtype.ext
  have htuple := congrArg Subtype.val h
  calc
    pre.1 = List.ofFn (lemma77RawPrefixTuple r t pre) :=
      (lemma77RawPrefixTuple_ofFn r t pre).symm
    _ = List.ofFn (lemma77RawPrefixTuple r t qs) := congrArg List.ofFn htuple
    _ = qs.1 := lemma77RawPrefixTuple_ofFn r t qs

noncomputable instance lemma77RawPrefixFiberFinite (r t : ℕ) :
    Finite (Lemma77RawPrefixFiber r t) :=
  Finite.of_injective (lemma77RawPrefixToAntidiagonal r t)
    (lemma77RawPrefixToAntidiagonal_injective r t)

noncomputable instance lemma77RawPrefixFiberFintype (r t : ℕ) :
    Fintype (Lemma77RawPrefixFiber r t) :=
  Fintype.ofFinite _

abbrev Lemma77TerminalPairRefinementFiber (r t : ℕ) :=
  (pre : Lemma77RawPrefixFiber r t) ×
    Lemma77OrderedPairRefinement pre.1

theorem lemma77_card_terminalPairRefinementFiber (r t : ℕ) :
    Fintype.card (Lemma77TerminalPairRefinementFiber r t) =
      ∑ pre : Lemma77RawPrefixFiber r t,
        Fintype.card (Lemma77OrderedPairRefinement pre.1) := by
  rw [Fintype.card_sigma]

theorem lemma77RawTerminalMass_eq_refinementFiberCard_mul_pow
    (r t : ℕ) :
    (∑' bs : Lemma77RawTerminalFiber (r + 1) (t + 3),
      lemma77RawPascalWordMass bs.1) =
      (Fintype.card (Lemma77TerminalPairRefinementFiber r t) : ℝ) *
        (1 / 2 : ℝ) ^ (t + 2) := by
  rw [lemma77RawTerminalMass_eq_tsum_refinementCard, tsum_fintype]
  rw [← Finset.sum_mul]
  congr 1
  rw [lemma77_card_terminalPairRefinementFiber]
  norm_cast

theorem lemma77HeightPotentialMass_eq_refinementFiberCard_mul_pow
    (start : TaoSection7RenewalPoint) (r t : ℕ) :
    lemma77HeightPotentialMass start ((r + 1 : ℕ) : ℤ) (t + 3) =
      (Fintype.card (Lemma77TerminalPairRefinementFiber r t) : ℝ) *
        (1 / 2 : ℝ) ^ (t + 2) := by
  rw [lemma77HeightPotentialMass_eq_rawTerminalMass start (by omega)]
  exact lemma77RawTerminalMass_eq_refinementFiberCard_mul_pow r t

def Lemma77MarkedPascalPrefix (r t : ℕ) :=
  {z : (Fin r → ℕ) × (Fin r → ℕ) //
    (∀ i, 2 ≤ z.1 i) ∧
      (∑ i, z.1 i) = t ∧
      ∀ i, 0 < z.2 i ∧ z.2 i < z.1 i}

def lemma77TerminalPairRefinementToMarked (r t : ℕ) :
    Lemma77TerminalPairRefinementFiber r t →
      Lemma77MarkedPascalPrefix r t := fun x => by
  let pre := x.1
  let q := x.2
  let b : Fin r → ℕ := lemma77RawPrefixTuple r t pre
  let a : Fin r → ℕ := fun i =>
    q (Fin.cast pre.2.1.symm i) + 1
  refine ⟨(b, a), ?_, ?_, ?_⟩
  · intro i
    exact pre.2.2.2 _ (List.get_mem pre.1 _)
  · exact Finset.Nat.mem_antidiagonalTuple.mp
      (lemma77RawPrefixToAntidiagonal r t pre).2
  · intro i
    constructor
    · simp [a]
    · have hq := (q (Fin.cast pre.2.1.symm i)).2
      dsimp [pre, q] at hq
      simp only [a, b, lemma77RawPrefixTuple]
      dsimp [pre, q]
      omega

theorem lemma77TerminalPairRefinementToMarked_bijective (r t : ℕ) :
    Function.Bijective (lemma77TerminalPairRefinementToMarked r t) := by
  constructor
  · rintro ⟨pre, q⟩ ⟨pre', q'⟩ h
    have hp := congrArg Subtype.val h
    have hb :
        lemma77RawPrefixTuple r t pre =
          lemma77RawPrefixTuple r t pre' := congrArg Prod.fst hp
    have ha := congrArg Prod.snd hp
    have hpre : pre = pre' := by
      apply Subtype.ext
      calc
        pre.1 = List.ofFn (lemma77RawPrefixTuple r t pre) :=
          (lemma77RawPrefixTuple_ofFn r t pre).symm
        _ = List.ofFn (lemma77RawPrefixTuple r t pre') :=
          congrArg List.ofFn hb
        _ = pre'.1 := lemma77RawPrefixTuple_ofFn r t pre'
    subst pre'
    have hq : q = q' := by
      funext i
      apply Fin.ext
      let k : Fin r := Fin.cast pre.2.1 i
      have hi := congrFun ha k
      simp [lemma77TerminalPairRefinementToMarked, k] at hi
      omega
    subst q'
    rfl
  · intro z
    let preList : List ℕ := List.ofFn z.1.1
    let pre : Lemma77RawPrefixFiber r t := by
      refine ⟨preList, ?_, ?_, ?_⟩
      · simp [preList]
      · simpa [preList, List.sum_ofFn] using z.2.2.1
      · intro b hb
        rw [List.mem_iff_get] at hb
        rcases hb with ⟨i, rfl⟩
        simpa [preList] using! z.2.1 (Fin.cast (by simp [preList]) i)
    let q : Lemma77OrderedPairRefinement pre.1 := fun i => by
      let k : Fin r := Fin.cast pre.2.1 i
      refine ⟨z.1.2 k - 1, ?_⟩
      have hpos := (z.2.2.2 k).1
      have hlt := (z.2.2.2 k).2
      have hget : pre.1.get i = z.1.1 k := by
        simp only [pre, preList, List.get_ofFn]
        congr 1
      omega
    refine ⟨⟨pre, q⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · funext i
      simp [lemma77TerminalPairRefinementToMarked,
        pre, preList, lemma77RawPrefixTuple]
    · funext i
      have hpos := (z.2.2.2 i).1
      simp [lemma77TerminalPairRefinementToMarked, q, pre, preList]
      omega

noncomputable def lemma77TerminalPairRefinementEquivMarked (r t : ℕ) :
    Lemma77TerminalPairRefinementFiber r t ≃
      Lemma77MarkedPascalPrefix r t :=
  Equiv.ofBijective (lemma77TerminalPairRefinementToMarked r t)
    (lemma77TerminalPairRefinementToMarked_bijective r t)

def Lemma77PositivePairComposition (r t : ℕ) :=
  {x : Fin r × Fin 2 → ℕ //
    (∀ z, 0 < x z) ∧ ∑ z, x z = t}

noncomputable def lemma77MarkedPascalPrefixEquivPositivePairComposition
    (r t : ℕ) :
    Lemma77MarkedPascalPrefix r t ≃
      Lemma77PositivePairComposition r t where
  toFun z := by
    let x : Fin r × Fin 2 → ℕ := fun p =>
      if p.2 = 0 then z.1.2 p.1 else z.1.1 p.1 - z.1.2 p.1
    refine ⟨x, ?_, ?_⟩
    · intro p
      by_cases hp : p.2 = 0
      · simp [x, hp, (z.2.2.2 p.1).1]
      · have hlt := (z.2.2.2 p.1).2
        simp [x, hp]
        omega
    · rw [Fintype.sum_prod_type]
      simp_rw [Fin.sum_univ_two]
      calc
        (∑ i : Fin r, (x (i, 0) + x (i, 1))) =
            ∑ i : Fin r, z.1.1 i := by
          apply Finset.sum_congr rfl
          intro i hi
          have hlt := (z.2.2.2 i).2
          simp [x]
          omega
        _ = t := z.2.2.1
  invFun x := by
    let b : Fin r → ℕ := fun i => x.1 (i, 0) + x.1 (i, 1)
    let a : Fin r → ℕ := fun i => x.1 (i, 0)
    refine ⟨(b, a), ?_, ?_, ?_⟩
    · intro i
      have h0 := x.2.1 (i, 0)
      have h1 := x.2.1 (i, 1)
      simp [b]
      omega
    · calc
        (∑ i : Fin r, b i) =
            ∑ i : Fin r, (x.1 (i, 0) + x.1 (i, 1)) := rfl
        _ = ∑ p : Fin r × Fin 2, x.1 p := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fin.sum_univ_two]
        _ = t := x.2.2
    · intro i
      have h0 := x.2.1 (i, 0)
      have h1 := x.2.1 (i, 1)
      simp [a, b]
      omega
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have hlt := (z.2.2.2 i).2
      simp
      omega
    · funext i
      simp
  right_inv x := by
    apply Subtype.ext
    funext p
    rcases p with ⟨i, k⟩
    fin_cases k
    · simp
    · have h0 := x.2.1 (i, 0)
      simp

noncomputable def lemma77TerminalPairRefinementEquivPositivePairComposition
    (r t : ℕ) :
    Lemma77TerminalPairRefinementFiber r t ≃
      Lemma77PositivePairComposition r t :=
  (lemma77TerminalPairRefinementEquivMarked r t).trans
    (lemma77MarkedPascalPrefixEquivPositivePairComposition r t)

noncomputable instance lemma77PositivePairCompositionFintype (r t : ℕ) :
    Fintype (Lemma77PositivePairComposition r t) :=
  Fintype.ofEquiv (Lemma77TerminalPairRefinementFiber r t)
    (lemma77TerminalPairRefinementEquivPositivePairComposition r t)

def Lemma77WeakPairComposition (r u : ℕ) :=
  {y : Fin r × Fin 2 → ℕ // ∑ z, y z = u}

private theorem lemma77_sum_one_pairIndex (r : ℕ) :
    (∑ _ : Fin r × Fin 2, (1 : ℕ)) = 2 * r := by
  simp [Fintype.card_prod, Nat.mul_comm]

noncomputable def lemma77PositivePairCompositionShiftEquiv (r u : ℕ) :
    Lemma77PositivePairComposition r (2 * r + u) ≃
      Lemma77WeakPairComposition r u where
  toFun x := ⟨fun z => x.1 z - 1, by
    have hpred :
        (∑ z, (x.1 z - 1)) =
          (∑ z, x.1 z) - ∑ _ : Fin r × Fin 2, 1 := by
      apply Finset.sum_tsub_distrib
      intro z hz
      have hzpos := x.2.1 z
      omega
    rw [hpred, x.2.2, lemma77_sum_one_pairIndex]
    omega⟩
  invFun y := ⟨fun z => y.1 z + 1, fun z => by simp, by
    rw [Finset.sum_add_distrib, y.2, lemma77_sum_one_pairIndex]
    omega⟩
  left_inv x := by
    apply Subtype.ext
    funext z
    have hz := x.2.1 z
    change (x.1 z - 1) + 1 = x.1 z
    omega
  right_inv y := by
    apply Subtype.ext
    funext z
    change (y.1 z + 1) - 1 = y.1 z
    omega

noncomputable def lemma77WeakPairCompositionEquivSym (r u : ℕ) :
    Lemma77WeakPairComposition r u ≃ Sym (Fin r × Fin 2) u :=
  (Sym.equivNatSumOfFintype (Fin r × Fin 2) u).symm

noncomputable instance lemma77WeakPairCompositionFintype (r u : ℕ) :
    Fintype (Lemma77WeakPairComposition r u) :=
  Fintype.ofEquiv (Sym (Fin r × Fin 2) u)
    (lemma77WeakPairCompositionEquivSym r u).symm

theorem lemma77_card_weakPairComposition (r u : ℕ) :
    Fintype.card (Lemma77WeakPairComposition r u) =
      Nat.multichoose (2 * r) u := by
  calc
    Fintype.card (Lemma77WeakPairComposition r u) =
        Fintype.card (Sym (Fin r × Fin 2) u) :=
      Fintype.card_congr (lemma77WeakPairCompositionEquivSym r u)
    _ = Nat.multichoose (Fintype.card (Fin r × Fin 2)) u :=
      Sym.card_sym_eq_multichoose _ _
    _ = Nat.multichoose (2 * r) u := by
      simp [Fintype.card_prod, Nat.mul_comm]

theorem lemma77_card_terminalPairRefinementFiber_eq_multichoose (r u : ℕ) :
    Fintype.card
        (Lemma77TerminalPairRefinementFiber r (2 * r + u)) =
      Nat.multichoose (2 * r) u := by
  calc
    Fintype.card (Lemma77TerminalPairRefinementFiber r (2 * r + u)) =
        Fintype.card (Lemma77PositivePairComposition r (2 * r + u)) :=
      Fintype.card_congr
        (lemma77TerminalPairRefinementEquivPositivePairComposition
          r (2 * r + u))
    _ = Fintype.card (Lemma77WeakPairComposition r u) :=
      Fintype.card_congr (lemma77PositivePairCompositionShiftEquiv r u)
    _ = Nat.multichoose (2 * r) u :=
      lemma77_card_weakPairComposition r u

theorem lemma77HeightPotentialMass_eq_multichoose
    (start : TaoSection7RenewalPoint) (r u : ℕ) :
    lemma77HeightPotentialMass start ((r + 1 : ℕ) : ℤ)
        (2 * r + u + 3) =
      (Nat.multichoose (2 * r) u : ℝ) *
        (1 / 2 : ℝ) ^ (2 * r + u + 2) := by
  rw [lemma77HeightPotentialMass_eq_refinementFiberCard_mul_pow,
    lemma77_card_terminalPairRefinementFiber_eq_multichoose]

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end

-- Upstream module Erdos1135.Tao.Renewal.Lemma77PascalFormula
section
namespace Erdos1135

namespace Tao

noncomputable section

namespace TaoSection7Lemma77

theorem lemma77_two_mul_length_le_sum_of_allGeTwo
    (bs : List ℕ) (h2 : taoSection7AllGeTwo bs) :
    2 * bs.length ≤ bs.sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      have hb : 2 ≤ b := h2 b (by simp)
      have htail : taoSection7AllGeTwo bs := by
        intro x hx
        exact h2 x (by simp [hx])
      have hih := ih htail
      simp only [List.length_cons, List.sum_cons]
      omega

theorem lemma77RawTerminalFiber_sum_lower_bound
    {j s : ℕ} (bs : Lemma77RawTerminalFiber j s) :
    2 * j + 1 ≤ s := by
  have hflat : bs.1.dropLast ++ [3] = bs.1 := by
    apply List.dropLast_append_getLast?
    simp [bs.2.2.2.2]
  have hdrop : taoSection7AllGeTwo bs.1.dropLast := by
    intro b hb
    exact bs.2.2.2.1 b (List.mem_of_mem_dropLast hb)
  have hlower :=
    lemma77_two_mul_length_le_sum_of_allGeTwo bs.1.dropLast hdrop
  have hlen : bs.1.dropLast.length + 1 = bs.1.length := by
    simpa using congrArg List.length hflat
  have hsum : bs.1.dropLast.sum + 3 = bs.1.sum := by
    simpa using congrArg List.sum hflat
  have hj := bs.2.1
  have hs := bs.2.2.1
  omega

theorem lemma77HeightPotentialMass_eq_zero_of_pos_of_lt_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 0 < j) (hs : s < 2 * j + 1) :
    lemma77HeightPotentialMass start (j : ℤ) s = 0 := by
  rw [lemma77HeightPotentialMass_eq_rawTerminalMass start hj]
  let : IsEmpty (Lemma77RawTerminalFiber j s) :=
    ⟨fun bs => (Nat.not_le_of_lt hs)
      (lemma77RawTerminalFiber_sum_lower_bound bs)⟩
  simp

@[simp]
theorem lemma77HeightPotentialMass_zero_nat
    (start : TaoSection7RenewalPoint) (s : ℕ) :
    lemma77HeightPotentialMass start (0 : ℤ) s =
      if s = 0 then 1 else 0 := by
  simpa using lemma77HeightPotentialMass_eq_sum_range start 0 s

theorem lemma77HeightPotentialMass_eq_multichoose_of_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 0 < j) (hs : 2 * j + 1 ≤ s) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      (Nat.multichoose (2 * (j - 1)) (s - (2 * j + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (s - 1) := by
  have h := lemma77HeightPotentialMass_eq_multichoose
    start (j - 1) (s - (2 * j + 1))
  have hjcoord : j - 1 + 1 = j := by omega
  have hscoord : 2 * (j - 1) + (s - (2 * j + 1)) + 3 = s := by
    omega
  have hexp : 2 * (j - 1) + (s - (2 * j + 1)) + 2 = s - 1 := by
    omega
  simpa only [hjcoord, hscoord, hexp] using h

theorem lemma77HeightPotentialMass_eq_choose_asymm_of_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 0 < j) (hs : 2 * j + 1 ≤ s) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      (Nat.choose (s - 4) (s - (2 * j + 1)) : ℝ) *
        (1 / 2 : ℝ) ^ (s - 1) := by
  rw [lemma77HeightPotentialMass_eq_multichoose_of_support start hj hs,
    Nat.multichoose_eq]
  have htop :
      2 * (j - 1) + (s - (2 * j + 1)) - 1 = s - 4 := by
    omega
  rw [htop]

theorem lemma77HeightPotentialMass_eq_choose_of_support
    (start : TaoSection7RenewalPoint) {j s : ℕ}
    (hj : 2 ≤ j) (hs : 2 * j + 1 ≤ s) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      (Nat.choose (s - 4) (2 * j - 3) : ℝ) *
        (1 / 2 : ℝ) ^ (s - 1) := by
  rw [lemma77HeightPotentialMass_eq_choose_asymm_of_support start
    (by omega) hs]
  have htop : s - 4 = (s - (2 * j + 1)) + (2 * j - 3) := by
    omega
  rw [Nat.choose_symm_of_eq_add htop]

@[simp]
theorem lemma77HeightPotentialMass_one_three
    (start : TaoSection7RenewalPoint) :
    lemma77HeightPotentialMass start (1 : ℤ) 3 = (1 / 4 : ℝ) := by
  have h := lemma77HeightPotentialMass_eq_multichoose start 0 0
  norm_num at h
  exact h

theorem lemma77HeightPotentialMass_one_eq_zero_of_ne_three
    (start : TaoSection7RenewalPoint) {s : ℕ} (hs : s ≠ 3) :
    lemma77HeightPotentialMass start (1 : ℤ) s = 0 := by
  by_cases hbelow : s < 3
  · exact lemma77HeightPotentialMass_eq_zero_of_pos_of_lt_support
      (j := 1) (s := s) start (by norm_num) (by omega)
  · have hsge : 3 ≤ s := by omega
    have hsub : 0 < s - 3 := by omega
    have hmulti : Nat.multichoose 0 (s - 3) = 0 := by
      cases hu : s - 3 with
      | zero => omega
      | succ u => simp
    have h := lemma77HeightPotentialMass_eq_multichoose start 0 (s - 3)
    simpa [hmulti, Nat.sub_add_cancel hsge] using h

theorem lemma77HeightPotentialMass_eq_piecewise
    (start : TaoSection7RenewalPoint) (j s : ℕ) :
    lemma77HeightPotentialMass start (j : ℤ) s =
      if j = 0 ∧ s = 0 then 1
      else if j = 1 ∧ s = 3 then (1 / 4 : ℝ)
      else if 2 ≤ j ∧ 2 * j + 1 ≤ s then
        (Nat.choose (s - 4) (2 * j - 3) : ℝ) *
          (1 / 2 : ℝ) ^ (s - 1)
      else 0 := by
  by_cases hj0 : j = 0
  · subst j
    by_cases hs0 : s = 0
    · subst s
      simp
    · simp [hs0]
  · have hjpos : 0 < j := by omega
    by_cases hj1 : j = 1
    · subst j
      by_cases hs3 : s = 3
      · subst s
        simp
      · simpa [hs3] using
          lemma77HeightPotentialMass_one_eq_zero_of_ne_three start hs3
    · have hj2 : 2 ≤ j := by omega
      by_cases hsupp : 2 * j + 1 ≤ s
      · rw [lemma77HeightPotentialMass_eq_choose_of_support start hj2 hsupp]
        simp [hj0, hj1, hj2, hsupp]
      · rw [lemma77HeightPotentialMass_eq_zero_of_pos_of_lt_support
          start hjpos (by omega)]
        simp [hj0, hj1, hj2, hsupp]

end TaoSection7Lemma77

end

end Tao

end Erdos1135
end
