import Conjectures.TriangleLogSaving.Mbr10.PairAssembly
import Conjectures.TriangleLogSaving.Mbr10.Gram

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Filter Finset MBar
open AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.PaperProblems.PrimitiveLDistinctGain.OneSidedZeroCount
open scoped Classical
noncomputable section
namespace MBR

def height (Z : ZetaZeroEnumeration) (n : ℕ) := (Z.zero n).im
def wide (Z : ZetaZeroEnumeration) (T : ℝ) :=
  (posNum Z (3*T)).filter fun n => height Z n ∈ Set.Icc T (2*T)
def pop (Z : ZetaZeroEnumeration) (T : ℝ) :=
  (posNum Z (3*T)).filter fun n => height Z n ∈ Set.Ico T (2*T)
def coreSet (Z : ZetaZeroEnumeration) (T : ℝ) :=
  (posNum Z (3*T)).filter fun n => height Z n ∈ Set.Icc (T+1) (2*T-1)

def Spaced {ι : Type*} (z : ι → ℝ) (S : Finset ι) (r : ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r < |z i - z j|

theorem Spaced.mono {ι : Type*} {z : ι → ℝ} {S U : Finset ι} {r : ℝ}
    (h : Spaced z S r) (hs : U ⊆ S) : Spaced z U r :=
  fun i hi j hj => h i (hs hi) j (hs hj)

theorem mem_wide {T : ℝ} (hT : 0 < T) {Z : ZetaZeroEnumeration} {n : ℕ} :
    n ∈ wide Z T ↔ height Z n ∈ Set.Icc T (2*T) := by
  rw [wide,mem_filter,mem_posNum_iff]
  exact ⟨fun h => h.2,fun h => ⟨⟨hT.trans_le h.1,by
    change height Z n ≤ _
    linarith [h.2]⟩,h⟩⟩

theorem mem_pop {T : ℝ} (hT : 0 < T) {Z : ZetaZeroEnumeration} {n : ℕ} :
    n ∈ pop Z T ↔ height Z n ∈ Set.Ico T (2*T) := by
  rw [pop,mem_filter,mem_posNum_iff]
  exact ⟨fun h => h.2,fun h => ⟨⟨hT.trans_le h.1,by
    change height Z n ≤ _
    linarith [h.2]⟩,h⟩⟩

theorem mem_core {T : ℝ} (hT : 0 < T) {Z : ZetaZeroEnumeration} {n : ℕ} :
    n ∈ coreSet Z T ↔ height Z n ∈ Set.Icc (T+1) (2*T-1) := by
  rw [coreSet,mem_filter,mem_posNum_iff]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  change 0 < height Z n ∧ height Z n ≤ _
  constructor <;> linarith [h.1,h.2]

theorem core_pop {T : ℝ} (hT : 0 < T) (Z : ZetaZeroEnumeration) :
    coreSet Z T ⊆ pop Z T := by
  intro n hn
  obtain ⟨ha,hb⟩ := (mem_core hT).mp hn
  rw [mem_pop hT]
  exact ⟨by linarith,by linarith⟩

theorem pop_wide {T : ℝ} (hT : 0 < T) (Z : ZetaZeroEnumeration) :
    pop Z T ⊆ wide Z T := by
  intro n hn
  obtain ⟨ha,hb⟩ := (mem_pop hT).mp hn
  rw [mem_wide hT]
  exact ⟨ha,hb.le⟩

theorem pop_mult (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) {T y : ℝ}
    (hT : 0 < T) (hy : y ∈ Set.Ico T (2*T)) :
    ((pop Z T).filter (fun n => height Z n = y)).card = ord y := by
  let S := (pop Z T).filter (fun n => height Z n = y)
  have he : (S:Set ℕ) = {n | Z.zero n = critPt y} := by
    ext n
    simp only [S,mem_coe,mem_filter,mem_pop hT,Set.mem_setOf_eq]
    constructor
    · intro h
      rw [←h.2,height,critPt_eta (root_re rh (Z.mem_strip n))]
    · intro h
      have hv : height Z n = y := by rw [height,h,critPt_im]
      exact ⟨hv.symm ▸ hy,hv⟩
  change S.card = _
  rw [←Set.ncard_coe_finset,he]
  by_cases h : critPt y ∈ CriticalStripZeros
  · exact Z.count_fiber _ h
  have h0 : {n | Z.zero n = critPt y} = (∅ : Set ℕ) := by
    ext n
    simp only [Set.mem_setOf_eq,Set.notMem_empty,iff_false]
    exact fun he => h (he ▸ Z.mem_strip n)
  rw [h0,Set.ncard_empty]
  exact (Nat.eq_zero_of_not_pos (mt (ord_pos_iff y).mp h)).symm

namespace Close

def trivialChar : DirichletCharacter ℂ 1 := 1

theorem many_isolated (rh : RiemannHypothesis) {d : ℝ} (hd : eligible d) :
    ∀ᶠ T : ℝ in atTop, 62/100 * mass T ≤ ((isolated trivialChar T d).card:ℝ) := by
  have hp : trivialChar.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have h1 : ∀ s : ℂ, 1/2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
    intro s hs hn hz
    by_cases h : 1 ≤ s.re
    · exact riemannZeta_ne_zero_of_one_le_re h hz
    have hv := root_re (ρ:=s) rh ⟨hz,by linarith,by linarith⟩
    linarith
  have h2 : ∀ s : ℂ, 0 < s.re → s.re < 1 → trivialChar.LFunction s = 0 → s.re = 1/2 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    exact fun s ha hb h => root_re rh ⟨h,ha,hb⟩
  obtain ⟨T0,hT0,hc⟩ := charge_upper trivialChar hd hp h1 h2
  obtain ⟨B,_,hb⟩ := one_sided_zero_count_lower hp
  filter_upwards [eventually_ge_atTop T0,
    mass_dominates B (by norm_num : (0:ℝ) < 1/100)] with T hT hB
  have ha := hb T (hT0.trans hT)
  rw [show T / (2 * π) * log T = mass T by rw [mass]; ring] at ha
  linarith [hc T hT,count_ineq trivialChar T d,mass_pos (by linarith : 1 < T)]

theorem embed_separated (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) {T d : ℝ}
    (hT : 0 < T) :
    ∃ S : Finset ℕ, S ⊆ wide Z T ∧ S.card = (isolated trivialChar T d).card ∧
      Spaced (height Z) S (d/log T) := by
  let U := isolated trivialChar T d
  have exists_index (z : ℂ) (hz : z ∈ U) : ∃ n : ℕ, Z.zero n = z := by
    obtain ⟨h1,h2,_⟩ := mem_filter.mp hz
    have he := (mem_ZFinset_iff _ _).mp h1
    have hs : z ∈ CriticalStripZeros := by
      have hf := he.1
      rw [DirichletCharacter.LFunction_modOne_eq] at hf
      exact ⟨hf,he.2.1,he.2.2.1⟩
    rw [DirichletCharacter.LFunction_modOne_eq,←Z.count_fiber z hs] at h2
    exact Set.nonempty_of_ncard_ne_zero h2.ne'
  choose! f hf using exists_index
  have hinj : Set.InjOn f U := by
    intro x hx y hy hxy
    exact (hf x hx).symm.trans (by rw [hxy,hf y hy])
  refine ⟨U.image f,?_,card_image_of_injOn hinj,?_⟩
  · intro n hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hn
    have ha := (mem_ZFinset_iff _ _).mp (mem_filter.mp hz).1
    rw [mem_wide hT,height,hf z hz]
    exact ⟨ha.2.2.2.1.le,ha.2.2.2.2⟩
  · intro i hi j hj hn
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    rw [height,height,hf z hz,hf v hv]
    exact isolated_pair hz hv (fun he => hn (congrArg _ he))

end Close
end MBR
end
