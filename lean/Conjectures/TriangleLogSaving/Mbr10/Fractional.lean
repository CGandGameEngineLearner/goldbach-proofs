import Conjectures.TriangleLogSaving.Mbr10.Movement

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical RealInnerProductSpace
noncomputable section
namespace MBR

variable {ι : Type}

def Law (p : Act → ℝ) := (∀ o, 0 ≤ p o) ∧ (∑ o, p o) = 1

def Valid (U : Finset ι) (p : ι → Act → ℝ) := ∀ i ∈ U, Law (p i)

theorem Law.cap {p : Act → ℝ} (hp : Law p) (o : Act) : p o ≤ 1 :=
  (single_le_sum (fun j _ => hp.1 j) (mem_univ o)).trans_eq hp.2

def total {d : Type} (U : Finset ι) (f : ι → Act → V d) (p : ι → Act → ℝ) :=
  ∑ i ∈ U, ∑ j, p i j • f i j

def pure (o : Act) (j : Act) : ℝ := if j = o then 1 else 0

theorem pure_law (o : Act) : Law (pure o) := by
  constructor
  · intro j; unfold pure; split <;> norm_num
  · simp [pure]

def mixed (u : Bool → ℝ) (o : Act) : ℝ := match o with
  | none => 1-u true/4-u false/4
  | some (b,_) => u b/8

theorem mixed_law {u : Bool → ℝ} (h : ∀ b, 0 ≤ u b ∧ u b ≤ 1) : Law (mixed u) := by
  constructor
  · rintro (_|⟨b,j⟩)
    · change 0 ≤ 1-u true/4-u false/4
      linarith [(h true).2,(h false).2]
    · exact div_nonneg (h b).1 (by norm_num)
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,mixed]
    ring

theorem mixed_total (K : ℕ) (a x : ℝ) (u : Bool → ℝ) :
    (∑ o, mixed u o • moment K (shift (ht K) a x o)) =
      moment K x + (1/8:ℝ) • ∑ b, u b • jump K a x b := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,mixed,shift_none,jump]
  module

def menu [DecidableEq ι] (T a : ℝ) (S : Finset ι) (z : ι → ℝ) (i : ι) (o : Act) :=
  if i ∈ S then shift T a (z i) o else z i

def costs (K : ℕ) (x : ι → Act → ℝ) (i : ι) (o : Act) := moment K (x i o)

def Feasible (K : ℕ) (U : Finset ι) (z : ι → ℝ) (x : ι → Act → ℝ) (p : ι → Act → ℝ) :=
  Valid U p ∧ total U (costs K x) p = ∑ i ∈ U, moment K (z i)

def Active (D : Finset ι) (b : Bool) (ρ : ℝ) (p : ι → Act → ℝ) :=
  ∀ i ∈ D, ρ ≤ p i none ∧ (∀ j, ρ ≤ p i (some (b,j)))

variable [DecidableEq ι] {K : ℕ} {d B c : ℝ}
  {z : ι → ℝ} {U S R : Finset ι}

theorem menu_bounds (h : Sites K d B c z U S R) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hK : 2 ≤ K) (hL : 1 ≤ log (ht K)) (i : ι) (hi : i ∈ U) (o : Act) :
    menu (ht K) (d/4) S z i o ∈ Set.Ico (ht K) (2*ht K) ∧
    |menu (ht K) (d/4) S z i o - z i| ≤ 1/log (ht K) := by
  have hl := log_pos (ht_gt hK)
  rw [menu]
  split
  next hs =>
    obtain ⟨hu,hv⟩ := h.buffer i (mem_union_left _ hs)
    have hh := shift_le (by positivity : 0 < d/4) (ht_gt hK) (z i) o
    have h₁ : 2*(d/4)/log (ht K) < 1 := (div_lt_iff₀ hl).mpr (by linarith)
    have h₂ := abs_lt.mp (hh.trans_lt h₁)
    exact ⟨⟨by linarith [h₂.1],by linarith [h₂.2]⟩,hh.trans
      (div_le_div_of_nonneg_right (by linarith) hl.le)⟩
  next => exact ⟨h.domain i hi,by rw [sub_self,abs_zero]; positivity⟩

theorem menu_fixed (h : Sites K d B c z U S R) (i : ι) (hi : i ∈ R) (o : Act) (a : ℝ) :
    menu (ht K) a S z i o = z i :=
  if_neg (fun hs => disjoint_left.mp h.disj hs hi)

theorem mixed_feasible {u : ι → Bool → ℝ} {a : ℝ} (hs : S ⊆ U)
    (hu : ∀ i b, 0 ≤ u i b ∧ u i b ≤ 1)
    (he : (∑ i ∈ S, ∑ b, u i b • jump K a (z i) b) = 0) :
    Feasible K U z (menu (ht K) a S z) (fun i => mixed (u i)) := by
  refine ⟨fun i _ => mixed_law (hu i),?_⟩
  have hh (i : ι) : (∑ o, mixed (u i) o • costs K (menu (ht K) a S z) i o) =
      moment K (z i) + (1/8:ℝ) •
      (if i ∈ S then ∑ b, u i b • jump K a (z i) b else 0) := by
    by_cases hi : i ∈ S
    · simpa only [costs,menu,ite_eq_left hi] using mixed_total K a (z i) (u i)
    · simp only [costs,menu,ite_eq_right hi,smul_zero,add_zero,←sum_smul,
        (mixed_law (hu i)).2,one_smul]
  unfold total
  simp only [hh,sum_add_distrib,←Finset.smul_sum,←sum_filter]
  rw [show (U.filter fun i => i ∈ S) = S by ext; simp; exact fun h => hs h,he,smul_zero,add_zero]

theorem fractional (h : Sites K d B c z U S R) (hd : 0 < d) (hd' : d ≤ 1/1000)
    (hB : 0 < B) (hK : 2 ≤ K) (hL : 1 ≤ log (ht K)) (hg : Band.GoodCount K) :
    ∃ p : ι → Act → ℝ, Feasible K U z (menu (ht K) (d/4) S z) p ∧
    ∃ (b : Bool) (D : Finset ι), D ⊆ S ∧ 3/100*mass (ht K) ≤ D.card ∧
      Active D b (allowance B/8) p := by
  obtain ⟨u,hu,h₁,h₂⟩ := mass_moves h hd hd' hK hL hg
  obtain ⟨b,hb⟩ := active_sign h hB hK hu h₁
  refine ⟨_,mixed_feasible h.moving hu h₂,b,_,filter_subset _ _,hb,?_⟩
  intro i hi
  have h₀ := (mem_filter.mp hi).2
  constructor
  · change allowance B/8 ≤ 1-u i true/4-u i false/4
    linarith [(hu i true).2,(hu i false).2,allowance_small hB]
  · intro j
    exact div_le_div_of_nonneg_right h₀ (by norm_num)

end MBR
end
