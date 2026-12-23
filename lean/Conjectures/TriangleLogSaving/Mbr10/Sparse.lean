import Conjectures.TriangleLogSaving.Mbr10.Optimize

/-
SPDX-License-Identifier: Apache-2.0
Proof development for Triangle Log Saving MBR10, December 2026.
Adaptations of Goldbach community proofs are identified at point of use.
Reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16,
Apache License version 2.0. Complete attribution and license in the entry file.
-/

open Real Finset Filter
open scoped Classical Topology
noncomputable section
namespace MBR.Rounding
variable {ι d : Type} {A : Form ι} {U : Finset ι} {p v : Plan ι}

theorem wt_pair (U : Finset ι) (p v : Plan ι) (t : ℝ) :
    wtSq U (p + t • v) + wtSq U (p + (-t) • v) = 2*wtSq U p + 2*t^2*wtSq U v := by
  simp only [wtSq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun o _ => by ring

theorem score_gain (hs : Symm A) (r : ℝ) {t : ℝ} (ht : 0 < t)
    (he : wtSq U v = 2) (hv : |value U A v| ≤ 20*√(U.card:ℝ)) :
    2*score U A r p < score U A r (p+t • v) + score U A r (p+(-t) • v) := by
  let X := value U A (p+t • v)-r
  let Y := value U A (p+(-t) • v)-r
  have hh : 2*(value U A p-r) = (X+Y)-2*t^2*value U A v := by
    unfold X Y
    rw [value_shift U hs,value_shift U hs]
    ring
  have h₁ := abs_sub (X+Y) (2*t^2*value U A v)
  rw [←hh,abs_mul,abs_mul (2*t^2),abs_of_pos (by positivity : 0 < 2*t^2),
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ t^2 by positivity)
  have h₃ := congrArg (fun a => penalty U * a) (wt_pair U p v t)
  rw [he] at h₃
  have h₄ : 20*√(U.card:ℝ) < 2*penalty U := by
    unfold penalty
    linarith [sqrt_nonneg (U.card:ℝ)]
  have h₅ := mul_lt_mul_of_pos_left h₄ (show 0 < t^2 by positivity)
  have h₆ := abs_add_le X Y
  unfold X Y at *
  unfold score
  linarith only [h₁,h₂,h₃,h₅,h₆]

theorem optimal_no_move (hs : Symm A) (r : ℝ) (f : ι → Act → V d)
    (hp : Valid U p) (ho : ∀ w, Valid U w → total U f w = total U f p →
      score U A r w ≤ score U A r p)
    (hz : ∀ i ∈ U, ∀ o, p i o = 0 → v i o = 0)
    (hc : ∀ i ∈ U, ∑ o, v i o = 0) (hm : total U f v = 0)
    (he : wtSq U v = 2) (hv : |value U A v| ≤ 20*√(U.card:ℝ)) : False := by
  have hvalid := valid_near hp hz hc
  have hm' : ∀ᶠ t : ℝ in 𝓝 0, Valid U (p + (-t) • v) := by
    have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x:=(0:ℝ))).tendsto
    exact ht.eventually hvalid
  obtain ⟨t,⟨h₁,h₂⟩,ht⟩ := (((hvalid.and hm').filter_mono
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))).and self_mem_nhdsWithin).exists
  have h (a : ℝ) : total U f (p+a • v) = total U f p := by
    rw [total_add,total_smul,hm,smul_zero,add_zero]
  have ha := ho _ h₁ (h t)
  have hb := ho _ h₂ (h (-t))
  have hh := score_gain (p:=p) hs r (show 0 < t from ht) he hv
  linarith

variable [DecidableEq ι]

theorem optimal_sparse [Fintype d] (hs : Symm A) (hA : Small U A) (r : ℝ) (f : ι → Act → V d)
    (hp : Valid U p) (ho : ∀ w, Valid U w → total U f w = total U f p →
      score U A r w ≤ score U A r p) : (mixedSet U p).card ≤ 2*Fintype.card d := by
  let F := mixedSet U p
  have hF : F ⊆ U := filter_subset _ _
  have ht (i : ↥F) : splitRow (p i.val) := (mem_filter.mp i.property).2
  unfold splitRow at ht
  choose a b hab using ht
  let W (i : ↥F) := total U f (switch F a b i)
  let G (i j : ↥F) := value2 U A (switch F a b i) (switch F a b j)
  by_contra! h
  have hh : 2 * Fintype.card d < Fintype.card (↥F) := by rw [Fintype.card_coe]; exact h
  obtain ⟨u,hu,hw,hg⟩ := low_dir W hh G (switch_bound hF hA)
  let v := path F a b u
  have hz (i : ι) (_ : i ∈ U) (o : Act) (h₀ : p i o = 0) : v i o = 0 := by
    by_cases hi : i ∈ F
    · let j : ↥F := ⟨i,hi⟩
      have ha : o ≠ a j := fun he => (hab j).2.1.ne' (by rw [←he];exact h₀)
      have hb : o ≠ b j := fun he => (hab j).2.2.ne' (by rw [←he];exact h₀)
      change path F a b u j.val o = 0
      rw [path_on]
      simp [pure,ha,hb]
    · exact path_out hi o
  have hv : |value U A v| ≤ 20*√(U.card:ℝ) := by
    unfold v
    rw [path_value]
    apply hg.trans
    rw [Fintype.card_coe]
    have := card_le_card hF
    gcongr
  exact optimal_no_move hs r f hp ho hz (fun i _ => path_sum i)
    ((path_total f).trans hw) (path_sq hF (fun j => (hab j).1) hu) hv

theorem sparse [Fintype d] (hs : Symm A) (hA : Small U A) (r : ℝ) (f : ι → Act → V d)
    {p q : Plan ι} {m : V d} (hp : Valid U p) (hq : Valid U q)
    (hp' : total U f p = m) (hq' : total U f q = m) :
    ∃ w, Valid U w ∧ total U f w = m ∧ (mixedSet U w).card ≤ 2*Fintype.card d ∧
      |value U A p - value U A q| ≤ 2*(|value U A w-r| + penalty U * U.card) := by
  obtain ⟨w,hw,he,hmax⟩ := optimizer A r hp hp'
  have hsw := optimal_sparse hs hA r f hw fun t ht ht' => hmax t ht (ht'.trans he)
  refine ⟨w,hw,he,hsw,?_⟩
  have ht := abs_sub_le (value U A p) r (value U A q)
  rw [abs_sub_comm r] at ht
  have hh := hmax p hp hp'
  have hh' := hmax q hq hq'
  unfold score at hh hh'
  linarith [mul_nonneg (penalty_pos U).le (wtSq_nn U p),mul_nonneg (penalty_pos U).le (wtSq_nn U q),
    mul_le_mul_of_nonneg_left (wtSq_le hw) (penalty_pos U).le]

end MBR.Rounding
end
