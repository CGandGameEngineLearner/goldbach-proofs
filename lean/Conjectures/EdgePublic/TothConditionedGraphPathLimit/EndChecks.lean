import Conjectures.EdgePublic.TothConditionedGraphPathLimit.EndMax
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.TVRight
import Conjectures.EdgePublic.TothConditionedGraphPathLimit.Shared

open MeasureTheory Filter Topology TothPTL GPath GPathBridge GPathTV
open scoped Classical

noncomputable section

namespace GPathControl

variable {d r : ℕ} {β h : ℝ}

lemma hit_time (hβ : 0 < β) (I : InterchangeData d β) (hh : 0 < h)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ β) :
    ∀ᵐ ω ∂I.μ, ∀ x, ∃ q : ℚ, t ≤ stamp β q ∧ stamp β q ≤ t+h ∧
      stamp β q ≤ β ∧ line I x ω q = I.π t ω x := by
  rcases ht'.eq_or_lt with h'|h'
  · refine ae_of_all _ fun ω x => ⟨1,?_⟩
    simp [line,stamp_one,h',hh.le]
  let f := fun n => nextRat (t/β) n
  let g := fun n => (f n:ℝ)*β
  have h₁ : Tendsto g atTop (𝓝 t) := by
    have h₁ := (nextRat_lim (t/β)).mul_const β
    rw [div_mul_cancel₀ _ hβ.ne'] at h₁
    exact h₁
  have h₂ : ∀ᶠ n in atTop, t ≤ g n :=
    Eventually.of_forall fun n => ((div_lt_iff₀ hβ).mp (nextRat_bounds (t/β) n).1).le
  have h₃ : ∀ᶠ n in atTop, g n ≤ β :=
    (h₁.eventually (gt_mem_nhds h')).mono fun _ hn => hn.le
  filter_upwards [right_pi I ht ht' h₁ h₂ h₃] with ω hω
  intro x
  obtain ⟨n,hlo,hhi,he,hle⟩ := (h₂.and (h₃.and ((hω x).and
    (h₁.eventually (gt_mem_nhds (lt_add_of_pos_right t hh)))))).exists
  have hf₀ : 0 ≤ f n := by
    have h₀ : (0:ℝ) ≤ f n := (div_nonneg ht hβ.le).trans (nextRat_bounds (t/β) n).1.le
    exact_mod_cast h₀
  have hf₁ : f n ≤ 1 := by
    have hu : (f n : ℝ) ≤ 1 := by
      apply le_of_mul_le_mul_right _ hβ
      rwa [one_mul]
    exact_mod_cast hu
  have heq : stamp β (f n) = g n := by rw [stamp,clamp01_eq_self hf₀ hf₁]
  exact ⟨f n,by rwa [heq],by rw [heq]; exact hle.le,by rwa [heq],by rwa [line,heq]⟩

def avoid (s : Scene d r) (η : ℝ) (i : Fin r) :=
  (line s.I (s.a i) ⁻¹' off s.β 0 (2*s.h) (η*Real.sqrt s.β) 0) ∪
  (back s.I (s.b i) ⁻¹' off s.β (s.β-2*s.h) s.β (η*Real.sqrt s.β) 1)

lemma close_pair {s : Scene d r} (hv : s.Valid) (η : ℝ) (i : Fin r) (t : ℝ) :
    ∀ᵐ ω ∂s.I.μ, ω ∉ avoid s η i → 0 ≤ t → t ≤ s.h →
      s.closeTo (s.left i t ω) (s.a i) η ∧ s.closeTo (s.right i t ω) (s.b i) η := by
  by_cases ht : 0 ≤ t ∧ t ≤ s.h
  swap
  · exact ae_of_all _ fun _ _ h h' => (ht ⟨h,h'⟩).elim
  have hb : 0 < s.β := zero_lt_one.trans_le hv.1
  have hh : 0 < s.h := zero_lt_one.trans_le hv.2.1
  have ht' : t ≤ s.β := by linarith [ht.2,hv.2.2]
  have ho : ∀ᵐ ω ∂s.I.μ, ω ∈ PathOK s.I := ae_iff.mpr (PathOK_compl_null hb.le s.I)
  filter_upwards [ho, hit_time hb s.I hh ht.1 ht',
    hit_time hb s.I hh (sub_nonneg.mpr ht') (sub_le_self _ ht.1)] with ω ho' h₁ h₂
  intro hn _ _
  constructor
  · intro k
    obtain ⟨q,hq,hq',_,he⟩ := h₁ (s.a i)
    apply le_of_not_gt
    intro h
    apply hn
    left
    refine ⟨q,ht.1.trans hq,hq'.trans (by linarith [ht.2]),k,?_⟩
    rw [he,line,stamp_zero,π_zero_eq_self_of_PathOK s.I ho']
    exact h
  · intro k
    obtain ⟨q,hq,_,hq',he⟩ := h₂ ((s.I.π s.β ω).symm (s.b i))
    apply le_of_not_gt
    intro h
    apply hn
    right
    refine ⟨q,le_trans (by linarith [ht.2]) hq,hq',k,?_⟩
    unfold back
    rw [he,line,stamp_one,Equiv.apply_symm_apply]
    exact h

lemma good_ae {s : Scene d r} (hv : s.Valid) (j : J r) (η : ℝ) :
    ∀ᵐ ω ∂s.I.μ, ω ∉ ⋃ i, avoid s η i → s.Good j η ω := by
  let T (i : Fin r) (u : Q) := (u.val:ℝ) * s.tm j i
  have hin (i : Fin r) (u : Q) : 0 ≤ T i u ∧ T i u ≤ s.tm j i := by
    have ht : 0 ≤ s.tm j i := by
      have hb := hv.1
      unfold Scene.tm
      positivity
    have hz : (0:ℝ) ≤ u.val := by exact_mod_cast u.property.1
    have hu : (u.val:ℝ) ≤ 1 := by exact_mod_cast u.property.2
    exact ⟨mul_nonneg hz ht,mul_le_of_le_one_left ht hu⟩
  have h := ae_all_iff.mpr (fun i => close_pair hv η i s.h)
  have h₁ := ae_all_iff.mpr (fun i => ae_all_iff.mpr fun u => close_pair hv η i (T i u))
  have h₂ := ae_all_iff.mpr (fun i => ae_all_iff.mpr fun u => close_pair hv η i (s.tm j i-T i u))
  filter_upwards [h,h₁,h₂] with ω hh hl hr
  intro ho i
  have hi : ω ∉ avoid s η i := fun hw => ho (Set.mem_iUnion.mpr ⟨i,hw⟩)
  obtain ⟨ha,hb⟩ := hh i hi (zero_le_one.trans hv.2.1) le_rfl
  refine ⟨ha,hb,fun u hu => (hl i u hi (hin i u).1 hu).1,fun u hu => ?_⟩
  exact (hr i u hi (sub_nonneg.mpr (hin i u).2) (sub_le_comm.mp hu)).2

end GPathControl
end
