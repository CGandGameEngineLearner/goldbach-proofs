import Conjectures.TriangleLogSaving.Oh04.Base

namespace OI
open Finset OE
noncomputable section

def sign (A : Finset ℕ) (i : ℕ) : ℝ := if i ∈ A then -1 else 1

def functional (A : Finset ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun := lin A
  map_add' f g := by
    simp only [lin,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> ring
  map_smul' c f := by
    simp only [lin,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> ring

lemma functional_single (A : Finset ℕ) {i : ℕ} (h : i ∈ D) :
    functional A (Pi.single i 1) = sign A i := by
  change lin A _ = _
  unfold lin
  rw [sum_eq_single_of_mem _ h]
  · simp [sign]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]

abbrev Four := ℝ × ℝ × ℝ × ℝ

set_option maxHeartbeats 3000000 in
theorem linear_sep (L : (ℕ → ℝ) →ₗ[ℝ] Four)
    (hn : ¬ ∃ m : ℕ → ℝ, (∀ i ∈ D, 0 < m i) ∧ L m = 0) :
    ∃ g : Four →ₗ[ℝ] ℝ, 0 < g (L 1) ∧ ∀ i ∈ D, 0 ≤ g (L (Pi.single i 1)) := by
  let T : Set (ℕ → ℝ) := {w | ∀ i ∈ D, 0 < w i}
  have op : IsOpen T := by
    have : T = ⋂ i ∈ D, {w : ℕ → ℝ | 0 < w i} := by ext w; simp [T]
    rw [this]
    exact isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_apply i)
  have ct : Convex ℝ T := by
    intro u hu v hv a b ha hb hab i hi
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with e|e
    · rw [← e,zero_mul,zero_add]
      exact mul_pos (by linarith) (hv i hi)
    · exact add_pos_of_pos_of_nonneg (mul_pos e (hu i hi)) (mul_nonneg hb (hv i hi).le)
  let R := L.rangeRestrict
  have su : Function.Surjective R := by
    rintro ⟨x,y,rfl⟩
    exact ⟨y,rfl⟩
  have nop : (0 : LinearMap.range L) ∉ R '' T := by
    rintro ⟨w,hw,he⟩
    exact hn ⟨w,hw,congrArg Subtype.val he⟩
  obtain ⟨f,hf⟩ := geometric_hahn_banach_point_open (ct.linear_image R)
    (R.isOpenMap_of_finiteDimensional su _ op) nop
  obtain ⟨g,hg⟩ := f.toLinearMap.exists_extend
  have pos (w : ℕ → ℝ) (hw : w ∈ T) : 0 < g (L w) := by
    have h := hf (R w) ⟨w,hw,rfl⟩
    rw [map_zero] at h
    change 0 < g.comp (LinearMap.range L).subtype (R w)
    rw [hg]
    exact h
  refine ⟨g,pos 1 (fun _ _ => one_pos),fun i hi => ?_⟩
  by_contra! hn
  let t := g (L 1) / (-g (L (Pi.single i 1)))
  have ht : 0 < t := div_pos (pos 1 (fun _ _ => one_pos)) (neg_pos.mpr hn)
  have hw : (1 : ℕ → ℝ) + t • Pi.single i 1 ∈ T := by
    intro j _
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
    by_cases e : j = i
    · simp [e,ht,add_pos]
    · simp [Pi.single_eq_of_ne e]
  have h := pos _ hw
  rw [map_add, map_smul, map_add, map_smul, smul_eq_mul] at h
  have z : t * (-g (L (Pi.single i 1))) = g (L 1) :=
    div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hn))
  linarith

end
end OI
