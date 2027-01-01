import Mathlib

-- Adapted from our GQ05 with original credits.
-- Adapted from our GL06 Profit with its original credits.
open Finset Filter Real
open scoped BigOperators Classical Topology
noncomputable section
namespace EngineD

private theorem continuousProfit (E B J : Finset ℕ) (M : ℕ → ℕ → ℝ) :
    let valid := fun w : ℕ → ℝ =>
      (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
    let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
    ∃ w, valid w ∧ ∀ v, valid v → val v ≤ val w := by
  intro valid val
  let S := Set.Icc (0 : ℕ → ℝ) 1 ∩
    {w : ℕ → ℝ | ∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0}
  have hS : IsCompact S := by
    apply isCompact_Icc.inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun d => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  have hz : (0 : ℕ → ℝ) ∈ S := by
    refine ⟨⟨le_rfl,fun _ => zero_le_one⟩,?_⟩
    simp
  have hc : Continuous val := by unfold val; fun_prop
  obtain ⟨w,hw,hm⟩ := hS.exists_isMaxOn ⟨_,hz⟩ hc.continuousOn
  refine ⟨w, ⟨fun x _ => ⟨hw.1.1 x,hw.1.2 x⟩,hw.2⟩,?_⟩
  intro v hv
  let u := fun x => if x ∈ E then v x else 0
  have he (x : ℕ) (hx : x ∈ E) : u x = v x := ite_eq_left hx
  have hu : u ∈ S := by
    refine ⟨⟨fun x => ?_,fun x => ?_⟩,?_⟩
    · by_cases h : x ∈ E
      · exact (he x h).symm ▸ (hv.1 x h).1
      simp [u,h]
    · by_cases h : x ∈ E
      · exact (he x h).symm ▸ (hv.1 x h).2
      simp [u,h]
    intro d hd
    exact (sum_congr rfl fun x hx => congrArg (M d x * ·) (he x hx)).trans (hv.2 d hd)
  exact (show val v = val u from sum_congr rfl fun x hx =>
    (he x (mem_inter.mp hx).1).symm).trans_le (hm hu)

private lemma triangleBound (r a b c x y z : ℝ)
    (ha : 49*r/200 ≤ a ∧ a ≤ 51*r/200) (hb : 49*r/200 ≤ b ∧ b ≤ 51*r/200)
    (hc : 49*r/200 ≤ c ∧ c ≤ 51*r/200)
    (hxy : x+y ≤ 1) (hxz : x+z ≤ 1) (hyz : y+z ≤ 1) :
    x*a+(y*b+(z*c+0)) ≤ 1/2*a+(1/2*b+(1/2*c+0)) := by
  have ab := mul_le_mul_of_nonneg_right hxy (by linarith : 0 ≤ a+b-c)
  have ac := mul_le_mul_of_nonneg_right hxz (by linarith : 0 ≤ a+c-b)
  have bc := mul_le_mul_of_nonneg_right hyz (by linarith : 0 ≤ b+c-a)
  linarith only [ab,ac,bc]

theorem profit (E B J : Finset ℕ) (M : ℕ → ℕ → ℝ) (r : ℝ) (hr : 0 < r)
    (W : Fin 3 → Finset ℕ) (hW : Function.Injective W)
    (hfam : ∀ X : Finset ℕ, (X.Nonempty ∧ X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0) ↔ ∃ i, X = W i)
    (hpair : ∀ i j, i ≠ j → ¬Disjoint (W i) (W j))
    (ht : ∀ x, ¬ (x ∈ W 0 ∧ x ∈ W 1 ∧ x ∈ W 2))
    (hs : ∀ i, 49*r/200 ≤ ((W i ∩ B).card:ℝ) ∧ ((W i ∩ B).card:ℝ) ≤ 51*r/200)
    (hv : ∃ w : ℕ → ℝ, ((∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)) ∧
       49*r/100 ≤ ∑ x ∈ E ∩ B, w x) :
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
∃ f t i : ℝ, opt E f t i ∧ r/10 ≤ f-t ∧ r/10 ≤ t-i := by
  intro opt
  let legal := fun X : Finset ℕ => X ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ X, M d x = 0
  let family := E.powerset.filter fun X => X.Nonempty ∧ legal X
  let a := fun i => ((W i ∩ B).card : ℝ)
  have hw (i) := (hfam (W i)).mpr ⟨i,rfl⟩
  have he : family = univ.image W := by
    ext X
    simp only [family,mem_filter,mem_powerset,legal,mem_image,mem_univ,true_and]
    specialize hfam X
    grind
  have hsum (g : Finset ℕ → ℝ) :
      (∑ X ∈ family, g X) = g (W 0)+(g (W 1)+(g (W 2)+0)) := by
    rw [he,sum_image hW.injOn]
    simp [Fin.sum_univ_succ]
  obtain ⟨w,hv1,hv2⟩ := continuousProfit E B J M
  obtain ⟨v,hv3,hv4⟩ := hv
  have hf : 49*r/100 ≤ ∑ x ∈ E ∩ B, w x := hv4.trans (hv2 v hv3)
  obtain ⟨i,_,hi⟩ := exists_max_image univ a univ_nonempty
  let t := 1/2*a 0+(1/2*a 1+(1/2*a 2+0))
  have ht1 : 147*r/400 ≤ t := by
    unfold t a
    linarith only [hs 0,hs 1,hs 2]
  have ht2 : t ≤ 153*r/400 := by
    unfold t a
    linarith only [hs 0,hs 1,hs 2]
  have hai : a i ≤ 51*r/200 := (hs i).2
  refine ⟨_,t,a i, ⟨⟨w,hv1,rfl⟩,hv2,⟨fun _ => 1/2,⟨fun _ _ => by norm_num,?_⟩,?_⟩,
    ?_,⟨W i,(hw i).2,rfl⟩,?_⟩,by linarith only [hf,ht2,hr],by linarith only [ht1,hai,hr]⟩
  · intro x _
    rw [hsum]
    specialize ht x
    split_ifs <;> norm_num
    grind
  · exact hsum (fun X => 1/2*((X ∩ B).card:ℝ))
  · intro z hz
    have hp (i j) (hij : i ≠ j) : z (W i) + z (W j) ≤ 1 := by
      obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp (hpair i j hij)
      have e : {W i,W j} ⊆ family := by
        rw [he]
        exact insert_subset (mem_image_of_mem W (mem_univ _))
          (singleton_subset_iff.mpr (mem_image_of_mem W (mem_univ _)))
      have h := (sum_le_sum_of_subset_of_nonneg (f := fun X => if x ∈ X then z X else 0)
        e (by intro X hX _; split; exact hz.1 X hX; exact le_rfl)).trans (hz.2 x ((hw i).2.1 hx))
      simpa [hW.ne hij,hx,hy] using h
    change (∑ X ∈ family, z X * ((X ∩ B).card:ℝ)) ≤ t
    rw [hsum]
    exact triangleBound r _ _ _ _ _ _ (hs 0) (hs 1) (hs 2) (hp 0 1 (by decide))
      (hp 0 2 (by decide)) (hp 1 2 (by decide))
  · intro X hX
    rcases eq_empty_or_nonempty X with h|h
    · simp only [h,empty_inter,card_empty,Nat.cast_zero]
      exact Nat.cast_nonneg _
    obtain ⟨j,rfl⟩ := (hfam X).mp ⟨h,hX⟩
    exact hi j (mem_univ _)

end EngineD
