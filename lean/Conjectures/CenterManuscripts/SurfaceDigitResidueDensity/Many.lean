import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Tags

/-!
Pair words of equal length with the same two actions. A fixed nonempty kernel element between
the two halves prevents cancellation and keeps both halves recoverable.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}

lemma paths (n : ℕ) (i : I) : ∃ S : Finset Word, S.card = 2^n ∧
    ∀ w ∈ S, w.length = n+2 ∧ ∃ j, j ≠ 1 ∧ Ends i j w := by
  induction n generalizing i with
  | zero =>
    obtain ⟨j,h1,h2⟩ := third 1 i
    exact ⟨{[i,j]},by simp,by simp only [mem_singleton,forall_eq]; exact ⟨rfl,j,h1,by simp [Ends,h2]⟩⟩
  | succ n ih =>
    obtain ⟨k,l,hk,hl,hkl⟩ : ∃ k l : I, i ≠ k ∧ i ≠ l ∧ k ≠ l := by revert i;decide
    obtain ⟨S,hS,hs⟩ := ih k
    obtain ⟨T,hT,ht⟩ := ih l
    have hst : Disjoint S T := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨_,_,_,h⟩ := hs w hw
      obtain ⟨_,_,_,h'⟩ := ht w hw'
      exact hkl (Option.some.inj (h.2.1.symm.trans h'.2.1))
    refine ⟨(S ∪ T).image (List.cons i), ?_,?_⟩
    · rw [card_image_of_injective _ (by intro u v he;simpa using he),
        card_union_of_disjoint hst,hS,hT,pow_succ,mul_two]
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    rcases mem_union.mp hv with h|h
    · obtain ⟨hv',j,hj,hj'⟩ := hs v h
      exact ⟨by simp [hv'],j,hj,(show Ends i i [i] by simp [Ends]).app hj' hk⟩
    obtain ⟨hv',j,hj,hj'⟩ := ht v h
    exact ⟨by simp [hv'],j,hj,(show Ends i i [i] by simp [Ends]).app hj' hl⟩

lemma expwin (A r : ℕ) : ∀ᶠ n : ℕ in atTop, (A*n^r)^2 * 245^n < (2^(4*n))^2 := by
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one (r*2) (by norm_num : (0:ℝ) ≤ 245/256)
    (by norm_num)).const_mul ((A:ℝ)^2)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n hn
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_lt_one (by positivity)] at hn
  rw [mul_pow,← pow_mul, mul_assoc, ← pow_mul 2 (4*n),show 4*n*2 = 8*n by ring,pow_mul 2 8]
  norm_num only [show (2:ℕ)^8=256 by decide]
  exact_mod_cast hn

lemma bigclass (L : LiftHyp D) (F : E) (M : ℕ) [NeZero M] :
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset Word, 245^n < S.card^2 ∧
      (∀ w ∈ S, w.length = 4*n+2 ∧ ∃ j, j ≠ 1 ∧ Ends 1 j w) ∧
      ∀ u ∈ S, ∀ v ∈ S, Same L F M u v := by
  classical
  obtain ⟨A,r,ht⟩ := tags M L F
  filter_upwards [expwin A r,eventually_gt_atTop 0] with n hn hn0
  obtain ⟨α,hα,f,hf,hf'⟩ := ht n hn0
  obtain ⟨T,hT,hT'⟩ := paths (4*n) 1
  let g := fun a => T.filter fun w => f w = a
  obtain ⟨a,_,ha⟩ := univ.exists_max_image (fun a => (g a).card) ⟨f [],mem_univ _⟩
  have hg : 2^(4*n) ≤ A*n^r*(g a).card := by
    have h1 := sum_card_fiberwise_eq_card_filter T univ f
    rw [filter_true_of_mem (by simp),hT] at h1
    rw [← h1]
    apply (sum_le_sum ha).trans
    simpa using Nat.mul_le_mul_right (g a).card hf
  have h1 (w : Word) (hw : w ∈ g a) := hT' w (mem_filter.mp hw).1
  refine ⟨g a,?_,h1,fun u hu v hv => hf' u v (h1 u hu).1 (h1 v hv).1
    ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)⟩
  by_contra! h
  apply hn.not_ge
  apply (Nat.pow_le_pow_left hg 2).trans
  rw [mul_pow];gcongr

lemma many (L : LiftHyp D) (hF : F.Good) (M : ℕ) [NeZero M] :
    ∃ k, ∀ᶠ n : ℕ in atTop, ∃ T : Finset Word, 245^n < T.card ∧
      ∀ w ∈ T, w.length = 8*n+k ∧ Ends 1 1 w ∧ Ker L F M w := by
  have hb := bigclass L F M
  obtain ⟨n,S,hS,hs,he⟩ := hb.exists
  have hS' : 1 < S.card := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    have := Nat.one_le_pow n 245 (by decide)
    omega
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hS'
  obtain ⟨_,_,_,h1⟩ := hs u hu
  obtain ⟨_,_,_,h2⟩ := hs v hv
  obtain ⟨w,hw,hw',hw''⟩ := nonempty_ker hF ((reduced_iff_chain _).mpr h1.1)
    ((reduced_iff_chain _).mpr h2.1) hne (he u hu v hv)
  obtain ⟨z,hz,hz'⟩ := hw.ends hw' hw'' 1
  refine ⟨z.length + 4,?_⟩
  filter_upwards [hb] with n hn
  obtain ⟨T,hT,ht,he'⟩ := hn
  let f (p : Word × Word) := p.1 ++ z ++ p.2.reverse
  have hi : Set.InjOn f (↑(T ×ˢ T)) := by
    rintro ⟨p,q⟩ hp ⟨p',q'⟩ hp' hh
    obtain ⟨h,_⟩ := mem_product.mp hp
    obtain ⟨h',_⟩ := mem_product.mp hp'
    change p ++ z ++ q.reverse = p' ++ z ++ q'.reverse at hh
    have hl : (p++z).length = (p'++z).length := by simp [(ht p h).1,(ht p' h').1]
    exact Prod.ext (List.append_cancel_right (List.append_inj_left hh hl))
      (List.reverse_injective (List.append_inj_right hh hl))
  refine ⟨(T ×ˢ T).image f, by rw [card_image_of_injOn hi,card_product,← pow_two];exact hT,?_⟩
  intro w hw
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  obtain ⟨hlx,i,hi,hx'⟩ := ht x hx
  obtain ⟨hly,j,hj,hy'⟩ := ht y hy
  exact ⟨by simp [f,hlx,hly];omega,(hx'.app hz' hi).app hy'.rev hj.symm,hz.pair (he' x hx y hy)⟩

end
end SDR
