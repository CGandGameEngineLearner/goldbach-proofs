import Conjectures.TriangleLogSaving.Mbr10.Signed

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
namespace MBR.Band

variable {ι : Type}

def Peak (f : ℝ → ℝ) (r z : ℝ) :=
  (∃ x ∈ Set.Ico (z-r) z, f x < f z) ∧ (∃ y ∈ Set.Ioc z (z+r), f y < f z)

theorem peak_slopes {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x)
    {r z : ℝ} (hz : Peak f r z) :
    ∃ p q : ℝ, z-r < p ∧ p < z ∧ z < q ∧ q < z+r ∧ 0 < g p ∧ g q < 0 := by
  obtain ⟨⟨x,⟨hx,hx'⟩,hfx⟩,y,⟨hy,hy'⟩,hfy⟩ := hz
  have hc := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  obtain ⟨p,⟨hp,hp'⟩,hep⟩ := exists_hasDerivAt_eq_slope f g hx' hc.continuousOn (fun t _ => hf t)
  obtain ⟨q,⟨hq,hq'⟩,heq⟩ := exists_hasDerivAt_eq_slope f g hy hc.continuousOn (fun t _ => hf t)
  refine ⟨p,q,hx.trans_lt hp,hp',hq,hq'.trans_le hy',?_,?_⟩
  · rw [hep]
    exact div_pos (sub_pos.mpr hfx) (sub_pos.mpr hx')
  · rw [heq]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hfy) (sub_pos.mpr hy)

theorem alternations {g : ℝ → ℝ} (hg : Continuous g)
    (s : Finset ι) (p q : ι → ℝ) {l r : ℝ}
    (h : ∀ i ∈ s, l ≤ p i ∧ p i < q i ∧ q i ≤ r ∧ 0 < g (p i) ∧ g (q i) < 0)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → q i < p j ∨ q j < p i) :
    ∃ t : Finset ℝ, 2*s.card ≤ t.card+1 ∧ ∀ x ∈ t, x ∈ Set.Icc l r ∧ g x = 0 := by
  have hex (i : ι) (hi : i ∈ s) : ∃ x ∈ Set.Icc (p i) (q i), g x = 0 := by
    obtain ⟨_,hp,_,h1,h2⟩ := h i hi
    exact intermediate_value_Icc' hp.le hg.continuousOn ⟨h2.le,h1.le⟩
  choose! m hm using hex
  have inj : Set.InjOn m s := by
    intro i hi j hj he
    by_contra hn
    obtain ⟨⟨hai,hbi⟩,_⟩ := hm i hi
    obtain ⟨⟨haj,hbj⟩,_⟩ := hm j hj
    rcases hd i hi j hj hn with h'|h' <;> linarith
  let U := s.image m
  have hU (x : ℝ) (hx : x ∈ U) : x ∈ Set.Icc l r ∧ g x = 0 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨ha,hb⟩,he⟩ := hm i hi
    exact ⟨⟨(h i hi).1.trans ha,hb.trans (h i hi).2.2.1⟩,he⟩
  have hgap (x : ℝ) (hx : x ∈ U) (y : ℝ) (hy : y ∈ U) (hxy : x < y)
      (hc : ∀ z ∈ U, z ∉ Set.Ioo x y) :
      ∃ z, (z ∉ U ∧ z ∈ Set.Icc l r ∧ g z = 0) ∧ z ∈ Set.Ioo x y := by
    obtain ⟨⟨hx₀,_⟩,hxg⟩ := hU x hx
    obtain ⟨⟨_,hy₁⟩,hyg⟩ := hU y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hne : i ≠ j := fun e => hxy.ne (congrArg m e)
    have h1 := (h i hi).2.2.2.2
    have h2 := (h j hj).2.2.2.1
    have ha : m i < q i := lt_of_le_of_ne (hm i hi).1.2 fun he => by rw [he] at hxg; linarith
    have hb : p j < m j := lt_of_le_of_ne (hm j hj).1.1 fun he => by rw [←he] at hyg; linarith
    have hc' : q i < p j := (hd i hi j hj hne).resolve_right
      (fun he => by linarith [(hm i hi).1.1,(hm j hj).1.2])
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := intermediate_value_Icc hc'.le hg.continuousOn ⟨h1.le,h2.le⟩
    have hv : z ∈ Set.Ioo (m i) (m j) := ⟨ha.trans_le hz,hz'.trans_lt hb⟩
    exact ⟨z,⟨fun hn => hc z hn hv,⟨by linarith,by linarith⟩,he⟩,hv⟩
  obtain ⟨W,hw,hW⟩ := gap_selection U (fun z => z ∉ U ∧ z ∈ Set.Icc l r ∧ g z = 0) hgap
  have hdis : Disjoint U W := disjoint_left.mpr fun _ hu hv => (hW _ hv).1 hu
  refine ⟨U ∪ W,?_,?_⟩
  · rw [card_union_of_disjoint hdis]
    have hu : U.card = s.card := card_image_of_injOn inj
    omega
  · intro x hx
    exact (mem_union.mp hx).elim (hU x) (fun h' => (hW x h').2)

theorem many_roots {f g : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (s : Finset ι) (z : ι → ℝ) {r T : ℝ} (hs : s.Nonempty)
    (hsp : Spaced z s (2*r)) (hb : ∀ i ∈ s, z i ∈ Set.Icc (T+r) (2*T-r))
    (hp : ∀ i ∈ s, Peak f r (z i)) :
    g ≠ 0 ∧ ∃ t : Finset ℝ, 2*s.card ≤ t.card+1 ∧ ∀ x ∈ t, x ∈ Set.Icc T (2*T) ∧ g x = 0 := by
  choose! p q h using fun i hi => peak_slopes hf (hp i hi)
  obtain ⟨i,hi⟩ := hs
  refine ⟨fun h0 => (h i hi).2.2.2.2.1.ne' (by rw [h0];rfl),?_⟩
  apply alternations hg s p q
  · intro j hj
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h j hj
    exact ⟨by linarith [(hb j hj).1],h2.trans h3,by linarith [(hb j hj).2],h5,h6⟩
  · intro j hj k hk hn
    rcases lt_abs.mp (hsp j hj k hk hn) with h'|h'
    · exact Or.inr (by linarith [(h j hj).1,(h k hk).2.2.2.1])
    · exact Or.inl (by linarith [(h k hk).1,(h j hj).2.2.2.1])

end MBR.Band
end
