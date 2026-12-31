import Conjectures.Erdos.P89.Support

/- SPDX-License-Identifier: Apache-2.0
Adapted from Liam Price, Erdős problem 89, and the Goldbach port for 4.36.0.
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Restrict the matching lines used to estimate the strip to any prescribed relation.
-/

noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Erdos89.Spin
open Wall Motion

variable {i : Bool} {P T : Finset ℂ} {g h : Motion} {x y u s : ℂ}
  {A E : Finset Comparison} {r z : Comparison} {d b B n k' U : ℕ} {R : ℂ → ℂ → Prop}

def Fits (R : ℂ → ℂ → Prop) (z : Comparison) : Prop :=
  R z.1.1 z.2.1 ∧ R z.1.2 z.2.2

def kept (R : ℂ → ℂ → Prop) (i : Bool) (P : Finset ℂ) (g : Motion) :=
  (dom i P g).filter fun x => R x (send i g x)

def restricted (R : ℂ → ℂ → Prop) (i : Bool) (P : Finset ℂ) (r : Comparison) (d : ℕ) :=
  (strip i P r d).filter fun x => R x (send (!i) (move (!i) r) x)

theorem fits_mem (hz : z ∈ All P) (hc : Fits R z) (i : Bool) :
    z.1 ∈ (kept R i P (move i z)).offDiag := by
  refine mem_offDiag.mpr ⟨mem_filter.mpr ⟨fst_mem i hz,?_⟩,
    mem_filter.mpr ⟨snd_mem i hz,?_⟩,(mem_offDiag.mp (mem_comparisons.mp hz).1).2.2⟩
  · rw [send_fst]
    exact hc.1
  · rw [send_snd i hz]
    exact hc.2

set_option maxHeartbeats 2000000 in
theorem restricted_rays (ha : A ⊆ All P) (hc : ∀ z ∈ A, Fits R z) {t : ℂ} {l : Ray}
    (hf : l ∈ (flags (!i) t).lines A) :
    ∃ z ∈ A, ∃ y ∈ P, send i (move i z) y ∈ P ∧ R y (send i (move i z) y) ∧
      l = ray (!i) t (y,send i (move i z) y) := by
  rcases mem_union.mp hf with h|h
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (fst_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_fst]; exact (hc z hz).1,by rw [send_fst]; rfl⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hy'⟩ := mem_filter.mp (snd_mem i (ha hz))
    exact ⟨z,hz,_,hy,hy',by rw [send_snd i (ha hz)]; exact (hc z hz).2,by rw [send_snd i (ha hz)]; rfl⟩

set_option maxHeartbeats 2000000 in
theorem restrict_bound (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    (ha : A ⊆ All P) (hc : ∀ z ∈ A, Fits R z) (hs : ‖s‖ = 1) (hu : HereSet i s A)
    (hw : Within i s A d) {t : ℂ} (hv : HereSet (!i) t A) (hr : r ∈ A) :
    (Flags.family ((flags (!i) t).lines A) ((flags (!i) t).x r)).card ≤
      (restricted R i P r d).card := by
  let h := move (!i) r
  let f (x : ℂ) := ray (!i) t (x,send (!i) h x)
  apply le_trans _ (card_image_le (s := restricted R i P r d) (f := f))
  apply card_le_card
  intro l hl
  obtain ⟨hl,ho⟩ := mem_filter.mp hl
  obtain ⟨z,hz,y,hy,he,hc',rfl⟩ := restricted_rays ha hc hl
  have hit : send (!i) h y = send i (move i z) y := (ray_on (hv _ hr)).mp ho
  apply mem_image.mpr
  refine ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hy,hit.symm ▸ he⟩,?_⟩,hit.symm ▸ hc'⟩,by dsimp [f]; rw [hit]⟩
  change ‖send i (move i r) y - send (!i) h y‖ ≤ _
  rw [hit]
  apply (near (hu _ hr) (hu _ hz) hs (unit_move _ (ha hz)) (shift_le _ (ha hz) hp)
    (hw _ hr _ hz) (show ‖twist i y‖ ≤ 1 by rw [twist_norm]; exact hp y hy)).trans
  exact le_of_eq (by ring)





structure MatchCut (R : ℂ → ℂ → Prop) (A : Finset Comparison) (P : Finset ℂ) (i : Bool) (d k' B U : ℕ) :
    Prop where
  sub : A ⊆ All P
  fit : ∀ z ∈ A, Fits R z
  cap : ∀ r ∈ A, LineCap P B r.1
  low : ∀ r ∈ A, freq i P (move i r) ≤ k'
  nearby : ∀ r ∈ A, (restricted R i P r d).card ≤ U

set_option maxHeartbeats 2000000 in
theorem MatchCut.mono (h : MatchCut R A P i d k' B U) (he : E ⊆ A) :
    MatchCut R E P i d k' B U := ⟨he.trans h.sub,fun z hz => h.fit z (he hz),fun r hr => h.cap r (he hr),
    fun r hr => h.low r (he hr),fun r hr => h.nearby r (he hr)⟩

set_option maxHeartbeats 2000000 in
theorem MatchCut.patches (H : MatchCut R A P i d k' B U)
    (hp : ∀ y ∈ P, ‖y‖ ≤ 1)
    {t : ℂ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hu : HereSet i s A) (hv : HereSet (!i) t A) :
    (flags i s).Opposed (flags (!i) t) A (rays i s P) B d k' U where
  front := flags_valid H.sub hs hu H.cap
  back := (flags_valid H.sub ht hv H.cap).restrict Subset.rfl
    (fun _ hr => mem_union_left _ (mem_image_of_mem _ hr))
    (fun _ hr => mem_union_right _ (mem_image_of_mem _ hr))
  turn := by
    let f := ray i s
    refine ⟨fun l => ray (!i) t (Function.invFun f l),?_⟩
    intro r _
    have he : Function.LeftInverse (Function.invFun f) f := Function.leftInverse_invFun (ray_inj i hs)
    exact ⟨congrArg (ray (!i) t) (he (src r)),congrArg (ray (!i) t) (he (dst r))⟩
  key := by
    intro r _ z _ e
    have e : move i r = move i z := by simpa only [flags,Bool.not_not] using e
    exact congrArg (loc s) e
  bounded := fun r hr => loc_le (hu r hr) (shift_le i (H.sub hr) hp)
  size := (tag_cost i false H.sub H.low).refine (tag_first hs hu) Subset.rfl
  size' := (tag_cost i true H.sub H.low).refine (tag_second hs hu) Subset.rfl
  size'' := (tag_cost i false H.sub H.low).refine
    (fun r _ z _ => tag_rent i ht r z) Subset.rfl
  strip := fun _ he hw _ hr =>
    (restrict_bound hp (he.trans H.sub) (fun z hz => H.fit z (he hz)) hs (fun r h => hu r (he h)) hw
      (fun r h => hv r (he h)) hr).trans (H.nearby _ (he hr))


set_option maxHeartbeats 2000000 in
theorem match_cut : ∃ C : ℕ, ∀ {R : ℂ → ℂ → Prop} {P : Finset ℂ} {A : Finset Comparison}
    {i : Bool} {d k' B U n : ℕ}, P.card ≤ n → (∀ y ∈ P, ‖y‖ ≤ 1) →
    0 < d → k'*d ≤ n → U ≤ k' → MatchCut R A P i d k' B U →
    A.card ≤ C*(B+1)*(Nat.log 2 U+1)*n^3 := by
  obtain ⟨C,hC,st⟩ := Flags.projected
  obtain ⟨D,hD⟩ := first_budget
  let K := 6000 + (50000000*C+400)*3000000 + 6*D
  refine ⟨4*K,?_⟩
  intro R P A i d k' B U n hn hp hd hk hu H
  rw [show 4*K*(B+1)*(Nat.log 2 U+1)*n^3 =
    2*(2*(K*(B+1)*(Nat.log 2 U+1)*n^3)) by ring]
  apply by_charts i H.sub
  intro E hE s hs he
  apply by_charts (!i) (hE.trans H.sub)
  intro T hT t ht hv
  have hj := hT.trans hE
  have hf := (H.mono hj).patches hp hs ht (fun r hr => he r (hT hr)) hv
  have ha := (hD P T i (hj.trans H.sub)).trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left hn 3))
  have hb := both_cost i s t T
  refine hf.count st hd hk hu ((rays_le ..).trans (Nat.pow_le_pow_left hn 2))
    (hb.1.trans ha) ?_
  convert hb.2.trans ha using 1 <;> try rfl
  apply congrArg Finset.card
  ext z
  simp only [mem_image]

end Erdos89.Spin
end
