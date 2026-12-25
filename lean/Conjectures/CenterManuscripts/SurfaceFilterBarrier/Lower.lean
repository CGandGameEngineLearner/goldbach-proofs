import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Height

namespace SFB
noncomputable section

open SurfaceCore SurfaceDigitLength SurfaceGrowthGap Filter Topology
abbrev Slice (P : Pt → Prop) (H : ℕ) := {p : Pt // P p ∧ ∀ i, (p i).natAbs ≤ H}
def sparse (P : Pt → Prop) := Tendsto (fun H : ℕ => (Nat.card (Slice P H):ℝ)/(Real.log H)^2) atTop (𝓝 0)

instance slice_fin (P : Pt → Prop) (H : ℕ) : Finite (Slice P H) := by
  let f : Slice P H → I → Finset.Icc (-(H:ℤ)) (H:ℤ) :=
    fun p i => ⟨p.1 i,Finset.mem_Icc.mpr (by have := p.2.2 i; omega)⟩
  exact Finite.of_injective f (fun a b h => Subtype.ext (funext fun i => congrArg (fun g => (g i).1) h))

lemma too_many {P : Pt → Prop} (k C : ℕ) (hC : 2 ≤ C)
    (h : ∀ n : ℕ, 2 ≤ n → (pairs n).card ≤ k * Nat.card (Slice P (C^n))) :
    ¬ sparse P := by
  intro ht
  have hh := ((tendsto_const_nhds (x:=(k:ℝ)*(Real.log C)^2)).mul
    (ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < C))))
  rw [mul_zero] at hh
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 2).and (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)))).exists
  simp only [Function.comp_apply,Nat.cast_pow,Real.log_pow] at hn'
  have h1 := (many n hn).trans (Nat.cast_le (α:=ℝ) |>.mpr (h n hn))
  rw [Nat.cast_mul] at h1
  have hl : 0 < Real.log C := Real.log_pos (by exact_mod_cast (show 1 < C by omega))
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at hn'
  nlinarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log C)),hn']

lemma pair_word {n : ℕ} (j : ↥(pairs n)) :
    ∃ w : Word, Reduced w ∧ expVec w 1+1 = j.val.1 ∧ expVec w 2+1 = j.val.2 ∧
      ∀ i, expVec w i + 1 ≤ 2*n := by
  obtain ⟨⟨ha,hb⟩,hc⟩ := show (1 ≤ j.val.1 ∧ j.val.1 ≤ n) ∧ (1 ≤ j.val.2 ∧ j.val.2 ≤ n) ∧
    Nat.Coprime j.val.1 j.val.2 by simpa [pairs,box,and_assoc] using j.property
  obtain ⟨w,hw,h1,h2⟩ := word_of_pair (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide)
    _ _ ha hc.1.1 hc.2
  refine ⟨0::w,hw,by rw [expVec_cons_ne _ _ (by decide : (1:I) ≠ 0)];exact h1,
    by rw [expVec_cons_ne _ _ (by decide : (2:I) ≠ 0)];exact h2,?_⟩
  have h0 := exp_pair (i:=0) (j:=1) (k:=2) (by decide) (by decide) (by decide) w
  intro i
  by_cases h : i=0
  · subst i; omega
  have := expVec_head_gt 0 w i h;omega

variable {D : Data} {X : Aux D} {T : ℤ} {e : ℕ}
lemma lower (hB : Big D X T) (hF : (env D T).Good)
    (P : Pt → Prop) (k : ℕ) (h : ∀ w : Word, Reduced w →
      ∃ c : Cuts k, ∃ q : Pt, P q ∧ link X T e (c.val++w) q) : ¬ sparse P := by
  let F := env D T
  obtain ⟨b,hb,he⟩ := exp_big F hF
  obtain ⟨C,hC,hread⟩ := read_bound (b^2) X T e k
  apply too_many (Nat.card (Cuts k)) C hC
  intro n hn
  choose w hw h1 h2 hl using fun j : ↥(pairs n) => pair_word j
  choose c q hq hlink using fun j => h (w j) (hw j)
  have hu (j : ↥(pairs n)) (i : I) : (q j i).natAbs ≤ C^n := by
    have hev (l : I) : (F.v (w j) l).natAbs ≤ (b^2)^n := by
      rw [← pow_mul]; exact (he _ (hw j) _).trans (Nat.pow_le_pow_right hb (hl j l))
    have hm := hread n (by omega) _ hev (c j) i
    rw [← (hlink j).eq hB]
    change (fromOrbit X T e (F.v ((c j).val++w j)) i).natAbs ≤ _
    rw [E.app]; exact hm
  let f : ↥(pairs n) → Cuts k × Slice P (C^n) := fun j => (c j,⟨q j,hq j,hu j⟩)
  have hi : Function.Injective f := by
    intro i j heq
    have hc : c i = c j := congrArg Prod.fst heq
    have hp : q i = q j := congrArg (fun x => x.2.val) heq
    have hli := hlink i
    rw [hc,hp] at hli
    have hs : F.v ((c j).val++w i) = F.v ((c j).val++w j) := hli.det (hlink j)
    rw [E.app,E.app] at hs
    have hw' := hF.inj (hw i) (hw j) (F.inj _ hs)
    exact Subtype.ext (Prod.ext (by rw [← h1,← h1,hw']) (by rw [← h2,← h2,hw']))
  have hi' := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_prod,Nat.card_eq_fintype_card,Fintype.card_coe] at hi'

end
end SFB

