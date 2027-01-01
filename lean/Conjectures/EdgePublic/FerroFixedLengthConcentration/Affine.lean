import Conjectures.EdgePublic.FerroFixedLengthConcentration.Base

noncomputable section
namespace FTOD.FLC
open Finset Equiv


variable {I : Type} [Fintype I] [DecidableEq I]

def coin (s : ℝ) (b : Bool) := if b then s else 1-s

def mix (h : I → ℝ) (f : (I → Bool) → ℝ) : ℝ :=
  ∑ b : I → Bool, (∏ i, coin (h i) (b i)) * f b

lemma mix_bound {h : I → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    {f : (I → Bool) → ℝ} {K : ℝ} (hf : ∀ b, |f b| ≤ K) :
    |mix h f| ≤ K := by
  have hu : (∑ b : I → Bool, ∏ i, coin (h i) (b i)) = 1 := by
    rw [← Fintype.prod_sum (κ:=fun _ : I => Bool) (fun i b => coin (h i) b)]
    simp [coin]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b : I → Bool, (∏ i, coin (h i) (b i)) * K := by
      refine sum_le_sum fun b _ => ?_
      have hn : 0 ≤ ∏ i, coin (h i) (b i) := by
        exact prod_nonneg fun i _ => by
          unfold coin
          split
          · exact (hh i).1
          exact sub_nonneg.mpr (hh i).2
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_left (hf b) hn
    _ = K := by rw [← sum_mul,hu,one_mul]

lemma mix_det (b : I → Bool) (f : (I → Bool) → ℝ) :
    mix (fun z => if b z then 1 else 0) f = f b := by
  unfold mix
  rw [sum_eq_single b]
  · have h (i : I) : coin (if b i then 1 else 0) (b i) = 1 := by
      cases b i <;> simp [coin]
    simp [h]
  · intro c _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have e : coin (if b i then 1 else 0) (c i) = 0 := by
      cases h : b i <;> cases h' : c i <;> simp [coin,h,h'] at hi ⊢
    rw [prod_eq_zero (mem_univ i) e,zero_mul]
  simp



def plug (z : I) (v : Bool) (w : {i // i ≠ z} → Bool) :=
  (Equiv.funSplitAt z Bool).symm (v,w)

omit [Fintype I] in
lemma plug_eq (z : I) (v : Bool) (w : {i // i ≠ z} → Bool) :
    plug z v w z = v := congrArg Prod.fst ((Equiv.funSplitAt z Bool).apply_symm_apply (v,w))

omit [Fintype I] in
lemma plug_ne {i z : I} (hi : i ≠ z) (v : Bool) (w : {i // i ≠ z} → Bool) :
    plug z v w i = w ⟨i,hi⟩ :=
  congrFun (congrArg Prod.snd ((Equiv.funSplitAt z Bool).apply_symm_apply (v,w))) ⟨i,hi⟩

def slope (z : I) (h : I → ℝ) (f : (I → Bool) → ℝ) :=
  mix (fun i : {i // i ≠ z} => h i) (fun w => f (plug z true w) - f (plug z false w))

lemma slope_bound (z : I) {h : I → ℝ} (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1)
    {f : (I → Bool) → ℝ} {K : ℝ}
    (hf : ∀ b c, (∀ i, i ≠ z → b i = c i) → |f b - f c| ≤ K) :
    |slope z h f| ≤ K := by
  refine mix_bound (h:=fun i : {i // i ≠ z} => h i) (f:=fun w => f (plug z true w) - f (plug z false w)) (fun i => hh i.val) ?_
  exact fun w => hf _ _ fun _ hi => by rw [plug_ne hi,plug_ne hi]

lemma slope_congr {z : I} {h g : I → ℝ} (he : ∀ i, i ≠ z → h i = g i)
    (f : (I → Bool) → ℝ) : slope z h f = slope z g f := by
  unfold slope
  rw [show (fun i : {i // i ≠ z} => h i) = (fun i : {i // i ≠ z} => g i) from
    funext fun i => he _ i.property]

lemma mix_step {z : I} {h g : I → ℝ} (he : ∀ i, i ≠ z → h i = g i)
    (f : (I → Bool) → ℝ) :
    mix h f - mix g f = (h z - g z) * slope z h f := by
  have decomp (p : I → ℝ) :
      mix p f = ∑ w : {i // i ≠ z} → Bool,
        (∏ i : {i // i ≠ z}, coin (p i) (w i)) *
          (p z * f (plug z true w) + (1-p z) * f (plug z false w)) := by
    unfold mix
    rw [← Equiv.sum_comp (Equiv.funSplitAt z Bool).symm,Fintype.sum_prod_type_right]
    refine sum_congr rfl fun w _ => ?_
    have prod' (v : Bool) :
        (∏ i, coin (p i) (plug z v w i)) =
          coin (p z) v * ∏ i : {i // i ≠ z}, coin (p i) (w i) := by
      rw [← mul_prod_erase _ _ (mem_univ z),plug_eq,prod_subtype _ (p:=fun i => i ≠ z) (by simp)]
      congr 1
      exact prod_congr rfl fun i _ => by rw [plug_ne i.property]
    rw [Fintype.sum_bool]
    change (∏ i, coin (p i) (plug z true w i)) * f (plug z true w) +
      (∏ i, coin (p i) (plug z false w i)) * f (plug z false w) = _
    rw [prod',prod']
    simp only [coin,ite_true,Bool.false_eq_true,ite_false]
    ring
  rw [decomp,decomp,slope,mix,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  rw [show (∏ i : {i // i ≠ z}, coin (g i) (w i)) =
      ∏ i : {i // i ≠ z}, coin (h i) (w i) from
      prod_congr rfl fun i _ => by rw [he _ i.property]]
  ring

end FTOD.FLC
